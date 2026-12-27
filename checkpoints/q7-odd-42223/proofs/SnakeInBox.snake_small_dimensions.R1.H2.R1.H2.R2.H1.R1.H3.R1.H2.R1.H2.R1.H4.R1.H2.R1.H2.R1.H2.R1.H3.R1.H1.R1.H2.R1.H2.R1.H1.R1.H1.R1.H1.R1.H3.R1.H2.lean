import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 56627600613411) (lf 1597519) (lf 56627600613411) (lf 56627600613411)) (lf 97926090784102505085681668) (lf 68726792429645)) (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 125359358771296) (lf 3154468903) (lf 3154468903)) (lf 62128917192781) (lf 679987)) (node (node (lf 100615985488019) (lf 2031623) (lf 100615985488019) (lf 100615985488019)) (lf 1458324) (lf 136904298930329) (lf 14093884496544902529086)) (node (node (lf 2080595991) (lf 102266124582956) (lf 2080595991) (lf 2080595991)) (lf 35738356244527) (lf 1585320401323032608) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 16912449603) (lf 127005875364007) (lf 127005875364007)) (lf 44535120453641) (lf 139104127590605)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 138554572243056) (lf 35737416622125) (lf 35737416622125)) (lf 14430150867) (lf 17114800375)) (node (node (lf 10330320810210796666888) (lf 13892780056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9076653868811560468630) (lf 14698569883) (lf 17114734817)) (node (node (lf 18144022470681) (lf 102266795671606) (lf 18144022470681) (lf 18144022470681)) (lf 96114251527134608588390430) (lf 1876164) (lf 3440925))) (node (node (node (lf 40133852274697) (lf 3490135) (lf 40133852274697) (lf 40133852274697)) (node (lf 32438613270563) (lf 14228774996) (lf 32438613270563) (lf 32438613270563)) (lf 1925325) (lf 110621361574202983892762670)) (node (node (lf 46730922074131) (lf 10200743943) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 121510330785989) (lf 8523833451)) (node (node (lf 50031738724379) (lf 13087506460) (lf 50031738724379) (lf 50031738724379)) (lf 9224227824150620029098) (lf 139103053766869) (lf 1144052859925168320)) (node (node (lf 87045020344130017658339344) (lf 105565599039546) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1581121) (lf 57731273498665) (lf 3326251))) (node (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (node (lf 59927477755949) (lf 17047347326) (lf 59927477755949) (lf 59927477755949)) (lf 14832738501) (lf 13577312605488242360368)) (node (node (lf 14295474325) (lf 1105992) (lf 14295474325) (lf 14295474325)) (lf 3959873587) (lf 119311441649815) (lf 68726792364093)) (node (node (lf 51131384602653) (lf 105564391079976) (lf 51131384602653) (lf 51131384602653)) (lf 106115557187757) (lf 69825498701855) (lf 3514795)) (node (node (lf 2617548835) (lf 13087801408) (lf 2617548835) (lf 2617548835)) (lf 581699) (lf 16846282987) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 14362001475) (lf 56628540137507) (lf 56628540137507)) (lf 116561924366530) (lf 132507057873125)) (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 138553498501216) (lf 7449600047) (lf 7449600047)) (lf 53331750363153) (lf 2023603)) (node (node (lf 7895918115861830975622) (lf 17046683655) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228309043) (lf 1794139) (lf 17114816751)) (node (node (lf 6375596055) (lf 11543314476) (lf 6375596055) (lf 6375596055)) (lf 35738356211743) (lf 7181492323) (lf 3326231))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 647240) (lf 1384489) (lf 1384489)) (lf 12101532530700077023300) (lf 9298226494919463764140)) (node (node (lf 3422773267) (lf 3416479) (lf 3422773267) (lf 3422773267)) (node (lf 35737416605737) (lf 139654889193596) (lf 35737416605737) (lf 35737416605737)) (lf 14430134419) (lf 17114783975)) (node (node (lf 119307280507017) (lf 125354526933016) (lf 119307280507017) (lf 119307280507017)) (lf 4362412057) (lf 53332555816989) (lf 16980582625)) (node (node (lf 53328528793625) (lf 12214403126) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 108203214782563847118798886) (lf 3178785))) (node (node (node (lf 79791760533807327459983364) (lf 3211615) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736881380318601250) (lf 15034081376) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1925315) (lf 140203773452463)) (node (node (lf 46730922074117) (lf 11274616839) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849705) (lf 990910679573217476) (lf 8255135803)) (node (node (lf 87421711769747) (lf 116558702215196) (lf 87421711769747) (lf 87421711769747)) (lf 1548349) (lf 121510330736797) (lf 3195139)) (node (node (lf 88521223381137) (lf 12482895930) (lf 88521223381137) (lf 88521223381137)) (lf 4362592289) (lf 62129454227529) (lf 3178801))) (node (node (node (lf 253969) (lf 3506533) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651596) (lf 126458065109076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 15906480269) (lf 16175177937)) (node (node (lf 47830836387863) (lf 14227767303) (lf 47830836387863) (lf 47830836387863)) (lf 1532083) (lf 9076770979996205891734) (lf 14020088513050138345532)) (node (node (lf 85837127663780156267462668) (lf 11274936360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 16980091067) (lf 105784551419033653416149022) (lf 3326217)) (node (node (lf 11476983971) (lf 116561118134336) (lf 11476983971) (lf 11476983971)) (lf 1630403) (lf 62129722712165) (lf 3326271)))) (node (node (node (node (lf 106663500726406) (lf 3162443) (lf 106663500726406) (lf 106663500726406)) (node (lf 96218610196643) (lf 15301640259) (lf 96218610196643) (lf 96218610196643)) (lf 98530627489893313900199942) (lf 130307900350637)) (node (node (lf 5435957257) (lf 3506545) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 16644866148) (lf 11745452199) (lf 11745452199)) (lf 101553901283135817486237712) (lf 137455463973042)) (node (node (lf 1677910037) (lf 94568200896536) (lf 1677910037) (lf 1677910037)) (lf 3691307031) (lf 6376087635) (lf 9408965512754617893054)) (node (node (lf 14966595743) (lf 117659287601196) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 13134568226422340206660) (lf 3522841))) (node (node (node (lf 1237127) (lf 3424597) (lf 1237127) (lf 1237127)) (node (lf 89464347790445215167578120) (lf 15033172040) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12101532530700077006856) (lf 62129856929839)) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 46734814781461) (lf 16577781943)) (node (node (lf 972865490711134356) (lf 138548666662936) (lf 972865490711134356) (lf 972865490711134356)) (lf 34638576115739) (lf 68725987057749) (lf 16980385985)) (node (node (lf 53328528777241) (lf 117659958689846) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117047) (lf 135255904018630) (lf 3227943))) (node (node (node (lf 92368641532038) (lf 3375457) (lf 92368641532038) (lf 92368641532038)) (node (lf 1053937981860438178) (lf 15436734566) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5436448837) (lf 1974385)) (node (node (lf 10268876947) (lf 12214255623) (lf 10268876947) (lf 10268876947)) (lf 106114751766673) (lf 990910679573102740) (lf 16980598971)) (node (node (lf 981871590655615122) (lf 126454307012636) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064438813) (lf 9298167940976811278492) (lf 3260675)) (node (node (lf 106113677861009) (lf 123157785346106) (lf 106113677861009) (lf 106113677861009)) (lf 11806208975238779502624) (lf 1925227) (lf 3506487))) (node (node (node (lf 647215) (lf 3424615) (lf 647215) (lf 647215)) (node (lf 846773498580123788) (lf 139652204838996) (lf 846773498580123788) (lf 846773498580123788)) (lf 778319) (lf 974947)) (node (node (lf 84022336846697872777953286) (lf 15033171975) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388643) (lf 136903762043093) (lf 16980484285)) (node (node (lf 8117288054694580748428) (lf 123156577386536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16980123837) (lf 8265145767599913156766) (lf 3326221)) (node (node (lf 55528088969251) (lf 126456722931776) (lf 55528088969251) (lf 55528088969251)) (lf 55530505183301) (lf 59930565189677) (lf 3440961)))) (node (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 16107044931) (lf 127005338443943) (lf 127005338443943)) (lf 1035941177349128326) (lf 132507057823917)) (node (node (lf 10805715081) (lf 3424627) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 16644882534) (lf 16040452263) (lf 16040452263)) (lf 5704933395) (lf 8523800631)) (node (node (lf 18143619751945) (lf 10201096216) (lf 18143619751945) (lf 18143619751945)) (lf 1107989974220161190) (lf 16846135515) (lf 17114833089)) (node (node (lf 12819095703) (lf 131952938975276) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 13134568226422339960868) (lf 3277083))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 13745036271621) (lf 13745036271621)) (node (lf 96768366002312) (lf 2031688) (lf 96768366002312) (lf 96768366002312)) (lf 12175328519692063703106) (lf 69826438324327)) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (lf 62125695639569) (lf 12544200348022960848916) (lf 8523849851)) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665754) (lf 68725987057693) (lf 16175079617)) (node (node (lf 35736342700049) (lf 131953610063926) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866527) (lf 1108016365720617126) (lf 3424553))) (node (node (node (lf 24740957888517) (lf 3490145) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055131685) (lf 2031823) (lf 26941055131685) (lf 26941055131685)) (lf 6241755205) (lf 62129722499121)) (node (node (lf 14295408787) (lf 12885426183) (lf 14295408787) (lf 14295408787)) (lf 132504104607913) (lf 12618104419007622332438) (lf 16846250171)) (node (node (lf 33537319477275) (lf 139648446742556) (lf 33537319477275) (lf 33537319477275)) (lf 68723839311917) (lf 69825498701915) (lf 3350935)) (node (node (lf 8265006124671624773784) (lf 16644522042) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953559217) (lf 7449960491) (lf 3277113))) (node (node (node (lf 1433745) (lf 3457387) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 131955757547606) (lf 3288719403) (lf 3288719403)) (lf 1827023) (lf 1007699)) (node (node (lf 118207768879251) (lf 15435874311) (lf 118207768879251) (lf 118207768879251)) (lf 12685041813) (lf 136903762043033) (lf 2089087)) (node (node (lf 2214846491) (lf 16644374568) (lf 2214846491) (lf 2214846491)) (lf 16980091037) (lf 53332689952801) (lf 3260687)) (node (node (lf 55528088969221) (lf 139650862661696) (lf 55528088969221) (lf 55528088969221)) (lf 55531042086981) (lf 62129722662957) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 1695939) (lf 56628003282983) (lf 56628003282983)) (lf 97926681079912863791333380) (lf 68726792429613)) (node (node (lf 1695903) (lf 3309935) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 126458870415456) (lf 4228243499) (lf 4228243499)) (lf 53331750395921) (lf 13651140118577370775602)) (node (node (lf 118209782145171) (lf 2031751) (lf 118209782145171) (lf 118209782145171)) (lf 12617924756) (lf 1117015867454570708) (lf 14093884496544902398014)) (node (node (lf 4228112411) (lf 105564659515436) (lf 4228112411) (lf 4228112411)) (lf 35738356244511) (lf 6913040483) (lf 3211543))) (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 16913031292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 57729796874309) (lf 130307497500845)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688749) (lf 139654083887216) (lf 62125695688749) (lf 62125695688749)) (lf 14698586323) (lf 16712130791)) (node (node (lf 88520954929301) (lf 116558433779736) (lf 88520954929301) (lf 88520954929301)) (lf 4362526761) (lf 1810525) (lf 17114734785)) (node (node (lf 35736342749213) (lf 105565330604086) (lf 35736342749213) (lf 35736342749213)) (lf 96114251522628260181950494) (lf 15839568068) (lf 3473693))) (node (node (node (lf 40134926016521) (lf 3359067) (lf 40134926016521) (lf 40134926016521)) (node (lf 58826892337187) (lf 14362001487) (lf 58826892337187) (lf 58826892337187)) (lf 1794255) (lf 132507192090855)) (node (node (lf 46731190509587) (lf 10201653272) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783085) (lf 121510330785941) (lf 8523833435)) (node (node (lf 50031738707987) (lf 10469572636) (lf 50031738707987) (lf 50031738707987)) (lf 9224227824150620029082) (lf 121510733455517) (lf 1144050660901912768)) (node (node (lf 87046200935750735069642768) (lf 12482797626) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4362592317) (lf 62129454243913) (lf 3440941))) (node (node (node (lf 112160656195725) (lf 3391845) (lf 112160656195725) (lf 112160656195725)) (node (lf 59926672416781) (lf 117661971955796) (lf 59926672416781) (lf 59926672416781)) (lf 15906480325) (lf 13577312604388730732592)) (node (node (lf 954848893111279762) (lf 1695751) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959840803) (lf 9076798002144061571270) (lf 1711436586065690716)) (node (node (lf 51131384569877) (lf 11274838056) (lf 51131384569877) (lf 51131384569877)) (lf 106115557187741) (lf 69825364451415) (lf 3547567)) (node (node (lf 2885984291) (lf 12885491776) (lf 2885984291) (lf 2885984291)) (lf 680003) (lf 16040943787) (lf 3473723)))) (node (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 14362894422) (lf 56628540203047) (lf 56628540203047)) (lf 125358017388738) (lf 139104396091627)) (node (node (lf 5435957261) (lf 3441009) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 139653010145376) (lf 11879702699) (lf 11879702699)) (lf 62127843385361) (lf 2056403)) (node (node (lf 7896026205551422750854) (lf 17046757502) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405335) (lf 6376104027) (lf 17114816703)) (node (node (lf 6375858207) (lf 11543371820) (lf 6375858207) (lf 6375858207)) (lf 69823350956087) (lf 6913024035) (lf 3408153))) (node (node (node (lf 319495) (lf 3277139) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 1695816) (lf 3288670247) (lf 3288670247)) (lf 12101424440460528091144) (lf 1957999)) (node (node (lf 5570256915) (lf 3441021) (lf 5570256915) (lf 5570256915)) (lf 26941055115281) (lf 14698569875) (lf 17114783959)) (node (node (lf 88520954912905) (lf 126454038577176) (lf 88520954912905) (lf 88520954912905)) (lf 171527438139416) (lf 68725718605909) (lf 16980582593)) (node (node (lf 53330676293663) (lf 12214460470) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117051) (lf 108202919607636519910162470) (lf 3359011))) (node (node (node (lf 79791760605864921497911300) (lf 3277151) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218878664867) (lf 15301640271) (lf 96218878664867) (lf 96218878664867)) (lf 1925339) (lf 8855513644349823500462)) (node (node (lf 46731190509573) (lf 11275395112) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766697) (lf 990910679573217428) (lf 17114833147)) (node (node (lf 102815008792731) (lf 117658213859356) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026797) (lf 139103053717661) (lf 3219847)) (node (node (lf 106113677893785) (lf 13893058618) (lf 106113677893785) (lf 106113677893785)) (lf 4362575921) (lf 62129454227497) (lf 3359031))) (node (node (node (lf 385041) (lf 3539301) (lf 385041) (lf 385041)) (node (lf 90673421238059478307602444) (lf 131955623329876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1695823) (lf 16175177905)) (node (node (lf 47832447000599) (lf 14228185172) (lf 47832447000599) (lf 47832447000599)) (lf 1466531) (lf 9076798002144061472918) (lf 1711436585126035516)) (node (node (lf 85837127663781805736230924) (lf 13892911144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103916399599773) (lf 105785658223678075989245982) (lf 3178765)) (node (node (lf 12013854883) (lf 117660629778496) (lf 12013854883) (lf 12013854883)) (lf 1728707) (lf 68727060930667) (lf 3350935)))) (node (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 100616656707747) (lf 15302418532) (lf 100616656707747) (lf 100616656707747)) (lf 98531217785703672605851654) (lf 139104127639725)) (node (node (lf 5436088337) (lf 3539313) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 138553766936676) (lf 12819226795) (lf 12819226795)) (lf 1728595) (lf 2023543)) (node (node (lf 18143619768329) (lf 100065759117336) (lf 18143619768329) (lf 18143619768329)) (lf 34638307581975) (lf 6107586587) (lf 17114833145)) (node (node (lf 10671579287) (lf 123156845821996) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 13134568226422340206628) (lf 3162395))) (node (node (node (lf 1368199) (lf 3473749) (lf 1368199) (lf 1368199)) (node (lf 96768366002312) (lf 15301640264) (lf 96768366002312) (lf 96768366002312)) (lf 647245) (lf 69826572574823)) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (lf 62125695672337) (lf 1531274456545771588) (lf 16577650871)) (node (node (lf 972861642219094152) (lf 139648178307096) (lf 972861642219094152) (lf 972861642219094152)) (lf 67624193450011) (lf 53332555767837) (lf 16712081633)) (node (node (lf 35736342732817) (lf 123157516910646) (lf 35736342732817) (lf 35736342732817)) (lf 105015911309487) (lf 135255904018598) (lf 3260711))) (node (node (node (lf 92369178402950) (lf 3408225) (lf 92369178402950) (lf 92369178402950)) (node (lf 1053944579064430763) (lf 16107044943) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6241787981) (lf 62129856946257)) (node (node (lf 117108257235091) (lf 12214919222) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 1761367) (lf 17114816747)) (node (node (lf 981886983952629915) (lf 131951865233436) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860077) (lf 9298167940976408625308) (lf 3285391)) (node (node (lf 123705863905425) (lf 125356808634426) (lf 123705863905425) (lf 123705863905425)) (lf 12953575613) (lf 7449976939) (lf 3522871))) (node (node (node (lf 9961593105864873607174) (lf 3457383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1062952877965025450) (lf 123159664394326) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 909391) (lf 974931)) (node (node (lf 84023517438318590189256710) (lf 15033491552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388627) (lf 119311441764505) (lf 16980353213)) (node (node (lf 8117414157133615939732) (lf 125355600674856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557073053) (lf 9371954918371161129118) (lf 3162383)) (node (node (lf 55528357404707) (lf 131954281152576) (lf 55528357404707) (lf 55528357404707)) (lf 55531042054213) (lf 68726792478765) (lf 3473729)))) (node (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 16107724912) (lf 127005875314855) (lf 127005875314855)) (lf 8486466157489704943750) (lf 139104396091597)) (node (node (lf 11879456905) (lf 3506547) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 138553901154406) (lf 16040583343) (lf 16040583343)) (lf 6107619411) (lf 7986798679)) (node (node (lf 2214797333) (lf 13087473688) (lf 2214797333) (lf 2214797333)) (lf 1107989974220161174) (lf 14832853147) (lf 17114800369)) (node (node (lf 14966579351) (lf 16644407340) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 15839568068) (lf 3326235))) (node (node (node (lf 22541129293829) (lf 3408215) (lf 22541129293829) (lf 22541129293829)) (node (lf 11812544648) (lf 16912449608) (lf 11812544648) (lf 11812544648)) (lf 1695949) (lf 69826438291503)) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446929) (lf 1531274456545656852) (lf 8389615723)) (node (node (lf 32437673631771) (lf 102265050841116) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550600218) (lf 68725718556749) (lf 1144052860462170336)) (node (node (lf 53328528744465) (lf 16644489270) (lf 53328528744465) (lf 53328528744465)) (lf 140200551833775) (lf 1108016365720617126) (lf 3522857))) (node (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 16912449615) (lf 26941055131661) (lf 26941055131661)) (lf 5167947789) (lf 13577312605488510992464)) (node (node (lf 10537345173) (lf 12886007872) (lf 10537345173) (lf 10537345173)) (lf 132503030800529) (lf 12618104422856248573974) (lf 16846119099)) (node (node (lf 51129505521691) (lf 94569274638376) (lf 51129505521691) (lf 51129505521691)) (lf 68723839311901) (lf 53332690034719) (lf 3416479)) (node (node (lf 8265006124671624773776) (lf 138550948364346) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953559201) (lf 7181459499) (lf 3309881))) (node (node (node (lf 1695889) (lf 3162479) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 16644751446) (lf 3288719399) (lf 3288719399)) (lf 1958095) (lf 1007667)) (node (node (lf 100615985504407) (lf 15436144742) (lf 100615985504407) (lf 100615985504407)) (lf 12617924756) (lf 136904298930389) (lf 69826975227967)) (node (node (lf 2214846487) (lf 138549740404776) (lf 2214846487) (lf 2214846487)) (lf 9298023808194401632412) (lf 1585320401457348688) (lf 3293455)) (node (node (lf 55528357404677) (lf 589891) (lf 55528357404677) (lf 55528357404677)) (lf 46734412128261) (lf 68727060930637) (lf 3178821))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 14227767363) (lf 56628540153895) (lf 56628540153895)) (lf 97926681115943859833552900) (lf 59930162339885)) (node (node (lf 1695919) (lf 3342703) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 131956428636256) (lf 7449468971) (lf 7449468971)) (lf 62127843418129) (lf 2056439)) (node (node (lf 118209782210711) (lf 16912449543) (lf 118209782210711) (lf 118209782210711)) (lf 1540244) (lf 1008925627905638552) (lf 14093884496544365527102)) (node (node (lf 6375596059) (lf 11543273516) (lf 6375596059) (lf 6375596059)) (lf 69823350956091) (lf 7181475939) (lf 3227927))) (node (node (node (lf 78582687194285503361908741) (lf 3244369) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 8486285992611741450374) (lf 17046683715) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120437257) (lf 139104127393965)) (node (node (lf 5570207763) (lf 3375485) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688745) (lf 16913465468) (lf 62125695688745) (lf 62125695688745)) (lf 14295916691) (lf 16712130775)) (node (node (lf 84122774184073) (lf 117657945423896) (lf 84122774184073) (lf 84122774184073)) (lf 4362526745) (lf 53332555817045) (lf 17114603713)) (node (node (lf 53328528793629) (lf 12214362166) (lf 53328528793629) (lf 53328528793629)) (lf 106115691405495) (lf 1892455) (lf 3490077))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 14362992726) (lf 58827831877675) (lf 58827831877675)) (lf 1925327) (lf 140203907735783)) (node (node (lf 15944596496389) (lf 10469212167) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849709) (lf 121510599237781) (lf 8523833403)) (node (node (lf 10404368998033204142098) (lf 10469629980) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224218816401005428890) (lf 123709890928797) (lf 1135043461647171776)) (node (node (lf 106113677910169) (lf 13087752250) (lf 106113677910169) (lf 106113677910169)) (lf 35738356260897) (lf 62129454243881) (lf 3457325))) (node (node (node (lf 112161729937549) (lf 3424613) (lf 112161729937549) (lf 112161729937549)) (node (lf 59927477723173) (lf 123159530176596) (lf 59927477723173) (lf 59927477723173)) (lf 13758931085) (lf 16175194349)) (node (node (lf 1237015) (lf 1105999) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 8191327264458147414166) (lf 1711436586065690684)) (node (node (lf 85835946946058649289785356) (lf 13087604776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12685107373) (lf 69825364451359) (lf 3178761)) (node (node (lf 2886000675) (lf 12885549120) (lf 2886000675) (lf 2886000675)) (lf 811075) (lf 16846250155) (lf 3522875)))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 15033172035) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1630279) (lf 132507057873069)) (node (node (lf 2214731785) (lf 3457393) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (lf 62128917192721) (lf 2056371)) (node (node (lf 1253401) (lf 85772107743256) (lf 1253401) (lf 1253401)) (lf 4228309031) (lf 6241869907) (lf 17114718399)) (node (node (lf 10805829783) (lf 13892943916) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 106993846205060452603936802) (lf 3424537))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 14227767368) (lf 57727649128487) (lf 57727649128487)) (lf 12101532526851584983048) (lf 62129856929895)) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 8043744303020015894674) (lf 17114783927)) (node (node (lf 119307280490633) (lf 131951596797976) (lf 119307280490633) (lf 119307280490633)) (lf 171528109228056) (lf 68725718605853) (lf 16980517089)) (node (node (lf 18143888220177) (lf 13893025846) (lf 18143888220177) (lf 18143888220177)) (lf 106115691372719) (lf 108203214755541699262988326) (lf 3457315))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (node (lf 102815948431523) (lf 15302516836) (lf 102815948431523) (lf 102815948431523)) (lf 1053962173398220994) (lf 9372026984762365821102)) (node (node (lf 10182728842672787832836) (lf 11543085063) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 97318390276241) (lf 972894631594852500) (lf 16980599019)) (node (node (lf 102814874558611) (lf 123155772080156) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026781) (lf 9298167940976811344076) (lf 3227907)) (node (node (lf 123705863938201) (lf 116560715481146) (lf 123705863938201) (lf 123705863938201)) (lf 4362575905) (lf 57731139051561) (lf 3408183))) (node (node (node (lf 647185) (lf 3359079) (lf 647185) (lf 647185)) (node (lf 103915728511147) (lf 16644735060) (lf 103915728511147) (lf 103915728511147)) (lf 663631) (lf 1085498367919390896)) (node (node (lf 47832446984211) (lf 14362001415) (lf 47832446984211) (lf 47832446984211)) (lf 1466515) (lf 9076798001593970114710) (lf 16980599021)) (node (node (lf 88521223397525) (lf 116559507521576) (lf 88521223397525) (lf 88521223397525)) (lf 12953559213) (lf 140202833862871) (lf 3195149)) (node (node (lf 97867944738979) (lf 123158187999296) (lf 97867944738979) (lf 97867944738979)) (lf 1613893) (lf 62129722712109) (lf 3375425)))) (node (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 127004935774371) (lf 15435874371) (lf 127004935774371) (lf 127004935774371)) (lf 98531217821735768159698950) (lf 139104396091621)) (node (node (lf 5436219409) (lf 3359091) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 139653278580836) (lf 16040452267) (lf 16040452267)) (lf 5839167571) (lf 8523800679)) (node (node (lf 2214797335) (lf 102264782405656) (lf 2214797335) (lf 2214797335)) (lf 93696104730988573316399126) (lf 104576584825608357357961242) (lf 17114833137)) (node (node (lf 12819095707) (lf 125355869110316) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 13134550210374361710628) (lf 3195163))) (node (node (node (lf 1630343) (lf 3490133) (lf 1630343) (lf 1630343)) (node (lf 11812544678) (lf 15435874376) (lf 11812544678) (lf 11812544678)) (lf 745551) (lf 62129856897071)) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 1531274456545771540) (lf 16712122584)) (node (node (lf 972865490711134344) (lf 92369446043676) (lf 972865490711134344) (lf 972865490711134344)) (lf 94902964506261946789871642) (lf 68725987057741) (lf 16712081601)) (node (node (lf 53328528777233) (lf 125356540198966) (lf 53328528777233) (lf 53328528777233)) (lf 140200551866551) (lf 130857387475110) (lf 3326247))) (node (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 1053944579064422562) (lf 16107823216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7315529805) (lf 62129856946225)) (node (node (lf 10537312403) (lf 12482723847) (lf 10537312403) (lf 10537312403)) (lf 132503030833297) (lf 12618104422856248672326) (lf 17114816731)) (node (node (lf 1286173) (lf 16644276252) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 1826911) (lf 3293443)) (node (node (lf 123708011454617) (lf 126456320278586) (lf 123708011454617) (lf 123708011454617)) (lf 12953575601) (lf 7315742763) (lf 3211577))) (node (node (node (lf 1187975) (lf 3506535) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 125358687682646) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1712335) (lf 974899)) (node (node (lf 84023517546408279781031942) (lf 15301640199) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824099) (lf 136904298930391) (lf 139104127525053)) (node (node (lf 8117414157133615890572) (lf 126455112319016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12684992669) (lf 1843297) (lf 3211535)) (node (node (lf 24741763391493) (lf 16644571200) (lf 24741763391493) (lf 24741763391493)) (lf 46734143692805) (lf 68727060930661) (lf 3506497)))) (node (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360931) (lf 2031683) (lf 100617059360931) (lf 100617059360931)) (lf 44535120453701) (lf 139104396091565)) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 139653412798566) (lf 1450033) (lf 1450033)) (lf 5839151123) (lf 7986798647)) (node (node (lf 1677893641) (lf 10201137176) (lf 1677893641) (lf 1677893641)) (lf 1107986125593821334) (lf 16846151899) (lf 17114800353)) (node (node (lf 14966841503) (lf 138550008840236) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 1933541) (lf 3375389))) (node (node (node (lf 40133315338245) (lf 3424599) (lf 40133315338245) (lf 40133315338245)) (node (lf 1400875) (lf 17046683720) (lf 1400875) (lf 1400875)) (lf 1679555) (lf 110620845065368920025317422)) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (lf 91880723694654925561987088) (lf 119311307530437) (lf 8389615707)) (node (node (lf 32437539397651) (lf 105563585773596) (lf 32437539397651) (lf 32437539397651)) (lf 94905178115550791936065562) (lf 68725718556701) (lf 1144052860462170304)) (node (node (lf 53330676293657) (lf 138550679928886) (lf 53330676293657) (lf 53330676293657)) (lf 140200551833759) (lf 62129454243941) (lf 3195179))) (node (node (node (lf 9887797112474236461060) (lf 3539297) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 24741897609229) (lf 16913129596) (lf 24741897609229) (lf 24741897609229)) (lf 7315628109) (lf 13577312605488510992432)) (node (node (lf 117108525703317) (lf 1597575) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497320592) (lf 119311441748167) (lf 9372081034554964132026)) (node (node (lf 33537319477269) (lf 100066832859176) (lf 33537319477269) (lf 33537319477269)) (lf 68723570745373) (lf 69825498701911) (lf 3424517)) (node (node (lf 8265006124671490523280) (lf 139650460008506) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 869299194305052832) (lf 109412288176133265261609002) (lf 3359035))) (node (node (node (lf 1302663) (lf 3211631) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 138552827412566) (lf 4228259887) (lf 4228259887)) (lf 53331750395977) (lf 811091)) (node (node (lf 118208171548823) (lf 16107044871) (lf 118208171548823) (lf 118208171548823)) (lf 1540274) (lf 123709622493337) (lf 69826438225983)) (node (node (lf 4228128799) (lf 139649252048936) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 1585320401457348640) (lf 3326223)) (node (node (lf 10773096719422698307588) (lf 1597512) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 55530505150469) (lf 68727060930605) (lf 3227973))))) (node (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 14228676692) (lf 30239724199971) (lf 30239724199971)) (lf 125908377247941) (lf 68726792233005)) (node (node (lf 927837191354318982) (lf 3375473) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 16644833376) (lf 7449468967) (lf 7449468967)) (lf 62128917192777) (lf 2023635)) (node (node (lf 6715326495144419672198) (lf 16912539772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 1117015867454554264) (lf 14093884494345342271550)) (node (node (lf 4228112407) (lf 13087637548) (lf 4228112407) (lf 4228112407)) (lf 35738356211759) (lf 6778806307) (lf 3277079))) (node (node (node (lf 73735) (lf 3260753) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 17047249022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57729259970569) (lf 9298240007368015970476)) (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 17047683198) (lf 62126769446959) (lf 62126769446959)) (lf 14698602707) (lf 16712130743)) (node (node (lf 119307280507029) (lf 123155503644696) (lf 119307280507029) (lf 119307280507029)) (lf 3691323417) (lf 68725987057755) (lf 16980582641)) (node (node (lf 35736342749209) (lf 13087719478) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405487) (lf 108203214782563847118798918) (lf 3522845))) (node (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736874783114616866) (lf 15033172047) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1794243) (lf 140203773485287)) (node (node (lf 46731190542357) (lf 10470088732) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 119311307415701) (lf 8255266875)) (node (node (lf 10404369013426501148690) (lf 13892812828) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9224227823600260169882) (lf 139103053717709) (lf 3187075)) (node (node (lf 123705863954585) (lf 12482838586) (lf 123705863954585) (lf 123705863954585)) (lf 4362592305) (lf 57731273269289) (lf 3522861))) (node (node (node (lf 112161730035853) (lf 3457381) (lf 112161730035853) (lf 112161730035853)) (node (lf 90673421238059478307651620) (lf 125358553464916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15906611405) (lf 16175194289)) (node (node (lf 47830433718291) (lf 1695879) (lf 47830433718291) (lf 47830433718291)) (lf 1499315) (lf 9076798002144061571222) (lf 1711436586065559612)) (node (node (lf 85837127663781805736280084) (lf 11274879016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107357) (lf 69825364418591) (lf 3227913)) (node (node (lf 87650737709102135901454371) (lf 13893107776) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1614019) (lf 1941613) (lf 3277119)))) (node (node (node (node (lf 1597603) (lf 3490121) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 15033983072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687899719) (lf 139104127639781)) (node (node (lf 3288473609) (lf 3482023) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 131956697071716) (lf 12819243183) (lf 12819243183)) (lf 101553310987325458780586000) (lf 1728691)) (node (node (lf 18143619768341) (lf 92369177608216) (lf 18143619768341) (lf 18143619768341)) (lf 4228309015) (lf 6241869851) (lf 17114587327)) (node (node (lf 12819112095) (lf 116559775957036) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 1876069) (lf 3490073))) (node (node (node (lf 1122439) (lf 3391829) (lf 1122439) (lf 1122439)) (node (lf 2751782921) (lf 14362001480) (lf 2751782921) (lf 2751782921)) (lf 12101532530700077023240) (lf 69826572574827)) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (lf 35737416605713) (lf 1744981) (lf 16577781975)) (node (node (lf 720660063086346376) (lf 16644243480) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 53332555767885) (lf 16980517057)) (node (node (lf 35736342732825) (lf 116560447045686) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372703) (lf 108203214782563847118569510) (lf 3309861))) (node (node (node (lf 83572548509830) (lf 3342687) (lf 83572548509830) (lf 83572548509830)) (node (lf 129205167022243) (lf 15435874383) (lf 129205167022243) (lf 129205167022243)) (lf 1679437) (lf 9372022478413690945710)) (node (node (lf 86321931657363) (lf 11543830572) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833321) (lf 990909030104334484) (lf 16980599003)) (node (node (lf 120409073868947) (lf 125354795368476) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311931) (lf 9298167940976811344028) (lf 3252619)) (node (node (lf 123708011454621) (lf 117660227125306) (lf 123708011454621) (lf 123708011454621)) (lf 4362477601) (lf 62129453998121) (lf 3424567))) (node (node (node (lf 647199) (lf 3408231) (lf 647199) (lf 647199)) (node (lf 130304812884139) (lf 138552693194836) (lf 130304812884139) (lf 130304812884139)) (lf 647239) (lf 1007735)) (node (node (lf 47832447049751) (lf 14362402902) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 123709622509781) (lf 16980598973)) (node (node (lf 121508719763613) (lf 117659019165736) (lf 121508719763613) (lf 121508719763613)) (lf 12953559197) (lf 123710025162911) (lf 3244301)) (node (node (lf 24741763391523) (lf 125357211287616) (lf 24741763391523) (lf 24741763391523)) (lf 46734412161093) (lf 68726792478821) (lf 3408193)))) (node (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (node (lf 100617059377319) (lf 15436636262) (lf 100617059377319) (lf 100617059377319)) (lf 963883583311200390) (lf 132507057823949)) (node (node (lf 82209907429036952849055752) (lf 3391859) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819226791) (lf 131956831289446) (lf 12819226791) (lf 12819226791)) (lf 6107603027) (lf 8523800663)) (node (node (lf 1677910025) (lf 105563317338136) (lf 1677910025) (lf 1677910025)) (lf 855784546461073558) (lf 14967087323) (lf 17114833121)) (node (node (lf 14966579355) (lf 126455380754476) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 13134568224772871192612) (lf 3244315))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 11342758024) (lf 16107044936) (lf 11342758024) (lf 11342758024)) (lf 876623) (lf 69826572574767)) (node (node (lf 12013756563) (lf 3408255) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 1531270608053633044) (lf 2056315)) (node (node (lf 972865490711117960) (lf 94568469331996) (lf 972865490711117960) (lf 972865490711117960)) (lf 94905178124558541550665770) (lf 53332555702301) (lf 16711950529)) (node (node (lf 53330676293661) (lf 126456051843126) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866543) (lf 135255433986214) (lf 3408169))) (node (node (node (lf 24740957921293) (lf 3473761) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 2031695) (lf 1417261) (lf 1417261)) (lf 5436448781) (lf 62129856716849)) (node (node (lf 117108525670547) (lf 12483354682) (lf 117108525670547) (lf 117108525670547)) (lf 106114751733905) (lf 12618104422856248672278) (lf 17114816699)) (node (node (lf 18143888236565) (lf 138548935098396) (lf 18143888236565) (lf 18143888236565)) (lf 35738221912093) (lf 53332690034775) (lf 3326211)) (node (node (lf 123708011454609) (lf 131953878499386) (lf 123708011454609) (lf 123708011454609)) (lf 12953575585) (lf 7449960547) (lf 3227961))) (node (node (node (lf 1302673) (lf 3359083) (lf 1302673) (lf 1302673)) (node (lf 1062952877965025420) (lf 126458199326806) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1695943) (lf 1007715)) (node (node (lf 100615582834835) (lf 15301927012) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 123709622509721) (lf 1139548160517701820)) (node (node (lf 1302559) (lf 131952670539816) (lf 1302559) (lf 1302559)) (lf 16980091053) (lf 53332690051153) (lf 3244303)) (node (node (lf 55528357437477) (lf 138551351017536) (lf 55528357437477) (lf 55528357437477)) (lf 55530236715013) (lf 62129722662989) (lf 3522881)))) (node (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 2031811) (lf 127005875298467) (lf 127005875298467)) (lf 40136939708425) (lf 132507057627309)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 16644964464) (lf 26941189365801) (lf 26941189365801)) (lf 102157552558725185994768402) (lf 7986667575)) (node (node (lf 2214797321) (lf 10201194520) (lf 2214797321) (lf 2214797321)) (lf 1107989974220062870) (lf 14967070875) (lf 17114800321)) (node (node (lf 1318945) (lf 139649520484396) (lf 1318945) (lf 1318945)) (lf 96111964126363120197550110) (lf 15839568068) (lf 3391773))) (node (node (node (lf 40133852209157) (lf 3473751) (lf 40133852209157) (lf 40133852209157)) (node (lf 32438747504683) (lf 14227767375) (lf 32438747504683) (lf 32438747504683)) (lf 1794253) (lf 110621361578709332567638062)) (node (node (lf 15944596496403) (lf 3539327) (lf 15944596496403) (lf 15944596496403)) (lf 91882494582086001678942224) (lf 119311307530389) (lf 8389615675)) (node (node (lf 50029725442067) (lf 10469531676) (lf 50029725442067) (lf 50029725442067)) (lf 105016045559979) (lf 68725718491165) (lf 1144052860462039232)) (node (node (lf 53330676293649) (lf 139650191573046) (lf 53330676293649) (lf 53330676293649)) (lf 9371810785588751483038) (lf 57731273498697) (lf 3309867))) (node (node (node (lf 9887797121270329483268) (lf 3309923) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538393350181) (lf 17046683727) (lf 33538393350181) (lf 33538393350181)) (lf 100344827939109294114897932) (lf 13577312605488510795824)) (node (node (lf 14295441557) (lf 589831) (lf 14295441557) (lf 14295441557)) (lf 1466419) (lf 119311441748119) (lf 2072701)) (node (node (lf 51129505521677) (lf 102265856147496) (lf 51129505521677) (lf 51129505521677)) (lf 12953559227) (lf 53332690001951) (lf 3449251)) (node (node (lf 1335331) (lf 12885450816) (lf 1335331) (lf 1335331)) (lf 565315) (lf 16040960235) (lf 3391803))) (node (node (node (lf 1433735) (lf 3244399) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 139652339056726) (lf 7449485359) (lf 7449485359)) (lf 62127843418185) (lf 811059)) (node (node (lf 118209782161559) (lf 16107233392) (lf 118209782161559) (lf 118209782161559)) (lf 12617924756) (lf 136903762026649) (lf 14093884496544902529118)) (node (node (lf 6375612447) (lf 100067101294636) (lf 6375612447) (lf 6375612447)) (lf 35738356244535) (lf 1585320401457250336) (lf 3408145)) (node (node (lf 1368103) (lf 1695811) (lf 1368103) (lf 1368103)) (lf 55531042021381) (lf 62129722466349) (lf 3342661))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f2555c68905f9 0x1602556c5290aae 0x16a2557c4810a6e 0x12ca105c20b0c6a) (w 0x274c4e68ab187e6 0xdb417e4ab3938e 0x1dcc45087c8956b 0xafe03982bf0f93)) (q (w 0x1d5e00287590ead 0x167255bc6bf0dc9 0x227440a4ab98bce 0x2aee00284390e9a) (w 0x167255ec0bd0605 0x22a44174abf8c2a 0x1fde3b187f69583 0x1d32561c88f10cd))) (q (q (w 0x1d3e002874d8e9e 0x59c02f813d0ede 0x228c3ba476f82d6 0x2b1600280730e92) (w 0x59c02c813d0276 0x2f41804ac782d6 0x1f2e45a87ca9593 0x8ea565c8b510d9)) (q (w 0x37c1804acd809a 0xc02568c2e7159f 0x22a44534ad381b6 0x20d256bc7ef15ab) (w 0x13e451747618ec2 0x2b6e026823895b3 0x89a56ec6190b39 0x14e42be4adf83d2)))) (q (q (q (w 0x1cc3ac877c95c3 0xc123bec8050eb3 0x18413b4ae381be 0x2b9e1b3830295cb) (w 0x1d92574c0e10605 0x1cc02587731142 0x125429e84b48ecb 0x2bb644a868295d7)) (q (w 0x1b9a577c4630811 0x2bbc2ce4af18a7a 0x2bbe4fe80df0b42 0x2bce06984a50995) (w 0x225457ac8b51149 0x138a57bc6830dce 0x22d43f64af98942 0x2bf655c865c95f7))) (q (q (w 0x20f257fc4a30d21 0x2c0e45c8b01913e 0x1f3a582c21b0b6d 0x2c1e45c87cf913e) (w 0x2c2617682eb0021 0xc0a585c55d0af9 0x37c1814b0d81b2 0x2c463688690961f)) (q (w 0xbf2589c2e70635 0x227c45c4b1585ce 0x22d44594b1790e2 0x2c6e37983049633) (w 0x6dc2be4b1d8996 0x1d8c3e94b1f8a66 0x2c8635286b48fa7 0x1a3c1804b2389f2))))) (q (q (q (q (w 0x21c2593c4cb164b 0x2bec4594871913e 0xb9c1b482fc9167 0x1bbe37782fc95f7) (w 0x2c32594c6f105f9 0x2c644434b0d85da 0x2cb632e86ff1657 0x16c2597cad51111)) (q (w 0x12842744b318bbe 0x2cd645488529667 0x2ce62be8b37914e 0x216259dc4ff0d69) (w 0x2cf63fa885990b6 0x168259fc5450995 0x1a2418044bd897a 0xc740cc81089683))) (q (q (w 0xb9c1804b438632 0x2d1e4518812968b 0x2d2603984390eea 0x1c0a5a5c6350c5a) (w 0x22d44434b4d872a 0x2d4617582fc969f 0x21425a9c2eb0605 0x2d5e37f8b559632)) (q (w 0xf425acc0d10021 0x22043d94b5b9166 0x2d7606f81328f67 0x2d7e5ae84ff1471) (w 0x27164e288d70021 0x1f0c432c89f10c9 0x21a3e1c26b0b2e 0x28b25b0c8eb1482)))) (q (q (q (w 0x12543414b5f96be 0x281e503801096c7 0x1ef25b2c2e905f9 0xb2c11947bd9146) (w 0x2cd659a882e96cf 0x34417f4b698b02 0x228c3ca4b6b85da 0x2dbe29984ba96db)) (q (w 0x5ac3e2888f0f45 0x2dc624a84b68f47 0x2da25b9c75f10a9 0x2dbe5b78b758a66) (w 0x9aa5bbc37105f9 0xd74301853d0f46 0x2de61d583428f47 0x22245bdc8a910c5))) (q (q (w 0x2dfe331859916fb 0xc025c0c2c7010d 0x21a577ca3315de 0x4bc51a81c50432) (w 0x28b43e180df0b06 0x238451587a30c06 0x28ec11b8aef06ba 0x278c4c48b0916ee)) (q (w 0x4c01b89fd11c2 0x22400b80150032 0x394047808d007a 0x1f1644787c48f87) (w 0x1d8c3d34b83915a 0x63e0c780868f4f 0x1e945c2c85b115d 0xbc418b47a58dd6)))))) (q (q (q (q (q (w 0x1a2418f4b878426 0x219c44788329713 0xea61d480869717 0x9c4139846900c5) (w 0x2e3e4298580971b 0x2e3417d81e916b1 0xb2c5b3836d1612 0x754280813496b3)) (q (w 0x27f44708b5883ab 0x55401e8089006e 0xbc418e47c38f86 0x1f0c4f14b598426) (w 0xb2c11d47c3807a 0x2e3644788ac96cf 0x2e0e1358b830dc9 0x24725c8c6850685))) (q (q (w 0x1f0e01e80390f86 0x8dc146872705b9 0x2c2457787a31476 0x27f44c48a3916be) (w 0x8ec1e0808f002e 0xf404680e50f86 0xdc00980150112 0x1a8c352841a802f)) (q (w 0xa3633c86e6811f 0x14f42fa87a502d5 0xddc1678a3b146e 0x2bbc17e823b0692) (w 0x5c4fe8b5f1612 0x54009803711c2 0x5e072808d007a 0xd1a20dc6bf0dcd)))) (q (q (q (w 0x71c04347a386fa 0x1ae430186e48f4b 0x2bbe36b83468f87 0x2dbc10887a51461) (w 0x37c0088a2d046e 0x27f409a813301a2 0x220440142119456 0x23e04786b48f4b)) (q (w 0x8da401c37705f9 0xef418d4b5f8436 0xb3c11d4b938d5a 0xe400b891c972b) (w 0x22a43cf4017807a 0xf400b89668f3f 0xd404740178076 0x2e5e1268272811f))) (q (q (w 0x21a5ccc6a70d69 0x2d3c4364b9b842e 0x2d3e298858090db 0x1c0c5cecb191149) (w 0x144c28784b8973f 0x1e0c3a58795028a 0xc0008b7101e6 0xe403480150032)) (q (w 0x5c4a14001802e 0x1d6c5c74017807a 0x28ec417853100d3 0xbec51683790002) (w 0x23845188b09159e 0x36c09781cd13fa 0x23401e8037002e 0xc02000c0e50122))))) (q (q (q (q (w 0x448e401781c2 0xc6a000c03d0072 0x1574381450f876a 0xe9e1d383a88e97) (w 0xea62988b690975 0x264a3adc6ad0635 0x276a3caca8906b2 0x13dc108482f8696)) (q (w 0x2dbc5b88a31145e 0x2b3c516421191c2 0x1e843af88310422 0x27f4584894302ca) (w 0xde417d416591c2 0x36c1d48a3b0423 0xbec00b8a2c85f7 0x36c09781cd1462))) (q (q (w 0x23844fe8b0902ca 0xbee1a482fc82cb 0x27f44708b0902ca 0x5400c8013006e) (w 0x244046803d0112 0xd0a000c00101ca 0xdfc19c401386ca 0x204c21c401585c2)) (q (w 0x5965be8662811b 0xc6a1d4cb0905f9 0x18cc32d475f8d66 0xe4000891c9613) (w 0xec01e8967007a 0xee44f88308003 0x2b5c1e8403d9156 0x20c635f837f0dce)))) (q (q (q (w 0x2dbe33a867b0e05 0x1c125c7c6c5066d 0x10a2382c7070cde 0x135a383c42d0122) (w 0x147c2b94ba1892a 0x175c2c84ba3832e 0x1dc0ee4ba58ba6 0x1ae437241d983b2)) (q (w 0x2e9e246866283bb 0x15743824ba98576 0x204421c4bab8c66 0xb2404347478e8e) (w 0x2eb62f086909023 0x16c257acaf50fb9 0x22043f34baf8c86 0x1cc1d18bb18ef2))) (q (q (w 0x2ece1af8b648747 0x221c41cc8b51071 0x18cc2ae866109aa 0x19dc3724bb58d36) (w 0x218c4538bb78b26 0x1c0c5ce86e690c7 0x1ae42ae85311773 0x2e7c3724bbb8d2e)) (q (w 0x2e7e35f83950d32 0x10ba5dec0ff0639 0xc725dfc5cf090e 0x19dc2c94bc185ce) (w 0x167454a4bc38dd2 0xa440f48254978b 0x10e43a9881684ab 0x205e10983188ea7))))))) (q (q (q (q (q (q (w 0xc6a5e3c2990c99 0x125453f4bc981fe 0x2f361f684ba9797 0x12ea5e7c37d0631) (w 0xfcc5b84bd187e6 0x165433e84b697a7 0x160c2fc859297ab 0x2f662998bd097af)) (q (w 0x16625edc4f90d69 0x13a25eec3f30b92 0x22d444a4bdf81fe 0x16dc3938bc6912b) (w 0x1b3436586850b62 0x2d8c44a882c8d97 0x160c24a869b096e 0x22562c185908d9b))) (q (q (w 0xc7240ac8150871 0x1a343774b638206 0x2f862438580978f 0x168a5f1c7291515) (w 0x36c1814be588ca 0x1ee644f87b897cf 0xc625f4c0ad05fd 0xa2c1294beb8436)) (q (w 0x2fb62c185a68517 0x1dd40394bef881e 0x1d8e3b187908eeb 0x1b923c6c89f0f19) (w 0x2e143c747918bea 0x219e5c688668f1f 0x131c2d04b8d8dc6 0x2fce0d8858097e3)))) (q (q (q (w 0x1ca5fac8670b21 0x21a15ec2bd0f92 0x16b2161c2d10586 0x84c5a147c9881e) (w 0x2fe6597866297ef 0x21942c84bfb8dca 0x2ffe01e84b497fb 0x179c2d14c018dd2)) (q (w 0xbf2602c3ed1807 0xfcc44a4c0786ea 0x302633c84b4912b 0x2aea605c5310969) (w 0x1642606c5890b16 0x12541f984b71716 0x1ba443385929717 0xc12607c67b0cfe))) (q (q (w 0x21542c04c1186de 0xc0434784cc9827 0x305e1a78ab6982b 0x3066605803d0dcd) (w 0xc7418d8297031d 0x306e244842e831f 0x218a60ec54b0995 0xd9418148639152)) (q (w 0xd241d44c1f85d2 0x10e21d4c90b144e 0x14e4373481b9036 0x1ad2611c6bf1843) (w 0x2b2c4524c258d46 0x264095804e984f 0x121c03488a68257 0x29fc34f89be80d3))))) (q (q (q (q (w 0x2a7434e89be914f 0x13ac25385729853 0x2dcc41e4c2b89d2 0x201a5b9c57d107b) (w 0x19142d84c2d9072 0x22743b34c2f8d52 0x1ff644e87fc8ecf 0x1352618c6b90e05)) (q (w 0x9c2619c49b0aae 0x10fc2a74271849a 0x19142d9454f8aa6 0x19242d945538d52) (w 0x121c33146498432 0x180c2fe8a8e986b 0x30e624a84d8986f 0x30ee37386790965))) (q (q (w 0x20d641a8b850dd5 0xef61dd83bd010d 0x21a5c0c2d71701 0xc621d6c3af075a) (w 0x3ec5cd4b85842e 0x12d25cdc31b0632 0x3e42734c3d892a 0x19f42588594987f)) (q (w 0x31061f6859e8963 0x27444ee855d139d 0x1de644087789887 0x1b9a5d8cbb100e5) (w 0x1a1c2754c458d72 0x22843d444e589ca 0x1cc0e084eb8ee6 0x15ec20e84d48383)))) (q (q (q (w 0x13ae2758072883b 0x2efa11cc1ff0471 0xfcc2c847a9881a 0x159c2b18b48988f) (w 0x312e07f84e49893 0x1c42626cbff0dcd 0x1ab41904c4f8ada 0xc8601880331216)) (q (w 0x314635981050635 0x21f2629c55509c5 0x10e431e88131146 0x143a687969027) (w 0x9341a0474d828a 0xb5416280868f2f 0xb5645a8aec858b 0x1f72576c1030635))) (q (q (w 0x1fe43f247dd916a 0x31561f9842c8fcb 0x21223a4c7490009 0xe7a5a3c439168e) (w 0x1b5c388439f9762 0x1de40394bb18d5a 0x125407584d68ef3 0x316660486e698af)) (q (w 0x316e31985830b51 0x4aa5d1c4791745 0xbc029412b805e 0x10661f4841880a7) (w 0x105a327c47b0c9d 0x11e42b8441787d2 0x193623d864c8ae3 0x12b2205c3e70815)))))) (q (q (q (q (q (w 0x11e42b944ad87d6 0x89e01982268ae7 0x192a111c0330445 0xcc112464b88f6) (w 0x2b7e1488ade844b 0x42a083c031020d 0xc4084410b8062 0x13e017804e8213)) (q (w 0x1022028c02f00a1 0xbac401440987ce 0x2c4e3538b1298bb 0x3ca5d8c3b51761) (w 0xa407a40f38052 0x123e236848e81eb 0x104a208c02d0821 0xb420a4413805a))) (q (q (w 0x11e0138046882b 0x12a024c0270091 0xf7c200404b804e 0x10161ef84048803) (w 0x15aa2b4c4710ad1 0x11cc320456b88e2 0x18f6239863c8c83 0x1242201c3df0805)) (q (w 0x11cc31f449188da 0x16361f2858c8c7f 0x83a24fc3e3093d 0xa4078420f8056) (w 0x836015820c81e3 0x82a324c6a90c91 0xfa4047420b8d3a 0x1d960138764811f)))) (q (q (q (w 0x204a606c3e51819 0xd3c418481388e6 0x2b1e1a88ac69063 0x123a8c7510009) (w 0x1d7401240058eaa 0x1d563bb8072804b 0x1ca3aec77300e5 0x1dfc04b40738ef6)) (q (w 0x1dce3d681e6812f 0x10e20f3c7ab03cd 0x207c22f44399032 0x117e40e845e8eef) (w 0x145224fc82b093d 0x211c28a477b908a 0x145642185148eff 0x17722c6c85f0b19))) (q (q (w 0x21dc2ee47ab90f2 0x1eb644b86828bbb 0x1a0a40cc8990d05 0x22d40f346839136) (w 0x145645a851483cf 0x20322eec8b50bb9 0x223c439480d911e 0x207e447888c903b)) (q (w 0x117a3b9c88f0ee5 0x223c3d5445f911e 0x203e42d880e8f57 0x1dda415c85b1081) (w 0x216c3bf477790b6 0x1f7e45487de8eff 0x1eb23bdc8a90ef5 0x227c40547ad9152))))) (q (q (q (q (w 0x9644f80249017 0x1f1a40cc89f1031 0x1fe43dd47c78ff2 0x1e4e45087928f77) (w 0x1d723fcc8a110f5 0x228c3b6475d9142 0x1d2645187488edb 0x2002046c8a30119)) (q (w 0x22743c24801913a 0x1ec644e87b08f0b 0x209a3ebc89d0fad 0x22043a848279102) (w 0x1642680048ea3 0x10e2039c84d00e5 0x1fac3b44439909a 0x1dc63f587708ed3))) (q (q (w 0x1e6a3c4c7eb0f11 0x1fac3da479b8fd6 0x1f063f587c08f6b 0x423f4c7eb0fd1) (w 0x10f400843e787ce 0xfae1f58010887b 0x42224c4490021 0x111c00843e987d2)) (q (w 0x1fae5008010888f 0x42420ca030021 0x261c008484393fa 0x211e4b28010908b) (w 0x42426ca270021 0x2504008485b9426 0x21ce50b801090bf 0x4243bca0b0021)))) (q (q (q (w 0x269c008487993c2 0x220650f801090f7 0x42446c91b0021 0x283c008488f9446) (w 0x4650d8010912f 0x1132006c00d0899 0x2374226400f801e 0x10461f08410889b)) (q (w 0x1052209c3e10825 0x11bc208441587c2 0x104e23784128823 0x210220ac46f0829) (w 0x11dc20c484191ce 0x105e23b84168833 0xfa244cc03315bd 0x23943f543e9806a))) (q (q (w 0x1136473844c8fd7 0x2112421c8e11085 0x232c4234845919e 0x2136485884c908f) (w 0x217a42dc8f710b5 0x23ec439485f918e 0x21de477887690e7 0x21e244dc8eb140d)) (q (w 0x234c43d487991b6 0x2206481888090f7 0x223a446c8c31119 0x23cc44b488f920e) (w 0x4647f8010912f 0x315a047c477011d 0x1ac4582489d8d3e 0x22860068878913f)))))))) (q (q (q (q (q (q (q (w 0xd120a7c14f088d 0x1b6c223814f05ee 0x53c17a8344829f 0x25da0a7c51b0db6) (w 0x2e4228dc9730bea 0x1b5c5bc48a38d12 0xbbc1da8aee9153 0x139c3578418916b)) (q (w 0xb2c1ee44e789ca 0x233e3ac884e918f 0x23760c980b30215 0x246e29c81b702cd) (w 0x191e35486470b61 0x16744a0c4630811 0x1a9453b49658b42 0xc9448749878d46))) (q (q (w 0xac433149a78646 0x27f60fb8bd693c3 0x1056237877d0829 0x2b12500c2ad0cc5) (w 0x1ca44f64a03847e 0x344404a078e56 0x1cac48b4a0b801e 0xc9c498892f134e)) (q (w 0xca439589a2941f 0x283c4dd89bd1226 0x269c39589609427 0x284c4ae897b12f2) (w 0x285e0228bbe9427 0x286e007800d10bd 0x287e007800d1389 0x1a42511cb190e01)))) (q (q (q (w 0x173462a4a2785d6 0x2b7e2408b48958b 0xbb4577c0d505fd 0x223a5c8c89716f3) (w 0xbfc05b8bbf85d6 0x2d4444740b782e6 0x1cc441863c97af 0x315e2fc8bdc98ab)) (q (w 0xc1462fc0d51101 0x318e05e830498c3 0x22864f3800f1141 0x27e2632c5cf13c5) (w 0x31a63958c678e26 0x216a635c4990969 0x15c1354c6d801a 0x162c0f342ab8556))) (q (q (w 0x129c3484c6f8482 0x31c62e78a38894f 0x31ce2ac85611691 0x31ca63ac327125d) (w 0xdbc05b4c778a5e 0x2de05e80c712ae 0x2f562e683f317a9 0x222a63cc5830b59)) (q (w 0x20042094c7b9016 0xc9c4984c7d8eaa 0x1a54319870098ff 0x1d2e34b874a9903) (w 0x16c41f6840d0851 0x19842f3862b0b36 0x320e406881f0cc6 0x1a4410f84a907d5))))) (q (q (q (q (w 0xb9c35386cb0b6e 0x1bbe37786908d97 0x321635a86cb09ba 0x1a9c17389211186) (w 0x121c48e4c879256 0x320445d881f0cc2 0x24cc49386330b8a 0x321c48b892d056e)) (q (w 0x1cac39387130e52 0x27e04f888c990f 0x19840df86370ea9 0x104c2e784870afe) (w 0x3c43c387850f4a 0x2304495821f013e 0x27e15b8913123e 0xc043d2c37901c5))) (q (q (w 0x1694112800b05fa 0xa5c1df8177013e 0x1354072831b063a 0x20ac42c881f1742) (w 0x157438188bd1176 0x321c49284950d2e 0x24cc49686c5070a 0x1c4c3938917124e)) (q (w 0x1a9c48a872b0e52 0x160204fc91305ce 0x31ca0bbc89110b2 0x3202643c48908fa) (w 0x14bc40d48b39166 0x121c5bf4c898a4a 0x13525bfc2ad0bf2 0x10b2645c6ff1606)))) (q (q (q (w 0xa64326422f845e 0x2c52646c5b10b6e 0x1b146404c8f8692 0x324e362874a9923) (w 0x321264ac329013d 0x1a9c17388db13ce 0x141435a4c858e56 0x32663538c978e52)) (q (w 0x326e06385330969 0x326264ec3791629 0x21644484c85990a 0x5de0bb86609933) (w 0x24f415681b10a66 0x2c5440183791306 0xb9c50389e3090e 0x1cac4f886330b8a))) (q (q (w 0x15cc2714c9f98d2 0x2df432e4ca1820a 0x268c6428c9e9947 0x1cac507809f192a) (w 0x325656084ba990b 0x1c9c642832913e5 0x27e507809f0e56 0x32160de81af1299)) (q (w 0x42264fc3f30861 0xc740cc8ca5815a 0x7dc2c94ca78632 0x1b141c2874a9953) (w 0x32b65bd88089957 0x2082657c2451691 0x1d523a3c4910e8e 0x16c2658c38d071e)))))) (q (q (q (q (q (w 0x32d62068cb38c56 0x26fa650cca109d1 0x4265bc6a10d4e 0x27a265cc00d001e) (w 0x27c491872b0652 0x32ee378859c813f 0x29ea65ecb2b0cb9 0xca44974cbf8d2e)) (q (w 0x17143198b2c9983 0x33045bb89f4965b 0x26ea661c9bb05ce 0xe643814cc5962a) (w 0x125c29284b4998f 0x17a42c285929993 0x18cc34a86fe9997 0x283c04f8cc2999b))) (q (q (w 0x330e2e78c34813f 0x7dc58a836d1339 0x2d0c1e98be8999f 0x2fa61738319063a) (w 0x2f52668c36f1629 0x10c44048ac116f6 0x28ec02283f3090e 0x1cdc54485cb199e)) (q (w 0x320c54d4bd59262 0x215c40f86610c66 0x28ec2e784870b02 0x33444ab81b10a66) (w 0x1cdc5448bd51526 0x2de3538931016e 0x2dc5eac32913ed 0xdb458a40b79262)))) (q (q (q (w 0xadc4ce89f7199f 0x2f5205bc0b7055a 0x24c405b8aa90e3e 0x334664c8660816f) (w 0x6c4299848702ed 0x334e071830082ef 0x2de4de80b714dd 0x2dc550873517a9)) (q (w 0x283c04f8931154a 0x2de3198c8a813f 0x24d2507c3851921 0x21642be8533193a) (w 0x2f56655855d117a 0xaec15385610829 0x283c1e884290afe 0x2c643fb880d10a6))) (q (q (w 0x20b441b88331582 0xe141f985c9096e 0x1bb42ce4cd5890e 0x137466bc6910ddb) (w 0x1a9c4b588cb0d96 0x301432d44dd85ce 0x22ec560881f096e 0x170c5078633116e)) (q (w 0x33544b984dd12ea 0x25f45ea896f1192 0x121c39589610e26 0x105226ec72912e2) (w 0x10a414281850082 0xce438187010862 0x1f7458c880b171e 0x1a0436287ed0fe2))))) (q (q (q (q (w 0x200c4ad46cb8ce6 0x232436583d10562 0xfcc2438385037a 0x175463b46cb8b92) (w 0x16442bf82bb054e 0x21641e88b8f17a2 0x1fdc3f28ac116f6 0x283c45f88b7117a)) (q (w 0x25a41f985c90d96 0xe140de89631192 0x1b2e33e8681090e 0x25cc17386a719ad) (w 0xb9c26e84930d96 0x1c4c4be81bd17aa 0x2584647872912e2 0xde449a44dd8e56))) (q (q (w 0x1b2e05e80c705fe 0x1b2c35384dd0d69 0x243c4af896705ce 0x1c9c4bb44dd92da) (w 0x211a26ec4dd0d97 0x206445c48c985da 0x2f561768302941f 0x25ec4bc84dd1425)) (q (w 0xfe4046409f813e 0x1c0226ecccb0b32 0x1b141cb8a138c6e 0x161c25882d498ef) (w 0x15846634cd583e2 0x11c437f4cc78d8a 0x5fc3814cd788e6 0x156428a417f82fa)))) (q (q (q (w 0x12da66cc4970a4a 0x12d266dc3e307be 0xb9c5bb416182c2 0x175e2eb86fe99bb) (w 0x116625a8459096d 0x337e240852f0af5 0x338623684710afd 0x24da671c3eb0d21)) (q (w 0x12ea672c37706f2 0x1982673c45308a2 0xbfa674c46d08e6 0xde449e4ceb85ce) (w 0x14942be4ced86e2 0x1dd4318881499df 0x2232318c7490e9e 0x6d42c04cf181aa))) (q (q (w 0x33d606a89c499e7 0x1dd267bc1f10b25 0x31b267cc39d0736 0x2a3c526861b001e) (w 0x32e652a8cb898db 0x32e230ac6150c42 0x27ba30ec61d0c4a 0x185463646258b3a)) (q (w 0x31b658a89128c2b 0x223a65cc5550e05 0x33ee52e800f001a 0x23267ec87d0c81) (w 0x137666584dd0bee 0x2d2267fc62d0b4d 0x23d65258a1111ea 0x262c46689851691))))))) (q (q (q (q (q (q (w 0x168e5e685a2919b 0x12ca4c2c58719ed 0x21ea4c5c3e307be 0x11c42bd4bcd85da) (w 0x31042594cf788da 0x253406a88969a03 0x6060c083389a07 0x34161b7836d126d)) (q (w 0xb0a3adc3b10eb5 0x1c02683c3dd18a2 0xdd44c94d098c5e 0xdd44cc4d0b929a) (w 0x125c2594d0d92a6 0x34465b681449a1f 0x1c02689c2eb1099 0xbb44464d15872a))) (q (q (w 0x3466175888c9a2f 0x271268dc0bd0975 0xbf468ec2ed05d6 0x33e45098b489a3f) (w 0x24fc5a44a13811a 0x161c3a74d21918a 0x19f42d64d23902a 0x349e2c285909a4b)) (q (w 0x34a635f835515e1 0x2522695c0d51135 0x21f431e4d2d8a72 0x5ec0c4857c9a5f) (w 0x6262c28ca882f7 0x1682572c2d115c9 0x34ce25b8d3187da 0x34d64a880d510e5)))) (q (q (q (w 0x34de455803b0965 0x34e656a8ab90dc9 0x34ee455803b0975 0x1b9a66cc14119b1) (w 0xbb43484d3d95aa 0xe443aa44ab8956 0x2f425b43938726 0x21942c8867d060a)) (q (w 0x202c4554d3f8076 0x14c424386e30862 0x135c087857c9a83 0x125434b855d1816) (w 0xfcc6a0410f8a62 0x350e2fa85cb008a 0x197424684811695 0x6c45a74d458cc6))) (q (q (w 0x6840b34d47890e 0x6ec5a741a18276 0xbac4404d49891a 0x2cdc6a34d4b85da) (w 0xca44d14d4d9a52 0xdd458a4d4f864e 0x14c469d86e29aa3 0x2bbe1ba8aee9aa7)) (q (w 0x19825abcb570af5 0xab45fd4d559656 0x34dc3734d578bfa 0x206a6acc4970a56) (w 0xce42ea81450f36 0x175619c80a7066e 0x356e2c8867d0965 0x88a6aec3f30b9a))))) (q (q (q (q (w 0x1a8c2db85b10532 0x2f41b782fe8447 0x43c61e8c9b12b2 0x229441c8531092a) (w 0x22bc42c88ab0076 0x35863018ca89abf 0x31c29e8d3b1a51 0x33540fc87569ac7)) (q (w 0x19cc24c84b11036 0x12cc30085ef0d02 0x17345e88d5d1ab2 0x219401d88a507e6) (w 0x12c629886e71156 0x12ec66483ef1691 0x359605e8b4499ab 0x2c6426a8cb50dfd))) (q (q (w 0x196a65ac6971072 0x1bfa6b3c6e5165e 0x16c26b4c6970aba 0x22ac315880b0f52) (w 0x121c2e786e51ace 0x2b0c45686e48f53 0x35b66b086031ad7 0x19726b7c3491a3d)) (q (w 0x35ce0ee8d71965e 0x1bfc595cb2b0cb5 0x164465684309aeb 0x17d46a183f30cee) (w 0x24ea656c487008a 0x347455a4d4386de 0xbc417983e69aef 0x93e12781ec9af3)))) (q (q (q (w 0x10420c4c5f10311 0x16a42d382030efa 0x104440088148efb 0x2f3e0ff8bce9af7) (w 0x60c02f876d0ee9 0xc623b6c16702d6 0xd9417e4d7d85ce 0x16426c0c2e91aff)) (q (w 0x194c2144d839946 0x20cc565880d0b4e 0x103c5c58b71105a 0x36161f985830d36) (w 0x169c2bf885910e9 0x361e34a840f0aba 0x942408c2db1021 0x5341a1425183d2))) (q (q (w 0xbd43cb4d8985ee 0x94614882508f2f 0x2be635284f115f1 0xfcc24385a1151d) (w 0x2164259858107da 0x1b9c45588af0076 0x1baa6c5c1bd0a62 0x2b542d483d10caa)) (q (w 0x21744298acb0fee 0x121c2e1858110a2 0x19bc33b86bf13ae 0x362e29881bd1b16) (w 0x24f46c6cd511305 0x363e4e0835506a6 0x17f41e88ad70dc9 0x2ffc6944ad78562)))))) (q (q (q (q (q (w 0x1fca5ffc0c70a7a 0xf4433187f3903e 0x364e1a78d6e9b23 0x26f26cac8191155) (w 0x16b26cbc9a10d7e 0xbac1f34d999596 0xc0460a82ed1b37 0x2cc6598859c9b3b)) (q (w 0x102e26584610815 0x198a6cfc80d10ad 0xc1264cc5811932 0x32f46b44da186e2) (w 0x369641588749b47 0x32625fbc2eb17ed 0x32662998487036e 0x2aca6d3c0d91389))) (q (q (w 0x25926d4c495095e 0x2b0441d4dab895e 0x135433c8d689b5b 0x21d4438882b1172) (w 0x18cc5ab4daf8b4e 0x21b643685a69b63 0x12d26d9c3771301 0x12342c04db59582)) (q (w 0x36e62fc865c9b6f 0x19826ddcbe1138d 0x165a6dec4870b9e 0x123456f4dbf8cfa) (w 0x370636186fe95bf 0x169a6e1c5410995 0x207426a8dc58cfa 0x103c45e88bb1056)))) (q (q (q (w 0x27444e78c431756 0x15fa5d5c9dd0c66 0xfc42144dc796aa 0x37262ae8c73082a) (w 0x31ca6e5c6c31691 0x18cc64087050d82 0x373e25084c89b9b 0x6fc15d8cd10afd)) (q (w 0x16744e94cd1891a 0x374e14e82349ba3 0x196a6eac29d0475 0xfb41f989d31806) (w 0x376624a84d49baf 0x271a6e5c6c11b95 0x2cd42594ddb890e 0x14bc1f78cdf1bbb))) (q (q (w 0xa9c6aa870499bf 0x16da6aac38d0c6e 0x32d44ea4ddf89c2 0x376c2bf4cb58c66) (w 0x2ca6594859c9bb7 0x1a8c4ea85bd13a6 0x378639389d70d12 0x15843938ddb13ad)) (q (w 0x27440d5871313ba 0x376e39589c10e52 0x16c26f1c3bf0635 0x379e46b8de5882e) (w 0xc944af821b1341 0x379c27c89150652 0x18cc4ea86a30c56 0x15844e0838f0e0a))))) (q (q (q (q (w 0x1a8c31585b313ba 0xe3c382863313aa 0x1ad44ee85611382 0x1c1431989d50d46) (w 0x15846ed88511632 0x270439489d1071e 0x277439389d70e56 0x1dac02e4ddb8e26)) (q (w 0x183c2ce405d8eba 0x379e10d8bc08ed7 0xca4192895f1342 0x105c27084f9122a) (w 0x227c4d04de991ae 0x37ae194832512be 0x1c4c393876b1919 0x1b0c2928b568ed7))) (q (q (w 0x18ac2e88cd11692 0x355466f85b1191a 0x310c4e68697092a 0x245427c84ff139e) (w 0x1dac4e985c91bd6 0x272424386b51bd2 0x1ca44e888d51386 0x1c9c4eb872b1382)) (q (w 0x271c6ed871313ba 0xde467a82fe8ed7 0xf1c33e8bb499a3 0x273c5d5840f1b0e) (w 0x121c4ee86950c66 0x26025dac5c313a2 0x27340bb82b11006 0x2ed427c84f1122a)))) (q (q (q (w 0x84c668893b036e 0x1cac4e0872913a2 0x170c38989dd0c66 0x3346173872713ae) (w 0x2b2c4e7840f0b5d 0x36f448a888709f2 0x33444af82b70652 0x270439489d103fe)) (q (w 0x277434a86330e56 0x1c9c4eb85c30e26 0xca411a895e99a3 0xefc27c828f122a) (w 0xc741be81991756 0x27041738cd10632 0x271c2e189dd0d2a 0x1c4c394872b0d6a))) (q (q (w 0x1dac4ea872713ae 0x245427c8baa851f 0x277434a83250716 0xf245da4cd18b86) (w 0x334414789a0976b 0x270439486b5138e 0x275439389d70e56 0x2eaa147c7130ed6)) (q (w 0x1dae4ee8695176a 0x30ac347819d18a1 0x271a0cec4e509d2 0x1a946f089d50ed6) (w 0x2704394828f0d46 0x1c4c39389d70e56 0x320433b85a6851f 0x66c05681068ed7))))))))) (q (q (q (q (q (q (q (q (w 0x15fa5d5c4e909c6 0x18842044bb5890e 0x136a668c5a10b3a 0x37c60a4cdf9b4a) (w 0x361e6d38b449aab 0x36f62f385f51ba1 0xbc44e24dd183ba 0x18cc5f74ddb85e6)) (q (w 0x37c6ce4bef8d2e 0x37ae14b83be9bc3 0x2fb262dc5bd18b5 0x2fb62de86950c66) (w 0x14e426580dd1275 0x20f426a4ded8a46 0x1b8c59b857a9bdf 0x1a3c387831a9be3))) (q (q (w 0x37ce07f8bdf09ca 0x37d642c841d0965 0x22ac45788390076 0x1ae434b86e7114a) (w 0x274429889dd1886 0x10ba6fbc9cf092a 0x257a6fcc5c3081e 0x166c10d85e70f52)) (q (w 0x121c6fc89d50b6e 0x1a6c2d889d48f53 0x375c072862b1872 0xdc20f8427025e) (w 0x2f41f6819f0f52 0x36a460584b30b02 0x202c01d881f10b2 0x22ac45688af1072)))) (q (q (q (w 0x125429886e7114a 0x22b220fc9c7090e 0x1bac2e782b71906 0x166c10d85e712be) (w 0x28407844278b6e 0x103c26a84d90abe 0x20543c2842713aa 0x302c25983ed07de)) (q (w 0x272401d8b011b52 0x125429883071386 0x1baa050c9c7090e 0x1af405088ab1b7a) (w 0x275c20f866f0d76 0x1a9c6c98df70e36 0x235c20b89c7021a 0x273429884f9139e))) (q (q (w 0x276c4e88b9909fe 0x32d442840a1851e 0x1a5c243857b16ae 0x277462189d70d72) (w 0x2844e0871f0e6a 0x273c4e68531092a 0x2e6427c84ff138e 0x1a9c14789db13a2)) (q (w 0x2fbc61381dc8143 0x2c5c2d740f18bea 0xe34101841f9902 0x140435a44278c66) (w 0x28635380a10f0b 0x1baa3d4c4f51731 0x14c45a78c27966e 0x13c44e389cd090e))))) (q (q (q (q (w 0x1ea44e881bd1732 0x364c05089150bea 0x3402641c28f13b6 0x1bac37385e70cf2) (w 0x2d3c4298ac115aa 0x271c4e684870a62 0x6f414789db09e2 0x364c05089151732)) (q (w 0x320c4e9828f13b6 0x320c3d489d09907 0x32d610d82349907 0x34062fa85c917f5) (w 0xb2c11d8ae5009d 0x17f46bb898095cb 0x36d66da88529aef 0x1a9c6ebc4f10d69))) (q (q (w 0x35026fec9cf1bf7 0xfcc2e48d53023a 0x6a466a4d418bea 0x160431b862f0236) (w 0x207c42c865b1a92 0x22ac45688af0076 0x121c29886b90dc6 0x270c4e48dff9aee)) (q (w 0x380614789db11aa 0x16dc2708ddb0639 0x38042e189d50436 0x1c7c4ee86a70d6a) (w 0x320c4e0873713a2 0x37fa6edc0a1122a 0x27246ed895f0b9e 0x28448a88d51386)))) (q (q (q (w 0x1c7c4ee873713a2 0xa3c4ed8c831382 0x273c6fe89cd138e 0x109408e84ba9907) (w 0x235c6f48418823b 0x3946b28120884b 0x124c6b284b49bb7 0x4742128ddb09da)) (q (w 0x21642c0857d0aaa 0x22ac45787630076 0x273429886e71162 0x1ae44e386b509e2) (w 0x27444ee8d93037a 0x1cd4399871b1382 0x276c4e78c8313ae 0x28448a86a7051e))) (q (q (w 0xa3c6c589da884b 0x277438d89c70926 0x276c6c984251776 0xc6c1be81ff051e) (w 0x1a9c18e821b13aa 0x2734050891505ce 0x1a9c18e82131b0e 0x2454194895f05ce)) (q (w 0x2b546e84c838142 0x275c35c8c81116e 0x274438e873313ba 0x86c1be89d51906) (w 0x364c353831d0636 0xca44af828f13b6 0x320e050891505ce 0x235c05a8bf71389)))))) (q (q (q (q (q (w 0x109426980a10d4e 0x2454194895f1906 0xa6c1df49c58142 0x2b45a24c838e1a) (w 0x1a9c46b8b431b0f 0x28421284d305ce 0x33d405680e29b17 0x362c1098b451b4e)) (q (w 0x28448a832912be 0x1b9c35b86909b17 0x14f461e803b1156 0x369c67a89cd1276) (w 0xc741098b45017a 0x257c17389c51b16 0xa3c4ed8d930652 0x109405089150d4e))) (q (q (w 0xa3c6bb89da938b 0x35de0d88ae099eb 0x369c675836f1276 0x35a431989d5043e) (w 0x357c58c8859139a 0x277435c88a5115e 0x2ba44e64d5f85ce 0x14e429883491276)) (q (w 0x33d46af86e30dca 0x275c050891505ce 0x1cdc62189d10e6a 0x277435c842509a6) (w 0x276c4e289c10e3e 0x170c5844d5f851e 0x357c5f44d8b890e 0x1a9c46b89c51382)))) (q (q (q (w 0x28621284d30142 0x1b9a212cb370dcd 0x14c460c49c59672 0x18bc5a44b37892a) (w 0x18cc37f4b398c6e 0x1c7c4ee8c430d72 0x18cc2078c8a97d3 0x306624d85630d2e)) (q (w 0x27426afc4fb1731 0x12ec4e7853109ea 0x369e14789db16e2 0x22ac2c886770dc5) (w 0x2acc419803b1586 0x17d42c784af0a62 0x1baa559c3f30b92 0x374629c8bf997f2))) (q (q (w 0x16b46edc81d1065 0x157c2ab8b489bd3 0x37be6f7857a9bfb 0x107a616cc2d09b5) (w 0xfbc606441f8c66 0x16b425980ed07ea 0x2b2c01d84d91866 0x1a7c45288ab1072)) (q (w 0x35a21fac495081e 0x30bc31589dd0d72 0x20b44eb8b190b62 0x12542988da91566) (w 0x140427f89d1139a 0x134c20b828f13b6 0x30944e986a311ae 0x1b8c5978b089567))))) (q (q (q (q (w 0x149c40a4c0d8d72 0x117637386e508ba 0x310c4e685310af5 0xa3c4ed84f909fe) (w 0x3740984da993a2 0x36f44ed4dff8396 0x2c946f64e01851e 0x14c44e684ff01be)) (q (w 0x27444eb8e010dd6 0xa3c4ed871d0e36 0xa3c4ed8d931c03 0x13e42808c429c07) (w 0x1cdc3528c429c0b 0x276c4ee8c310d6a 0x318c25a4e07851e 0x276c28089d10a62))) (q (q (w 0x13fc4e68495051e 0x3152704c4f9139e 0xe6c32985d30912 0x1b8c6d4817b081e) (w 0x2e8426a8c310dfe 0x20e458c88ab10aa 0x23544e4882d0076 0x2844d086990d72)) (q (w 0x274429889dd1c0a 0x125414789db0a02 0x13e44e784ff139a 0x27346fb83491c12) (w 0x276c27c850109fe 0x23740b945d3851e 0xe2c6c98bb898ab 0x277462189c10d72)))) (q (q (q (w 0x1a1c35087351bda 0xa3c4ed84ff0d6a 0x2ee62ba80a11342 0x37dc39a8d931381) (w 0x15d414789db0e36 0x310c35c80b69b53 0x380a05bc9cf13ba 0x38026fbc83b15aa)) (q (w 0x37dc61c831107ea 0x2dc38f89c11b26 0x12546d489d70b86 0x276c46a89c90a62) (w 0x268434e8575051e 0x2de4e7840f0142 0x277462186b91b61 0x1a1c35084871bda))) (q (q (w 0x13fc5dc86b513ae 0xa3c4ed80b7139a 0x2844d0869d0aea 0x1a8c5ed40b79646) (w 0x2ee605b89d507eb 0x168437583ed1a6d 0x275c4e08d931b7a 0x1c6c38f8531092a)) (q (w 0x309427f85d3139a 0x27545dc89cf1566 0x2de14789db016e 0x1b942e9cb9d1901) (w 0x1ad43518dbd13aa 0x275c35c8d930716 0x1cdc39989dd1382 0x268414789db0e3a))))))) (q (q (q (q (q (q (w 0x2dc4e885010142 0x32f205bc9c7122a 0x1d3a559cc810c66 0x31ec2184bb9817e) (w 0x17d46c14c7b8cc6 0x36a635185b69b07 0x2cfa65eccbd0e01 0x7c455d4b3f81c2)) (q (w 0x145c2b941f18bde 0x2eac0cd84cb1b63 0x13c43528af91666 0x2d542be4b338942) (w 0xc9c4d04dbd8e06 0x15f26f6c0b70142 0x38060de8df78a62 0x347e49d836f1a3d))) (q (q (w 0xa3c4ed873717d1 0x2fa605089a10d3a 0x2c82083c19b020d 0x1e40274e0389e2) (w 0x2c5e58b8bee9c0b 0x2f40638c111275 0x6c468f4e09816e 0xa346054d1f816e)) (q (w 0xa3656a8ac10a62 0x772705c4f50d69 0x16f45594e0d90ce 0x38463178ade9c1f) (w 0x3792709c71f13b9 0x35a44ea862b0d46 0xa3c4ed86b917d2 0x1cdc70189cf13a2)))) (q (q (q (w 0x212c2b548d791ae 0x17cc37249cf8ea6 0x13c42654de58d76 0x18dc7084e158942) (w 0x14c468f89d70b02 0x310c27889cd0e6a 0x27242ba85610ab2 0xa3c4ed88d51386)) (q (w 0x268405b83251382 0x2742621c6f90142 0x1c047038c430e6e 0x22bc58c88591862) (w 0x2dc19289c1114a 0xa3c4ed86b90df2 0x310e05089a10d32 0x33d667a873513ad))) (q (q (w 0x276c6218d1f83ba 0x2dc19289c1051e 0x347a621c0a11342 0x270414789db15aa) (w 0x2844d080b7064a 0xc9467a89c09a3f 0x33d605089a1016e 0x270439a88d713ad)) (q (w 0x2844d080b7064a 0x6424387649c0f 0x369c6a48b4f0242 0x67c70389cd1c12) (w 0xe741878ded1392 0x275c45b878b0736 0xec39b89d10e6a 0x1ae467a86e51156))))) (q (q (q (q (w 0x347c429828f13b6 0x2dc19289c11886 0x36ea67ac0a11342 0xdbc49d81b10a72) (w 0x1cd44eb8cf507ba 0xa3c4ed873713a2 0x310c1be8d1f10a6 0x268405b83251382)) (q (w 0x2fa44ea4cf58142 0x33d435a86a30d4a 0xc944e0873513ae 0x22dc05089a1016e) (w 0x18bc32f4be99a3e 0x35244e3848719aa 0x235c4e685311c12 0x2c6401d881f10b2))) (q (q (w 0x229445588ad115e 0x1cdc2fe89d10dca 0xb2c16c898113ae 0xe741cd8be9053a) (w 0x23544e189c91886 0xc944e08ded12be 0x1ae405089a1016e 0x35bc709828f13b6)) (q (w 0x268405b83251382 0x349426a40a18142 0xa3e00c8404816f 0x8d21cdc6430b65) (w 0x9ec2d4439d85b2 0x1ec43aa48d584fe 0x2540c5875491af 0x270e13e85810afa)))) (q (q (q (w 0x272609b818d0265 0xc7a5f4c0fb0269 0xb1c1d6808701f6 0x161469142c785ae) (w 0xc7e243857a85af 0x310e29485590af9 0x12dc67ac67d0b21 0x348e1ba8ae89a3f)) (q (w 0xce26d3cc090dc5 0x11a45f24dbb86a2 0x1b5435584a688d3 0xa4c14b81ec894f) (w 0x27741aa895897cb 0x186c3058a0a9bdb 0x19f4645460b94b2 0x1a5c2ae8daf0cee))) (q (q (w 0x19e437f461b881e 0x21d4415869709aa 0xc5a6d7c8711172 0x312438143179712) (w 0x229423f848b1632 0x18bc31b86e51a02 0x1a5c2fa85c9197a 0x2cc46464b898d72)) (q (w 0x37742bd4b318d46 0x286e4a38a1a9c0f 0xc72009c2e90025 0x361e10d82e71b0e) (w 0x2d0c5afc12916bd 0xb9c18e80310d6a 0xc746c38ddf0436 0x361e35a821b05ce)))))) (q (q (q (q (q (w 0x19325b1c2f316c5 0x1c3418e80b5175a 0x2d617983190536 0x2712386c6b91841) (w 0x26c11b4bad8a72 0xbc41f4409b846a 0x382629886e69843 0x35cc45283c71445)) (q (w 0x1ae434a863303ba 0x384602881349447 0x384e178821f0639 0x29ea084c1930211) (w 0x1ab43598aa70aba 0x27641c289f49c2f 0xce270cc36906e2 0x1e645a481450d8e))) (q (q (w 0x195c2ee46c78ef2 0xf7c25c45dd95be 0xac44dc4e1b87c6 0x16f42d44e1d92fe) (w 0xe5418a4e1f8b06 0x2b2c70f4e2185c2 0x1f0a711c633114a 0x1e3c0904e2595aa)) (q (w 0x389e1ba83048f1f 0x7ac714c2ed10f1 0x1b8c34a8e229c57 0x3884583874a9c47) (w 0x38b634b80eb072a 0x34b2717c5331b79 0x1cd45354d2d81aa 0x2a12719c9e91c63)))) (q (q (q (w 0x2cda71ac9ed0e6a 0x2a8a71bc349017a 0x316a71cc71f0e6a 0x1ae47114e3b8d2a) (w 0x19642bd4e238bea 0x22f456a88590dc6 0x19546f84e3d916e 0x157471e8d690cae)) (q (w 0xc3c3a546558d72 0x157441c8b191742 0x36d42be4e3d8d2e 0x160c2de85929b6b) (w 0x1dd42b087029c7f 0x38fa67cc69919f2 0x35449e4e418bea 0x390e176835d05fe))) (q (q (w 0x27e4722c325137d 0x38761928e1c9c8f 0x132c26480d907cd 0x21e439a80109c93) (w 0x39361ca8c909c97 0x393e4f4872b14dd 0x39464f5873514f1 0x27c26d6cdad1741)) (q (w 0x27ca729ca970e6a 0x27ca72ac7330e6e 0x39664fc8e578e36 0x1c9c4fb4e5b9c72) (w 0x1cac5504e5d93e6 0x390272ece5d0e6a 0x265a706c5f51c1a 0x263a72fc9f10562))))) (q (q (q (q (w 0x267a730c9e90562 0x29aa731c99d0e26 0x30f2732ca6f0e4e 0x20e45608ba10222) (w 0x4462be885110a6 0x399e55087131545 0x399c393871b1551 0x44629881109cd3)) (q (w 0x38de5a28e371629 0x1b9c735c5391219 0xbf4180834901c2 0x39be1ac87c29cdb) (w 0x2a12738c3c91389 0x302a739ca890e4e 0x44408d81151b5a 0xb845074111892a))) (q (q (w 0x21ea507c6c51956 0x39d617e8dad85d6 0x24e41bc8e7796f2 0x216c06a894e9cf3) (w 0x32ac1c28b5a9cf7 0x39f61a483690142 0x2a0c459c8b307a1 0x31c29e8c4c9cff)) (q (w 0x14f441a84b49d03 0x18ac32f4835818e 0x3a162fa8d729d07 0x442743c3951925) (w 0x282088c6970aba 0x2d946c94e898d7e 0x194c6b44e8b8692 0x215445c86e30af6)))) (q (q (q (w 0x14c42ae86b91156 0x1ae42fa8e0e8ca7 0x39f40db890c9c1f 0x2d4468b4e8d86f2) (w 0x14cc6da4d1785fa 0x18ec3804db5836e 0x368a747c695071a 0x1b8a6d1c5bd0c66)) (q (w 0x7fc70f4e91965e 0xdf444383191596 0x17d42de8e0f0cba 0x320a70fc6950c66) (w 0xc6418e8c838332 0x422749c21b0b66 0x17f40ee40b38166 0xe140de83d08213))) (q (q (w 0x3a5e10d831c9d2b 0x205a692cd2509b1 0x30144f7481785e2 0x2b545e884bb1b4e) (w 0x39026d3c5311582 0x136274cc5f51ad6 0x2b5441586e50cf2 0x160c2d6886f10ea)) (q (w 0x2f4274dc69b0bea 0x4274ec03b1592 0x23fc27880d917ee 0x205c04d83bc9d3f) (w 0x361c20c4ea18426 0x4408184a909da 0x214c70085551d42 0x3a7c2828a6b051a)))))))) (q (q (q (q (q (q (q (w 0xbf41808349017a 0x295419289b905ce 0x39a472d8a8511fe 0x1ad438e871b0df2) (w 0x10642764e698d42 0x14145898d870e1e 0x1c06c80b1015a 0x38c058c71d0d42)) (q (w 0x1a8435a82e70602 0x85c1dd83189d3f 0x8d404d82dc8777 0xac42fe8bfa85bb) (w 0x1adc2e184871d43 0x340c4218845111e 0x84c43c8ce310e6 0x5541ba82dd0066))) (q (q (w 0x1c6c38f87131d3e 0x2c417e83490776 0x1ad438e82e70602 0xbc11b4e9f8d42) (w 0x39474d4ea39686 0x103c2e18b1310b6 0x223c43b870b0b42 0x84c67188731086)) (q (w 0x131c75181ff0066 0x2c46c38e9f09e2 0x1c4c17e83010692 0x2c635082e70d6a) (w 0x26a274dc0b31169 0x27da74fc9e3064a 0x390a751c9bd064a 0x309c2c04e438692)))) (q (q (q (w 0x3a960d88539184f 0x3a9e17680d50601 0xdd46cb8e1d1a01 0x3a9c73a832506ce) (w 0x121c1928ea51272 0x2f3417e4e758bea 0xbb46d64ea996a2 0x2d3c14688529b5b)) (q (w 0x2fc44d74eab837a 0x36b418080bd1d56 0x121c7458e75136a 0x27ba73ac3251366) (w 0x3a94756c5a10bea 0x3abe07084c7127a 0x35046a98d3113dd 0x2844c186bf0bfa))) (q (q (w 0x21e45a8836706ea 0x214c6a3893d1d4e 0x2f475789e91b4e 0xbac43c4d41890e) (w 0x1ad46a0830105da 0x351e1aa893c9a83 0xd245a88e2905f9 0x3a8c73a89ed1a82)) (q (w 0x1ad473480b11d3e 0x1c6c38f87130d42 0xcc18e40b18e3a 0x102c2664d418062) (w 0x369e43386ea8817 0x132c1f685230b22 0x3a243724e69899a 0x22bc42c8b4e9ceb))))) (q (q (q (q (w 0x14c45fc86eb079e 0x2b0456a8c3a879f 0xf3e24383ce969f 0x309e29c81b7184d) (w 0x364c1ac8d811221 0xac435f8d009877 0xdd41b389110142 0x309c48680e1060a)) (q (w 0x17242fa83cf1246 0x3a2661d891d090e 0x245c4988ea11221 0x121c55c8c269d43) (w 0x8542244eaf9876 0x192423182dd0c4e 0x170c495859d0b42 0xd9c05086bf1d42))) (q (q (w 0x3abc4868ea706ea 0x30ec74489291a2e 0x245c4968927090e 0x2c4461891d1262) (w 0x1c4c38f871b0e3a 0x14c46d388948163 0x21b6436865a8c93 0x22ac01d88651ab5)) (q (w 0x121c7524d178dd2 0x6f42438d909d13 0x3a8625686909b23 0x3abe4d7832513d1) (w 0x26cc758c32513d9 0x27ac19289b09d67 0x14f40638c009d6b 0x20ac3414eb7892a)))) (q (q (q (w 0x31c68f468389b2 0x3ae6432803b07e6 0x3aee4f88325136d 0x39d61a483671ce9) (w 0x26d275ec6b90dfd 0x168275fc9ef064a 0x66418c4ec18812 0x1ae45d64ec3863a)) (q (w 0x3b1e02782369d8b 0x279c49083251359 0x234c19288c29d93 0xfdc55d4ecb91b6) (w 0xc442d643f787e2 0x20ac40e84db1d9b 0x1d2c20788bd1176 0x16fc34c838b0aba))) (q (q (w 0x12242184ecf8b06 0x30c4747803718e6 0x244440488b7172a 0x180430185ef169e) (w 0x248c1f986490a62 0x16fc76789251666 0x247448c88c1123e 0x30ec35c8733124e)) (q (w 0x245c1c587271262 0x24cc48986990e6a 0x230c2d284190162 0x2d242278ec09da3) (w 0x230448f804f0112 0x19ac2ce444f9232 0x18e42274ec18476 0x1c0474785590ac2)))))) (q (q (q (q (q (w 0x1b9c4528b191862 0x30ec35c89230a62 0x113e48986990716 0x22dc56a8ab903b9) (w 0x113c59989250e96 0x106476889291d82 0x1ccc49388c30b4a 0x1c9c4988c3b0d72)) (q (w 0x244c39a89170716 0x1022227c0b11266 0x16842d8841709e2 0x1ad42ce86650c2e) (w 0x3841824ed18d46 0x14e44868ed386ea 0x2b543e186e71222 0x13c4492874b116e))) (q (q (w 0x204a76acc3b0d72 0x1764142858108fa 0x2844868b8f036e 0x3b5e48c8d8106ea) (w 0x28407981ff1c41 0x1d2417487830b66 0x165c0f981fb0602 0xc1476b89110c06)) (q (w 0x1a0433e8499017a 0x12cc25d85610c56 0xec4328c310e02 0x1f3442988b70fba) (w 0x1b9c5a788a51156 0x2eec1f985311ab2 0x3b444948ed51246 0x113c49586a30d6a)))) (q (q (q (w 0x244c61d838b0d32 0x246446188c10ca2 0x249c39a8917123a 0x1c9c49886b90e66) (w 0x24aa227c0b11266 0x3b4404687010c72 0x332449483ef0ce6 0x2f45e884bb1816)) (q (w 0x1b9c455803b168a 0x249427889230a62 0x2464461891f0e96 0x1ae43998927123a) (w 0x2d3e5cc87271262 0x85c04381011119 0x205c58983190112 0x230448f837d1962))) (q (q (w 0xb9c35389211186 0x39b429889229187 0x2d3c45b8ad50dce 0xcac3ea87d71186) (w 0x245c1148c3b05ce 0x1ae439989270e6a 0x2c449987271262 0x1f22227c44f060e)) (q (w 0x136a3e4c5bf0b06 0x12242bf47d7907a 0x12240df85809187 0x86c35385b2969f) (w 0x39b61778bea9777 0x178434884a910e5 0x8d410b82130c9e 0x1a9c3338cb505ce))))) (q (q (q (q (w 0x40c276464f8d2a 0x3a0469a46678952 0x3b1a65acb451d16 0x3b461098ec78136) (w 0x23ec20c866710e6 0x155434a864f1776 0x1a9c05887050e02 0x168442d464f8d72)) (q (w 0xd6437388ab1d3a 0x111c36e8d81108a 0x14c42248ce307ce 0x392c35382e71a82) (w 0x3b561f784ba9d3b 0x3a7639386511d39 0x3b5e0588ed10d72 0x2f47298db51a69))) (q (q (w 0x1c0c05d86730d2a 0x106427685551746 0x2c17984a90206 0x18ac5dd8ed7000e) (w 0x1ccc32880b10c9e 0x1b9a76bc6b90d4e 0x3b5c45b8ad5191e 0x378a76bc6b90a62)) (q (w 0x13c10b810300ee 0xb3c6c08235112e 0x3b4417386a7172a 0x155433388969bc7) (w 0x106454186950e06 0x2c64327862b1776 0x1ae435386e7114a 0x378c3ca8ed111e6)))) (q (q (q (w 0x194471a80b10e6a 0x193e39387331dae 0x193c29e8d031689 0x193e3998ed71da2) (w 0x1a543cac5551b79 0x86c20c8a350cce 0x3b444218103063a 0x278c1738531037a)) (q (w 0x1cd432788e11462 0x1ae4353844f0e66 0x210c74e88968c9f 0x1ccc0588b130206) (w 0x193c1be88170d72 0x2f4146464f8d4e 0x380405d83a910a6 0x106433385551746))) (q (q (w 0x12a4081831d0436 0x3b44545890b109a 0x2c432789f905ce 0x1a9c22787330e6a) (w 0x36f433c8db48753 0x2f406a89570a66 0x1a542aa8ba30176 0xdf420c8a9b0cce)) (q (w 0x40c18e831b0436 0xb9c0de888f0952 0x39cc4fb89071da2 0x194405883a91552) (w 0x113c39987270e6a 0x34b405d43a98d4e 0x1a542aa8ba31b7a 0xdf420c8a690cce))))))) (q (q (q (q (q (q (w 0x40c18e831b0436 0xb9c768889b0952 0x299447586b9037a 0xea45388e651c66) (w 0x1ccc32880b11bae 0x2eb21d4c6a7089e 0x1ae42ae864f86b6 0x392c44b8c8510be)) (q (w 0x364070884d10ee 0x23ae3998651168a 0x23ac44780d91689 0x2e6476885050e4e) (w 0xea422787330162 0x241e0058bf691d7 0x392a5d1c5bf18f1 0x3afa5fbc87b064a))) (q (q (w 0x6c45d64c798b3a 0x24e4192893c9a5b 0xbf417480a09bc7 0x34b4700c34906aa) (w 0x389671288b69a5b 0x3a9c18082eb17ed 0x15746968de301c2 0x34b635c8e031d6a)) (q (w 0x23444bf82a10d8d 0x399619283851d2a 0xe545c7823f0d8d 0x399446c89a31306) (w 0x378c1ba83670142 0x2d445bc8bf69ccb 0x158423e84891cca 0x1a044e285811bc6)))) (q (q (q (w 0x12cc08d80c70182 0x1f741f98bd11ab2 0x262c45887f7114a 0x216467b88ab0076) (w 0x14c435c86e7115e 0x167430b84088913 0xbb417e498b8b42 0xd245a88bf71ccb)) (q (w 0x3abc4c58ebf0912 0x391c7518eb31a5a 0x1ccc22788eb1d3e 0x2c432887350e4e) (w 0x26e419289f2889f 0xda45868eae8913 0xe1473c80a11932 0x391c2ba8d910e82))) (q (q (w 0x2aea475c3250912 0x345c06085870a76 0x7c6ac8d270b22 0x3abc5ee83f31a3e) (w 0x219435186b509f6 0x288c45589b70076 0x26ac2e485f503ba 0x1ae419289a511a2)) (q (w 0x179c2e18a22803f 0x13ec612859d1d76 0x7c75f8dab1d5e 0x3a7c3948ea31d16) (w 0xc9465d8ea8803f 0x31745e6880297bb 0x2fde1b48b50979b 0x23ac1c2887b0142))))) (q (q (q (q (w 0x25fc2fc83571b22 0x3afc2e48bcd1c3a 0x1d047598e7917ba 0x391c74f8325003e) (w 0x8542d9401f8912 0x3aec31586a311d7 0x17e45598cbd17bb 0x1b141ca8c790b92)) (q (w 0x2d4437883690142 0xbb45944cbb8d32 0x3abc0208c9e9653 0x261c3178dd71b92) (w 0x324c38087031d6a 0xe546488c77198e 0x279446c89df0d8a 0x172424389a30d32))) (q (q (w 0x2f45ec8eae993f 0x2de417f8b0d1bc6 0x202c64f80a106d2 0x22244458b191582) (w 0x17242fc8663110e 0x21e41768b291d7e 0x121c72389a31976 0x1224058801f140e)) (q (w 0x200a65dce9f089e 0x304a696cc5d1c52 0x304e0d885331d72 0x3ad42ae8dc70e95) (w 0x304c75780d91c2a 0x2840d886c5072a 0x3994379836919da 0x2ca475f85c90bf2)))) (q (q (q (w 0x121c0588e471346 0x3a7c2278489140e 0x2c644058c9e9653 0x22ea609c85110aa) (w 0x9142c287010f56 0x2abc5da8c730c5e 0x23644ef85f91826 0x1b140d8869913ca)) (q (w 0x28463c89a3072a 0x2d44378836919da 0xa8c1598b2910f2 0x281c69689831976) (w 0x7c2448e471d3e 0x2502503c0b1089e 0xc042d0859d01c2 0x2506753887905d6))) (q (q (w 0x3ac6488b070629 0x7b475a8ebb03fe 0x131c1378e03184a 0xc042d0859d01c6) (w 0xe5434c800b05d6 0x2e74648426f85c2 0x21e4137837a960f 0x367434480d905fa)) (q (w 0x2844b284fb0d6a 0x9be4a089a31d96 0x1bac383853f1425 0x2b5440788b90ace) (w 0x21bc43a88711b5e 0x174412781ff0b5e 0x18cc2e18c19081e 0x118c1f68ebb0c4e)))))) (q (q (q (q (w 0x16742d08c251d6a 0x21e407184fb1c06 0x1a644f288d913be 0x378c70086b91346) (w 0x260c2fe82e90602 0x2592127c4891d46 0x3604180824f01b2 0x3a7c4a0826f05d2)) (q (w 0x2c4723844f0912 0x378c75c8eae849f 0x22ac1808ea701b2 0x17d42e48e430f86) (w 0x9be6c0898305d2 0x3ad435180f11d75 0x13ec2e48e030d6a 0xd241b3830101c6))) (q (q (w 0xba4137887916a2 0x3a8c22784891d3e 0x93c75f80b11c8e 0x32445ee870084df) (w 0xd2437288a51632 0x378a231c6b916a2 0x3abc1f98d631d4e 0x2c5c648494189f6)) (q (w 0x1a8c3528ebb1d6a 0x21e44a086b50b92 0x9bc050839508c6 0x1d041278ebf0bea) (w 0x268c34c8a071d46 0x2c47238e9f003e 0x2f6200fc44f0912 0x6c42998b69018e)))) (q (q (q (w 0x170c319861a849f 0x118e34784e284df 0xc62244c0b30635 0xece17782170766) (w 0x25061d68c51010d 0x2d0a20bc035082d 0x19f46994a079a82 0x21c445c8c909427)) (q (w 0x18dc0dd8dc890e3 0x216432d85810c5e 0x22bc2b0880b103e 0x1b8c6f888ab115a) (w 0x172424386b90bea 0x2c5e56a86e28c6f 0x2ca62ae85591af5 0xc62059c6b30165))) (q (w 0x22025a1c3a505de 0x2da648184190cce 0x13625eec2f31101 0x304e41c8acb1b8a) (w 0x63cc5c3081e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(2,14942159955973048942596),(6,1053962173398220947),(7,1053962173398220963),(8,131952268165232),(9,1126004372998037658),(10,94905178138069340432818202),(11,14295646365),(15,9187343339902712610841),(18,127241951433774327643832325),(29,3449173),(30,3121493),(35,9740061028098951421956),(36,9740205143287027277828),(37,9740205152083120300036),(39,10201727113),(40,11275468937),(41,11275534473),(46,1582216129874555527191914881269764),(52,14056927944257059758112),(57,14942214005766452543494),(70,14499618272979467206722),(71,16711876807),(75,125731236935163603138478088),(77,11342758033),(79,66498742336053757865033852),(80,16711630906),(88,140204444033176),(89,1112489723677573271),(90,9076879079579590115475),(91,7261949424761318277202483706642470),(120,2576175538829575279716924261998652),(121,10256777031044749778962),(122,10256777044239291965458),(131,1004402782663532690),(132,14020097521898995810349),(133,963870386419851410),(135,7140255034235639892578951104208921),(136,4686035998007800537113),(142,102762089251003545854091273),(149,10805747849),(167,8154447272264659714182),(176,102761830983064717237657620),(178,13171484234767120597040),(187,2292184663456931902743279120392217),(189,1585320401322631191),(191,14093884496544901898271),(192,777463219196383572383053897751),(196,13134563722822712401961),(199,609128765760427308884987871366),(206,5152341173534668555024111376982166),(208,703177749821822150881258446868),(224,1582186419313723367543556622385158),(234,9187491964736656031880),(236,1008911880453062808),(238,1711437685778645052),(243,124825206662251983023669283),(248,1393944954803470532306562123364968728857985028),(261,108203030288100962167349295),(262,10846928735012546469922),(263,10847144907794660253730),(264,139100167577748),(273,9187518989085145628834),(274,1035923583082487970),(275,1035927981531652258),(279,99135754459968184181399591),(284,96768365756455),(295,30528955996469640005132313),(296,128654404575399),(298,128655344099495),(311,4685981958111478079561),(312,6936818041613744103564),(325,1053944579265757355),(326,15385147560759206051860),(327,11953940565911115702281),(341,742796666782169733297973993489),(350,1582186420220897410657437207363590),(351,2271823009066154195719340926566406),(353,7600927850414807957638),(354,8892258482369632387206),(355,4989982852131919602931171549454470),(362,15237560108916392214578),(363,2048768509300306193827614299308036),(366,8855301942178095636646),(381,1458237),(395,104465886920854),(399,12987016787982040137801),(400,855784546460819582),(457,119686534117683002794442758),(461,1108018015256764582),(462,132504104542374),(463,1582186424452580546205703156662278),(465,2555776747748960717202868393869318),(467,7600927858112328761478),(468,9187564034427335286936),(470,7600927858112060326022),(473,1107988324952694953),(477,9408947463717465219241),(478,9408767324130752200838),(487,2535581007550171788193750915227708),(499,108312768168070),(500,13355991186),(501,116009349562502),(506,136904701567129),(507,17614319690372887953074616393892249606),(512,11953868503918762827780),(513,11953940561512800755716),(514,11953940565911115702276),(516,14228750533),(517,1026939476592181396),(520,179226167279687),(521,179227241021511),(522,30830781559934586322026502),(523,1753287),(524,15436669062),(525,1711436584052031547),(526,58492968690803916469930165103328043077),(527,2576168112700828887851586105622566),(530,1589839396126556220),(531,21103969179245190249280193377461461033),(540,14942340130748496445506),(542,112710814679174),(547,120407396073606),(548,129203489095814),(550,128657491853447),(551,136905372278936),(556,1531270608053706772),(558,8032775075259351722838073734086716),(559,128452353245149422426816524),(561,9076798002144061472947),(564,15369609357),(580,74356833968547788393504920),(583,12396644407632368042000),(584,12396716465226405969936),(591,14757800630218742456338),(595,140202431144114),(597,137455464046739),(598,981902380739747986),(600,170161456236168507727740851050985552158726),(606,125908645748947),(622,65305546110558776927524043133746167844),(626,999917878962077846),(627,8191327264458147020934),(629,10662569380665836568582),(647,9408947465916824043670),(650,124826092304153396034289690),(653,8855464068462991482920),(679,1135030266232471708),(681,140203907670182),(692,12913153249393756520478),(693,12913288357382577635358),(696,1008928926708973726),(697,1144037465621479582),(710,14905446649199623692322),(721,12544848945534810628116),(745,14056991008397147824190),(746,234973840395912376422046390803157348393671558875545623),(747,115457101795695841317249118),(750,2531773935071782318824901025359072595191216594176228704262),(773,1139547061341757658),(778,9335119983066211024996),(781,38387453524891685003911241),(782,9335119983066211524720),(786,129755257798720),(792,1260143204043290272890768723106387507726565380),(795,1416267480067569535053966754091104943032442886),(798,13503521126143666995246),(799,13503584177088541573166),(800,13503584176538450182190),(803,140203505017030),(804,2535568626940816239309221714796604),(805,1080995317913796782),(806,1144046262788374702),(807,37783433305411992103944221),(809,126941897095542867908812885),(810,38388006967742994066366513),(819,9076798001593164685459),(833,302093036513265115335368261654),(867,1924881752448672614255098183005977527084704378400391954438),(869,1139547606197600296),(870,302088503152122026567353647124),(886,16980599013),(887,139104731414706),(898,1720444884026638398),(899,12101532526851584983057),(902,14020097521897922068509),(931,2271892346101135253292025345753104),(932,14499438098204019703812),(933,14093884496543493054526),(934,1825580282690812405835944039596036),(935,14647012050793696116740),(936,14794586003383372529668),(937,14794766178158820032578),(938,14610172612439680614406),(939,15089733908562725355524),(940,15089787958356128956422),(941,1148524020133937302),(942,14351918195407746891782),(943,968378385771675798),(944,3514709),(945,3547417),(946,193140408490553001469529890820),(947,3252489),(948,3350793),(949,63477898215840277688793395428265082942),(950,212522434585259103273066868442397856799337966311882756),(951,212522434562944746281378621978594027842483066687766532),(952,3350797),(953,128451984121095870547787811),(954,14462598659850004201478),(955,129661279064764051601522700),(956,14794640053176776130566),(957,126035018123768025208995866),(958,32702415028987189600061777988242621852080230498310),(959,129661795582611912733114394),(962,136905708282009),(964,3350807),(966,3449113),(967,14056563113100126093320),(968,14020088513050473963580),(969,3186971),(970,552159645417589399154955108384),(971,9224227824150619988131),(973,3350811),(975,3416349),(977,9224214307853038731327),(978,9335007368332086255762),(979,3547421),(980,136904298913975),(981,128452869835063674763231274),(982,15385134061506068627506),(984,3252519),(985,3285287),(986,3350823),(988,3449129),(989,3547433),(990,3219755),(992,3350827),(993,14020097521898190503981),(994,3481901),(995,3547437),(996,108203214751036999385817126),(997,3383607),(999,3449143),(1001,3547447),(1003,13023932792477858709526),(1006,3383611),(1007,3416379),(1010,3547451),(1012,3350847),(1013,10872832079),(1017,3023169),(1019,3547457),(1020,3187055),(1022,3252549),(1024,3252551),(1025,16980000941),(1029,3449161),(1030,3481929),(1031,3514697),(1032,8892258482369363951750),(1033,277332120402588647808542720046),(1034,14610298737421724516418),(1035,1107989974220087459),(1036,15532708014095745040434),(1037,15053020595190753755202),(1038,3481959),(1039,3481969),(1043,3285329),(1045,3514711),(1047,9297996750854388424749),(1048,37782326356633139330547744),(1050,37782916742528135302717465),(1052,3383639),(1054,2892119),(1056,13892862098),(1057,10872832072),(1058,94568872820780),(1059,92369849565224),(1062,139648849559678),(1068,3514721),(1069,125355198398564),(1071,89070912028700),(1073,126035128867289459990167588),(1074,3449189),(1075,3121509),(1078,2393604140929220610521119094079558),(1080,13245334264205453803579),(1081,126454710026342),(1083,117658617004118),(1084,105563989098560),(1085,100066430959670),(1088,16644325522),(1094,89070643593240),(1095,138549337931900),(1098,107598382910852910686052425),(1099,123156175143008),(1100,126456052408487),(1101,116559105376340),(1102,12617996332616766644249),(1103,127006882062505),(1104,1053962173263904832),(1105,1112493574183149722),(1107,1144031965311123575),(1108,9408708775686597656730),(1113,2576168111189302502788899319185440),(1114,1148520721598988442),(1121,12986944728737324990481),(1123,7121298999746791547040),(1124,98417566302248),(1126,425883413369146834369548369936),(1127,12949965645805820968966),(1130,108203214755541699262816303),(1131,10883930309550351187974),(1134,117659959255191),(1141,1108016365720379555),(1146,564532698138107373520033136656),(1155,74356833937014893413859462),(1165,703187724824920070567139426324),(1184,532376483693691140661029503110),(1202,1876180),(1218,13134568226422339739683),(1219,136905774383190),(1221,16175112404),(1235,92369177813047),(1249,8032705742153564073476369376608262),(1250,37783433305411993916112928),(1252,972864940955304072),(1255,2555846082063747991168796903096350),(1264,111225344855152482161532973),(1278,107598567378293647781240873),(1280,111225344855152482161369129),(1281,106179065807071620372715647736749119029252),(1283,74356833937019841417511058),(1285,1117021365079752908),(1287,2576158203135295134353143460487223),(1289,1531349774031822868),(1291,99136086609449551411879961),(1293,1053962173263609884),(1295,8634058124478226317370),(1297,314474553079800153585719189564),(1299,137455463973027),(1365,2023612),(1366,12986944727088997072925),(1367,12987016787980898795549),(1368,12544240884268099321929),(1369,314473646385435442613838135344),(1370,12953469101),(1371,1711436585125773371),(1372,1876077),(1373,2150158270771006118228631549427716),(1374,12617924629),(1375,16980517093),(1376,3416405),(1377,3481957),(1378,99135643833548586854195208),(1379,25942680003081725013854013281011702741382419578886),(1380,1458197),(1381,3383655),(1382,96768365895825),(1383,14295646361),(1384,14295687321),(1385,11946664089),(1386,3416445),(1387,309521886228100243637634703392),(1388,1121515614495227976),(1389,792726454291079313),(1390,16175112365),(1391,18777495616067495222860172620810403846),(1392,12987070831177568092189),(1393,14295728281),(1394,71333744647247422238728344),(1395,102816283861140),(1396,117110606282909),(1397,12544348967910376710164),(1398,9076766462650871070867),(1399,97868145991827),(1400,14020088513048594579485),(1401,990910679572750483),(1402,3121467),(1403,309521886412716319656584380466),(1404,1121518367436087494),(1405,16980074679),(1406,13577835024694687629360),(1407,1126035161471426738),(1408,3449175),(1409,3137879),(1410,1108012515215204521),(1411,14056991003448674074683),(1412,111225861386506744800010320),(1413,12987079838376689066016),(1414,14295728275),(1415,117110606282905),(1416,1139545959749345458),(1417,136901949841558),(1418,1540279),(1419,1878069772278399068),(1420,3383679),(1421,16980353172),(1422,1139529467276443796),(1423,12986944728738130567197),(1424,16711876823),(1425,16711868569),(1426,1728660),(1427,120960776315028),(1428,2576128492272047002810899038265410),(1429,14130714927699797540944),(1430,2576168112700828905865986225602601),(1431,3121521),(1432,9372067517708566831302),(1433,628948803854353926367921750168),(1434,2892117),(1435,37783433305408145155653652),(1436,21103786620220644551435978661649580038),(1437,136905708183705),(1438,2892097),(1439,1013428677710069917),(1440,2023572),(1441,1107991623756079270),(1442,1499284),(1443,12950091770787864870978),(1444,2150158270771006118235229424582662),(1445,18777597042970793841947384013270417414),(1446,115457101795695840444506167),(1447,12986944727637813633041),(1448,1540259),(1449,12617801876),(1450,3137889),(1451,314473646569911886701293961296),(1452,1107986124989816982),(1453,14130498728526183006240),(1454,972894627769270408),(1455,8523373143789608837271),(1456,954858789118541908),(1457,1108003718115410067),(1458,1540283),(1459,106114483298440),(1460,74962477650141248446980258),(1461,12617719955),(1462,3219739),(1463,1720444882952634419),(1464,1531271707766587412),(1465,1544788004811014176),(1466,12581116354168382291997),(1467,16980123826),(1468,12617752723),(1469,3416421),(1470,3023205),(1471,2292169807269766059423063941128228),(1472,7600927850414539522182),(1473,309521886043610277204814233612),(1474,9076653868811560542377),(1475,855784545857069206),(1476,1416267480067549217976298903756539765817999366),(1477,267426484283635823224025587732),(1478,1607853794636169308),(1479,94905362591999278646181930),(1480,1008909681496924256),(1481,1148518522240098454),(1482,132502762365064),(1483,8707709982337003790499),(1484,16711876791),(1485,4989982851225225242723798423306374),(1486,3137917),(1487,38388006945223344514359351),(1488,12618104422856248696854),(1489,108203214751036998446268454),(1490,13134581738870691110980),(1491,111225344855152483302244369),(1492,111225344855152483302383633),(1493,609131789255712101706524459157),(1494,37783433305411991768399901),(1495,1108018015256764614),(1496,1148548761762881719),(1497,1581243),(1498,12987016787982039982112),(1499,940942028867007175288410308644),(1500,982944339723124794798035222532),(1501,1121527164602605737),(1502,9076766458802244731033),(1503,138550478782588),(1504,135252212498582),(1505,7708197100478522779962659396091940),(1506,139653815451748),(1507,2072827),(1508,9076766462650871070873),(1509,1144031961552691283),(1510,139100436144182),(1511,1107986125592977447),(1512,12544240884268099248148),(1513,12544240881519320178708),(1514,12617678995),(1515,138551082762364),(1516,102762421346442267177754644),(1517,136905708200089),(1518,136351724232866),(1519,74356907868128918665355417),(1520,12987016787981905764384),(1521,1144053410284159072),(1522,105015307264163),(1523,103366039675033),(1524,7969817686545936883848),(1525,9076838520244908998825),(1526,13208440776058035019846),(1527,886403455692537632955302600777),(1528,125908645748885),(1529,12986944727638283100185),(1530,14056905430107817787460),(1531,16980074659),(1532,309519165960714326864380264496),(1533,309521886228293921512698118192),(1534,15532644956004581916740),(1535,4612068869479650795545),(1536,309521886043754412736338427924),(1537,15369535597),(1538,15368822853),(1539,11946795165),(1540,1531291499445788692),(1541,12544348973407935283220),(1542,314474553079800153585719410768),(1543,309517654655852345188011106340),(1544,12953297044),(1545,1022574139820154865835366203414),(1546,118761551593620),(1547,1711436585125814331),(1548,38387896287281850276831305),(1549,99135754568056224639754248),(1550,9335025395928627650708),(1551,12550774932),(1552,109413689352338),(1553,14020088499303021502493),(1554,16711999704),(1555,37782916796570231655333917),(1556,1144040761404145783),(1557,5152341173534668555024111376777366),(1558,12138489076939800231958),(1559,140203907670214),(1560,14093884498194169839678),(1561,12618104424505784590406),(1562,111225344855152483302449200),(1563,1080989263283986477),(1564,12618104419007823659030),(1565,684615867199627288),(1566,1531274456680013844),(1567,74357129233564152391475347),(1568,15839567941),(1569,12987079838376621506589),(1570,1711437685778513980),(1571,107598382910851810973098057),(1572,21103644603738431038246131263311314950),(1573,8191327264457341984921),(1574,37783433282889047305846804),(1575,77078245480485829981429950),(1576,968378385771675807),(1577,9076770979996205891679),(1578,544758301753712218434901827732),(1579,107598567364772951415431204),(1580,114860497212360430753120276),(1581,108203546859990918712041510),(1582,16979959971),(1583,136350314766485),(1584,136352059637917),(1585,1540117),(1586,864753257909059625),(1587,1139547607808327744),(1588,139104932053056),(1589,1531274456545263635),(1590,103364294000664),(1591,1022569604466520189188582965283),(1592,136347026006057),(1593,21103644608692609047026881621257224198),(1594,136349642842153),(1595,14093884494345543311407),(1596,1022574139930862351875387760662),(1597,279807093712908632553433726984),(1598,252563344724350988826827685894),(1599,1134990677303025705),(1600,14093884496544566927422),(1601,1076465876877131927),(1602,1008892082800304153),(1603,21103644608692609157716357112402395142),(1604,123314344747336099095494722),(1605,314473646569911885051556675654),(1606,9372054006909886062790),(1607,1499197),(1608,14093884491596093177915),(1609,14093884482798926413883),(1610,1878051627853185044),(1611,9335174032858541621400),(1612,2292179711696774761222180664901661),(1613,12544222866021097381913),(1614,16980041885),(1616,5152341173534742346508954450313399),(1617,13171484235866900856880),(1618,963857191877664917),(1619,74356833937019841417511061),(1620,107598382910851810972770345),(1621,14093884482798926438459),(1622,2535581006341135288114679483015193),(1623,122514613606123305572641435666738422349830),(1624,119688341966159519812812806),(1625,135255433986159),(1626,38219016960904155763463169440941088793),(1627,136905774579766),(1628,14094316844858177667134),(1630,2576168112700828914875934930616368),(1631,136353804181623),(1632,136349642924073),(1633,111225344855148633400934441),(1634,16644538422),(1635,14093884494344469569567),(1636,1531277205727518740),(1637,13134590746069945851940),(1638,14093884496544566927454),(1639,12953510061),(1640,16980418772),(1641,954860988007645330),(1642,31058091864822055346328411466469096720757271166982),(1643,1720444884832141391),(1644,1022576860345939324725442863133),(1645,186922681524244),(1646,16980123831),(1647,13245293721362373328918),(1648,193520556695584),(1649,9224480020230516654214),(1650,139100904849436),(1651,1531270607986597908),(1652,1657386792259280944),(1653,12617965716),(1654,139100905013276),(1655,12986944728738533384224),(1656,729669461498568728),(1657,12986944727638283100177),(1658,13134568226422340083780),(1659,193520556802127),(1660,65139919988403118505392991128179048454),(1661,1135035763589218428),(1662,14462814868371346866222),(1663,886400735609457011388431745094),(1664,309521886228262383120697229360),(1665,1008895386972848156),(1666,106115556016156),(1667,35727181041000252405785657190405898374),(1668,115457101795695841719967806),(1669,1008910226822627356),(1670,1080967821934297116),(1671,1531274456948449348),(1672,14499546182396724600850),(1673,139649990410366),(1674,115457101795695841518247991),(1675,2535603290470878943056946704973884),(1676,98416492429336),(1677,1531305793096949828),(1678,12483715130),(1679,881516070650823149021578166292),(1680,3164318368661698062457567396986896),(1681,117109935153309),(1682,7261949424761318277198634274832406),(1683,13134568228071808999492),(1684,1711436583582261277),(1685,954852191981707348),(1687,14462751817976563679278),(1688,1876037),(1690,1035916984737120284),(1691,1715922041267961924),(1692,1878126947084484668),(1693,1715922041267847188),(1694,1878069772278267964),(1695,127246378976657376568582212),(1696,135252212596871),(1697,869298644414054428),(1698,4103490942106170490968169530094585216715964422),(1699,7084252354570109820987),(1700,106390084321065884673318929),(1701,2031795),(1702,309519165554800378403080085529),(1703,105565330415641),(1704,12282339485),(1705,37783433354953238614933524),(1706,118761551593625),(1707,309521886228275893918706802729),(1708,4612235507615410978876),(1709,881516070650823149022048067652),(1710,881516070650809633274893770793),(1711,136904298897591),(1712,107599010100150317097525289),(1713,4612068861783069401113),(1714,1499157),(1715,309521886228302930912586891324),(1716,14093884496544365551703),(1717,1607853794636169276),(1718,309521885896220999688657412137),(1719,12482748474),(1720,14056927951404959334448),(1721,314474553079809162984064254000),(1722,2576168112700828914875934930878544),(1723,12987070831177568067609),(1724,108314177724550),(1726,135252682399910),(1727,12550815917),(1728,1532077),(1729,309519166034501308108228821040),(1730,279805884750290113066737147924),(1731,1121531562649116841),(1732,9224227824150619857043),(1733,111225861386506744732852297),(1734,864791744305692716),(1735,7084387494448861806653),(1736,18777536198219978401174215792364224537),(1737,102262970523709),(1738,14056968488198980911154),(1739,1135009372893569078),(1740,124825944775242850415198246),(1741,108313909018758),(1742,118761551200390),(1743,2892105),(1744,16980123796),(1745,2576168111189487141387865214869552),(1746,2941271),(1747,1607853793696514108),(1748,136904701427878),(1749,1876053),(1750,12215279670),(1751,13245334262555582586950),(1752,1144037465621504158),(1753,1139514622056284204),(1754,29319919496391667547873300),(1755,12987016787981905428497),(1756,111225344864159682825420845),(1757,777463219196379063835288641562),(1758,314473646569853338256736239648),(1759,13134568224771864559652),(1760,14093884494345342271579),(1761,9335038908376978964628),(1765,2576170576490284032236265043787782),(1766,4259615215139179625607818890244983145778774022),(1767,990910679707459780),(1768,2535581007550171788191001263603741),(1769,11342757937),(1770,11342512177),(1772,12618104422856248696902),(1773,2941269),(1774,1589821251701588036),(1775,9076838535090463359127),(1776,118761551241350),(1777,864791194482475033),(1778,1711436585058664493),(1779,1108012514208456854),(1780,103065280022179525270487078),(1781,9371810785588751425694),(1782,9371783744745506840637),(1783,292183169190877664491053121606),(1784,37783433354953239219109968),(1785,77078097771412605287981209),(1786,583981373029461656867476285911297927299145),(1787,12987070831177568526368),(1788,99136086636478846428848136),(1789,136903627808951),(1790,17614238573116594006839822204813836294),(1791,7969952812676565639318),(1793,16711868629),(1794,11745296521),(1795,29319919527918515348176964),(1796,14020088513049400090684),(1797,136905708282071),(1798,38388006967746293205008420),(1799,38388006967746293205024816),(1800,7969750132551123648656),(1801,1108012514208407702),(1802,1121517267924459668),(1803,1117028509555630175),(1804,1139547057851195455),(1805,1531274456545648660),(1807,4989925902354574382329440137682992),(1808,93696437024585678579875862),(1809,38388006967746293205270566),(1810,14130777986340447813677),(1811,11611119764),(1812,105565130080320),(1813,105565130121280),(1814,314473645795045031920724656153),(1815,2576168112700238546995334984499229),(1816,1121512868400726100),(1817,1121512862964678720),(1818,1121519460034543680),(1819,6752071348007836770389),(1820,136902150701168),(1821,13208440776058035019814),(1822,124826276897697671206838327),(1823,13134590746619634556964),(1824,13134644792563942072356),(1825,7084211822173463486509),(1826,1144014369366482969),(1827,1144019870683217945),(1828,8117540287063797284998),(1829,1121485377455915072),(1830,14093884491596093153335),(1831,1121512863769985088),(1832,1121513962476322880),(1833,1121522758569476160),(1834,136904298070080),(1835,1148554807062954048),(1836,1121501868788154432),(1837,136897654292544),(1838,136897520074816),(1839,8486367059600433004593),(1840,7822284272946888998961),(1841,1121490873671974956),(1842,1540243),(1843,1121528257067319408),(1844,35893476559417857741561012497716887612),(1845,5756068766866727477272),(1846,9076838520245177475241),(1847,14020097521898190544941),(1848,309521885637935054161132904508),(1849,1121519460839981152),(1850,14020646996240860422252),(1851,103366308110390),(1852,139100435169308),(1853,1026909785482362908),(1854,5132066180989867623318502043418656),(1855,313096998527313475219790193806781989650464),(1856,37783433251362199170162713),(1857,13577880060690826919984),(1858,314474553079809160784839671856),(1859,14093884482798926389303),(1860,309519165960682791220285775897),(1861,8389140541),(1862,42041886154676552463447452686643232792),(1863,14093884496543895527471),(1864,1661896990164615260),(1865,74357461166855143376175273),(1867,9076838516396282683542),(1868,37783433377474536360345636),(1869,77076917049169904617586839),(1872,75566940505900969258008722),(1873,1135012671428460569),(1874,37782916796570231319535641),(1875,1286291),(1877,309514329408777539721235734548),(1878,7231988436749660299328),(1879,954868686333313049),(1880,1008911876090159129),(1881,1008911881861857305),(1883,309521886043731894736724926489),(1886,14093884498194169970782),(1887,1026926280371372057),(1888,132506520461448),(1889,1107986125593821343),(1890,38388006895683748613062685),(1891,11342758040),(1892,113812339867800),(1894,886400735277397600362400505879),(1895,2576168108166914310904964387971127),(1896,100616656674968),(1897,14295605405),(1898,12544200348022625345556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x327e2c185bf0b25 0x2de465dcb511099 0x177632c85dc9a5b 0x1966519826f14e9) (w 0x2984007800d1099 0x7e086801e9a67 0x1426bdc7370d4e 0x14609881330132)) (q (w 0x25f26e2c0df0815 0x37c4998d7b064e 0x1a8465b86890602 0x371e1a48aaa9af7) (w 0xc0406f83251265 0x1a241b68dc993f2 0x3a226ebc6a1196e 0x387651e8e018bfa))) (q (q (w 0xc9c4be844f1546 0x1ba274ac0df1266 0x3a541804e9d90ce 0x32dc3448dd7133e) (w 0x25646e38d7b1516 0x37226bdcaab0d42 0x1a246bd8aa906e2 0x2aae55586a1196e)) (q (w 0x35ee24385c30851 0x2aae5a080e11555 0x21325e2c6031789 0x8dc4be4dc781a2) (w 0x10b40ff8205006e 0x20cc565880d1746 0x16fc1f984b7105a 0xc0405e8965152a)))) (q (q (q (w 0x125465b86930d12 0x28f43518a9d081e 0x1a9453f8aab14e2 0x2f40994aab8d42) (w 0x10b425b80e5006e 0x20e4407876109b2 0xfcc2ca886110d2 0x103c24a85830b7e)) (q (w 0x37260cf8130996f 0xfcc2d68ddb096d 0x12de2c18495081e 0x33fa6ebc36f1a59) (w 0x2016402881b0822 0x201267fc1e90449 0x201624b84990eae 0x10624ecc0a113b1))) (q (q (w 0x11940314419806a 0x34761748d1c80c7 0x287a505ca591415 0x184c30e4a1f9396) (w 0x187606d8cf08c27 0x38d2678c0e11a55 0x1acc3334d2b9caa 0x2d8e3598b628ccf)) (q (w 0x10526edc6a71c2d 0xbb45774415805a 0x363e6c98d8e95df 0x2f7a2dcc6a30b71) (w 0x1ab41dd4bdf8d66 0x385e34c8e208777 0x246a44ac5bf1129 0xb8c637491b86b6))))) (q (q (q (q (w 0x1b263648cd898df 0x35ba66cc6bd1ab1 0x16f45f74d5986a6 0x308e1aa8c2297df) (w 0x63a483c009120d 0x1acc650418f9a82 0x35be114809e9943 0x3612690c9451a41)) (q (w 0x1b0c60c4d858b86 0x309e1ad8c269833 0x38b2710c3591c85 0x11c45944e2d8d8a) (w 0x304e34d8c129653 0x322a639c47118e5 0x11c46244c8b8d2e 0x2cb634a8b2c9893))) (q (q (w 0x2b7a6fec4711bf9 0x11cc59c4adf88da 0x19262df86489673 0x321a05ac6b10169) (w 0xf7c1fb4c8788e2 0x283e34b8a0e87ef 0x2dfa65bc69b196d 0x1a542134b7f8b9e)) (q (w 0x270e67089c2884f 0x18c25b4c6b316d1 0x33a46a2463188e6 0x335670d8cd499d3) (w 0x12422eec46d0bb9 0x11443ae88210c66 0x24c3aa88010826 0x11cc014857d0af6)))) (q (q (q (w 0x1d2c1448ba1030e 0x12cc4578859083a 0x157426a88ab0076 0x35a441c84950d2e) (w 0x1ae437388a51632 0x1ac46c341878a62 0x2ca61f08b288827 0x2b5a656c5c91959)) (q (w 0x7dc5bf4ad786b2 0x2b961b98ae496ff 0x33ea6a2c2e71b59 0x102a306c61f0c1a) (w 0x2f5a30fc4a11756 0x25945494bd796f2 0x70e27581c29b0f 0x13ae30b860919f5))) (q (q (w 0x2b9a304c6a90b61 0x111c36e461781b6 0xefa573cce30892 0x3b0c18c81ed0526) (w 0x33ee35387848527 0x36b629e84951899 0x14e40db855d1b79 0x38d629a86ea9c37)) (q (w 0x3d63bc878701e9 0x345a61fc4a9187d 0xc0a721c60307e6 0x1cc4414e9585d2) (w 0x1c0c14486fe80e7 0x180c0fb8b829107 0x3a7e29884ba9707 0x3042754c3f31a3d)))))) (q (q (q (q (q (w 0xfcc5bf4eb581c2 0x3ae6445865c96ff 0x31aa651c6331945 0x10c60d4c6b8182) (w 0x2a1c3908a9e8087 0x1c744d94ebb954e 0x1c744f64ecb937e 0x1c744784ed793f2)) (q (w 0x19bc3724ed99212 0x3b7627c84169db7 0x28da76fc5f50b31 0x28ca770ca8f0b9a) (w 0x3b8677085cb0b9e 0x27c2771c623001d 0x27cc4f189f904de 0x9bc54d4ee593da))) (q (q (w 0x3b8e3088ee29dcf 0x194477085c912e5 0x3bae35c874a9dd3 0x2a4454f85f51549) (w 0x3bbe3198e849ddb 0x314a778c6a71779 0x2c645f68ccd081a 0x87c18c4bed9596)) (q (w 0xffc76f4ef38d62 0xc1277ac5cb03f2 0xbd417e4ef781b6 0x328c71f436b86d6) (w 0x38fe27a84169947 0x3be676183b3010d 0x298277dce03082d 0x19645404efd8e26)))) (q (q (q (w 0x121c0b24659951a 0x1a8c2d841658b92 0x3c0606888409dff 0x2d42781cb151359) (w 0x19ac11a4f0586be 0x3c261b48b649e0f 0x13a783cf0714a9 0x29140c38a4109fe)) (q (w 0x11e435386670d6a 0x1c6c530847700f6 0x1ccc11d8a491082 0x3bfa335c2130cd6) (w 0x262a785c47708f6 0x13a4c5c6b5098e 0x29240c38a4101be 0x1a94522807b0e66))) (q (q (w 0x1684180898b1d82 0xd64335822705d6 0x2984785898d010a 0x10ec36f86290e36) (w 0x19ae39a89e7088a 0x2954335872714b9 0x16c4113466b9e0e 0x21423d82e705d6)) (q (w 0xabc5a4422788ee 0x25ac3358a589317 0x287c5d88a608cd7 0x10ec23d86bf0d72) (w 0x3b06221844508f2 0x89a783c1ed1081 0xb3c17e82350d12 0x2914591844e9e1b))))) (q (q (q (q (w 0x29246c089cb1956 0x279c38d8a610e66 0x7744528b190e6a 0x1c6c5308f0d0692) (w 0x19ac309860d14b2 0x179c52a844312d6 0x1a945ed89208cd7 0x272c6558a450652)) (q (w 0x2c6439a89e706ca 0x3c361a481dd114a 0x292215ac2b507a1 0x3c367868f0f8e66) (w 0x3c34788c71b14c1 0x3c36221860d0bce 0x2e362988b8d1129 0x3b3c4d64f0f9e1e))) (q (q (w 0x29143998a49162a 0x11e47878a4115f2 0x1cd44f386b908ee 0x3b3e2f38a2b1e22) (w 0x3b3c787ceff14a1 0x11ec309860d1e1a 0x19ac52a84770886 0x10ec39386288c1b)) (q (w 0x2954306858f088a 0x131c26f84ac8c1b 0x2c2d086910602 0xb9c5898319044a) (w 0x3c2c22180851732 0x61c52244df8d4e 0x248459d84f91482 0x29245308b990652)))) (q (q (q (w 0x279c1ac87330e36 0x184e4c686a70e6a 0xc8c314c73513cd 0x18642758613135a) (w 0x11143068a4d0c2a 0x29643358a550886 0x183606d8c1089d7 0xbfa309cb511081)) (q (w 0xba45f3461586d2 0x3b3e3598bc88cd7 0xdea786c5b114a1 0xb9c5694f1195a6) (w 0x3c56275859c9e27 0x3c5e1e683c31b79 0x14c40c386970aba 0x2cec27c8a41148a))) (q (q (w 0x24844d686a71732 0x3c6635c83290646 0xe2c59d86a71359 0x1ae40c3874b1482) (w 0x3c6c5918a449e37 0xd6473788a51632 0x25ac167844f131a 0x19b478a8a4d1e32)) (q (w 0x1ccc524872714ba 0x11d4275871b14c2 0x11d652c8a5508f6 0x2c52275c3591ad9) (w 0x39426d466d86ca 0x296423a86289e2b 0x3c2c528447594aa 0x295601e86e28c53))))))) (q (q (q (q (q (q (w 0x3c661f985f50966 0x1a9c78dc3231359 0x3c7e5d989d89e3b 0x2924790c26f1455) (w 0x291478e89e70e6e 0x1a8c55586a514a2 0x17f46b94f1d88ea 0x18cc2e282ad1e47)) (q (w 0x3c9455a898c9e4b 0x29843958a5d08ea 0x2102793c6290e3e 0x3c9c794c2eb05da) (w 0x286c193861c9e4f 0xbac4e58355060a 0x110c222843b05d2 0x1cac52e82fd0692))) (q (q (w 0x3c0c793cf270692 0x293470f8f0c9e07 0xf4c1af86dd09be 0x11ec4c682ad162a) (w 0x11d423b8443088a 0x1cac52e8f1d0452 0x26b4173871f14c2 0xdb47814f279e4e)) (q (w 0x2c5478d4f039e4e 0x3c6a793cf0313ce 0x11e423d8f1b9762 0x1db46b289ac9e57) (w 0x6dc31a832307a2 0x207c50d865d0a72 0x12041ba87f70f4e 0x7e445888ad091a)))) (q (q (q (w 0x3a643728bfb131a 0x3cac4e586bf1ada 0x3bbc530871d1492 0x111421d85830bea) (w 0xadc471846b0886 0x3c9c1a48f0313ce 0x11d47858a510b8a 0x3fc71b8a4488d7)) (q (w 0xdf406f8b131482 0x2d1419483d11242 0xc8c45889ad0fee 0xdd450d81b71846) (w 0xadc22184450876 0xd2423a8f0313ce 0x28aa3b6c6bf1e4e 0x26346ab8e37890e))) (q (q (w 0x171479383490eda 0x1afc23a8f0b14a2 0xc8c26f89ac8edb 0x292438e86dd077e) (w 0x21404184450eda 0x3c0c4f382290886 0x272c2358a4d0dbe 0x18cc78d8a608107)) (q (w 0x1bac456881f0cba 0x248459d8a410a7a 0x286c4c685fd0652 0x11ec041836706ca) (w 0x110c22284790876 0x3c0c4f382b71e3a 0x29442e28f270692 0x3242041c4751e16))))) (q (q (q (q (w 0x6dc1c2846b96b6 0x286c5248a611396 0xde4394871306d2 0x3c2c528808314ba) (w 0x279c15b8f270692 0x110c222843b1e06 0x5740b0408388ea 0xc64059831682c3)) (q (w 0x58c0ae857c8167 0x20e0418a5882bb 0x1baa0b1c5fd0dc9 0x167226fc5fb0a7e) (w 0x1db655a86dd8c4e 0x2932781c3751ded 0xd7c58a4f1b8b3a 0x3c9e27c84e49e3b))) (q (q (w 0x28aa795c40f09a9 0x4941194f2d879e 0x84c0f6831d04da 0x36c068837b1082) (w 0x20c4b5830105fa 0x13c1194f2f85ce 0x1ec42081ed04da 0xb9c041896b05fa)) (q (w 0xb9c17e83c106f6 0xdd41298f0684db 0x111418e80ad04da 0xb9c18082fd010a) (w 0x2102042c3c11e5e 0x36b4522426d9d4e 0x11e406c86671482 0x210405e8ec108ee)))) (q (q (q (w 0x214109826d1436 0xc0422184450876 0xcbc173808312d6 0x1a9c52c40858dbe) (w 0x3c8a042c08504db 0x387c78d48418562 0x11e45d88a6105ce 0x1944313826d08f6)) (q (w 0x36044c682b10dbe 0x110c21d8085143e 0x16ea042c475088a 0x11ec0428a510436) (w 0x20c4b5826d08ee 0x9b61748300810b 0x25aa221cf290601 0x36044c645bb8106))) (q (q (w 0x1b724b5cd9306b2 0x11d432884450876 0x168426384088dbb 0x13a50dc6b50876) (w 0x286c2214a1f825a 0x37c7644a1b94b2 0x272c4a38d291482 0x22dc6c0837515aa)) (q (w 0xe2c64086dd05fa 0x2d045558a510d72 0x11d41e086df1e16 0x2144d68a1b0d12) (w 0x294236ec96b14b2 0x11d43518aab1902 0x143d781fc9437 0x8c0f180ab03fb)))))) (q (q (q (q (q (w 0x390434e859105aa 0x27fc47185830b7a 0x22ac43282570106 0x22943ee83370672) (w 0x293423a85f50dca 0xdfc35f82e10dba 0x2144d68d811396 0x2c6450d8f0d12d6)) (q (w 0xdfc35f86e5114a 0x11dc23d8d811396 0x1b7452684750bea 0x25ac52c8085135a) (w 0x110c7808ec88107 0x11dc23d85b9042a 0x296404283c10b76 0x38dc52440ab92d6))) (q (q (w 0x3bbc5fd8a610e3a 0x17d40558a510b7a 0x29644b586dd149a 0x11d4041898d0562) (w 0x37c7968a408107 0x1b7452685f51d92 0x1c74524844308ea 0xf0404186b914c2)) (q (w 0x16f452c896b010a 0x20e23a86dd149a 0x20e04180ab14a1 0x2b9a042c5f50c91) (w 0x2c4c40b82e7015a 0x239c1be8395135a 0x2ecc4e586f90dbe 0x2ae2dd808313ce)))) (q (q (q (w 0x2ac6408d39116d 0x1a243b640ab8886 0x11d432884450876 0x2ac04189e70dbe) (w 0x1c7c5288a610d72 0x20c4f384751e16 0xf6450f823a8157 0x1ad403d82fd0602)) (q (w 0x10ee04189e70b76 0x294414e83951c1d 0xb9c2d88235135a 0x1c7c530843b044e) (w 0x293423a847708f6 0x279c5d989cb0156 0x174a113c5bb0106 0x1afc2fa81dd072a))) (q (q (w 0x10ec5d989ca8877 0x2aac3538a51135a 0x2ac52682270d46 0x2ae04189e708ea) (w 0x3032113c5f51719 0x10ee24385c30a62 0x2b942cf806304ed 0x179c2fe898d0596)) (q (w 0x28ac1138a4d0876 0x16ec23a807b09f2 0x2ac1a4808313ce 0x2be452086b90c52) (w 0x1a9435a847708f2 0x18c7908a4480c7 0x2982031c4750c52 0x1ee04189e70e3e))))) (q (q (q (q (w 0x1ec03187371491 0x3782031c08313ce 0x18c52c407b89e6 0x20e27e8de080c7) (w 0x33ca055c1cb118d 0xbbc5e44227891a 0x103c6bd42778d66 0x11163d88cb08887)) (q (w 0x29722ddc3791ded 0x31ca2e9c0631dfa 0xaec15385e90bee 0x18a61f784b28bd3) (w 0x1b76031872b14b9 0x2914352847b1e19 0x1b74764476d88ee 0x251c1bc86128f5f))) (q (q (w 0x200c4c682b102ee 0x170c3d7866705ce 0x279c515876d0c66 0x29042e984750dba) (w 0x248423b847915f2 0x297452287291492 0x2df432d417780c6 0x2f6c0bb4479912a)) (q (w 0x11d20bbca450d4a 0x5de0bb85d31e42 0x3c3a23ac6a31675 0x5de23b847b02ee) (w 0x2924031872914b9 0xc72031ca5902ee 0x1fe4410417785de 0x15f4229857e88ef)))) (q (q (q (w 0x2a2427a8a7c88a7 0x172c654447b954a 0x172c2c945d38bf2 0x174e33885d28c27) (w 0xbbc36ecddf0639 0x17d46b3476d8436 0x2b0c2c847af8b92 0x26f434f8a7c8ff3)) (q (w 0x21e0318086918f 0x30aa1d3c063074d 0x18c0c748e380c6 0xb1603182c4831f) (w 0xef2473c0631735 0x18c1d643bd80c6 0x3e031800e875b 0x32161c0630585))) (q (q (w 0x18c683400d80c6 0x204603188109243 0x25020cec0630339 0x18c163494180c6) (w 0x251e0318ee2858f 0x3be24b5c0631701 0x17940f6406380c6 0x41e08384e28bcb)) (q (w 0x25ba08cc1190855 0x29e2271c9750d36 0x1a7c517498d8d36 0x1a6c4f849ad9352) (w 0x5045a449cb93d6 0x29c43898a6e93cf 0x1c4c38e8a8893ff 0x286c5f18aa89437)))))))) (q (q (q (q (q (q (q (w 0x287e34d8a7e9437 0x28ae0ff837d062d 0x1c7c5454a4181ca 0x287c54e4a458e6e) (w 0x29265228ed6943f 0x29360188033062d 0x138e50f80b109c5 0x2946018803509d1)) (q (w 0x281a52cc2f117b9 0xbbc2874a5d843e 0x101c311859e8a1f 0x3400783e694c3) (w 0x373a572c407089a 0x30825bec6911af2 0x12a43484b8185e6 0x86c5c085b6971b))) (q (q (w 0x29ec34d8a989737 0x2f7610d8ec69793 0x296652c8aed1101 0x2bb649986951255) (w 0x287c34a869714ed 0x2f8e69b8c44943f 0x30364fc869713d5 0x2552610cad51889)) (q (w 0x148c29c84cb01ba 0x33ce3ee8b8e9857 0x244a683c15b0671 0x26c269cc9330d32) (w 0x229e45386990d2e 0x35e64fc86991345 0x35ee34a8699136d 0x19cc5584c299852)))) (q (q (q (w 0x35c66b886e49563 0x373e6a083bd11cd 0x377e04383bd18a1 0x38226f0c21f0b6d) (w 0x1c745424e098cde 0x1340434e0f8e36 0x38de098813701fa 0x3b06554869714f9)) (q (w 0x3b2655486951535 0x3b8e551869714f1 0x3bbe55486991379 0x7160e881c5010d) (w 0x2e4a163c21b058d 0x1b540074b9381f6 0xdc0974ef98da6 0x32fe65f8aa69dfb))) (q (q (w 0x3c06426869710ed 0x27ac783c32912dd 0x3c3606c8ce29e17 0x3c3e4ac86971295) (w 0x3c6e51e8697145d 0x298a52ec00b14b9 0xa4a790ca710d2e 0x3ca610d8f2385ce)) (q (w 0x223a0c0c1810ba9 0x20ac6fa45d5819e 0x125445b88bd1582 0x25bc0c3896c9beb) (w 0x1ac476e85b69e5b 0x37d43a54f2f8436 0x21dc35b85330aba 0x87c1be8ce310be))))) (q (q (q (q (w 0x3440938bc11626 0x13e435882e71a82 0x324c5818ba09e63 0x1ae42584b038aba) (w 0x2d12799ca7d14ea 0x200c5374f359e62 0x198c2fc85f5131e 0x6dc5da8857103e)) (q (w 0x157477082b7090e 0x25b45358a671292 0x13e41738f3514c6 0x3cd676e84ff1662) (w 0xd2473e8c451475 0x2f442982ff15aa 0x14cc15b8db50afa 0x28dc2ae8495036e))) (q (q (w 0x28bc51689671286 0x13fc27c82e71e6a 0xfcc6ee8be09e6b 0x2a8c24a81b70a66) (w 0x28f45388959152a 0x2cc427c8f3514fe 0x225a79acedd09fe 0x1ac406881271c26)) (q (w 0x3cd67898f35168a 0x14cc1f984871c0d 0x27bc4f9855d092a 0x27b44f489e3127a) (w 0x2cc479a89f913d6 0x3c4c27f8edd09f2 0x386e35c8e1a9e6b 0x3cde2d886650b39)))) (q (q (q (w 0x3cc44214f398d62 0x37742be4f3181a2 0x2a4c0db853307e6 0x12540c389571476) (w 0x3ccc5174f3b8aba 0x23b45218a0912de 0x3cc417f83491e76 0x193a798c4f905ce)) (q (w 0x1574799c1b70d72 0x298c4a48a6f1e77 0x13fc27c8f391e62 0x1ac476e8de10e4e) (w 0x3584336899e9e63 0x1afc41980a11586 0xfcc25884b30cee 0xd6c79c8a950b9a))) (q (q (w 0x256455484950a66 0x25f453f8a3d14e2 0x3cc44848a2514be 0x1c9c27f8edd09f2) (w 0x166c33285b09e63 0x12cc1f683f31502 0xd6c37388ab0076 0x2a2424a86b90a7a)) (q (w 0x29cc5188a65129a 0x13e43588f311516 0x3cc639384ff1dba 0xdf418281271625) (w 0x61c6fa87030692 0x27dc2ae85330d72 0x27b44f489e3127a 0x1c9c79889f913d6)))))) (q (q (q (q (q (w 0x13e427f8f131e6a 0x3cd61a483049e63 0x3444404f3981b6 0x87c79fc3011e7b) (w 0x12bc28180ff1782 0x32aa7a0c2e70d62 0x266c4ec82a916b6 0xd2470c837706d2)) (q (w 0x2d6c7628aa496b7 0xbfc53d83490aba 0x3d0453684f301be 0x6dc553897905ce) (w 0x2a1c4fa8f1312aa 0x2d7c5e04ec59e62 0x2d7e3588ec50436 0x384a762c1ab0af9))) (q (q (w 0x2c646554e138d62 0x29f465589da9e63 0x252c655893a9e83 0x31f62378c7c9e87) (w 0x230a7a2c55d1bb1 0x157453e48c3836a 0x3d1e38087050d72 0xc127a4cf2d12f5)) (q (w 0x3446714f4b86ce 0x1b461b486d1060a 0x16ca327c1b70c9d 0x103c4a1429b8536) (w 0x24c0e045b392a2 0x220c2be857b02fe 0xa461488cfe9e9b 0x33fe53d84ff14c5)))) (q (q (q (w 0x3d3e4aa84ff1291 0x2b1a7a8c47d0af5 0x1e7c42c8e8f169e 0x1fb43f787f51632) (w 0x2f44cd82a907a2 0x89418081df18ba 0x276414b837d0d8a 0x28e457d8bc10636)) (q (w 0x29ec64786b301fe 0x240450e8a5705ce 0x16ec4aa81b71532 0x3d4c5ad82fc9ea7) (w 0x16ec4aa81b70a66 0x33527a9c2e716be 0xc042b08639017a 0x3a3c6188701169e))) (q (q (w 0x22bc58c803b10b2 0xdf462288a51156 0x28e458a831b0692 0x1ae429886b301fe) (w 0x240454c8aa514f6 0x3d4c1738b5f14ae 0xd6c79c89549eab 0x3d545528f57830e)) (q (w 0x13cc5364f539ea6 0x2d6c1824f5594f6 0x29b47a780df036e 0x3d527acc5bb1eaa) (w 0x14d46224f559ea6 0x10c61981ab1692 0x2b54407882b07a2 0x22fc45b88bd0fee))))) (q (q (q (q (w 0x3d6e1c28cab0552 0xd9c1ba89d91336 0xd244808a1d14ae 0x3d7e0db8bac9ebb) (w 0x18ec1a48f5d1e9e 0x186c20783050c72 0x1ae451c80df0b8e 0x157454c8aa514da)) (q (w 0x2d7c7a98f591eaa 0x160431c8c869ea7 0x2c6442c8e8f0e02 0xaa41e887ed0fea) (w 0x36f458a83771322 0x28bc4a581b70a66 0x323c4768a0914ee 0xe1436285bb09f2))) (q (q (w 0x38ba7aacafb13b2 0x3d142d98e2f836e 0x157465588bd1056 0x276436283851eaa) (w 0x16a27aac5bb15f6 0x162431c8f47179e 0x6dc5708581190e 0x21647478f131296)) (q (w 0x22944578acb1632 0x14c42e38349188a 0x29dc5178b150d72 0xb9c53e88ed1412) (w 0x2f3e7aa86a709f2 0x28ec415840f1e89 0x32ac0c388bd1536 0x185c77b89d90692)))) (q (q (q (w 0x2dcc7a24f4785ce 0x255c20781b70a66 0x323c0c38a9b1476 0x3d545e7855d1e8e) (w 0x6dc1548e7c96e7 0x16ec1bb8949131e 0x27647ad898e979f 0x28fc17386171aa2)) (q (w 0x252230bca0511d2 0x29bc35c86171ebe 0x103c31c863b179e 0x15741a485c70c36) (w 0x33fc58a8a2d14d2 0x3d4c27c84ff16e6 0x323c7a4461796be 0x22e465589d915f6))) (q (q (w 0x125420784d51602 0x25bc4b3896d0aba 0x25d44bc84f909fe 0x299230bcb5f0c2e) (w 0x185c5434b73959e 0x12dc6688a80979f 0x2f40938bc103fe 0x171c27f8a65168a)) (q (w 0x2a0c27c8a731462 0x25c45e786a716be 0x36b44a64f478c2e 0x1ae45a280bd01b6) (w 0x2c547a383491512 0x13e427f8a7314ca 0x3d3230bc617179e 0x14c40c3857d02c2))))))) (q (q (q (q (q (q (w 0x214445c8e5d0d72 0x20ec41c8b011582 0x1254207826f09aa 0x278c4f4855d02c3) (w 0x27d427c84ff13d6 0x279446c89ed13e2 0x185e5af810d0c2e 0xaa41e84bcf954e)) (q (w 0x31741be87f7133e 0x12d46718b13106e 0x2d1405e80d1024e 0x12544be890b05ce) (w 0x29c45e384f914fe 0x2bec4ec834d09fe 0x16ec4ac89f90d4e 0x16ec4ac81b70a66))) (q (q (w 0x3d1e27f8a7113f2 0x19dc41681ff1b31 0x49c6268c0b1782 0x2aa42988b45017a) (w 0x171c2078f47191e 0x29fc51e8a71092a 0x2f3c27c86a709fe 0x185c545897d153a)) (q (w 0x18e4639461796be 0x61a5e7c7011d1e 0x7240974d9986b6 0x28ac2d641c9809a) (w 0x135433c867d0e06 0x140a515c8391596 0xf0c0c34f47959e 0x2b246da4f499862)))) (q (q (q (w 0x34443b4f5392ae 0x3cfa7aac30516a2 0x3d1c17386b316b2 0x61c5524f4785ce) (w 0x2a9279cc5bb1e72 0x3d1c30b4f599c32 0x3d1c0938b449e8f 0x28ae58c8a2a9e8f)) (q (w 0x2a3a7adc0d1112d 0x9bc0084f5d8cb2 0x22f44158f449ebf 0x21da7b0ccab081e) (w 0x2d14068812716b2 0x38ba7b1c6a709f2 0x226c671885f0d6e 0x49c5898b5906fa))) (q (q (w 0x350427f80d101b6 0x15745a286a705ce 0x278c0b089e89c5f 0x38bc4f288d913e2) (w 0x2d7c0868f630aba 0x5867a384ff0c2e 0x11fc7478c491999 0x198433b85890916)) (q (w 0x2a142e186330b4e 0x22e411d829d1022 0x20fc580881d103e 0x39407d81291872) (w 0x299447988f1141a 0x29cc518840f09fe 0x3d6c5a248f389f2 0x2a0c4f688f316b2))))) (q (q (q (q (w 0x2d7c7a386a702c2 0xb3404341618c2e 0x2132479c2330582 0x2d14068812716b2) (w 0x185c0b08f470d4e 0x1a3c5c08bde82c3 0x2d7e2ac8cee8c2f 0x4cc0988099031d)) (q (w 0x2d6a04cc6b301fe 0xbfc4aa8a7b036e 0x25e417385bb0132 0x3d5c53d4b5b82c2) (w 0xbbc04c8a6d154a 0x2640c38a7a9703 0x276455282e7069e 0x5845ad8b8114da))) (q (q (w 0x3fc20c819c96b7 0x25525c0c5a50d66 0x157424a80db1b6a 0x5845368b8114f6) (w 0x28e25adcb5b017a 0x17046b04b81881e 0x2b445ad4cef8b06 0x114c5568b4896b7)) (q (w 0x2a1c5ad89f488a7 0x38be1b2899c96b7 0x25b479685311e2d 0x3c5e35c896f0aba) (w 0x29ea256c5210959 0xb9c06d8f390132 0x2647098f3c9e73 0x2a927a3c2e701fe)))) (q (q (q (w 0xc6c57d837d1dd6 0x135c65580e513b2 0x15f442888391632 0x25540db8533092a) (w 0xb9c3588a6d1e72 0x2b3c7a38a7b0aba 0x2d6c0b08a9905ce 0x384c06883e896b7)) (q (w 0x1ac407f8099033a 0x2d6c4fa4f5785ce 0x9bc4cc4b5b950e 0x6727adc9911312) (w 0x1b1465c419d81fe 0x254c13789429973 0x103c66f4f6392a2 0x3c545154cdf8f92))) (q (q (w 0x3c564528a2b9072 0x16ce4a485b31e89 0x2d6c7a2c1611731 0x3d967ad899696b7) (w 0x28e45368f6113b1 0x29340bb83be9ec3 0xc4019807d00fe 0x307606e8c1c82ef)) (q (w 0x21dc4218f5f10e5 0x3d9e0ff88f29ebf 0x2044072823919bd 0x2fa211cc9c90266) (w 0x204416d80fb031e 0x34407b813285b7 0xb9c16d823a8267 0xa4c19f81ec85b7)))))) (q (q (q (q (q (w 0x3d7c4e4c213102e 0x2a7a5f4c2e705fa 0xb6c5f44cdf84de 0x10640ce81770266) (w 0x4ce543816116b6 0x29b216dc6b314f5 0x28ac05e882d17a6 0x8e62ae840f0472)) (q (w 0x1f406d81db0269 0x8e4180803100ea 0x28e20edc2e71472 0x2a6454881db0b7e) (w 0x250a0edc2db12ca 0xc0405e80db1b6a 0xb9c66f8a2d092a 0x76c53d8a990aba))) (q (q (w 0x2d6c0998a870d66 0x2f46da413382c2 0x3ce44aa8301092a 0x76e2ae82e714da) (w 0x8e67ab8417113d 0x4ca16dc0bd17a5 0x2d6c0b08acf0472 0x494180413385ce)) (q (w 0x8e6173887716b2 0x3d84440821300c5 0xbc17382391532 0x10640ce8a87009a) (w 0x6760b08b5b0266 0x34407b818f0261 0x1341738161033a 0x29ea0cecb5b0266)))) (q (q (q (w 0x6743598a8703b6 0xa6c043419d82c2 0x1ac410d88e71d86 0xbc0268acf033a) (w 0x27d41738b5b0266 0x28f2099c1611732 0x2a9a0b0c4d9081e 0x2682099cf450266)) (q (w 0x2ea0cec38b070a 0x5360a68d890d16 0x83a0edc3ff0b29 0x19dc3fc420f8f62) (w 0x37d477542399066 0x2c4214dc55d0a62 0x24c0e147f985d2 0x1d443c080cc91cf))) (q (q (w 0x1e061bc8304819b 0x18524d0c0db1e95 0xc8c4dd4b1185d2 0x25e45f4c9f516b7) (w 0x2cc279cc13319bf 0x3a546c94f458e4e 0x16ec4bd4f4b8692 0x14c46fa8f489ebf)) (q (w 0x26a42ae8781137a 0xc8c06d89af1362 0x3d2478b8f5e9e93 0x3c5e0998f3909f2) (w 0x38f46fa88511e99 0x1e044fb86b90a62 0x27ac4f1855d01b6 0x279446c89a313d2))))) (q (q (q (q (w 0x43479c84f91e2e 0x12ca71ec1550266 0x259454046e18dc2 0x25c419189ec9e2f) (w 0x38f60998e3d1366 0x3ce23c0c0dd0f01 0x2fa271ece3d09fe 0xb6c4da4f498266)) (q (w 0xda4174896505fe 0x2c645608cab0142 0x157458f885110a6 0x26bc49c89b11352) (w 0xa6a16dc4f90646 0x255c4a589430716 0x26c27a6c9391e9e 0xc8c4d789bd1b32))) (q (q (w 0x3d2427c82db1e9a 0x2c4216dce3d0266 0x1b146da80a1017a 0xa6c6de897b1ebf) (w 0x25bc4b3855d092a 0x14cc0db897909f2 0x25744b689350716 0xb6e71e813305b6)) (q (w 0x3c244fb82fb030d 0xe544e08f6185d2 0x324c78489c09ed3 0x14cc14d8df513ee) (w 0x27ac4f18f690aba 0x27a449e8f4909f2 0x4cc16d89a312c2 0xc8c4d942db9c7a)))) (q (q (q (w 0x38f64f689710266 0xba436842db85b6 0xb6c27f8be88da3 0xb6c27f89790266) (w 0x118e344846285b7 0x27620edc1f903b5 0x12c451c4f498d8a 0x182c3a14f6b94ae)) (q (w 0x34443d460b8dee 0x3db62ae8b1e8e87 0x3dbe25480f909cd 0xd241a7866b0141) (w 0x30c445b8ad5188a 0x19ae2dd89bd0a62 0x4cc33589a10339 0x22dc1e68d3c8cd7))) (q (q (w 0xf3635c8c311b7a 0x1ae41e683c31ce1 0x157459089b0879b 0xb6c33581331a7b) (w 0x3ce409989af1272 0x84606d82108cd7 0x39c679c82db1641 0x1b42335c3230cd5)) (q (w 0x2844bf86a518ba 0x3db41a683571362 0x22f43fb885907a2 0xadc3198705117e) (w 0x26e2368c8d3036e 0x1b463688f6d8e4e 0x1b463688c25136d 0x1b463688f090339))))))))) (q (q (q (q (q (q (q (q (w 0xb6c3688f331379 0x6540a846d18266 0x18bc56f858082a3 0x2c6442c870118ee) (w 0x23441e887ed0fea 0x1b42317c6c5134a 0xb6c09989af1a7a 0x19ae191866b1e72)) (q (w 0x36f42be86791bb9 0x19ac2dd89348da3 0x2ce46e587009a7b 0x37765908f2c9b97) (w 0x34f44bd89a11b26 0x19ac79c82db126a 0x36f433c8f5e9a7b 0xe2c796c533036e))) (q (q (w 0x2c844b74f3392da 0x3772799cf330aba 0x34f4799897b06b6 0xb6c099866b12ba) (w 0x1944772466b9e72 0x34f659089eb184a 0x39726eecb2113d5 0x1b7c33582db1a7a)) (q (w 0xa6c4f14d3d9e72 0x34f44fb8e7113d6 0x377269ec66b13d2 0x27a479c82db1ec2) (w 0x268c69e83951382 0x216a335c66b0266 0x211a69ec2ed05d6 0xd3c4c04ddd85d6)))) (q (q (q (w 0x37c5884981933a 0x1a2c251860a9ce3 0x152e1bc8c1d0a96 0x204c44284830eb1) (w 0x3852305cadf0c7a 0x19ac58dc0df1636 0x5441a24ee59e72 0x1a3c10841518682)) (q (w 0xddc1824211983a 0xf4415b8f6c983b 0x22fc0db834d0fee 0x6742dd8cab1272) (w 0xc8c4d88e710142 0x3ce433581331dca 0x3cce15886ca9dcb 0xf447998c1d12b5))) (q (q (w 0x84449a81b7069a 0x28465588bf0fee 0x37c58d8e7112de 0x4cc772895d0716) (w 0x84679c866b05b6 0x367258dc6a51675 0xc8c09980df11a6 0x1ad260ec66b05b6)) (q (w 0x1b9c29184cb0d0e 0x3bac45b8ad50d72 0x2c6c4b7897b0716 0x3ce416d89a11b26) (w 0x37c4ae821112f6 0x2c6e3358c1d0266 0x24d45908e1b12dd 0x25744bd838b1636))))) (q (q (q (q (w 0x4cc79c8211183a 0x157418f421185b6 0x171c20780b6863f 0x37c46d8d9c816f) (w 0x846335821105b6 0x2be4274819b1b61 0xb6e3528e150832 0x2da335c0df1649)) (q (w 0x22f445d882b103a 0x8461088e3c91b7 0xd6c6c989a11299 0x2d443a186149637) (w 0x26ea30ac36905d2 0x2f344bf47438266 0x307610a85b6979b 0x17e4158816518ad))) (q (q (w 0x1b24663862e82cb 0x6dc1e887ed1632 0x2f32317c34d0a66 0x1c9c4dc862f0562) (w 0x185473c80a1033a 0x4cc4d189af0e86 0x11cc23887048c2b 0x2f8459e83d08c5f)) (q (w 0xc123a1c2b10e0b 0xc0259ecb511e7a 0x36c60968bcd9a96 0x8fc71ec245190d) (w 0x1f7442c8b8f0b02 0x37541e887ed0fea 0x2a441f986d11b62 0x28e43a18a9f157e)))) (q (q (q (w 0x6dc4808a1d0716 0x16ec4aa83570a66 0x2cf41b489d905c2 0x1b4630a82111336) (w 0x1b4636883771679 0x36c65a88b6b10f1 0x226a368c6d113e9 0x39c65a88dd596d6)) (q (w 0x3b12368c6d114d9 0x321c51c4ec58ac2 0xf443fa88590b02 0x374e4808a1d1ba6) (w 0xabc2418c95012d 0x16c1fd80cb0002 0x1e1c04687490ef2 0x7fc70b80f30f06))) (q (q (w 0x8fc12082451ba6 0x1f746dd8b8f027a 0x240450e8a57021a 0x15742b0855905c2) (w 0x1b141c581b71b7a 0x2f456340018a66 0x352c440830103be 0x1fb41e882af0542)) (q (w 0x240450e8a570f3a 0x204bcb3d0692 0x29ec7b780970f96 0xe2c6de85550aba) (w 0x14cc0db8b3d0692 0xddc4ec899b0d8a 0x16ec59e895506d2 0x1b4430a82111206)))))) (q (q (q (q (q (w 0xbf2000ca6d13ea 0x157443b84f908c6 0x3bdc42f8f2d0aaa 0x45a88b6b07d2) (w 0x278204bc6150716 0x120e2e485f9090e 0x3d14393894f12a6 0x22ec415881f0b66)) (q (w 0x250c4a58f43117a 0x3b741bc836919ca 0x25c59085b389f2 0x3d8c4a546d18002) (w 0x309436883790f3b 0x25c00085b30e4e 0x1d0c3938a788b67 0xddc2ae8991145e))) (q (q (w 0x14cc1a484f91e5a 0x2aca368c38b036e 0x325615889e18bf2 0x29e453b82b108d5) (w 0xddc2ae80a11322 0x30945908f2d06d2 0x16cc0db86d10e4e 0xd2430a838b0002)) (q (w 0x16ce6d88097812e 0x14cc7b48df51925 0x15741b48ced1382 0x185427c89eb13c6) (w 0x1b462d980970002 0x1d5425d83fb0e9d 0x16040da815718e6 0x50456f853316ae)))) (q (q (q (w 0x904122813b027a 0x21645c78339047e 0x22dc45e87e51582 0xe541708c81117e) (w 0x18cc4e089830d8a 0x27c41b4837719da 0x1b4439389f3184a 0x277c46c85b30692)) (q (w 0x430a809713ca 0x114a1fdce71012f 0xce42d9c2450276 0xa843f28859171e) (w 0x39f445f88bd055e 0x6dc36282e11956 0xddc4a480a1131e 0x298c2ae837906d2))) (q (q (w 0x28fc50288e909f2 0x11aa368c3490716 0x25240508e61036e 0x29a41bc836906ee) (w 0x1b443938a6b184a 0xe2c00083fb0692 0x630a809713d2 0x34406d8b5110bd)) (q (w 0x26846c94097860a 0x26c430ac18707f7 0x2dac44746d1937a 0xd644c44dd396a2) (w 0x13e47aa81870536 0x36046c94e7d8716 0x374c73e8f55030e 0x1b4627c8f4d0da2))))) (q (q (q (q (w 0x1b446e98d991ea9 0x36fc25946d189f2 0x21ea6c9c8650076 0x4cc5a88d9996d6) (w 0x39f61f484629b7f 0x30fc5a880db05fe 0x229458c8c310aaa 0x374c29883fb188a)) (q (w 0x2dac42f43fb8d4a 0xe2c1fd4ee596a2 0x34421fdcee51b7e 0x344666a8cf90146) (w 0x4cc00086d107f5 0x18547aa43fb967a 0x46e98ee507f6 0x61c5908f5487f7))) (q (q (w 0x1b446e983fb06b6 0xfee0008b3d0266 0x36c230acd931155 0x439f43fb87f6) (w 0x61c59189b08da3 0x3d4a6c9c133137a 0x12542ae89a105d2 0x5143cd8c889b7f)) (q (w 0x14945c783390bb6 0x3b407787e50a66 0x2c0c50788bf1bea 0x2847a086c505c2) (w 0x296c510838b1b7e 0x29f424a855d1476 0x3442076cd931646 0x2e3c19c82850bb2)))) (q (q (q (w 0x3d341b380a105c2 0x3be1c587010692 0x18e453b89870b61 0xf442c0827f190e) (w 0x61c50488ed036e 0x22bc42c88b10fee 0x229458c87010c56 0x1ae41a48531188a)) (q (w 0x28c00d87488a4b 0x181c1f7845f0482 0x2e3c67c8c8719aa 0xce47478639179e) (w 0x26440508a7705c2 0x3bc1ba8367184a 0x1c045a785251296 0x1f7458c803b10b2))) (q (q (w 0x22b445785590ac2 0x28bc1e688a51156 0x31144768a091486 0x3b435c8531030e) (w 0x364c1c58b23082e 0xfec1a480010266 0x2c8c4f5401b8da2 0x1b4400d89f7030e)) (q (w 0x6e00083fb0692 0x39bc076c96514cd 0x386c4a48375131e 0x3bac45b8ad51ce2) (w 0x29bc5368b2314c6 0x4cc4d7838b0002 0x1e04000c01b13d2 0x6e00084af1e9e))))))) (q (q (q (q (q (q (w 0x4077c34915c5 0xa8409d8cae87f7 0xf446dd8b8f1186 0x14a43fb87e510b2) (w 0x36f445f88bd0a6e 0x276436282e11956 0x2cf41bb83691336 0x295c50e89011472)) (q (w 0x157400d81b707f6 0x13cc4dd838b19fe 0x6e00084af0266 0xbc56780f91b35) (w 0xfee06f81370262 0x3dba0c8c1910ae5 0x29441f3445f800e 0x117c567868905d6))) (q (q (w 0x132c2a083fb0322 0x64606f84a1099a 0xce415782a10b65 0x1f9442c83d1171e) (w 0x266c45f88bd0fee 0xddc36282e11956 0x2cf44ec855d036e 0x24042a58a7b12aa)) (q (w 0x6445888a57143a 0x3bc06f89bb0716 0x6e00081330036 0x37c567868f1639) (w 0x400d852589fe 0x2b3c1758e7c8037 0x5bc2a8851708be 0x132c1fd8461060a)))) (q (q (q (w 0x37c27984a1099a 0x794207820e82df 0xc5426d845d0502 0xb840c08de5171e) (w 0x20ac4ec899b03ba 0xdd43e987e515aa 0x22f429a85271342 0xf344aa88bf116e)) (q (w 0x28e42ae8e1b1dd6 0x295c50e8cff167a 0x2a9435c838b0452 0x60606f8f35095e) (w 0x3bac6158c21116d 0xe2c06f8a7b164a 0x3cd44dd8181154a 0x2d0459d418181be))) (q (q (w 0x37c0b7818103cb 0x410881330036 0x6062518dc28037 0x114c5a4815b1ea1) (w 0x4ec0a0823f048a 0x21646dd8b8f1186 0x324c45f88bd0fca 0x13cc4f589e30aba)) (q (w 0x1b1446c89df13ca 0x2d2423e89e282b7 0x2e3c2bd8141047e 0x21640d281b51b76) (w 0x22fc45e8dbd0fca 0x23644ef89e51926 0x22842e8855d0d8a 0x132c4f585230a8e))))) (q (q (q (q (w 0xb840ad81910302 0xddc4e08983072a 0x4cc4d18ced1622 0x36c41a480df164a) (w 0x27d20adc0010036 0xe5468e418189fe 0x229458c8eeb159e 0x6042658523188a)) (q (w 0x56c4fb816f13d6 0x37c5928db10692 0x4cc000801b1346 0x6e5b588968003) (w 0x5be1b4815b96a2 0xc020c0c001150d 0x225c0c8c2ed01a2 0x1a0c4378ecc834b))) (q (q (w 0x103c2df85830f5a 0x17e46598cbc841f 0x1a8c73982b10b92 0x1b7c1c5820f1506) (w 0x299424a86c505c2 0x264c6688a811462 0x5bc4e8815b06ee 0x60427c8edd14e6)) (q (w 0x44f681331366 0x1b1464a89928503 0x33444e883771502 0x28c42e1816f02b6) (w 0x1c9c5428c251506 0x26cc1c582810302 0x5be00089ed0266 0x18cc5658b190ed5)))) (q (q (q (w 0xbb417588968303 0x5bc1fdcacf0503 0x83c78b416f8002 0x26cc41c8c390616) (w 0x28c42078a65092a 0x39bc2ce8a808617 0x77429e85e71a16 0x56e0ad8b1b188a)) (q (w 0x2a0a229c53d1299 0x18ac76e830b1dfe 0x56c4528b190e02 0x26cc1c586b914ca) (w 0x30941858a8288bb 0x29cc0ad88a508ba 0x4cc5328a871646 0x5bc54486b913da))) (q (q (w 0x600083fb0002 0x56e5a88b6b1099 0x28f20b7c001154d 0xf443fa885917c2) (w 0xac40db853306fe 0x2a8c4ac899f13ba 0xd241bc837706d2 0x29c2185c15b0e4e)) (q (w 0x2aac18583fb9676 0x26fc4fc8a8b02de 0x25620b7c1330002 0xc2e1ad8f4b01b6) (w 0x27746c08bc5133d 0x1b9c37586bf0bce 0x2d2222ec30b0a62 0x114404a82790bb6)))))) (q (q (q (q (q (w 0x20c42af83371032 0xdfc35f82e10b02 0x27740db8ae1155a 0x24247818d8112b2) (w 0x11461858a5f144a 0xce412080a30199 0xdfc35f82e1066e 0x4340aa89a113ba)) (q (w 0x3361858a251212 0x267c066826d06f5 0x12cc05e802108a2 0x2c8c53f84951816) (w 0x1f7401d885902b6 0x117445288ab115e 0x14c44fc8133137e 0x5bc5548a711516))) (q (q (w 0x2aac59d8001154e 0x1c0a000c001154e 0x2ce2010c6c30ab2 0x12042c040cd8ac2) (w 0xfe425d41338a5e 0x11466f2898a82df 0x33638080cd0e05 0x187222ecb9b1d25)) (q (w 0x28222fc37916a2 0xe1448984cd95f6 0x117c18245298716 0x1c9c496445f86f2) (w 0x160448e84870a6f 0xaa41e887f510b2 0x243448881b70a66 0x33ac1a4837906ee)))) (q (q (q (w 0x14a449383231226 0x14cc3a189108a83 0x24741a48377036e 0x117c182892d121a) (w 0x249c2a0890f089e 0xc8c63645418a52 0x14cc2d145478002 0x2b0448e8bd91252)) (q (w 0xaa437a83d10fde 0x24344888d6f036e 0xde41bb836903b2 0x249c36f85470692) (w 0x24bc2a080bd0a52 0x168449445298002 0x2b0425d8bd907da 0x6dc2998be110a6))) (q (q (w 0x117c496890d123a 0x2f4294890f089e 0x4493892f0a82 0xf7c2cb8a108a53) (w 0xc94662454187ca 0xb9c40145478a52 0x165e17483408a97 0x36f44298ac11811)) (q (w 0x422d1c5611d8a 0x7c4ae45b381aa 0x93e243824e8bb7 0x3343b280290241) (w 0x4cc02c805707be 0x216463b816b0976 0x2c643cf8ac10f1a 0x1fb43f787f10fea))))) (q (q (q (q (w 0x168c158874307a2 0xd3436281bd0a66 0xca458a85da819b 0x151e2948547064a) (w 0x199c2d1c21b0831 0x29ec5a280e316c6 0x1b146de85550aba 0x26ec70c89d912f2)) (q (w 0x255429983250652 0xde429481bd0002 0x22ca341c54706d2 0x104c4a989510562) (w 0xca46f189350e4e 0xde41a481bd19ca 0xda405083850d8a 0x2f845aa8c808d87))) (q (q (w 0x104c4cc8989132e 0xea64c8895b0752 0x106433380e31689 0x1b2c227841314f2) (w 0xca42ed83a9019a 0x11c42ac855d064a 0x31c2998dbd0aaa 0x28436283850d86)) (q (w 0xde41bb83690d06 0x14a400081bd0a8e 0x2e421d4ca87019b 0xca44b8454796a2) (w 0x25341bc85468d07 0x13344d94547819a 0x282361c38b070a 0x1fb458c8c911e12)))) (q (q (q (w 0x2a0c158835707a2 0x200c2098a851326 0xca417389710e4e 0x151c0d786c31d66) (w 0x33629480cd0752 0xfcc1d4c6150dc5 0x151e1b58c5e8a53 0x1cfa30ac81714b1)) (q (w 0xd9c58a46d1819a 0x1cfe2278a368deb 0x113c4a9476b92ce 0x31c17f8367126a) (w 0x1dac08e8121017a 0x1e0432887408f03 0x1d8c01d88590b02 0x39445888ab115e))) (q (q (w 0xf0c18d89d90dce 0x1ae437c837d070a 0x1a9c17381bd0a62 0xf0419283290bb6) (w 0xa601480f48f03 0x4740148ac90241 0x9fc04a86570ed6 0x1c041e88c6b0b02)) (q (w 0x1fdc3b1803b10b2 0x22c445588af1632 0x1e0417d86e7114a 0xf3417384710ac2) (w 0xca40de81110bb6 0x1b440668001064a 0x1ae437c83c1095e 0x259449440298a62)))))))) (q (q (q (q (q (q (w 0x246446084af0962 0x1ae461d891d123e 0x476227874081eb 0x401480f5121e) (w 0xf0425786d1019a 0x4744bd40298df2 0xa449883c10652 0x425780cd0da2)) (q (w 0x2552014c6f90782 0x2552066c99b0a8e 0x113c4bd40f598be 0x276208ec9310652) (w 0x255a1e6caa51e12 0x2d545da454797ae 0x1b4611e8cf28caf 0xa40008329124d))) (q (q (w 0x7a3c0c6f90782 0x25c40008927162a 0x1be41e080290f02 0x1d023c6c029150e) (w 0x1d023d6c99306ee 0x39fa3e9c6f90dbe 0x28464284130d8a 0x2a24361836906f2)) (q (w 0x2a143d682b10fa6 0xf047598a87089e 0x25c41a489270df2 0x1be400087810f1a) (w 0x25fa014c0290782 0xe2c58a819d1b02 0x24541b289108d87 0x12545648c4c8f03)))) (q (q (q (w 0x24dc29e82771322 0xf0c1be836506ce 0xe144ec82e70d72 0x6741b2897e84ef) (w 0xe14361878104ee 0x3c244de42778716 0x1e361c586c3833a 0x276a3d6c3691c5d)) (q (w 0x1e3458a87ad1b66 0x245213bc38504ee 0x51a3c6c38516ca 0x12d4289c5130932) (w 0x59c02b877516da 0xe3c1c6838502d6 0x247c46083c30792 0x22c43d382e91592))) (q (q (w 0x14f437388ab0076 0x9dc3c68367121a 0xf0c35c8385122a 0x1f4e3588bea8f1b) (w 0x1fc653c8a2314ed 0x1e3440cccfb0051 0x206c2c48af690df 0x1d3c24c813f0152)) (q (w 0x15c54c8cb10eb2 0x77c779805900b6 0x2f479e816b02ce 0xb9c1c7838d06fa) (w 0x1e9c52b8901143a 0x1ae429e86e71162 0x230e2e68a389167 0xf244aa88b30601))))) (q (q (q (q (w 0xd9c43782e70786 0xf04788878d04ee 0x1e3436f827704ae 0x1704654486f85ce) (w 0xd9c49a45c18b06 0x21bc58a48b392be 0x15a42eb8af690df 0x126409f80a91692)) (q (w 0x32c43ac874f109e 0x30f402c805b00ae 0x1e9c01d816b02ce 0x229445888ab1632) (w 0x21ec29e81df0dce 0x2f406d80d11272 0xe3c1c680290aea 0x26944d588d10d72))) (q (q (w 0xf0c1e483010716 0x1e34437819d05d2 0x3c2449840a984ee 0x17e4651413f922a) (w 0x36942d7419d83ee 0xbf213bc40f1872 0xa409f8cfb1eb2 0x1b0c17380a9070a)) (q (w 0x35ca054c38b0152 0xe3e2fe838d8c66 0x175e31985bd1d09 0x9da25bc5bf096d) (w 0x2d2213bc6330b86 0x169c22a848b0b12 0x170c60c86610cba 0x2442361c40f0c66)))) (q (q (q (w 0x17145118d7f0bfa 0x301c486478d9876 0x17f456a8d291222 0x1e346b988b7122a) (w 0xadc64085c50c66 0x2a40148733125a 0x1e3661d86b905ce 0x18a624a86291891)) (q (w 0x105c5c48b311251 0x246446086f9124a 0x21be496891d123e 0xadc43784f51849) (w 0x1e344958733125a 0x1e3605480291876 0x1e3449887290051 0x14ac373478d921e))) (q (q (w 0x17ac56a808d10df 0x320451188b70bf6 0x227a43dc6b90b86 0x21ea4afcb991c7e) (w 0x21ee48f89191876 0x21ec4bfc7291261 0x24743ea895f1256 0x8a4227832b125a)) (q (w 0xc1c05480290f1a 0x2d45cd8a068f1b 0x2e6427a8e3f0b72 0x8d23eac21b0d4e) (w 0x225243dcec31022 0x1e3449746e18dc2 0x261e24a8f2a8f1b 0xf861f083e50b4d)))))) (q (q (q (q (q (w 0x261c2b384270d85 0x1e32213c2b7081e 0xf2c55945679032 0x2bc21e5c6b91446) (w 0xd6408446c386b6 0x253c78189948213 0x16f42fa83ca9033 0x274627b8c4a9317)) (q (w 0x283e4aa8f031335 0x14f431481b30569 0x2b4c4aa42b586b6 0x274453d82b50c53) (w 0x18e450e890112f2 0x30c43808e8f0aaa 0x22ac58c87f70076 0xb9c01488a51162))) (q (q (w 0x2a43c685670d72 0x18a215ac5a50832 0x1ae415a86c305ce 0x159c51c878d0ace) (w 0x18a62e38978856b 0x274421c856314f5 0x22542aa86390c02 0x2c644328c310e02)) (q (w 0x106435c88a51156 0x274652b8a1d0b4a 0x27443618e6f141d 0xa4548832b0fb6) (w 0x159c3c683070152 0x259415a82290d72 0xad62b38a39095e 0xddc62e8f3d05fd)))) (q (q (q (w 0x103c11787c88fb7 0x2762117c4f714f6 0x29ec7848c4b1972 0x2c64407822f196e) (w 0x165443088691596 0x2a442c183f303ee 0x18a42d284190052 0xb9c3ed899b12f2)) (q (w 0x6044438afc845f 0x13dc53d89d1881e 0x2742508c6330552 0x37aa4e8c6330552) (w 0x312c5e0831b0ade 0x29ec35980ff1e12 0x1be41e08a1113a2 0x18a42d284190052))) (q (q (w 0xb9c3ed899b12f2 0x15bc55f8a9e8adf 0x1e340548aa5045e 0x3a3a117c2b50ace) (w 0x77c416820d1632 0x2f479e8bd3096e 0x3cf22b7ca910602 0x1acc07f809916b2)) (q (w 0x15ba314c2e709ee 0x1b143148a7b12ca 0x2cf43d9836913b2 0x12bc552832b0fb2) (w 0xb9c3c683070052 0x8bc11482b50ace 0x6cc15783d0845f 0x2fdc4e941b386ae))))) (q (q (w 0x8bc51c42b590b6 0xd6c6d6422f8ace 0x17d46b58ede8657 0x34dc361456787e6) (w 0x254c1f9856f8a7a 0xcac4aa4629951e 0x3d1a3d9c0bd01b6 0xcac4a849d189ee)) (w 0x2d144e9c0bd01b6 0xa42808c250d72 0x1423 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(2,14942159955973048942596),(6,128657491853459),(7,128657491853475),(8,131952268165232),(9,1126004372998037658),(10,94905178138069340432818202),(11,14295646365),(13,1008909681496891488),(15,1121501872546717721),(16,14093884494344469831742),(18,127241951433774327643832325),(20,1008876143438897217),(29,3449173),(30,3121493),(33,99135754568056224639950865),(35,9740061028098951421956),(36,9740205143287027277828),(37,9740205152083120300036),(39,10201727113),(40,972869888757645460),(41,11275534473),(46,1582216129874555527191914881269764),(49,609123023362784143795528269958),(52,14056927944257059758112),(57,13540261456164526620678),(61,118211795427462),(65,123709353566342),(66,309519165776233378077517357116),(67,95668115996806),(70,14499618272979467206722),(71,16711876807),(75,12617719836),(76,7969961814379671527572),(77,11342758033),(79,66498742336053757865033852),(80,16711630906),(84,4686004466211862601752),(85,58337681405925716353327257),(88,140204444033176),(89,7010587004609114628248),(90,8855513642697401614483),(91,7261949424761281343178090410745894),(102,1116995521924661276),(118,14227898452),(119,14295441469),(120,2576175538829575279716924261998652),(121,10256777031044749778962),(122,136350314700828),(131,4990007617582793537179848369430674),(132,14020097521898995851309),(133,963870386419851410),(135,7140255034235639892578951104208921),(136,4686035998007800537113),(140,812112846981141677038440226837),(142,9298280541958181978177),(149,10805747849),(153,12987016787981436035104),(159,83571205685272),(166,470474041341850402655652970643),(167,8154447272264659714182),(168,619035913036677177452637946002),(173,139650594447486),(174,12986944728736519659541),(176,846827758309856624945119510550),(177,14020088513050473627693),(178,279804977834492407918379769892),(183,12544240884268099280916),(187,1144049558168723591),(189,1585320401322631191),(191,14093884496544901898271),(192,1022576860198437436877838008382),(195,4686035998007800537148),(196,13134563722822712401961),(199,9076622340864248823952),(200,1253523),(206,314470925970277396720327696425),(208,703177749821822150881258446868),(210,123156175200352),(217,11806208975237772714001),(224,1582186419313723367543556622385158),(225,1947304454500553425822304321011718),(226,869290396399902854),(228,6235706646178032681105),(234,9187491964736656031880),(236,1008911880453062808),(237,107598235323386772274356229),(238,1711437685778645052),(242,136903493099668),(243,124825206662251983023669283),(248,1393944954803470532306562123364968728857985028),(254,163421384845592134983488684036),(261,108203030288100962167349295),(262,10846928735012546469922),(263,2474746156628341630704283885690930),(264,76775054551657472173531254),(273,9187518989085145628834),(274,1035923583082487970),(275,12987016787981905403921),(279,55313042251845393552252952),(284,12581233460404688822340),(295,34155881083312061513179161),(296,128654404575399),(298,128655344099495),(310,1532052),(311,4685981958111478079561),(312,6936818041613744103564),(315,2576158207668988318838537184395286),(320,15033852000),(325,1053944579265757355),(326,15385147560759206051860),(327,11953940565911115702281),(328,126455314186407),(329,628947895979266973795418947747),(333,314474553264218045379856900158),(341,742796666782169733297973993489),(346,1139536059849015354),(350,1582186420220897410657437207363590),(351,2271823009066154195719340926566406),(353,869292046472691846),(354,1085464828586475654),(355,609136321915757308587025834118),(362,15237560108916392214578),(363,2048768509300306193827614299308036),(365,5152348602988588149141432323162260),(366,8855301942178095636646),(381,1458237),(389,9371635109465061597245),(395,104465886920854),(399,106390158108042179981795401),(400,855784546460819582),(405,37783433260371048027889684),(437,102815948365981),(454,314474553079800153585719148592),(455,314474553079782138634568073261),(457,119686534117683002794442758),(461,1108018015256764582),(462,132504104542374),(463,1582186424452580546205703156662278),(465,2555776747748960717202868393869318),(467,869299743993495686),(468,309521886043794948981476851748),(470,869299743725060230),(473,1107988324952694953),(477,1148518522240229545),(478,1148522920622030982),(485,314474553079800153585719189566),(486,16644014138),(487,2535581007550171788193750915227708),(496,13208400242012188368963),(499,108312768168070),(500,13355991186),(501,116009349562502),(506,136904701567129),(507,2150185509078721673959301611405318),(509,9372067521001866379348),(512,11953868503918762827780),(513,11953940561512800755716),(514,11953940565911115702276),(516,14228750533),(517,1026939476592181396),(520,179226167279687),(521,136904701305001),(522,3763523139640452431888),(523,1753287),(524,1884359),(525,1711436584052031547),(526,58492968690803916469930165103328043077),(527,2576168112700828887851586105622566),(530,1589839396126556220),(531,151404398989470047064232435801516282340666207704001367905000562694),(540,14942340130748496445506),(541,314474553079800153035560886345),(542,112710814679174),(545,99136086636484344456749124),(546,89162965020890133151481862),(547,120407396073606),(548,129203489095814),(550,128657491853447),(551,136905372278936),(552,34712057805698466077407168145950454178217357197318),(553,8264843975289668870229),(556,1531270608053706772),(558,9076838521344621994153),(559,16979828760),(561,999917878962077875),(564,15369609357),(565,2576145825244878850845877811413024),(570,136904701550745),(571,3006801),(572,2292184664666116057855129167724617),(573,1135026411431264342),(577,111225344823623436009480237),(580,74356833968547788393504920),(583,12396644407632368042000),(584,12396716465226405969936),(591,14757800630218742456338),(595,140202431144114),(597,137455464046739),(598,963886882651070610),(600,170161456236168507727740851050985552158726),(603,292184982837838984368496099348),(606,125908645748947),(614,139104932519994),(622,65305546110558776927524043133746167844),(623,14020088508100255383581),(625,75264118737138464116891688),(626,999917878962077846),(627,8191327264458147020934),(629,309521885896220999688992956457),(647,1148553157460549782),(649,10404346509174138716187),(650,124826092304153396034289690),(653,8855464068462991482920),(658,139104932765849),(660,309521886043794948981476892708),(667,1139547605123858456),(672,1603406818917769252),(675,138551082582044),(677,16980041901),(679,1135030266232471708),(681,140203907670182),(691,2535603291982036217571384077287460),(692,12913153249393756520478),(693,12913288357382577635358),(695,37783433251362199707328541),(696,1008928926708973726),(697,1144037465621479582),(710,14905446649199623692322),(715,1126004373065261226),(721,109413689270439),(729,1080952981548081264),(732,1121527164602728614),(733,16979828889),(736,13134568225872583958569),(745,13134617770966043172905),(746,9297888682611179692156),(747,38388006967746293205008432),(749,9187343339894994173977),(750,37726371512884956802973384372658518878577282498566),(754,1130532711032996003),(756,21103786615272209641360240988515606534),(772,140203706343622),(773,151102985252886795056965713345359145844742),(774,12953297049),(777,107598567396306946577735716),(778,9150693064278522912937),(779,972895729294401689),(781,38387453524891685003911241),(782,89070979162136),(783,609135416070086959987015729304),(786,129755257798720),(788,39881464649212184458382478590083670081),(791,210015244378174),(792,153826074712310752356334116195437035700228),(795,1416267480067569535053966754091104943032442886),(798,13503521126143666995246),(799,13503584177088541573166),(800,13503584176538450182190),(803,140203505017030),(804,309517654618958859791048974396),(805,1080995317913796782),(806,1144046262788374702),(807,4612235510914549817373),(809,126941897095542867908812885),(810,38388006967742994066366513),(811,14130714920552032182304),(812,69521647352062761900056676),(819,999917328065290387),(821,14295916697),(822,12550856877),(833,1008898681950707737),(865,14020088513048594620445),(867,1924881752448672614255098183005977527084704378400391954438),(868,124826276785104381853261853),(869,1139547606197600296),(870,302088503152122026567353647124),(872,124827900233674912518594610),(878,74357461279461076979040422),(880,59157542141210141299988855616474480701),(886,16980599013),(887,139104731414706),(890,12550856861),(898,2292152473388247490218667104665632),(899,12101532526851584983057),(902,14020097521897922068509),(927,1121489226149265480),(929,2292152473388247490218667104641056),(931,2271892346101135253292025345753104),(932,14499438098204019703812),(933,14093884496543493054526),(934,1825580282690812405835944039596036),(935,14647012050793696116740),(936,14794586003383372529668),(937,14794766178158820032578),(938,14610172612439680614406),(939,15089733908562725355524),(940,15089787958356128956422),(941,1148524020133937302),(942,14351918195407746891782),(943,968378385771675798),(944,3514709),(945,3547417),(946,193140408490553001469529890820),(947,3252489),(948,3350793),(949,1121479877615747112),(950,74357461279461077247516841),(951,212522434562944746281378621978594027842483066687766532),(952,3350797),(953,128451984121095870547787811),(954,14462598659850004201478),(955,129661279064764051601522700),(956,14794640053176776130566),(957,126035018123768025208995866),(958,32702415028987189600061777988242621852080230498310),(959,129661795582611912733114394),(960,851263896349409304),(962,136905708282009),(964,3350807),(966,55313964629589722013376536),(967,14056563113100126093320),(968,14020088513050473963580),(969,3186971),(970,552159645417589399154955108384),(971,9224227824150619988131),(973,3350811),(974,72544035643007747563986972),(975,3416349),(977,9224214307853038731327),(978,9335007368332086255762),(979,3547421),(980,136904298913975),(981,128452869835063674763231274),(982,103916399198252),(983,309521886228302927062685524028),(984,3252519),(985,614064506395841626910814281793),(986,3350823),(988,3449129),(989,3547433),(990,3219755),(992,3350827),(993,14020097521898190503981),(994,3481901),(995,3547437),(996,108203214751036999385817126),(997,3383607),(999,3449143),(1001,1040435979809603753),(1002,75264487748621267973251224),(1003,13023932792477858709526),(1005,1139547057113374873),(1006,3383611),(1007,3416379),(1010,3547451),(1012,3350847),(1013,10872832079),(1016,39881505357633040892399706176848666684),(1017,3023169),(1019,3547457),(1020,139104731414715),(1022,3252549),(1024,3252551),(1025,16980000941),(1026,17978342792608882045847998855509549887244278937122912692387844),(1029,3449161),(1030,3481929),(1031,3514697),(1032,1085464828318040198),(1033,277332120402588647808542720046),(1034,14610298737421724516418),(1035,1107989974220087459),(1036,1026904834391244828),(1037,15053020595190753755202),(1038,3481959),(1039,3481969),(1043,3285329),(1045,3514711),(1047,9297996750854388424749),(1048,37782326356633139330547744),(1050,37782916742528135302717465),(1052,3383639),(1054,2892119),(1056,314474553079809160782423752749),(1057,10872832072),(1058,94568872820780),(1059,92369849565224),(1062,139648849559678),(1068,3514721),(1069,125355198398564),(1071,89070912028700),(1073,126035128867289459990167588),(1074,3449189),(1075,3121509),(1078,2393604140929220610521119094079558),(1079,14020088513048997437500),(1080,13245334264205453803579),(1081,126454710026342),(1083,117658617004118),(1084,105563989098560),(1085,74357830061199821934739590),(1088,16644325522),(1089,14093884496544902397999),(1094,89070643593240),(1095,138549337931900),(1098,13134568225872584286281),(1099,123156175143008),(1100,126456052408487),(1101,116559105376340),(1102,12617996332616766644249),(1103,127006882062505),(1104,1053962173263904832),(1105,1112493574183149722),(1107,139652339515511),(1108,9408708775686597656730),(1113,851272692442398748),(1114,1148520721598988442),(1121,136346489102377),(1123,1135024766056366199),(1124,98417566302248),(1126,425883413369146834369548369936),(1127,12949965645805820968966),(1130,108203214755541699262816303),(1131,10883930309550351187974),(1133,948297737204732587516178538534),(1134,117659959255191),(1137,628947897159993720095179522198),(1139,1947311891812675323878802223988742),(1141,1108016365720379555),(1145,6383334649110599893126),(1146,564532698138107373520033136656),(1155,9076761955202013356184),(1165,85838345315541998721253396),(1168,4361195967071186529657970633212038),(1184,64986884071755370049175686),(1187,1067479020399337635),(1199,1121523315909255337),(1202,1876180),(1205,869292046204256390),(1215,1121520012474941464),(1216,9297996777242667491372),(1218,13134568226422339739683),(1219,103367511472574634396393545),(1221,38388006967746293205049406),(1222,1080981566299963495),(1232,12550643865),(1235,92369177813047),(1238,117659958960200),(1249,980554900165229981190756499462),(1250,37783433305411993916112928),(1252,628947895979280484594301083811),(1253,1035945574925262912),(1255,2555846082063747991168796903096350),(1256,9150625515783348215961),(1257,4665333063529004540030586544889921),(1260,1523770),(1264,2576168111189339567435273189326893),(1267,144292685089063367234297342980680394604550),(1278,107598567378293647781240873),(1279,1121512863904530516),(1280,111225344855152482161369129),(1281,106179065807071620372715647736749119029252),(1283,74356833937019841417511058),(1285,136355147104460),(1287,136349709860892),(1288,41375933428611014828135204957989806145),(1289,1531349774031822868),(1291,99136086609449551411879961),(1293,136897654390880),(1295,139653413519479),(1297,314474553079800153585719189564),(1299,137455463973027),(1301,8377088290750267007067692016001094),(1312,100609542119447),(1314,136902150701152),(1316,136897654161472),(1318,12752183431),(1320,1108004270019068039),(1322,1535796200598241372),(1324,9150693064278522912930),(1326,74357461265932685575217304),(1328,125908377247917),(1365,16712130686),(1366,12986944727088997072925),(1367,12987016787980898795549),(1368,12544321954009664102473),(1370,12953469101),(1371,1711436585125773371),(1372,1876077),(1373,2150158270771006118228631549427716),(1374,12617924629),(1376,3416405),(1377,3481957),(1378,99135643833548586854195208),(1379,25942680003081725013854013281011702741382419578886),(1380,1458197),(1381,3383655),(1382,96768365895825),(1383,14295646361),(1384,14295687321),(1386,3416445),(1387,37783433377453643022049312),(1388,1121515614495227976),(1389,792726454291079313),(1390,16175112365),(1391,2292174757820739162940200003551238),(1392,12987070831177568092189),(1393,14295728281),(1394,1053968221517553861),(1395,628949711360244752949959606406),(1396,117110606282909),(1397,12544348967910376710164),(1398,1144040759390822424),(1399,11611119763),(1401,990910679572750483),(1402,3121467),(1403,309521886412716319656584380466),(1404,1121518367436087494),(1405,16980074679),(1407,1126035161471426738),(1408,3449175),(1410,1108012515215204521),(1411,14056991003448674074683),(1412,111225861386506744800010320),(1413,12987079838376689066016),(1414,14295728275),(1415,117110606282905),(1416,16980074644),(1417,136901949841558),(1418,1540279),(1419,1878069772278399068),(1420,3383679),(1423,12986944728738130567197),(1424,16711876823),(1425,16711868569),(1426,1728660),(1427,120960776315028),(1428,38387305919409498479984711),(1429,14130714927699797540944),(1430,314473646385435442063478226985),(1431,3121521),(1432,9372067517708566831302),(1433,628948803854353926367921750168),(1434,2892117),(1435,37783433305408145155653652),(1436,2576145827663652890332513010057222),(1437,136905708183705),(1438,16644538521),(1439,1013428677710069917),(1441,1107991623756079270),(1442,1499284),(1443,12950091770787864870978),(1444,2150158270771006118235229424582662),(1445,18777597042970793841947384013270417414),(1446,115457101795695840444506167),(1447,12986944727637813633041),(1448,1540259),(1449,12617801876),(1450,3137889),(1451,314473646569911886701293961296),(1452,1107986124989816982),(1453,136351656189993),(1454,972894627769270408),(1455,12987079838376621940768),(1456,954858789118541908),(1457,118209782268051),(1458,1540283),(1459,106114483298440),(1460,9150621010534453403810),(1461,12617719955),(1462,3219739),(1463,1720444882952634419),(1464,1531271707766587412),(1465,1008904183334305876),(1466,12581116354168382291997),(1467,16980123826),(1468,12617752723),(1469,3416421),(1470,5071211533911136053717542293135494),(1471,34155881083312061513310249),(1472,136346354769991),(1473,309521885785355860172880551948),(1474,9076653868811560542377),(1475,855784545857069206),(1476,1416267480067549217976298903756539765817999366),(1477,267426484283635823224025587732),(1478,1126035161202704531),(1479,94905362591999278646181930),(1481,1148518522240098457),(1482,132502762365064),(1483,8707709982337003790499),(1484,16711876791),(1485,1108012514208538793),(1486,3137917),(1487,38388006945223344514359351),(1488,12618104422856248696854),(1489,108203214751036998446268454),(1490,13134581738870691110980),(1491,111225344855152483302244369),(1492,111225344855152483302383633),(1493,609131789255712101706524459157),(1494,37783433305411991768399901),(1495,1108018015256764614),(1496,1148548761762881719),(1497,1581243),(1498,12987016787982039982112),(1499,940942028867007175288410308644),(1500,982944339723124794798035222532),(1501,1121527164602605737),(1502,9076766458802244731033),(1503,138550478782588),(1504,135252212498582),(1505,7708197100478522779962659396091940),(1507,2072827),(1508,136354878636151),(1509,1144031961552691283),(1510,2031764),(1512,12544240884268099248148),(1513,12544240881519320178708),(1514,12617678995),(1516,102762421346442267177754644),(1517,136905708200089),(1518,127005875314840),(1519,7969961829224420925593),(1520,12987016787981905764384),(1521,38388006873160804150575164),(1522,105015307264163),(1523,103366039675033),(1524,136352328237097),(1526,68626385290013864731876430773832441957),(1527,108203546837467422882717769),(1528,125908645748885),(1529,12986944727638283100185),(1530,14056905430107817787460),(1531,16980074659),(1532,309519165960714326864380264496),(1533,309521886228293921512698118192),(1534,15532644956004581916740),(1535,4612068869479650795545),(1536,309521886043754412736338427924),(1537,15369535597),(1538,15368822853),(1539,11946795165),(1540,1531291499445788692),(1541,12544348973407935283220),(1542,1144031965982154816),(1543,309517654655852345188011106340),(1544,12953297044),(1545,124825649627337670324174870),(1546,118761551593620),(1547,1711436585125814331),(1549,99135754568056224639754248),(1550,1108012515215089827),(1551,12550774932),(1553,1711436584387567645),(1554,16711999704),(1555,4612172460518827106333),(1556,139653413257335),(1558,12138489076939800231958),(1559,140203907670214),(1560,14093884498194169839678),(1561,12618104424505784590406),(1562,111225344855152483302449200),(1563,1080989263283986477),(1564,12618104419007823659030),(1565,684615867199627288),(1566,1531274456680013844),(1567,9076798002144061104275),(1568,15839567941),(1569,12987079838376621506589),(1570,1711437685778513980),(1571,107598382910851810973098057),(1572,2576128491667288936085706539925510),(1573,8191327264457341984921),(1574,37783433282889047305846804),(1575,77078245480485829981429950),(1576,968378385771675807),(1577,9076770979996205891679),(1578,544758301753712218434901827732),(1579,107598567364772951415431204),(1580,114860497212360430753120276),(1581,108203546859990918712041510),(1582,16979959971),(1583,136350314766485),(1584,136352059637917),(1585,1540117),(1586,864753257909059625),(1587,1139547607808327744),(1588,139104932053056),(1589,1531274456545304595),(1591,124825391170226766032961571),(1592,136347026006057),(1593,2576128492272046993798200480104454),(1594,136349642842153),(1595,14093884494345543311407),(1596,1022574139930862351875387760662),(1597,279807093712908632553433726984),(1598,30830265051100522454581254),(1599,1134990677303025705),(1600,14093884496544566927422),(1601,1076465876877131927),(1602,1008892082800304153),(1604,123314344747336099095494722),(1605,38387896273766103323918406),(1606,9372054006909886062790),(1607,1499197),(1608,14093884491596093177915),(1609,14093884482798926413883),(1611,9335174032858541621400),(1612,2292179711696774761222180664901661),(1613,12544222866021097381913),(1614,16980041885),(1615,13134568225872584187940),(1616,628941247846624910751009652919),(1618,963857191877664917),(1619,74356833937019841417511061),(1621,14093884482798926438459),(1622,309519165702428380786294333465),(1626,38219016960904155763463169440941088793),(1629,139650594390142),(1630,2576168112700828914875934930616368),(1631,139654621479031),(1632,136349642924073),(1633,111225344855148633400934441),(1634,16644538422),(1635,14093884494344469569567),(1636,1531277205727518740),(1637,13134590746069945851940),(1638,14093884496544566927454),(1639,12953510061),(1641,954860988007645330),(1642,3791270979592536053018604915250385118984011782),(1643,1720444884832141391),(1644,562999986905186364),(1645,186922681524244),(1646,16980123831),(1647,136352328237224),(1648,193520556695584),(1649,9224480020230516654214),(1651,1531270607986597908),(1652,500914421643819640010762882085025894088710),(1653,12617965716),(1654,139100905013276),(1655,13134644787066249257001),(1656,89070979162196),(1658,13134568226422340083780),(1659,193520556802127),(1661,136904298651801),(1662,14462814868371346866222),(1663,977398777151930452),(1664,309521886228262383120697229360),(1665,1008895386972848156),(1666,106115556016156),(1667,6368978701026023118460197177401373),(1668,115457101795695841719967806),(1670,1080967821934297116),(1671,1531274456948449348),(1673,139649990410366),(1674,115457101795695841518247991),(1675,2535603290470878943056946704973884),(1676,98416492429336),(1677,1531305793096949828),(1679,881516070650823149021578166292),(1680,386269332112014665571836854288),(1681,117109935153309),(1682,7261949424761318277198634274832406),(1683,13134568228071808999492),(1684,1711436583582261277),(1685,136896714637376),(1686,139650594480254),(1687,14462751817976563679278),(1688,1876037),(1689,1144042962843959422),(1690,1035916984737120284),(1691,1715922041267961924),(1692,1144014371111755800),(1693,1715922041267847188),(1694,15302287460),(1695,127246378976657376568582212),(1696,135252212596871),(1697,869298644414054428),(1698,1466422),(1699,7084252354570109820987),(1700,106390084321065884673318929),(1701,2031795),(1702,309519165554800378403080085529),(1703,105565330415641),(1704,12282339485),(1705,37783433354953238614933524),(1706,118761551593625),(1707,309521886228275893918706802729),(1708,102262970490925),(1709,881516070650823149022048067652),(1710,881516070650809633274893770793),(1711,136904298897591),(1712,107599010100150317097525289),(1713,4612068861783069401113),(1714,1499157),(1715,309521886228302930912586891324),(1716,14093884496544365551703),(1718,309521885896220999688657412137),(1720,309521886228302930912586727472),(1721,314474553079809162984064254000),(1722,2576168112700828914875934930878544),(1723,12987070831177568067609),(1724,1144019870683160640),(1725,126456052047991),(1726,135252682399910),(1727,12550815917),(1728,1532077),(1729,309519166034501308108228821040),(1730,34155954888303855178162196),(1731,138552693194852),(1732,9224227824150619857043),(1733,111225861386506744732852297),(1734,864791744305692716),(1735,864793395318464573),(1736,18777536198219978401174215792364224537),(1738,14056968488198980911154),(1739,1135009372893569078),(1740,846776796376670262),(1742,118761551200390),(1743,2892105),(1744,16980123796),(1745,2576168111189487141387865214869552),(1747,1607853793696514108),(1748,136904701427878),(1749,1876053),(1750,37783433260371047692345364),(1751,13245334262555582586950),(1754,29319919496391667547873300),(1755,12987016787981905428497),(1756,111225344864159682825420845),(1757,777463219196379063835288641562),(1758,314473646569853338256736239648),(1760,14093884494345342271579),(1762,1026939476592181401),(1763,1144003376062832766),(1764,972861642219094049),(1765,34894767849227468224415885537433830870050612051974),(1766,4259615215139179625607818890244983145778774022),(1767,77078097622773474673238160),(1768,2535581007550171788191001263603741),(1770,954866485968445524),(1771,139650930024574),(1772,12618104422856248696902),(1773,135801967747167),(1774,98417566171176),(1775,77076953924640905016508550),(1776,1108012515215204515),(1779,1108012514208456854),(1780,103065280022179525270487078),(1782,9371783744745506840637),(1783,292183169190877664491053121606),(1784,37783433354953239219109968),(1785,77078097771412605287981209),(1786,948297736983371661381382873161),(1787,12987070831177568526368),(1788,99136086636478846428848136),(1789,136903627808951),(1790,2150175607069896720337866078683142),(1791,7969952812676565639318),(1792,309519165554746328059786534937),(1793,16711868629),(1794,11745296521),(1795,29319919527918515348176964),(1796,14020088511400132649020),(1797,136905708282071),(1798,38388006967746293205008420),(1799,140204443566176),(1800,7969750132551123648656),(1801,127005875265686),(1802,1121517267924459668),(1803,11437553315291882373142),(1805,314474553264218045378514632733),(1806,5152044038000525467511848698093593),(1807,4989925902354574382329440137682992),(1808,864771950948884525),(1809,38388006967746293205270566),(1810,14130777986340447813677),(1811,11611119764),(1812,105565130080320),(1813,105565130121280),(1814,38386973832960382815485977),(1816,1121512868400726100),(1817,1121512862964678720),(1818,14020088505352818630716),(1819,534855083154316699033710788742),(1820,136902150701168),(1821,13208440776058035019814),(1822,172879561212315112242957625037848582643718),(1823,136904298930375),(1824,13134644792563942072356),(1825,2535603289261842402441629530554413),(1826,1144014369366482969),(1827,1144019870683217945),(1828,8117540287063797284998),(1829,1121485377455915072),(1830,14093884491596093153335),(1831,1121512863769985088),(1832,1121513962476322880),(1833,1121522758569476160),(1834,136904298070080),(1835,1148554807062954048),(1836,1121501868788154432),(1837,136897654292544),(1838,136897520074816),(1839,8486367059600433004593),(1840,7822284272946888998961),(1841,1121490873671974956),(1842,1540243),(1843,1121528257067319408),(1844,35893476559417857741561012497716887612),(1845,5756068766866727477272),(1846,9076838520245177475241),(1847,14020097521898190544941),(1848,116560850264148),(1850,14020646996240860422252),(1851,103366308110390),(1852,139100435169308),(1853,1026909785482362908),(1856,37783433251362199170162713),(1857,13577880060690826919984),(1858,314474553079809160784839671856),(1859,14093884482798926389303),(1860,309519165960682791220285775897),(1861,8389140541),(1862,42041886154676552463447452686643232792),(1863,14093884496543895527471),(1864,1661896990164615260),(1866,12617998484),(1867,9076838516396282683542),(1868,37783433377474536360345636),(1869,77076917049169904617586839),(1870,13171538285659498971196),(1871,12544348973407935168532),(1872,75566940505900969258008722),(1873,1135012671428460569),(1874,37782916796570231319535641),(1875,1286291),(1876,881516070650823149021578207252),(1877,309514329408777539721235734548),(1878,7231988436749660299328),(1879,954868686333313049),(1880,1008911876090159129),(1882,14295769245),(1883,309521886043731894736724926489),(1884,15495773989154304360496),(1885,136347898478688),(1886,14093884498194169970782),(1887,1026926280371372057),(1888,1144052858179518583),(1889,1107986125593821343),(1891,11342758040),(1892,1144052859253260407),(1893,1121496371229884470),(1895,968378385771675801),(1896,100616656674968),(1897,14295605405),(1898,12544200348022625345556),(1899,1121501868788023360),(1900,136897654161415),(1901,1711436585864364092),(1902,136903761911961),(1903,107599010140684363212816420),(1904,131956697014313),(1905,1144046261109710960),(1907,623991297720491002931641507913),(1908,1026913081601368137),(1909,14093884498192760496190),(1910,1135043461647204461),(1911,1144052856032034935),(1912,9187446923244502040729),(1913,1040435979809603747),(1914,107599010140682712871411717),(1916,140204578537635),(1917,16711852231),(1918,720660063086346249),(1920,1144031963969110135),(1921,11611119769),(1922,12953542819),(1923,963862685005914137),(1924,2072763),(1925,963875884648546329),(1926,75566940483363176556175494),(1927,1144031963566235676),(1929,12282208409),(1930,7728051183433413553501379974848582),(1931,123159530209376),(1932,309521886228262389718572482633),(1933,139652338999368),(1934,12953542839),(1935,1581114),(1936,1144031967324332116),(1937,76775866208406613012037795),(1938,38388006967746290453422121),(1939,9187478466035421749398),(1940,628947897418140034792131207331),(1941,103367511472574634396368969),(1943,9187518999530573209753),(1944,15237582615368918638651),(1947,1108018014988312774),(1949,4686035998007800373277),(1950,136350314733717),(1951,136351388549273),(1952,945862360236710454566627057729),(1955,9150625510835545890969),(1956,12483289211),(1957,81372249595965),(1962,117660361891926),(1963,76775312950216084623384729),(1965,72543445158030259979558956),(1966,72544035706095531581235300),(1970,72544035643016543657009196),(1971,6383334644711076970535),(1973,41208603472620747060450261293039165446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25446188b9d0d85 0x26462580db0aaa 0x309420c8a1114ee 0x1ae417380290a02) (w 0x29ec3d983009423 0x2a644e886b905ce 0x2a6a3d9c0291422 0x27462808729184a)) (q (w 0x3cf410f8f090525 0x2a9418086b105ce 0xf043d989d11532 0x8bc17380290df2) (w 0x28ea117c0a90f1a 0x140461242938e52 0x1ece3968a9e8f1b 0x29f453a898b14f1))) (q (q (w 0x28461588db893a3 0x244a531c04d026d 0xc8c4b74ab3934e 0xc8c4bb4abf9362) (w 0xc8c4de4ad39372 0x257257ec97b15e3 0x30e41f08311084e 0xac415881d08e2)) (q (w 0x22f445d8c8b110e 0x32043198181083e 0x25d21f0c495081e 0xa2213c9b70646) (w 0x170c1f04b038f0a 0xf843998ad287c3 0x1ca457e43e18052 0xf8601483e10d72)))) (q (q (q (w 0x109c1f08b21157d 0x259a1f0c0290a02 0x337c1f089a90646 0x8bc05483c11566) (w 0xc444158c3887c3 0xc46640841f117a 0xc4435c86c5027d 0x170c27a8925081e)) (q (w 0x4fe48e844f125a 0x103c18886b912fd 0x4fc35a86a5124a 0x113c496891d0b86) (w 0xa4489892b125e 0x4fe1f0822f0152 0x28444e888031321 0x109e53c863314ea))) (q (q (w 0x2c641b48c9113b1 0x2594213888713a2 0x29dc2e186b50d12 0x14042578f5514f2) (w 0x42440c44278e66 0x22dc56a898b0d86 0x219444a48199902 0x25fe73786031156)) (q (w 0x262e01485011641 0x2fba40cc6b91031 0xc4445d89b5103a 0xc462e1840f1902) (w 0x170c50887ad05f9 0xda45b582b48f5b 0x1b1405087ad1526 0x221c4b288190622))))) (q (q (q (q (w 0x18cc58181810d12 0xad620784af0b86 0x18a468682df17cd 0x1ae42b7897f041e) (w 0x83e54783f3092a 0x1ccc10787291541 0x1ccc15a89b90052 0x83e257802912ca)) (q (w 0x3d2c5c48e271cbd 0x1ae42b789d312a2 0x293c47c84950782 0x2a6a15ac3f3142a) (w 0x2a5c54682b50e52 0x262c2138965041e 0x83e0148733095e 0x83c01488190525))) (q (q (w 0x83c4b28a35146e 0x2a40148733095e 0x283a107c13f045e 0x17f445b8ad50d86) (w 0x170c35c83cb1902 0x68c11f89e68527 0x2e3c19c85ed0bfe 0x207c32e83d10366)) (q (w 0x22ec15887f70fca 0x3244170899b117e 0x25541a483770d8a 0x295c2dd8b3d13b2) (w 0x3c244dd8a1d1202 0x18cc2e18293154a 0x125453d41a39472 0x15ba0d9c4f70ade)))) (q (q (q (w 0x3d9c70b4293892a 0x360418089d9024a 0x139423180e501fa 0x15540d9829314f6) (w 0x22943e58b190e06 0x266c78189550d86 0x26ec54883f312fe 0x3f648180290d72)) (q (w 0x106407e87b31549 0x36ac51c81a30052 0xf8409f820f1532 0x34fa07ec22f0152) (w 0x244448688ab06ea 0x1724158829303ba 0x24a45c483f30bea 0x2cc449286b91876))) (q (q (w 0x1ca471f84f51262 0x1a8c49686b5123a 0x247c559892f089e 0x49637c88c11232) (w 0x1a8c054822f0f0a 0x12e209fc02901fa 0xf0466f41a399ea 0x1be4328873c841f)) (q (w 0x220215ac6df0782 0x15543158c3f11d6 0x1abc58c8c310e02 0x6cc3618a7b114a) (w 0x83c35c80290526 0xa1429d88128367 0x2e3c38084b30b0a 0x1f7458c803b05aa)))))) (q (q (q (q (q (w 0x276445288ab05c2 0xd241b38e6f19b2 0x287478183051336 0x125406d86b91522) (w 0xa427b829394f6 0x25542d282928623 0x2a441f982b50366 0xb2411a42939376)) (q (w 0xa4c71b82190593 0x25540e680db0622 0xfcc15a8a9f0366 0x83c48185a50052) (w 0x6ce51c89bb1522 0x8540f686d11059 0x2f479e82f917a6 0x2cf453d8bcd0692))) (q (q (w 0x57c25c41cd841e 0x164413483d10cfa 0xec43287c50fda 0x2e3c3f087e30fba) (w 0xbe410a81ed047a 0x2f341a480bd1e7a 0x17e41f9820f167a 0x255454885c90562)) (q (w 0xb841bb899b0b76 0x2a9459e836913b2 0xa2a0afc9bb0366 0x8540f682350736) (w 0xddc1b48f3d05f2 0x7343578bcd167a 0x83c59e836913b2 0xb84548815f153e)))) (q (q (q (w 0x2a9459e836913b2 0x259451c89bb0366 0x3f4092813f095e 0x2a601480a9045e) (w 0x3f6559844f1259 0x4963618385160d 0x35446bf89350142 0x1ae417385fd12b6)) (q (w 0x170c4b3413f92ee 0xbec4bb813f1446 0x176c399897505ce 0x4fe1e08329064a) (w 0xec43280bd1a3d 0xfcc37288ab168a 0x25dc4b9851b1dd2 0x38fc612415f92ce))) (q (q (w 0x1ccc0af81b39662 0x25ec35c82fb027e 0xc942ed82e70df2 0x2dc209fc3c10652) (w 0x172437287f1007a 0x73635c85f507e6 0x73453a832b1cf5 0x73605e86b905f6)) (q (w 0x29f454d8d851525 0xb9c3538907039a 0xf0419483250bb6 0x73605e810d089e) (w 0x22ac01d88651a3d 0x8be2fa83f30dca 0x176c4af87a90399 0x4fc1e08329064a))))) (q (q (q (q (w 0x254a0e6c0a90052 0x36046a880a11ac6 0x2a3c4bf83f31332 0x159a134ca971542) (w 0x7345a2428b8b92 0x434227895f04d2 0xf0419483250bb6 0x73601480a9027e)) (q (w 0xd242e18ab91445 0xcac69a4269962a 0x257c35c826914ee 0x1be41738b151392) (w 0xa435386b509ea 0xc942ed8b45017a 0x9a61e080a90652 0xc6407281ff04ed))) (q (q (w 0xa4e17386a71626 0x116415d82a71891 0x36bc08a86c107a2 0x284c2d38277083e) (w 0xdf40c087ed105a 0x18cc24a840f0526 0x288454d847b0b86 0x257c2ba8269120a)) (q (w 0xd2405e86a70d6a 0x2d1476381ff162a 0xf0419483250bb6 0x434014813f039a) (w 0x35457341158152 0xcac4a981cd86ce 0x4545508a790d72 0x2c544e484f5017a)))) (q (q (q (w 0x1a9c0bb86b5168a 0xc942ed82e70df2 0x4fc22783c10652 0x456054810d0052) (w 0x125474081cd1285 0x2c544e484f5145e 0x1ae417d86b5168a 0xa409f81151476)) (q (w 0xb9c37c86a702ee 0x2a419483250bb6 0x45601487290782 0xdd44ec812512a9) (w 0x288c2fe899b1afe 0xb9c2e182fb05fa 0x2a9435c83251376 0x2a62092c0a9022a))) (q (q (w 0x25e4086812517ba 0xc9408a89bb0652 0x49608a8a390152 0xdd44ec8d6312a9) (w 0x25fc4cd82fd1b02 0x26ec1738a9107e6 0x2a940548115064a 0x185209fc1151532)) (q (w 0x52405d41778d66 0x4fc51c41018202 0x86c43d413f822a 0x25e4481813f0d62) (w 0xc944dd82e70652 0x4540548125153e 0xec69884ba824b 0x2554361853d1156))))))) (q (q (q (q (q (q (w 0x434763821318be 0x4fe1738301017a 0x25e455286b9024a 0xc9408a89bb0652) (w 0x1e9417e41258152 0x526173831d015a 0x7361c2834d08d5 0x2a644aa81af079a)) (q (w 0x1b7c109821b18be 0x26ec2a5899b0562 0x9a61948979064a 0xde44aa81af0399) (w 0x1ac454c83cd05fa 0x43425782690292 0x266c15886df05ce 0xc0419289bb0a96))) (q (q (w 0x1ecc19289bb05ce 0x2a408a81250052 0x2a6222820c8053 0x67208ac3591081) (w 0x377417e41258b8a 0x6764ad837516f2 0x1642134c2ef05f9 0x1b8213bc3df07ca)) (q (w 0x10b44048ac116f6 0xa4e1f98495081e 0xc1215ac3231225 0x343417ccb510b66) (w 0x1ec4106431192a6 0x7841c580a88657 0x2c6462d87010056 0xaec153846d1596)))) (q (q (q (w 0x38342eb8d67114a 0x18cc2fa86b903ba 0x32416b40a98b7a 0x172468f85910182) (w 0x1a9470540c187e6 0x1ae424a8cb48193 0x32454d8a77120e 0x78608686a70faa)) (q (w 0x18cc74282b70151 0xf2e3598bbc854f 0xc121e6c21b14ed 0xf864aa8367019a) (w 0x109e3588b9b0fa5 0x4160188105010d 0x266a216c6b11531 0x19f425c44458fb6))) (q (q (w 0x118e638897888b3 0x348a235c5bb12a9 0xdb4182447b85d6 0x159e1b88b508a37) (w 0x143a2b7c6b11bc1 0x1a8c60e450f8d5a 0x18561b78e768b67 0x2e5a368c2f11de5)) (q (w 0x1a6c3e446e186ca 0x1e160168c7c8e7b 0x176a3d2c69b130d 0xbcc08045db9a9e) (w 0x12de34d84b68203 0x2972271c4e31791 0x1ac416347a985e2 0x53617b814c858f))))) (q (q (q (q (w 0x37ca17bc00911e5 0x1a6c63c47ad8d66 0x18e6a080628f63 0x3ca23d9c6b314b1) (w 0xf9416b47c58d62 0xf9634d88da85af 0x239a0c0c6950301 0x293449047c988da)) (q (w 0x1f6e34b8e1a8fab 0x11e236ec6b30db9 0x1a6c05b44798b86 0x107e34a841e816f) (w 0x3c2149c5bf0525 0xbc44e440f18b86 0x182e239860a8fc7 0x1142317c62f1b95))) (q (q (w 0x19cc402445186b2 0x1ea635887a88fe3 0x18a402c6ad1b9d 0x1ac46f3406385de) (w 0x1176358845c9027 0x1142092c2ad0249 0x12543f844518542 0x206659e892e8fe3)) (q (w 0x68a420cb511089 0x1dfa0d1c3f90bee 0x1e0413445f7892e 0x27644988913022a) (w 0x3dc10f8f0084d3 0x3b3c18d831914ee 0x1a5434986f905de 0xfd4453477f8d2e)))) (q (q (q (w 0x1dfc6148b5b07eb 0xdf434c86f904d2 0xa41c289d90df6 0x28bc76789a884d3) (w 0x9a42e7891d05d2 0x27641be86990d2e 0x243a134c029070a 0x1a4c4898aed1cda)) (q (w 0xc641e6896e8df7 0x26ea1e6c2ef1d9e 0x1bec1e688a71646 0x1a5434986f904d2) (w 0x27641be86990d2e 0x27647848029070a 0x17d46234269870a 0x6dc49381b31252))) (q (q (w 0x22ac3fb886507a2 0xadc32886c31162 0x2434209890f0b9e 0x355c1e787c8879b) (w 0x1d021e7c5fd0b9e 0xf3c48786fb92be 0xce45c78179047e 0x42456b88a50fba)) (q (w 0x1bd40508c071222 0xb9c61d83cd02aa 0x2304576892f123a 0x1be41e089311226) (w 0x19c433786750ca2 0x42613480290d32 0xf363498bdb1e1d 0x2e621e7cbdb114d)))))) (q (q (q (q (q (w 0x1dfe50f867589f2 0xf043c0c78d0e81 0x384c79f478d8efe 0x32fc54c80ff0f93) (w 0x1e3632882e70f1a 0x1e34614878116b5 0x1a5437c86510782 0x287a3c0c1090052)) (q (w 0x19d44b7478d9646 0x30a23c6c78d0826 0x1e363c683f587ea 0x26ec4bc80ff1bcd) (w 0x1e363c68cbf1532 0x1e32422cf2f1731 0x1a4c37c81090f02 0xa434c86970d2a))) (q (q (w 0x14cc0db87048213 0x24323c0c34d0e0b 0x3c244ec8781193a 0x1a644898269056e) (w 0x24bc3948927123a 0x243a3c6c0290212 0x2bb4497878d0826 0xa434c86f91226)) (q (w 0x29cc3c08a2e8f1b 0x1ca42dd83cd0cea 0x1e0473c43cd93b2 0x27641e689b31352) (w 0x16ee15b87291e12 0x152c4cb884512b5 0xfd457d83cd0562 0xac43c043cd8b76)))) (q (q (q (w 0x111454389d91472 0x11ac17384f715f6 0x32fc54c89bb1e8e 0x9a4084878d079a) (w 0x1a6434b86950df2 0x9a619481098052 0xf044ba81e10e81 0xa434a81090df2)) (q (w 0x1d020f0c2690ca2 0x25ec17d815f0366 0xf0413481e10df6 0x1944014866f0df2) (w 0x26c031415f85ce 0x1f1444040638436 0x25e410d8b6300c6 0x57c65f8a9904d2))) (q (q (w 0x1a5434986f90782 0x176c4dd40638052 0x42403180290d32 0x14ec06040638782) (w 0x338a060c5f51e32 0x2e4256415f801e 0x6ce1c284cc8173 0x265c51a83570e85)) (q (w 0x2a0c4a8854b0a66 0x2dd464d41e1990a 0x25c449a83cd890e 0x32140f0841312ce) (w 0x1a540d98729193a 0x18c08480290ce6 0x5245a241e184d2 0x1a5454c81498436))))) (q (q (q (q (w 0x7844bc80290d26 0x18c084810d095e 0xf344d941e184d2 0x39e439481af1352) (w 0x42401486730d32 0x2d44630406380c6 0x26ec192810884d3 0x26ea031c1e100c6)) (q (w 0x1ac474b4109864a 0x29f407f893083c3 0x34e41e789ba879b 0x2e0461c43cf8d26) (w 0x11ae336899a87eb 0x1642256c9651521 0xfcc51c44cd8c02 0x24b433a8a788b77))) (q (q (w 0x19d63bf8aec8cdb 0x30ec2988d651899 0x19cc3378931124e 0x19963328c408d63) (w 0x22ac01d85b10966 0x12c42988e0914ea 0x28244768a4314fa 0x25bc78d834914e6)) (q (w 0x211476e8b1509f2 0x19d43998b990d62 0x18c37c83cf0cda 0x1a5c339866f0d26) (w 0x19b233ac0290d32 0x1be433a83cf0e4e 0xa434c869700c6 0x3fc17387c8879f)))) (q (q (q (w 0x24bc65f8a991376 0xa434a8699079e 0xac2d643cf8df2 0x18cc08a45ad805a) (w 0x19fc68386e6822b 0x2b5440e81ff0b52 0x22dc45d8f230fca 0x32440e6888d117e)) (q (w 0x2d1448a80d9070a 0xadc08a89111b02 0xf0449685c50c66 0x1a9c34a86b90df2) (w 0x28ac42841cd9876 0x2494207855d0afa 0x6dc29c86951c06 0x24742e38733124e))) (q (q (w 0x3845a241cd839a 0x24bc0e6890d0b53 0x29b20e6c3cf1246 0x1a5400080df19f6) (w 0xf3c18086f90782 0x29b20e6c1cd05ce 0x13ec612466d959e 0x1b7c37c83c10e82)) (q (w 0x24447128caa8ceb 0x2ba41b38375122a 0x30ec35c864f121a 0x3cdc49446b18aba) (w 0x380c77d89250d62 0x1a8c33a8733124e 0xf3c491892f1256 0x19b20e6c1cd05ce)))))))) (q (q (q (q (q (q (q (w 0xb9c0e683cf19f6 0x1ac627c8cfe8ceb 0x1be41e086750e81 0x1a9c21646758dbe) (w 0x1a5c3588b98885b 0x1ac637c87330422 0x1ac43bfcad114d9 0xf3c1e081cd0cea)) (q (w 0x9bc48e41cd8452 0x2e642788675924a 0x14de29b8729124e 0xbfa358c0d91119) (w 0x24943d486b11d1a 0x380c394892705ce 0x24ac393892d056e 0x248c49789310a6e))) (q (q (w 0x229bc3cf039a 0xf043c0c69519f6 0x2cec537478d8df2 0xf3c0e685370d4e) (w 0x3c8427c8f56839b 0x13fc5cc47c594d2 0x1ca410887c50f93 0x1be41e0878d039a)) (q (w 0x19b429b8229079e 0x73617383cf0a6e 0x13c448386b10601 0x2a2108c6a705ce) (w 0x8445cc40a98d2a 0x9bc4924211921e 0x248c108892e8a6f 0x29a2108c1cd079e)))) (q (q (q (w 0xf044b688450f02 0x8440e68b3b0df2 0x8443bf86a7079e 0x3a9c68c41cd879e) (w 0x1f6c48680e10602 0x13ec49384f1124a 0x32ac32b80fc8423 0x24340db8f09122a)) (q (w 0x1574108893108be 0x13c44938925123a 0x846489838b09f6 0x7fc20785c3083d) (w 0x1a944928ec7123a 0x243c612892b0d6a 0x244c1c580fd0d72 0x19d207ec211056a))) (q (q (w 0x24b439489271c06 0x24ac07e89310e4e 0x248c4978211184a 0x26ba07ec1cd079e) (w 0x1b144f042118646 0xddc4ec898f1cc2 0x16f40548a6f06d2 0xd245358a6714d2)) (q (w 0x39c43998965184a 0x1a6400085010422 0x1be41e089af0716 0x8461e780fd039a) (w 0xad6180868f0815 0x37c0f2438b89fe 0x84607e821103cb 0x427e89031b39))))) (q (q (q (q (w 0xf040e689bb0d32 0x84453680df0df2 0x2f3207ec0fd079e 0xcac40a41cd81be) (w 0xcae37e85a68423 0x3b8a1e7c0d31101 0x117e37c8f2100c6 0xa4336c32912d9)) (q (w 0x1dfe031866c8ceb 0x1dfe3bf832912ed 0x26e44cc8d510c51 0x19d633a80fc8c53) (w 0x1dfe07e87330efd 0x1bec17d82a714d1 0x29ac37c83c105ce 0x1724757802914de))) (q (q (w 0xa45168a6714d6 0x117a153c0fd0782 0x1dfc15386931c16 0x1e060ff8ec688bf) (w 0x1dfc22f810d089d 0x13ac314445f81fa 0x19c433986991dc2 0x25dc5508a370cde)) (q (w 0x19b40318029151e 0x18a633680fc89d7 0xc1417e82eb19e1 0xfcc2988be28eff) (w 0x25cc4b3897105f6 0x176c33982e70652 0x47434c80fd0782 0x19d431480fd021a)))) (q (q (q (w 0x47622f80fd09d6 0x3f4086844f054d 0x86c36e42a7823a 0xfcc3b544eb9506) (w 0xbec275853117c6 0x19cc114810d05ce 0xf0400f80630d2a 0x13ac2278a8e89d7)) (q (w 0x1b72275c063021a 0x26f4314c21b05ce 0x1a6434a84eb1536 0x29a431489ae89d7) (w 0x1a6435a850509d6 0x43415386930d2a 0x47608e845f01fa 0x3f2153c4fb0d69))) (q (q (w 0x364008445f8652 0x2a1479d8a7889d7 0x43422789708c53 0x113c4b7467581fa) (w 0x18a408686751e76 0x39ba314c0a901fa 0x103c2ae86759e2a 0x1a545428a790622)) (q (w 0x16a44a643118b7e 0x157433a819c8dbb 0x113c7858935081e 0x16fc34a810d0782) (w 0x18a405483110dba 0x24d2188c0fd1abe 0x3cec54146298b52 0x3cec4b7467594ee)))))) (q (q (q (q (q (w 0x19d633a841312e2 0x265c6558b9d1cdd 0x2ba41b3837513b2 0x29dc4a88a8305ce) (w 0x22cc79888a48dbb 0x24d40ce8ae91cde 0xb9c209897112de 0xc446af86750dba)) (q (w 0x1cfa188c45f023a 0x259c07e810d0152 0x2a42098a348153 0x4746fd831112ce) (w 0xc944ae40a988be 0x19d61b38ae88623 0xc441e0801f01f9 0x2a6054845f01fa))) (q (q (w 0xc4626480d707cd 0x10ba36ecb0d10bd 0x2a239fc57f1b3e 0x4544ca40a99d16) (w 0xc0406c8ae6822b 0xb9c48381151b02 0x170c47b86f90d4e 0x2a345198733151e)) (q (w 0xf0475f84fb184a 0x1bec7ae4115821a 0x43437c83c1089e 0x47422f8973022a) (w 0x3f41e08ebf01fa 0x2a608e80a91c06 0x45635382a70239 0x3b9a153cb0d111d)))) (q (q (q (w 0x113c37c8aa10df6 0x4341e081151512 0x25ec53e8a3b01fa 0xf0475180a908be) (w 0x3a8a08ac0a901fa 0x4540548dfb0782 0x3402054c0fd023a 0x10ba08ac2bb0916)) (q (w 0x132a016c02d004e 0x7fc71d411d8622 0xa434c89b88577 0x2594054431180c6) (w 0x176a3c6cd5f0ed7 0x1e343e2c3c1064a 0x17144b3478d81fa 0x1f5c6bb481d8b86))) (q (q (w 0x25d42ae840f01ca 0x3c2c18d896712e2 0x1be450f83c10652 0x21ee1be82ef0d4e) (w 0x21ec453c3291269 0xbbc33a487b89e2 0x25c243dc87b0ceb 0xf041948f0b0fb6)) (q (w 0x19d443d84f1114e 0x35a45aa8d7690f7 0x1a0c78386b90aba 0x236c33a88a691b7) (w 0x21ec2d8862b09e2 0x21ee35384f1082e 0x26ca453c5890b4d 0x21ec3e248db864e))))) (q (q (q (q (w 0x239e36d869090f7 0x25c44b787db0c51 0x27643e283850652 0x1dac07e84f110f6) (w 0x239c65046298f1a 0x1a9c25082ef0832 0x21ee5cc87c48fb7 0x328428b851d16f9)) (q (w 0x1a9c2508a5115f2 0x3f4314887a8a3b 0x21ee06c88968c53 0x239e5cc8bf11689) (w 0x7a475cbf10601 0x18a41e088f391ce 0x18a605480fd0ed6 0x3f43b5c32912f5))) (q (q (w 0x13c43ed48f78c52 0x1be4764802914de 0xa44738a6e8fb7 0xf0475186f91d82) (w 0x2e643b687da922b 0x380c537476d8d4a 0x1db43edceef0052 0x2a823b6c6f9122a)) (q (w 0x22f442c8bb5089e 0x43453e8f410aba 0x3b240144915837a 0xf04701845d14de) (w 0x1db448a87db0df2 0x28ec3c68a8911ee 0x3f437c80a90c52 0x2a422f89788153)))) (q (q (q (w 0x2b2c1958a2a8c53 0x36044cd8e6f114a 0x16fc2c18695081e 0xbbc1be87d31532) (w 0x1db60bb8a7a8657 0x2a9451c837d0656 0xfc4108432b8152 0x327c31c859103e6)) (q (w 0x160c2df8e8f0e7a 0x2a6410d85b48423 0x1c042b1862b0422 0x2b2c58c88651862) (w 0x180c73788a51156 0x32fc20b8d811336 0x295c50e86f914f6 0x2a455286b91472))) (q (q (w 0x412108c3070452 0x4160f0821b0136 0x41454c86950051 0xece35983b305de) (w 0xc0406c8ed11101 0x8441d98a6d0f1b 0x2a407e810d0656 0x18a40548a9105de)) (q (w 0xcae08480fc8423 0x25e21d9c0a90422 0xb2408247db8652 0x32fc1738a990436) (w 0x2a7c37c80290d2a 0x424054810580c6 0x2e1a164c0a901fa 0x92c03b83bf194a))))))) (q (q (q (q (q (q (w 0x84c11981ed009e 0xb9c18080d91102 0xb3c5c48a9e809f 0x287437c804f053a) (w 0x29ec51c8a571202 0xefc70282f6809f 0x2204125c2131d86 0x2cfc06c837b02ee)) (q (w 0x1acc25084ef168a 0xdea17bc2e705fa 0x13c17382fd002e 0xc944dd86f905ee) (w 0xd3c31482c914da 0x4341d989d9070a 0x2a9454883c101fa 0x16a453640178152))) (q (q (w 0x32fc79d829b12aa 0x5c54386f914f6 0x8444ec83851472 0xdea00bc0a9154a) (w 0x36407088810496 0xb9c17e8177168a 0x3f408686f90782 0x41453686b30152)) (q (w 0x18a40548211002e 0x5e05480fd0212 0x13e29584971899 0x41630385f31035) (w 0x2a9435c813f1549 0xb9c3c6410981fa 0x29b407e810d027f 0x5c05486290212)))) (q (q (q (w 0x42606c8880802f 0x5e05480170655 0x264a054c1b30f89 0x2a400b41b39eca) (w 0x2bec3e240a981fa 0x32ac0de86568423 0x25bc4bb89710aba 0x92e39387290652)) (q (w 0x2764125832912cd 0x84600b80fd0422 0x92e5168063146d 0x25b214dc0630d95) (w 0x5c108829b1c06 0x1ca400b421188be 0x1a542098a968537 0xb2603180290622))) (q (q (w 0x17e44a483571b21 0x263c67885c91cc2 0xb245338a6514d6 0xf046c08bf71622) (w 0x1f4c64181e08593 0x1a541738a971776 0xf0403180290622 0x362c2f4866080c7)) (q (w 0x22ec42c881f176a 0x121c3198c81117a 0x117400f41e18b92 0x29ac0de81e114d2) (w 0x299c4748a0514ca 0xb244ec86c500c6 0xf0414d87270496 0x844054801701fa))))) (q (q (q (q (w 0x3644541406392ca 0xd2c2fc82b113c2 0x1b1432c81b30b92 0x7c20b854b113e) (w 0xf420d9c7290782 0x152c4c4834b0562 0x6f445f87f7003e 0x6cc5178a311956)) (q (w 0x3f41e08f0913b2 0x5c10887290152 0x241c2758b448153 0x43405487c50d4e) (w 0x113c07e821100c6 0x23cc07e8211021a 0x84403180fd0782 0x26ea031c0631c06))) (q (q (w 0x1a5434c8a990292 0xa419489790d26 0x5c07e810d14da 0x4fc4bc401780c6) (w 0x43419283291376 0x5e00b806301fa 0x4ec2b08b6f1b75 0x1ae43c840298d8a)) (q (w 0xa5c6528b1280c7 0x1a9c1738ca70102 0x91431c87aa8103 0x3f61738ece8153) (w 0x343a09fc0071119 0x2dac00841498a56 0x7861ac882e8367 0x7c42c842119302)))) (q (q (q (w 0x5260a482d70b2a 0x7c61718241171d 0x92e66b86b914b5 0x240214bc6bd10dd) (w 0x14ac2fb429b9db2 0x214c6fb42c98d7a 0x2c44ad42f7851a 0x3022188c99f1336)) (q (w 0x4e40b387a10076 0x31c36186b70026 0x360418840138a7a 0xcae00b810d0652) (w 0x26fc4ac836719d5 0x1ccc553434b8dae 0x1baa1c2ca8b1546 0x1aac62743b38c0e))) (q (q (w 0x10f21dfca8714f6 0x256469980d5102e 0xd2c4be890b137e 0x1a1436b86d90db6) (w 0x1974211848e8697 0x1ae03582890cbe 0x108e19287c51375 0x22cc4ac80b112a9)) (q (w 0x94222fc32f06ce 0x2cc05781e90892 0x117c1a18341060a 0x2be17483210696) (w 0x3aea1a0c5e304a1 0x1e621a5c3851c1e 0x12ec289806b104e 0x22ac01d80c7106a)))))) (q (q (q (q (q (w 0x14f437588ad103e 0x15c02d83a30306 0x1e9c0b3816b0306 0xd2c2fe86eb1162) (w 0x14f4063832f0536 0xca421180af078e 0xdf41958257064a 0x2d1a02dc10d002e)) (q (w 0xec3d5856b19ce 0x19e41f1867d092e 0x1bac41a88ab115a 0x412035c53d018e) (w 0x332466d85130f36 0x1e9c01d891b1816 0x273a0c1c8b11156 0x181c2f98183052e))) (q (q (w 0x1ae063801700d6 0x5ac21080590095 0x4143d38c390ed2 0x155c41a88370cde) (w 0x1ac24a8c3d166e 0x484048883b05ee 0xa3442985810f16 0x2892025c53d018e)) (q (w 0x12c50e89630162 0x2441d182890506 0xc6c0728121004e 0x214c0c58ddb0b02) (w 0x16c14682f70f16 0x108c05780c70a7a 0xcac12b83250652 0xcbc1be8017021a)))) (q (q (q (w 0x205c671402785d2 0x9e1e480268097 0x2d2202dc53b0765 0x9a035ca0911da) (w 0x1c7452f40278786 0x2af417b4091802e 0x2be0de847106b2 0x2bc466879719c5)) (q (w 0x1b417483671b12 0x10d4219807100de 0x297c36b88e5086e 0x24452380171556) (w 0x31c17b40af94ae 0x6f4057894506b6 0x11c452b8091148e 0x25e2013c37d004e))) (q (q (w 0x40c3af409182ee 0x19746388090815f 0x60e26983bf0c56 0x241c141c0f50609) (w 0x170c51c429b92f2 0xcae17387d31532 0x22b440f865d08c6 0x18ac2fe82b10dca)) (q (w 0x15d426983bf1d76 0x15d475d432f9336 0x18ac195865c870b 0x2f245d085550e22) (w 0xc6c4bc80e50fa6 0x22b441c881f0652 0x17f415886e5114a 0x266c1978a7b070a))))) (q (q (q (q (w 0xb9c35f834f002e 0x2cbc0c1432b8d5a 0x167477641838dca 0x1c8415b81830bce) (w 0x1b7c00b80911d76 0x55414d40918aea 0xcac048832906ea 0x276435f834f021a)) (q (w 0xfd2048c9bb0d5a 0xc6c53d8bc901ca 0x2a6435682e702ee 0x1d1432281838fb6) (w 0x155445287111072 0x6f429889c50dce 0x1b7c1e08091150e 0x1ab44ec86bf069e))) (q (q (w 0x178c13a40919376 0x377c32582cd0bbe 0xca44bc87d30776 0x3aec19783bf0ca2) (w 0x29ec17389030aea 0x15ac04588ce84eb 0x9d454382f70b02 0x59c61e80550282)) (q (w 0x1e9c01d885902d6 0x14f445888ab115e 0x25540d780c71a52 0x240452b89bb0122) (w 0x276435f834f002e 0x25dc40b80108123 0x12a13acb130206 0x12e17383211556)))) (q (q (q (w 0x22bc42c8be112cd 0x25c40de85310dce 0x40c00b804b0537 0xdec58a42f79626) (w 0x1c6c17b82748643 0x2aac4ec86bf069e 0x3a9c0254275802e 0xbde6b28b368097)) (q (w 0x5c025896f12e2 0xcbe59b88768657 0xf0413a832b0641 0x1c7435f834f0dbe) (w 0x25da13ac09113b2 0x38a190c10d0162 0x40c58a8b4506ea 0xe1658984af021a))) (q (q (w 0x2cda1d1c10d0161 0x25c449a83b3818e 0xe1419583a312de 0x1c7435f834f04ea) (w 0x1f14194809113b2 0xe0c1c0837d0122 0x24601389d906fe 0x12e4df804b154d)) (q (w 0x12c13ac32912f9 0x29fc24a8bff12b2 0x5c55389d90192 0x15ac6b28cc88097) (w 0x28f45a78759109e 0x14c452f890909a6 0xbdc53f432b9516 0x22bc01d88590656))))))))) (q (q (q (q (q (q (q (q (w 0x14c437389c51156 0x12c17bca8b037a 0x26fc4ec86bf069e 0xe0c1bf8091002e) (w 0x9c1be89d90702 0x15b438e8b688097 0x1a343e98685102e 0x2ffc07a83008123)) (q (w 0x108c048804a8657 0x1254195409186fa 0x2764048871d14f6 0x1a343428817004e) (w 0x2461be84230096 0x8a40bb871b0641 0x1b7c1e087448643 0x43419086510162))) (q (q (w 0x2a1c5648b368643 0x24419080b114f6 0x27641a786b7021a 0x1a341be8423004e) (w 0xc863ed80918096 0xcae048871d0fb5 0xca41c2c71b12ed 0xa6a190c0910642)) (q (w 0xcac1908329069e 0x276402586b70122 0x19cc5ff4091804e 0x2a7450f81608537) (w 0x20e4194897d0fa6 0x267c2fe86e5114a 0x12545ff8959180e 0x1ccc55180c914fe)))) (q (q (q (w 0x39400b89dd069e 0x27741a782f71626 0xdfc4df8aa7002e 0x2444ee83810706) (w 0x9c025868d0d6e 0x1aa013c37d002e 0x14cc0b3404b9486 0x7bc1008c6e80d7)) (q (w 0x326006815e8123 0x57e38b8713150d 0x3220b0c00b1d41 0xa5432540c9889a) (w 0x2dfc51d41ef8bc6 0x2a94058897a8403 0xde43898268852b 0xc8638b8a8685ef))) (q (q (w 0xc6410987b314f5 0xcae17389790d5a 0x2b7c38885d10c95 0x2c7c55685810aaa) (w 0x15c3b243bf8a66 0x5ac25d840f0032 0x1e9c5608c390242 0x217442988390ec6)) (q (w 0x1c5454f83bf10a2 0xc84299832b0d36 0x31c3e983bb1532 0x295c50e890112f2) (w 0xc6c0728bc712aa 0xe0c38986ad05ce 0xddc4ec83110702 0xb9c17b82fd06d2))))) (q (q (q (q (w 0x108c1e183c906fa 0x4340138329052a 0x2e445a42f7802e 0xbdc00b8aa68173) (w 0x5c17b8e448643 0x27c40b884c8657 0x43437b837903b2 0x2bec5558bc7095e)) (q (w 0x27e58981031552 0xcac04f86f31629 0xdf41e083210e52 0x5c53f80271552) (w 0x2c54195409f85ee 0xbdc554809f0de2 0x325a04fc017004e 0x12bc08683211556))) (q (q (w 0x5c01382f71552 0x2a1a013c09f09a6 0x114204fcaa5051a 0x3aea02dc05b052e) (w 0xc62081c99b0562 0x20411241d9876a 0x8962e289fc8103 0x1b1a146c52f02dd)) (q (w 0x339c3408339030a 0x22943ee804f189a 0x1afc37388ab0076 0x160415782a11592) (w 0xec42c83d118d6 0x22c445588af0fee 0x255217bc9c50dce 0x2d2c6b84321993a)))) (q (q (q (w 0x240422e8a990b86 0x276435f8a1d14ae 0xcac29d8ed48657 0x1b94455803b009e) (w 0x46c51c89d90d7e 0x2b5c2fe81a70372 0xf042ba8ebb0206 0xdd41888979004e)) (q (w 0xd9c4ec86bf002e 0xc8414a895504d2 0x40e08683290846 0x2a1c0de853105ed) (w 0x276418886bf0206 0xb9c14a836706ea 0x295c50e832104d2 0x5c08689551202))) (q (q (w 0x40e2118329004e 0x6f44ec86bf15ad 0x25c40ce86f512ee 0x1c7438d8295126a) (w 0x108c08187130162 0x40e013810d0652 0x334a08dc8951471 0x2ffc24a8a7b16c6)) (q (w 0xb9c0aa84af021a 0xeec16e419d8846 0x6e60f18336834f 0x17f445580130621) (w 0x2ffc41a803b13b2 0x6bc00b810d096a 0x4e29e8329018e 0x25e400984950ed9)))))) (q (q (q (q (q (w 0x2da453d40138652 0x6745ff8213092a 0x4c1da870f13b2 0x15d475d89790846) (w 0xca438b8295002e 0x2762009c10d0206 0x86c3e983b5033a 0x108c17389790026)) (q (w 0x40c1948717052a 0x96c15f4013821a 0xcdc0b581a104f2 0x22c434087dd0f4e) (w 0x34a435f8bff114a 0x1f4c0c1419d818e 0x2540ce89d9076a 0x20ec42983d10b02))) (q (q (w 0x1d1404f86510fde 0x9c1e0810d052a 0x295c48080c7035e 0x108c173832912f2) (w 0x28e204aca870a66 0x152c54f83110e86 0x2a1c29980950e2a 0x43421183290026)) (q (w 0x40c0d78027002e 0x2560638aea8027 0x121c75587130529 0x25c438d897712ce) (w 0xca408180c70e3a 0x4e009810d0162 0x19f43c8803d0181 0x172466c85910cee)))) (q (q (q (w 0x19dc117403d87e6 0x27e2fa85c91716 0xf2081c3791a59 0x3a9c573403d8bea) (w 0x60e1b382e70fc6 0x25420786771bd1 0x256405e8a7f1b5a 0x1d040ff8b4509ea)) (q (w 0x3b1c58a86b50306 0x2aa4555890b021a 0x2a8c37d8a9d0b86 0x13d42714183947a) (w 0x1bec35a81830e82 0x25f422784230782 0x2a9c555810d0652 0x2a2a0c1c0170026))) (q (q (w 0x256451e87290e0a 0x152c4cf82b10206 0x2a9c2278aa30306 0x4c194842312fa) (w 0x4e0138017021a 0x9e37186770c25 0x40e0178033046d 0x4c1a48b150845)) (q (w 0x60e1b3877e8027 0x198a0cec4210921 0x29ca0f1c4870b86 0x189a11bca6509e2) (w 0xc4c5d1425b88ce 0x9e62fa8e8884d3 0x308a14ac5f514cd 0x1cc31f42bf95aa))))) (q (q (q (q (w 0x1c24348407388e6 0x11fc245862e85bb 0x1c4438e857085ef 0xc4e1e281c08623) (w 0xc861738d4119c5 0x27dc4c183531381 0x180c5db42118422 0x27043018ab68657)) (q (w 0xe064f789f71306 0x260a057c2e7015d 0xeee00b899b0e56 0xa7e11f829f04cd) (w 0x1e9c3e382ab158e 0x180c35f86e91162 0xefe0d8853906a2 0xe5c19b82850e01))) (q (q (w 0x29c40098932872f 0x20465343c3802e 0x229a040c2e70d4e 0x180c29443c58c5a) (w 0xce40c28702878f 0x1ab40ec43c98732 0xf8e2ae84da83b3 0xfd65608ad518b1)) (q (w 0x278c1f985a113dd 0x31c29e84bb07da 0x13642fe819c8843 0xc053805f0242) (w 0x208c42481470ad6 0x206c04687710f36 0x115c33786790d76 0x1bac37381850116)))) (q (q (q (w 0x5ac694870d052e 0xec3d388ab00d6 0x16045708421106e 0xfd441d878b10a6) (w 0x14f406389e513be 0x17bc37140038362 0xd7437541218d76 0x268449e41478bfa)) (q (w 0x1b7c1ae8211030b 0x6144e0419d9306 0x1b9437586bf0a72 0xd54781893c830b) (w 0x6760ce8d811382 0x6740ee8ed7030a 0x27cc07889e2830b 0x27e40ce89ef0e66))) (q (q (w 0x27ac35189f10e3a 0x27dc078c6b50d4a 0x396214bc5010e52 0x6740c2870d0bea) (w 0x27c410f8ef08843 0x434a8c0d1af2 0x10844fb8c670df2 0x27b45ec803b1156)) (q (w 0x24f443c82eb052e 0x27bc05e80db01a2 0x13e41738098852f 0x10860008c0d1af2) (w 0x21472d44518e26 0x17d472b4085833a 0x12cc01d88ab030a 0x309427c89eb092a))))))) (q (q (q (q (q (q (w 0x27dc298808513e2 0x27b421086f908a2 0x3c2042c9e307e6 0x278c14b80850a02) (w 0x1ca44fb40f193de 0x278c14b808501e2 0xa945a4408593de 0x36ac04240f18572)) (q (w 0x66bc8000810b 0x21604281e513d1 0x396a0c2cbf50dc5 0x27a20cecd2b030e) (w 0xe0437388e70a62 0x27cc39382111cba 0x27bc6b28bd08423 0x22ac01d89e312ca))) (q (q (w 0x34ac25785310422 0x84672d8e5d0d72 0xdec10885a913d1 0x2582108c9f30e4e) (w 0x7e4d18327003e 0x2144f9844f12c1 0x245c1088d4f052f 0x353c48b4211810a)) (q (w 0x27cc38d8e550002 0x84458a4001852e 0x2bfc57240018002 0xa5e4338cee8423) (w 0xc152c3671279 0x34ac72e89e9162a 0xae604289170002 0x2c2c1c0cdfb13d5)))) (q (q (q (w 0x27bc3e188af10b2 0x24f429c81b111ce 0x34ac72e82b90cea 0x245c00089831cb6) (w 0x21448b801f010a 0x2d4471088788003 0x39744c180010692 0x15741c040019aa2)) (q (w 0x6c429c86b9138a 0x449e800313d2 0x39746958e5b191e 0x245c00f8085122e) (w 0xbac6034001810a 0xe0606a88790573 0x245a001c0031279 0x2c2a210c085003e))) (q (q (w 0x1afc16a445190aa 0x39424984e888af 0x117e577887888bb 0x22bc06387610975) (w 0x2282231c53d0dc6 0x143a233c6230c22 0x1b1468a447f81fe 0x9bc59989ea8927)) (q (w 0x27b400089f10832 0x1ca44f1808513f2 0x125e3898b99184a 0x80e31a82030b5d) (w 0x1814135845b0b31 0xf9c1f584c888b7 0x1136226800f001a 0x4c20f2c1e51c61))))) (q (q (q (q (w 0x146c4cc44c981be 0x13be3018e9c89c7 0x280a294ce251dd5 0xce45c7813b027a) (w 0x13bc677452f8d8a 0x152e29c814689df 0x3e625480f909d1 0x2fa22abc00113e9)) (q (w 0x2b545e1456b968a 0x17242c8459596f6 0x7dc19545d18bea 0x2aaa195cad516f6) (w 0x10c22f1ca99002e 0x2bd437245e9806e 0xbb443945f38672 0x29a4009892a8bef))) (q (q (w 0x2012302c0e101b6 0x181e178821315b6 0x18461e8837d1d9d 0x22c459b87f714ee) (w 0x18a60db8c230d7e 0x58445a85210d21 0x1b5c23f81d90522 0x21cc534862913aa)) (q (w 0x2f42f1819101be 0x18144a882fd0692 0x1c4c54d82e70602 0x58600b8a9d1532) (w 0x8a40b083291255 0x2a5c15b81608a43 0x5c54e89750e36 0x21ca0b0c0131256)))) (q (q (q (w 0x1ad40c8812716b2 0x24ac3538161168a 0x21942e841618026 0x345c45586770c0b) (w 0xfcc2e485f50dd6 0x14c438d8a35152e 0x5844f84629951a 0x148615b852082c3)) (q (w 0x2a74290871b152d 0x28d2290c975002e 0x394c2fe864b9d12 0x195c59d892a8caf) (w 0xdbc1b68951132e 0xd24353852113e2 0x5c4f845219536 0x113c54b4657953a))) (q (q (w 0x24ac4738a8d04f2 0x2a6c2908a3515a2 0x113e2d489510692 0x27c400b87131539) (w 0xa2227c44f06e2 0x1c7c54e43998732 0x24ac27c8a77030e 0x2a5c5cc8a351a9a)) (q (w 0x27544a88a9b0e6a 0x5841af836f06e2 0x5861a4844f14d2 0x2a0c39b871d0cad) (w 0x2a6417382fd02c2 0xefe0fb83be82c3 0x2fca227c03b08a1 0x4ec19c44518a66)))))) (q (q (q (q (q (w 0x6b60d6816a8a43 0x17de5a885f705f9 0x2a6232bc7351531 0x8c13546598e6e) (w 0x14fc15984850eee 0x1d5c046877900b2 0x2124425884f048a 0x15a45c781f1072e)) (q (w 0x5043ee8b190f8e 0x22c4457813b027a 0x7745cf85f3114a 0xe542fe86bf05c2) (w 0x12165278a1511f2 0x16040da815719a9 0x23e47018a69146a 0x22ac01d8539149e))) (q (q (w 0x2a5c2a588af10b2 0x9140a0860b1532 0x2e3c1cb8dbb0e02 0x22943ee8b190052) (w 0x35ec1ca84850a96 0x25441a48a1511f2 0x5844db82e106de 0x2a5c1af89d50d7e)) (q (w 0x265c1b88a9b0cae 0xa653b85f706da 0x55e54e871f1531 0xd2432540298052) (w 0x2a5c2fe836f12a2 0x265c1b88a9b0cae 0x2a0a242c5f706da 0x36f2242c4850e4a)))) (q (q (q (w 0x2a0c29c855d0362 0x1afc1b789510cb2 0x27541ca80290d3e 0x2a740b089b706be) (w 0xdc454d892b090a 0xfe42c644858bee 0x7c412280051576 0x4f406587dd171e)) (q (w 0x17cc60088a50ac6 0x34a457b8be3173e 0x1afc170853d092a 0x161ca869f0bfa) (w 0x23e4002808314d1 0xd245278a1511f6 0x195c54b836f12a2 0xdb44cb83711536))) (q (q (w 0xd7c4ea84850052 0x160b089b70bee 0x2a0c2a58b9d1dd5 0x5844db8395000a) (w 0xdbc4a8835f13aa 0xdb44cb83711536 0xa432b8a970bee 0xd4c0b1400582ae)) (q (w 0x20e3628b4c8053 0x1b8a0abc5fd1401 0x18a20b1c6bd0a4e 0x2a0c4ea834f12ca) (w 0x27c400b8a9d0e3a 0x12165348a99000a 0x2a6424287131535 0x144f88017153a))))) (q (q (q (q (w 0x158e192892a890b 0x144f88161136e 0x2a642f184851676 0x9b4242c00513e2) (w 0x26dc59d856284db 0x144f885e302c2 0x4e43d183d082c3 0x1e9c455806b00b6)) (q (w 0x20dc01d855f0fde 0x12546058db507ea 0x29da02dc1b70a66 0x29a4009892b17b6) (w 0x144f885e302c2 0x1c4438d81ee8ac7 0x16c6da833f0aaa 0xd944cb8563092a))) (q (q (w 0x285447c80bd05fa 0x254417d86d7149e 0x3c2454d82e91342 0x1c7454184850bc6) (w 0x58453480131256 0x144f88017153a 0x13a002ca9904da 0x14c420d404f8d7a)) (q (w 0x3941be831a80b7 0x20e458c84d71dd6 0x21a401341618aba 0x128416d4027915e) (w 0xa635f802883df 0x1e42136c6690b39 0xc9c4dc42db90ce 0x240a17dc92d12ee)))) (q (q (q (w 0x35146a0433f8d4e 0xcfe469833f11a6 0x22a220dc1031195 0x240a242c2e906be) (w 0xc9c09f45638e36 0xd40198da8827f 0x5c72545699206 0x2400385631216)) (q (w 0x23ba2b1c6511206 0x225c2b9826f1e4e 0x24018800703aa 0x240c03e8035005e) (w 0x14470813f1216 0xd401980090b6a 0x1104326843f067e 0xce2b188ff00fe))) (q (q (w 0xce019871f1205 0xcc43c8323067d 0xce20d8009000e 0x3c6409fc2390965) (w 0x10620eac3f30a62 0x191400242398b4a 0x106e2d880048833 0x1221fc5b70009)) (q (w 0x169444c44418b6a 0x163635180048ac7 0x122d8c6af0009 0x86c00245b58d52) (w 0x16de32180048437 0x1210fc21f0009 0x8640024215842a 0x88611080048433)))))))) (q (q (q (q (q (q (w 0x122f1cc2f0009 0x88c00245f78c8e 0x18a661280048447 0x122dcc5b90009) (w 0x3234002439b8736 0x104e20980048c87 0x1205ac0b50009 0x169414846098c12)) (q (w 0x11d623a80048523 0x12322c6d10009 0x15bc00246479026 0x192e2d28a1e8adf) (w 0x272a32bcbdd0009 0x1ea400246598b4a 0xb1e16380048cbf 0x12334cf470009))) (q (q (w 0x2cc400246759c26 0x1a4e44f80048d0b 0x1e720f7c5a503dd 0x16cc00246a38b4a) (w 0x1aa63e980048b67 0x12357c8450009 0x2c1400246c7975e 0x154e2a980048d97)) (q (w 0x202213c4270009 0x15a400240818b4a 0x213438e8902800b 0x240038879002e) (w 0x27622b4c9030e6e 0x3a446c545a586be 0x216c002859b0bce 0x14c41e08e4b195a)))) (q (q (q (w 0x223c35c8569112e 0x240c38f884d0e56 0x12368c009000e 0x1c2b4889704de) (w 0x1a9447140058012 0x2234002887709f2 0x1c7c725884d0da2 0x2401880070782)) (q (w 0x15a4481807d006a 0x141918878800b 0x1d45b088430812 0xcc19f807f00fa) (w 0x160048007108e 0x2d72019c3271119 0x240c017803109fe 0x14423833f0066))) (q (q (w 0x1608180070012 0x75433c867d0309 0x14c42e483f30bea 0x19ec3408c00800f) (w 0xbe08384e88013 0x213419480b1108d 0xc60868881002e 0x15f2019c7350c85)) (q (w 0x24e201ac56102fe 0xa5453540759cee 0x1fe27c87ac80fb 0x21a081c3510a5d) (w 0x141d34087800a 0x5fe00282c4820f 0xeb20c2c0050779 0x1427341d5800a))))) (q (q (q (q (w 0xb16002843c852b 0xfaa0a7c005029d 0x14224433f800a 0xeb60028446874f) (w 0xb0a1dec00507cd 0x1467142c3800a 0xfae0028d9c87cf 0x2502204c0051021)) (q (w 0x14724443d800a 0x11260028ae6888f 0x1ea273c00512d5 0x14786407b800a) (w 0x14be0028e3689d3 0x377a0e2c0050389 0x141634569800a 0x16002811c858f))) (q (q (w 0x47654f81e51259 0x190e25085b10d21 0x2c126836b02a1 0x39746058d2a82a3) (w 0x7bc59d8baa86d7 0x1a9427884a10a3a 0x7fc71689d683df 0x24b417d8ec71766)) (q (w 0x47228ec9b914f2 0x38e4695851d021a 0xbea28ec4af0782 0x2a8c5558b3b0162) (w 0x147628e89f3002e 0x1b4641c8acb1a49 0x132228ec8e70a39 0x24b40cf84c989fe)))) (q (q (q (w 0x1b664288d7715c2 0x2c4c54782691371 0x2c64381837d0a3a 0x28dc20786d91596) (w 0x134c34a86b901ca 0x397469582698aba 0x3ac4968dff12a6 0x1ad455586a71372)) (q (w 0x380c53c83c10c52 0x104a36cca6b01ca 0x380c53c895304d2 0x397472d8eb5150a) (w 0x29e407589b90782 0x10460d42699c06 0x13ec134892c8db7 0x9a625786d909fe))) (q (q (w 0xf601e886700c5 0x304417e82eb1a05 0x283401e8349129a 0xfcc23188f1148e) (w 0x21a01ec6b90bea 0x3ec18b46d981f6 0x1972378c3d509ce 0x75212fc26504be)) (q (w 0x1a42132c427009a 0x13409a46f385e2 0x4d60f88102809b 0x2a2237acb0d112d) (w 0x1bd407146f79b42 0x1bdc00d8d0302aa 0x399454483710ace 0x201200dca8906e2)))))) (q (q (q (q (w 0x315a04dc2130136 0x2c434146f783ee 0x2a243898a8a8d07 0x2a1c00d89ed002e) (w 0x27b408686828037 0x7ac10846838e3e 0x10fc11187090b42 0x7ae350841b0bee)) (q (w 0x7be314823903dd 0x25c42e18781083d 0x236c39a851d072a 0x3c140508b991366) (w 0x103c00d86b9021a 0x5c4f686291462 0x1a0c0f78a731516 0x7bc43d83ea83df))) (q (q (w 0x6c1c68a8a83df 0x17f4156871f150a 0x2534542899306ba 0x6c75a8735156a) (w 0x27b2108c2e712e2 0x236c2e382110652 0x2a2a108ca3112e2 0xe3608680170162)) (q (w 0x170c0508395083d 0x29246958bb30d72 0x26cc0ff838d13da 0x6c10888e71d8e) (w 0x8dc518840f021a 0xc02108c4af03de 0x5c4f64237898e 0x1c242f08a8b0066)))) (q (q (q (w 0xa04348438d8b1a 0x163420d838d097a 0x7bc27884170422 0x7fc50389b283df) (w 0x1140868231064e 0xe3643d83008423 0x107e5a8836d1d61 0x106c3dc862b1d71)) (q (w 0x2a141c6800b0422 0x173414084f1082e 0x7dc00d86031462 0x16340f78a8112e2) (w 0x131e00b8a8a8423 0x194438d851d9a56 0x34aa108c9930422 0x264c10882ad0552))) (q (q (w 0x2d441c6421192e2 0x107c4d945f786da 0x434108838d0cbe 0xe32108c28109e2) (w 0x105c14082110b66 0x1472108c62909e2 0x2d4437a438d8d06 0x8340c588d6883f)) (q (w 0x38ec6408493199a 0x22940f98acb1632 0x2844c982b30546 0xdb42eb81dd1d32) (w 0x291c20f834906be 0x27b434a86b911e2 0x18cc00d85f5002e 0x317))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136902083477568),(1,475416127804673910423859724313),(2,8117540287063797285021),(3,4612194980717128228937),(4,37782916774054981961932820),(6,128657491853459),(7,128657491853475),(8,131952268165232),(9,5704785945),(10,94905178138069340432818202),(11,1040449),(13,15033401440),(15,1121501872545857561),(16,14093884494344469831742),(18,127241951433774327643832325),(19,1059714456729599077424986136612),(20,1711436585461309485),(22,1477237857751474183),(23,609131789255712101706524459154),(24,89070240276505),(25,76775977132091824433274982),(26,945892580172179116144766713887),(29,3449173),(30,37222298701505702293467043496421040153),(33,99135754568056224639950865),(35,9740061028098951421956),(36,9740205143287027277828),(37,529870376669163829950157144080),(38,7969754636150751019153),(39,562999986905120788),(40,972869888757645460),(41,11275534473),(45,14020088499304699232315),(46,1582216129874555527191914881269764),(49,14020097521898996146236),(52,14056927944257059758112),(53,703179261901438377002587602964),(57,311994743918519630106273644550),(58,103366307266588),(61,14430150809),(62,8855464092652247294036),(63,9408960992109875617945),(64,616558823847733784346348396647),(65,14093884494344268242999),(66,136902083813440),(67,11678236816),(70,14499618272979467206722),(71,16711876807),(72,15237474508084322050083),(74,12544348967910376710169),(75,12617719836),(76,7969961814379671527572),(77,9408663734191557730457),(79,309519165702383344790020784148),(80,16711630906),(84,8620338555198160893675308820422701),(85,58337681405925716353327257),(87,118210252169363),(88,140204444033176),(89,7010587004609114628248),(90,8855513616307981541478),(91,886468435086361993005005873190),(92,77076917161775289605742762),(96,266421884743334269874449421134515372553545868600614918),(100,9224480051020600803506),(102,1116995521924661276),(118,14227898452),(119,14295441469),(120,18777495598732707710884511605890203654),(121,10256777031044749778962),(122,136350314700828),(124,9076770979995400216723),(126,118210252169369),(128,7748456757111532191891),(129,28683385836118142332270315980964047803659843584004),(130,123315045777652445849600045),(131,106115691405456),(132,136353737359509),(133,963870386419851410),(135,7140255034235639892578951104208921),(136,4686035998007800537113),(138,309521886228262379271869661201),(140,812112846981141677038440226837),(141,13135198732569329573973),(142,1080970020957880344),(144,1711436585059000412),(146,4685981958111746170921),(149,10805747849),(153,12987016787981436035104),(154,28683385836118142332272794581310229677458281512964),(159,304565894498710824090092585028),(163,14020088508101261893661),(164,266421884743309767549864571620832230993162666822909956),(166,57430913249726052638556307),(167,995415926790119594),(168,75565907353110007013286051),(171,111225787599528249327460393),(173,139650594447486),(174,12986944728736519659541),(175,17114832992),(176,68626385208298636513041371675486773330),(177,1711436585126076507),(178,279804977834492407918379769892),(183,12544240884268099280916),(187,1117010917840052393),(189,1585320401322631191),(191,132503030833310),(192,124826276857169123924820030),(193,12550643796),(194,140200551833744),(195,4686035998007800537148),(196,13134563722822712401961),(197,5050874652826851662363135677562920),(199,9076622340864248823952),(200,1253523),(206,75260244461480086239445052),(208,703177749821822150881258446868),(209,7221379652282700511306904238661652),(210,123156175200352),(211,631421962669094798853391327398),(214,703177749821687039593298403340),(217,1080967275534819440),(220,777463219196383572383053946915),(224,1582186419313723367543556622385158),(225,1947304454500553425822304321011718),(226,106114550341785),(228,6235706646178032681105),(230,16644743321),(234,106115691372688),(236,1148520721599053990),(237,107598235323386772274356229),(238,1711437685778645052),(240,1135009365041324077),(241,111225344855151933546635312),(242,1121502420355907668),(243,124825206662251983023669283),(245,631424684117383112208149708902),(247,9187509996181621833753),(248,94905362591999278646140963),(254,163421384845592134983488684036),(256,623959260669658789606316154921),(257,886400735609443500037578809385),(261,108203030288100962167349295),(262,10846928735012546469922),(263,136351657033793),(264,9187487472128721944601),(266,92919941062758),(268,96218610196582),(269,100616656707686),(271,100616522457190),(272,100617059360870),(273,9187370361500409806950),(274,13134590743870720811049),(275,12987016787981905403921),(279,2535603291982036217571384077287444),(283,119311307415730),(284,1630311),(293,1720513604644421711),(295,34155881083312061513179161),(296,128654404575399),(298,128655344099495),(301,9298240007368016109740),(303,111225344864159680141041701),(306,7121267464102697050214),(308,75264487667538881554546711),(310,16175112401),(311,4685981958111478079561),(312,6936818041613744103564),(314,1144006672785088537),(315,1603340847951945795),(316,309519165702428374188352053273),(320,15033852000),(321,136352059637788),(325,309521886228262385869476298788),(326,12544240887016878350356),(327,11953940565911115702281),(328,94019519832167),(329,309516143387834308217084026888),(330,999917878962176150),(331,14056981990751726837801),(333,4612221993516248834073),(335,742796666782232786991896141860),(338,864795044853841948),(339,1135024216703516796),(341,742796666782169733297973993489),(346,125358822826132),(348,11611168925),(349,13208620927740382339173),(350,1582186420220897410657437207363590),(351,1878069770600275997),(353,106114751766686),(354,13758644370),(355,7121267468501817434214),(356,15827869416879370706970),(362,15237560108916392214578),(363,250093812170447533423001124868),(365,13171538285659834589244),(366,1148553160950431922),(379,4259615215970149929739173861203024712002945030),(380,131954013085808),(381,1080963977402581104),(389,9371635109465061597245),(392,5172633494215527789315502309359774),(393,12961250901750548473411021536191709190),(395,104465886920854),(399,106390158108042179981795401),(400,1126035159055089810),(405,126035128849273409461657641),(407,4340836791884590585378657914028052),(415,14161297554),(416,131403183644839),(421,8456634464),(437,102767881650242080219856916),(448,864786246748250176),(450,1148554805452341288),(453,1121521665836261524),(454,1121519460034543641),(455,314474553079782138634568073261),(457,119686534117683002794442758),(459,7748657933327505630536693407170607),(460,945881095376780154737839562781),(461,1108018015256232038),(462,132504104542374),(463,1582186424452580546205703156662278),(465,140204444033049),(467,15771910290),(468,309521886043794948981476851748),(470,14698168466),(473,309521885637903525115114790937),(477,139099764678700),(478,13221773458),(479,11419107861322724522003086430493069305592831705094),(481,139652205051969),(482,108203214796076295335501894),(483,309521885785499995703800602660),(484,7748657933327505630536693407170591),(485,968374537145335961),(486,9297983254902872915992),(487,1117009816449130645),(496,136351991562268),(497,103367843581523604846198806),(498,115758447680766126273667110),(499,1126035158719545490),(500,13355991186),(501,14497259668),(506,15385147558010426982420),(507,2150185509078721673959301611405318),(509,9372067521001866379348),(512,11953868503918762827780),(513,11953940561512800755716),(514,11953940565911115702276),(516,132503030800542),(517,1026939476592181396),(520,179226167279687),(521,136901479964774),(522,3763523139640452431888),(523,1753287),(524,140203907735654),(525,135255903748198),(526,58492968690803916469930165103328043077),(528,136902084051008),(529,12214345753),(530,1589839396126556220),(531,104465886945382),(534,16577388646),(540,14942340130748496445506),(541,314474553079800153035560886345),(542,7932969247040450445456),(543,135253219131494),(544,130855172620390),(545,99136086636484344456749124),(546,1139547057113210924),(547,990910679573217442),(548,76776087812529877069086866),(550,8634067138275356352716),(551,12581251468755078930464),(552,12986944723789992402969),(553,8264843975289668870229),(555,124826203092707527279206450),(556,12544231877068844466196),(557,7221280614359363798183568682098724),(558,9076770979995399643159),(559,864786247083860032),(561,37783433354946640403996697),(563,8744788135112649056320),(564,15369609357),(565,136351992700972),(570,136903493099622),(571,3006801),(572,279807698323495990643430916169),(573,117109599527069),(575,1148536115030319257),(577,111225344823623436009480237),(578,140200686084250),(580,74356833968547788393504920),(583,12396644407632368042000),(584,12396716465226405969936),(585,14093884494345341984823),(587,9335174016365799931968),(591,14757800630218742456338),(595,140202431144114),(597,137455464046739),(598,16644735076),(600,170161456236168507727740851050985552158726),(603,31133566489239492302782484),(606,125908645748947),(611,139653009899585),(612,1121513415942283414),(614,107599010100150317097787460),(622,65305546110558776927524043133746167844),(623,14020088508100255383581),(625,1080970023374028844),(626,999917878962077846),(627,106114751733918),(628,9224480039473044013205),(629,1080981019430133872),(631,309521885859327508242703425577),(647,140200283398294),(649,10404346509174138716187),(650,124826092304153396034289690),(653,12953428116),(656,777463219196383572383053897757),(658,139104932765849),(660,314474552637028746872188534829),(663,65289927142860925175013524),(667,529884280681270071676941967384),(672,1603406818917769252),(675,138551082582044),(677,14020088508101597437981),(679,1135030266232471708),(681,140203907137638),(683,12885819456),(689,100067035111527),(691,16980123811),(692,9408807852129016725648),(693,136352327958569),(695,108863933407334),(696,1008928926708973726),(697,1144037465621479582),(710,16712130662),(714,1032479775680835256241600561188),(715,1126004373065261226),(721,109413689270439),(722,12953559098),(724,14295687325),(726,13208400238713586335751),(728,16577650790),(729,1121505170209136742),(730,17114783846),(731,132507192090726),(732,1121527162387873894),(733,136346220535877),(736,13134568225872583958569),(744,107599010140682713744089156),(745,13134617770966043172905),(746,9297888682611179692156),(749,1121501872545775641),(750,37726371512884956802973384372658518878577282498566),(753,140203907399782),(754,1130532711032996003),(756,12101681162682389569604),(761,309521886043619291002078380058),(763,8265100717857327915104),(770,127244054709420437833064516),(771,9408663733092046102681),(772,140203706073190),(773,18445188629502782599727253331441336326),(774,12953297049),(776,6490903442700351226527333520637984),(777,107598567396306946577735716),(778,106115087179830),(779,972895729294401689),(781,38387453524891685003911241),(782,89070979162136),(783,609135416070086959987015729304),(786,129755257798720),(788,16711876710),(791,4259615215970149929737662445656066197924478982),(792,153826074712310752356334116195437035700228),(795,1416267480067569535053966754091104943032442886),(798,13503521126143666995246),(799,13503584177088541573166),(800,13503584176538450182190),(801,1126018118638256230),(802,104465886896230),(803,100616656568422),(804,309517654618958859791048974396),(805,139652338999399),(806,1144046262788374702),(807,4612235510914549817373),(809,126941897095542867908812885),(810,38388006967742994066366513),(811,100616656584806),(812,963875881360351296),(815,963870936511217766),(818,132507192041541),(819,999917328065290387),(820,9150557956289231790182),(821,14295916697),(822,954855485616955417),(826,100616253915238),(833,1148554809210306585),(834,9372067517708432359526),(841,108863933456486),(849,72543445085972665941631004),(852,855784546461098086),(855,1121496923871846502),(856,959355791273533464),(865,14020088513048594620445),(867,1108018015256494182),(868,124826276785104381853261853),(869,1107994372266598502),(870,302088503152122026567353647124),(872,1022574139598789424553990078486),(876,824254399589310608),(877,99135754568056224639819793),(878,959370085595840540),(880,1062952328209211555),(886,16980599013),(887,139104731414706),(888,7121267468501817540761),(889,1126035160867201187),(891,107598567364772951415431209),(899,12101532526851584983057),(902,14020097521897922068509),(926,13208332683068834390054),(927,257520848090832965900962103304),(931,2271892346101135253292025345753104),(932,14499438098204019703812),(933,14093884496543493054526),(934,1825580282690812405835944039596036),(935,14647012050793696116740),(936,14794586003383372529668),(937,14794766178158820032578),(938,14610172612439680614406),(940,15089787958356128956422),(941,1148524020133937302),(942,14351918195407746891782),(944,3514709),(947,3252489),(948,3350793),(949,1134999473396129817),(951,212522434562944746281378621978594027842483066687766532),(952,3350797),(953,128451984121095870547787811),(954,14462598659850004201478),(955,129661279064764051601522700),(956,14794640053176776130566),(957,126035018123768025208995866),(958,32702415028987189600061777988242621852080230498310),(959,12617752660),(960,11342643239),(962,3763460089245669244944),(964,3350807),(967,14056563113100126093320),(968,14020088513050473963580),(969,3186971),(970,552159645417589399154955108384),(971,9224227824150619988131),(973,3350811),(975,3416349),(978,12618036868861838139465),(979,3547421),(983,309521886228302927062685524028),(984,124825760334823710345732118),(986,3350823),(989,3547433),(990,3219755),(992,3350827),(993,14020097521898190503981),(995,3547437),(996,136903493345433),(997,3383607),(999,3449143),(1002,532372554574119449421138993312),(1003,13023932792477858709526),(1006,3383611),(1007,3416379),(1010,3547451),(1012,3350847),(1013,10872832079),(1016,267897727131297793740453417331652345778334388377927684),(1017,3023169),(1019,3547457),(1020,139104731414715),(1022,3252549),(1024,3252551),(1025,16980000941),(1026,9408663734191557648528),(1029,3449161),(1030,3481929),(1031,3514697),(1034,14610298737421724516418),(1035,1107989974220087459),(1036,16644538392),(1037,15053020595190753755202),(1038,92366560895079),(1039,3481969),(1045,3514711),(1048,37782326356633139330547744),(1050,37782916742528135302717465),(1052,3383639),(1054,2892119),(1056,103365636931628),(1057,10872832072),(1059,92369849565224),(1062,139648849559678),(1068,3514721),(1069,125355198398564),(1071,89070912028700),(1073,126035128867289459990167588),(1074,3449189),(1078,2393604140929220610521119094079558),(1080,13245334264205453803579),(1083,117658617004118),(1084,105563989098560),(1088,16644325522),(1089,14093884496544902397999),(1094,89070643593240),(1095,138549337931900),(1098,13134568225872584286281),(1101,116559105376340),(1102,12617996332616766644249),(1104,1053962173263904832),(1105,1112493574183149722),(1121,136346489102377),(1123,1135024766056366199),(1124,98417566302248),(1130,108203214755541699262816303),(1134,117659959255191),(1139,136904567333047),(1141,125908645748914),(1146,564532698138107373520033136656),(1155,9076761955202013356184),(1187,1067479020399337635),(1202,1876180),(1218,13134568226422339739683),(1222,1080981566299963495),(1232,12550643865),(1235,92369177813047),(1238,117659958960200),(1249,980554900165229981190756499462),(1260,1523770),(1279,1121512863904530516),(1280,111225344855152482161369129),(1283,74356833937019841417511058),(1285,136355147104460),(1288,111225344864159682825560109),(1291,99136086609449551411879961),(1293,136897654390880),(1299,137455463973027),(1312,100609542119447),(1314,136902150701152),(1316,136897654161472),(1322,1535796200598241372),(1328,125908377247917),(1329,7969754636150751002769),(1365,16712130686),(1367,12987016787980898795549),(1368,12544321954009664102473),(1370,12953469101),(1371,1711436585125773371),(1372,1876077),(1373,2150158270771006118228631549427716),(1376,3416405),(1377,3481957),(1378,99135643833548586854195208),(1379,25942680003081725013854013281011702741382419578886),(1380,1458197),(1381,3383655),(1382,96768365895825),(1383,14295646361),(1384,14295687321),(1385,1080963977402253377),(1386,3416445),(1387,37783433377453643022049312),(1388,1121515614495227976),(1390,16175112365),(1392,12987070831177568092189),(1393,14295728281),(1394,1053968221517553861),(1400,1135007169977524265),(1401,990910679572750483),(1404,1121518367436087494),(1407,1126035161471426738),(1408,3449175),(1411,14056991003448674074683),(1412,111225861386506744800010320),(1413,12987079838376689066016),(1414,14295728275),(1415,117110606282905),(1416,16980074644),(1417,136901949841558),(1418,1540279),(1419,1878069772278399068),(1420,3383679),(1423,12986944728738130567197),(1424,16711876823),(1425,16711868569),(1426,1728660),(1427,120960776315028),(1428,38387305919409498479984711),(1429,14130714927699797540944),(1430,314473646385435442063478226985),(1431,3121521),(1434,2892117),(1435,37783433305408145155653652),(1436,2576145827663652890332513010057222),(1437,136905708183705),(1438,16644538521),(1441,1107991623756079270),(1442,1499284),(1444,2150158270771006118235229424582662),(1447,12986944727637813633041),(1448,1540259),(1449,12617801876),(1451,314473646569911886701293961296),(1452,1107986124989816982),(1453,136351656189993),(1455,12987079838376621940768),(1457,118209782268051),(1458,1540283),(1459,106114483298440),(1461,12617719955),(1462,3219739),(1465,1008904183334305876),(1467,16980123826),(1468,12617752723),(1469,3416421),(1471,34155881083312061513310249),(1473,309521885785355860172880551948),(1474,9076653868811560542377),(1478,1126035161202704531),(1479,94905362591999278646181930),(1481,1148518522240098457),(1482,132502762365064),(1484,16711876791),(1486,3137917),(1487,38388006945223344514359351),(1488,12618104422856248696854),(1489,108203214751036998446268454),(1490,13134581738870691110980),(1491,111225344855152483302244369),(1492,111225344855152483302383633),(1494,37783433305411991768399901),(1496,1148548761762881719),(1497,1581243),(1498,12987016787982039982112),(1500,982944339723124794798035222532),(1503,138550478782588),(1504,135252212498582),(1507,2072827),(1509,1144031961552691283),(1512,12544240884268099248148),(1513,12544240881519320178708),(1514,12617678995),(1516,102762421346442267177754644),(1517,136905708200089),(1519,7969961829224420925593),(1520,12987016787981905764384),(1522,105015307264163),(1524,136352328237097),(1526,68626385290013864731876430773832441957),(1528,125908645748885),(1529,12986944727638283100185),(1532,309519165960714326864380264496),(1533,309521886228293921512698118192),(1534,15532644956004581916740),(1537,15369535597),(1538,15368822853),(1541,12544348973407935283220),(1543,309517654655852345188011106340),(1545,124825649627337670324174870),(1546,118761551593620),(1547,1711436585125814331),(1551,12550774932),(1553,1711436584387567645),(1555,4612172460518827106333),(1558,12138489076939800231958),(1560,14093884498194169839678),(1561,12618104424505784590406),(1562,111225344855152483302449200),(1563,1080989263283986477),(1566,1531274456680013844),(1567,9076798002144061104275),(1569,12987079838376621506589),(1570,1711437685778513980),(1573,8191327264457341984921),(1574,37783433282889047305846804),(1576,968378385771675807),(1577,9076770979996205891679),(1578,544758301753712218434901827732),(1582,16979959971),(1585,1540117),(1586,864753257909059625),(1587,1139547607808327744),(1588,139104932053056),(1589,1531274456545304595),(1593,2576128492272046993798200480104454),(1594,136349642842153),(1595,14093884494345543311407),(1597,279807093712908632553433726984),(1599,1134990677303025705),(1600,14093884496544566927422),(1604,123314344747336099095494722),(1607,1499197),(1608,14093884491596093177915),(1609,14093884482798926413883),(1612,2292179711696774761222180664901661),(1613,12544222866021097381913),(1615,13134568225872584187940),(1618,963857191877664917),(1629,139650594390142),(1630,2576168112700828914875934930616368),(1632,136349642924073),(1633,111225344855148633400934441),(1634,16644538422),(1635,14093884494344469569567),(1637,13134590746069945851940),(1638,14093884496544566927454),(1639,12953510061),(1644,562999986905186364),(1646,16980123831),(1647,136352328237224),(1648,193520556695584),(1652,500914421643819640010762882085025894088710),(1653,12617965716),(1654,139100905013276),(1655,13134644787066249257001),(1656,89070979162196),(1659,193520556802127),(1662,14462814868371346866222),(1663,977398777151930452),(1664,309521886228262383120697229360),(1666,106115556016156),(1668,115457101795695841719967806),(1673,139649990410366),(1675,2535603290470878943056946704973884),(1677,1531305793096949828),(1680,386269332112014665571836854288),(1681,117109935153309),(1683,13134568228071808999492),(1684,1711436583582261277),(1685,136896714637376),(1687,14462751817976563679278),(1688,1876037),(1691,1715922041267961924),(1693,1715922041267847188),(1694,15302287460),(1695,127246378976657376568582212),(1697,869298644414054428),(1698,1466422),(1699,7084252354570109820987),(1700,106390084321065884673318929),(1701,2031795),(1702,309519165554800378403080085529),(1704,12282339485),(1705,37783433354953238614933524),(1706,118761551593625),(1707,309521886228275893918706802729),(1708,102262970490925),(1709,881516070650823149022048067652),(1710,881516070650809633274893770793),(1712,107599010100150317097525289),(1713,4612068861783069401113),(1714,1499157),(1715,309521886228302930912586891324),(1716,14093884496544365551703),(1718,309521885896220999688657412137),(1720,309521886228302930912586727472),(1721,314474553079809162984064254000),(1722,2576168112700828914875934930878544),(1723,12987070831177568067609),(1726,135252682399910),(1728,1532077),(1729,309519166034501308108228821040),(1731,138552693194852),(1733,111225861386506744732852297),(1734,864791744305692716),(1735,864793395318464573),(1736,18777536198219978401174215792364224537),(1738,14056968488198980911154),(1739,1135009372893569078),(1740,846776796376670262),(1744,16980123796),(1745,2576168111189487141387865214869552),(1747,1607853793696514108),(1749,1876053),(1750,37783433260371047692345364),(1755,12987016787981905428497),(1756,111225344864159682825420845),(1757,777463219196379063835288641562),(1758,314473646569853338256736239648),(1760,14093884494345342271579),(1762,1026939476592181401),(1763,1144003376062832766),(1764,972861642219094049),(1766,4259615215139179625607818890244983145778774022),(1768,2535581007550171788191001263603741),(1770,954866485968445524),(1771,139650930024574),(1772,12618104422856248696902),(1782,9371783744745506840637),(1783,292183169190877664491053121606),(1784,37783433354953239219109968),(1786,948297736983371661381382873161),(1788,99136086636478846428848136),(1789,136903627808951),(1790,2150175607069896720337866078683142),(1791,7969952812676565639318),(1792,309519165554746328059786534937),(1793,16711868629),(1795,29319919527918515348176964),(1799,140204443566176),(1800,7969750132551123648656),(1802,1121517267924459668),(1803,11437553315291882373142),(1806,5152044038000525467511848698093593),(1807,4989925902354574382329440137682992),(1809,38388006967746293205270566),(1811,11611119764),(1812,105565130080320),(1813,105565130121280),(1814,38386973832960382815485977),(1816,1121512868400726100),(1817,1121512862964678720),(1818,14020088505352818630716),(1820,136902150701168),(1821,13208440776058035019814),(1822,172879561212315112242957625037848582643718),(1824,13134644792563942072356),(1825,2535603289261842402441629530554413),(1827,1144019870683217945),(1829,1121485377455915072),(1830,14093884491596093153335),(1831,1121512863769985088),(1832,1121513962476322880),(1837,136897654292544),(1838,136897520074816),(1840,7822284272946888998961),(1841,1121490873671974956),(1843,1121528257067319408),(1844,35893476559417857741561012497716887612),(1845,5756068766866727477272),(1848,116560850264148),(1850,14020646996240860422252),(1856,37783433251362199170162713),(1857,13577880060690826919984),(1859,14093884482798926389303),(1860,309519165960682791220285775897),(1864,1661896990164615260),(1866,12617998484),(1868,37783433377474536360345636),(1869,77076917049169904617586839),(1871,12544348973407935168532),(1874,37782916796570231319535641),(1875,1286291),(1876,881516070650823149021578207252),(1878,7231988436749660299328),(1879,954868686333313049),(1883,309521886043731894736724926489),(1886,14093884498194169970782),(1889,1107986125593821343),(1891,11342758040),(1893,1121496371229884470),(1895,968378385771675801),(1896,100616656674968),(1897,14295605405),(1901,1711436585864364092),(1902,136903761911961),(1903,107599010140684363212816420),(1904,131956697014313),(1909,14093884498192760496190),(1910,1135043461647204461),(1914,107599010140682712871411717),(1916,140204578537635),(1917,16711852231),(1918,720660063086346249),(1921,11611119769),(1929,12282208409),(1931,123159530209376),(1932,309521886228262389718572482633),(1934,12953542839),(1935,1581114),(1936,1144031967324332116),(1938,38388006967746290453422121),(1939,9187478466035421749398),(1941,103367511472574634396368969),(1950,136350314733717),(1956,12483289211),(1957,81372249595965),(1965,72543445158030259979558956),(1973,41208603472620747060450261293039165446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4944c982810bed 0x5c4f6838d0316 0x7bc54086831516 0x1a9c48341258422) (w 0x7be29e8e428317 0x28c439a803d1509 0x299400989ed0036 0x295404a403d9516)) (q (w 0xa0417e42118a7a 0xe3609289648503 0x1c7c1c6803d1501 0x494532801313da) (w 0x34ac70784c6807b 0xab43198cbc824b 0xe3635c85c50bfa 0x249a20fce7508a5))) (q (q (w 0x2b3a0d2c03d034a 0x107c37544c785d6 0x225220fc01b0692 0x114c25c451d9b4e) (w 0x19f418080bd01b6 0x22ac01d88650b22 0x17d41f985c9083e 0x249c51881a505d6)) (q (w 0x3c5c00d8125007a 0x6941758b73095e 0x6e140803d124e 0x384201ec51d0c51) (w 0x3b74342412581f6 0xbbc0ec41a58c52 0x13e4047807e8503 0x107e1748ace811f)))) (q (q (q (w 0x114e174835f05fd 0x115a0e8c1d114c5 0xbac180445785c2 0x175e10a85528a3b) (w 0x2d0a2fbc2150739 0x3dc2874683885a 0x6e00d8a868deb 0xfcc25c867d0ba1)) (q (w 0x19dc56185d08973 0xb0404346fb9066 0x2d42dc42c1859a 0x1c06353801e816b) (w 0x1c0e23e85350b01 0x169a382ce6114d5 0x135433e846f08e6 0x201c26ac8391596))) (q (q (w 0x11b402285c7085e 0x2792387c47108de 0x1cdc38bca5f002e 0x21b23a1ca570e3a) (w 0x12546f747458b06 0x28fc521801b0a62 0x11b427f84f90a02 0x92a3abc47108de)) (q (w 0x1c7c4288a5f1632 0x4c29889e519ee 0x1d7e3a1801b0dbe 0x6f452f871f13c9) (w 0x22e4670824b0ec7 0x6c41c8b0110a2 0x1b2c4d5424b8e86 0x290c12584db01d6))))) (q (q (q (q (w 0x11c42378efb1c06 0x1d7c51f46cb8b1a 0x294a365c6df0d96 0x11b450b842b0cca) (w 0x3382215c04508de 0x2c6442a8ebd0ec6 0x11c423988071016 0x6a332c7430036)) (q (w 0x1c7400d47318e62 0x1ca6394801a8e3b 0x6a0e7c1cf0035 0x13d400d44fb89f6) (w 0x1c96392801a89eb 0x6a39bc7370035 0x140400d472d8e5a 0x13f627e801a8a03))) (q (q (w 0x6a399c7330035 0x151400d47398e72 0x1c86390801a8a8b 0x6a2b6c56d0035) (w 0x71c00d44f789ee 0x75e0eb801a838f 0x153a00dc1d30035 0x15d42b841d38aea)) (q (w 0x15c62ba85728a9f 0x1532282c5750a09 0x15d42a8454d8aea 0x141e2ba85068aa3) (w 0x1cea281c5750a05 0x15d43a045738aea 0x1cee34a8aa68aeb 0x124a041c6990105)))) (q (q (q (w 0x1a5c1f144938d32 0x80e2e2820287c7 0xe323a0c69b1e55 0x1b141e4438d8d2a) (w 0xc4e0be83128793 0xca1cbc6c5072d 0x1afc2f940338e3e 0x9e2fa80268be7)) (q (w 0x4d2117c5c9045d 0x15b4625413586a2 0x5c39589e48e87 0x1c4c52f476394ae) (w 0x13523b1ca570ec6 0x135634d847108de 0x1faa3a2c5f50e89 0x178c52f4765961a))) (q (q (w 0x1cdc38e87168bc7 0x105c2f1471794ae 0x297a2f1c4d30d2e 0x2e6438d89ab0d32) (w 0x1b42f1804b09e2 0x10d4219807100de 0x1eba2f1ca57086e 0x1d8c52d847308da)) (q (w 0x178c529476d8cde 0x297a2f1ca290eda 0x294c2f186950e36 0x178e5148a570eda) (w 0x1c7c690864f13c9 0x1a544d58a5f0b52 0x1bc03684710d3a 0x10dc21a843300e2)))))) (q (q (q (q (q (w 0x295c38b876314b6 0x380c52b464f8cde 0x2e6425e82dc8edb 0x106c4d58a5f05ce) (w 0x290c20b869f0d2e 0x178c47a864f0eda 0x10cc038806f00da 0xb7652b8437086a)) (q (w 0x1a7c4d5865f0ec9 0x18a22f1cae309a6 0x178c025876589e2 0x1b416e83490c9e) (w 0x10d4219807100de 0x295a16eca57086e 0x135442845e39676 0x44c4b48ce10d96))) (q (q (w 0x1994236842f008a 0x247c12584db14b6 0x290c52b87630bc6 0xb7438b8a290eda) (w 0x292a26ac47108de 0x296c36588e70b7e 0x92c26d80eb1356 0x11c42378a570ec6)) (q (w 0x106a075ca43123e 0x1c3c2e688f50856 0x199426a80eb12d2 0x290c20b85e3123e) (w 0x1bc03682dd0eda 0x10dc21a843300e2 0x295c38b876314b6 0x1cd452940eb9452)))) (q (q (q (w 0x5c52189e504de 0x3ac555858d0d4a 0x3ae52b87171452 0x2d5c55587570d69) (w 0x1c5c3af8531123e 0x296c238847308da 0x92e0758a3f0ec6 0x37bc5558bdb0095)) (q (w 0x92c48f86790d72 0x11c4237846d0ebe 0x10cc038806f00da 0x296c2988437086a) (w 0x3ac51f87170ec6 0x381c60288f48097 0x19bc3398ab11be2 0x33dc4298ac10096))) (q (q (w 0x11c423687170a62 0x10cc038806f00da 0x3ac51f8437086a 0x295c514876314b6) (w 0x18d415186608097 0x2444009898280db 0x35415c888c80df 0x36c03780db0026)) (q (w 0x1c41c0806e80e3 0x1574666406f81b6 0x3ae2f38d8a80e3 0x1982125c3bd0b41) (w 0x121c3198d8b04c2 0xae60258ac684c3 0x205216ec04b0ea9 0x12c3ae43818096))))) (q (q (q (q (w 0x10ce02587748857 0x1d6221ac04b0ef1 0x12c40d44378096 0x236025808c88db) (w 0x10e2237c04b0ea5 0x12c26e44398096 0x11ce0258b4888e3 0x12c21c9c04b0725)) (q (w 0x12c3be44b18096 0x176025805c89ab 0x18da26ec04b1b99 0x12c64445e38096) (w 0xfde02583f68c6f 0x1fc215ec04b0579 0x12c0e1464f8096 0x70602581c08387))) (q (q (w 0xb5a1cfc04b073d 0x12c06042d78096 0x19960258aba8183 0x522082c04b0209) (w 0x12c3a341498096 0x40e02581028cdf 0xc4a1dfc04b077d 0x12c07843138096)) (q (w 0x12e025813481e3 0xb7209ac62b0835 0xfc24e855f0e9e 0x20ac6fc84d909b6) (w 0x1b2e2078487101e 0x1a421c0c7fd0701 0x2de2387c2e7085a 0x2cec4b2471786de)))) (q (q (q (w 0x13e45e547479556 0xec3a9c6b50966 0x2aa430186eb1156 0x2aac39987270a66) (w 0x14f401e472787e6 0x17e464c8a1b0a02 0x1c9c55182b10b92 0x5e40e1472786ae)) (q (w 0x2a8c2ba8ad7022a 0x45655483c11212 0x45439985310ea5 0x1f7401d8337047e) (w 0x17cc73a88a51156 0xdfc55486030d7e 0xb7c1a48379137e 0x2aac1808305168a))) (q (q (w 0x277406d83f3021a 0xfec39389591342 0x140435a41159556 0x28f408a8a9482f3) (w 0x59a0e1c747022b 0x15c205fc13d017e 0x1dc09242df8a3e 0xfee27a8416824b)) (q (w 0x106a2b8c36d1ba9 0x5043324727882e 0x1fcc1e84665827a 0x1bf428a47538906) (w 0x17408186650a5a 0x31dc00e83c91672 0x35cc33f867d0116 0x6244c2845b0b32))))))) (q (q (q (q (q (q (w 0x355c6b68b830ba6 0x17e40fb82ad0b96 0x2c643ee83530d72 0x18cc5958c9080bb) (w 0x1d561a98ab68dfb 0x21a3abc2e71725 0x27323acc409159a 0x29042d7475d86be)) (q (w 0x18cc5658c130302 0x5e655581788303 0x33c0e48101010d 0x344c18040cf81ee) (w 0x29c207bc19101be 0xf2080c0f71b56 0x180c003803d8a02 0x2aa44cf8aa30a7a))) (q (q (w 0xdc41b6873512b2 0x28f45388a950c1a 0x56c1a480f70202 0x1d7c0e189f88ebf) (w 0x1c2fa803c8ec7 0x2134096851c807b 0xf45518b950d6a 0xddc4ac8aa90a7a)) (q (w 0x6443b1899f1e06 0x2aac51e815b0692 0x3dc5388101152a 0x2b045bd8d5a807b) (w 0xf601e8aa681ef 0x28f2080cdd712b1 0x1cac71c8aa91a9a 0x25644ee8aa7148a)))) (q (q (q (w 0x4c4fc8dd71766 0x32ea096c03d1266 0x391c1b88763961a 0x29c401e89331552) (w 0x180c375476d825a 0xf421189328eeb 0x1df67448a3c8ef3 0x2a9c5248e1d1c71)) (q (w 0x25641a4836d133e 0x1de44fc8dd70ec6 0x24cc0968a710eda 0x3874499412d807a) (w 0x38e45534763807a 0x1d8c55a899e8edb 0x1d8e09682e70eda 0x1acc0ea8b850879))) (q (q (w 0x1d8c5248aa68edb 0x1d8e4ac89f91bda 0x1de64fc8cdd0259 0x2aa43b18f1d0259) (w 0x27e46eb89f90ef2 0x36476880308ec7 0x24cc0098a71168a 0xf60968763007a)) (q (w 0xbe34782ed005d 0x2132096c03d04e9 0x13ec23d8005094a 0x24cc7818958800b) (w 0x5e40dec1bd036e 0x25642a280048ec7 0x1d8c49983c3035e 0x11640ed4005837a))))) (q (q (q (q (w 0x2e320dec0cb07fe 0x454499445985da 0x163c1bb899f025a 0xca4499454598d2) (w 0x56c1e1476395c6 0x151663485450ec6 0x15143b1c03d12f9 0x185449c45459552)) (q (w 0x1b765a886dc8c2b 0x276a049c0930af5 0x1ae436289f71766 0xda41b889c08ef3) (w 0x1e2e6e4857c86d3 0x2c2a049c0930af9 0x5740e0478d907a 0x214460580930afa))) (q (q (w 0x27020aec531105a 0xd7c15241c19a86 0x14c449841c18382 0x1d744f442a5913a) (w 0x34e06980108ebb 0x1e7615782a105b9 0x21a3d0c4a5067d 0x8ca00dc01b038e)) (q (w 0x71e10d82c704ca 0x1baa132c53d07e9 0x252453785f50a72 0x8ca163ca6b14ce) (w 0x8ce37883170252 0x29b451c8bd30959 0x170c0c0882d1aca 0x29ec5538a9f081e)))) (q (q (q (w 0x1ce427e8a390c96 0x71c28084f70e4a 0x140c1e78b448303 0x3b3c0c0831b0d4e) (w 0x606119821305ce 0x3ec09484e70475 0xf5456641298302 0x2a7a094c12903aa)) (q (w 0x1bc411a41818e72 0x74436c81308467 0x1343b64131838a 0x2e6453d404d81fe) (w 0x19445cc85728477 0x58441643178252 0x34c719849506d6 0x1a9c05e83c10e6a))) (q (q (w 0x8ec34d83171e7a 0x4c417381c5009a 0x4a41198213042e 0x9bc51d40d3838e) (w 0x34c5528e5d02c3 0x13411d81c70782 0x8cc10b82e7038a 0x3cf2026ccdd0252)) (q (w 0x85c098804d0e6e 0x371c09482330426 0x8cc10982170262 0x1c7c79e404d8252) (w 0x85c1098131009a 0x40a026c1290466 0x2b6451c40d383e2 0x4a635189588207)))))) (q (q (q (q (q (w 0xeb416285510899 0x61c4ab4131874e 0x9520e2c94b12b2 0x1ab43888bb10da6) (w 0x8ce27b8742838f 0x13411dc01713d5 0x64443b425594fe 0x26e178809a862f)) (q (w 0x164212ac255062e 0x160c2fa86bf05b6 0x143c0a942db8b7a 0x199c0ca851f05be) (w 0x3fc25480cf0176 0x95204cc09909ee 0x185c12a40bb81fa 0x33c2d183ca819f))) (q (q (w 0x3e419f40cf84aa 0x3fc5ac80cf17be 0x2202067c2550d66 0x1acc06784f916b2) (w 0x262067c25501fe 0xbcc5b1821701a2 0x26612a80bb019e 0x26411c821b1781)) (q (w 0x26612a80ff0d66 0x2ee19a867b0675 0x33e0a0813b08e5 0x32e3a780cb0571) (w 0x3e610687b508d9 0x371c53f84b70ce9 0x49418084f9017a 0x1dc07d818f147a)))) (q (q (q (w 0xb9c3538ec303fe 0x5c5538747152a 0x132453841258eae 0x2a9c353818f024a) (w 0x1dc07d8757002e 0x37f458f40fb85ce 0x2a8c56484b8824b 0x12c401d88650e66)) (q (w 0x276469486bf1156 0x56c4ac83650a7a 0x15144cf830b1e06 0x289448482e7022a) (w 0x29c43a38a95147a 0x220208ac97d0f92 0x26c55341538322 0x54c02689f5002e))) (q (q (w 0x25e432b809b92f2 0x25e432881a682b7 0x27d400b8aa705ce 0x2a9c3568ec30582) (w 0x27d44bc82e7002e 0x6560848b44831f 0x102454f41a78426 0xb9c0d38ec3031e)) (q (w 0x4c5538a6d0d5a 0x24bc4bc89f5002e 0xe3c552418f8136 0xbf45538cdd0692) (w 0x56c1738ec30d5a 0x3d435f8eb6841b 0x2ecc5a2834913b2 0x29b455285fd05fa))))) (q (q (q (q (w 0x83410981a719ba 0x24bc1738c5114f6 0xb2c4cd829d0136 0x2a7c2e184e7075e) (w 0x56c4bc818f05b2 0x424180418f9472 0xb9c0098a6d0426 0x25e404d892f13ea)) (q (w 0x69e0c78979046a 0x8360d8878f0e19 0x8d212ac5e50d21 0xa214ec979031e) (w 0x2cc45142c1960e 0xb6617783611686 0x2d1216fce9b0a1d 0xb9c3ad809b194a))) (q (q (w 0x25e41d88177034e 0xeca03bc077034e 0x276453689550d7e 0x12140ca834906de) (w 0x6340c98a7b07ba 0x26c49780870ad2 0x1c94173875b0426 0x2a940c7829d042e)) (q (w 0x69c4bc83b10e32 0xd54141407780ee 0xd7c17e41778692 0x25520c7c2e7034e) (w 0x2c541a4836f1d02 0x1ae40ca8a6d092a 0x64e5538cdd154a 0x2a208dc6030235)))) (q (q (q (w 0xe5c21b8473020a 0x13c340867d07de 0x68451c8e811ac6 0x22b43ee8b190f4e) (w 0x14f469488a51162 0xdbc4cd8955018e 0x1cec4808a1d06da 0x2a9c35c819514da)) (q (w 0x64c53d876d0112 0x3374552817705ce 0x24bc0c789d905fa 0xb9c109815b0136) (w 0x69c4bc829d00ee 0xe542d283dc809f 0x424182407786fa 0xb8406940a996a2))) (q (q (w 0x56e02c805701a7 0x22ac3e3886500b9 0xd4c03188a51162 0x267c00b898280bb) (w 0x63e38d873502ef 0x266c00b83a3133d 0x1c7439b81768327 0x1c7c7ad899e82ef)) (q (w 0x18b46fe41a18e6a 0x1c4c441a790da 0x63c4cd4213931e 0x26741dd8e62831f) (w 0x6842c642179336 0x260c39b8b3b1c06 0x2cea0d0c99b002e 0x24444cd81a11556)))))))) (q (q (q (q (q (q (q (w 0x2f82109c2130343 0x84c4cc429d836e 0x2592109c217031e 0x5dc10989950342) (w 0x18b46b841a19336 0x341418242138d76 0x5de0bb899a842f 0x256a178c72b1335)) (q (w 0x6840c9c1930652 0x368a178c2f11306 0x2102185c6b90caa 0xc5e49b8d051d4e) (w 0x3c7a19acbe11311 0x26740c785751846 0xcd219dc17705e2 0x63c4cc88af10b2))) (q (q (w 0x6c4178899d0a72 0xc5c19d81a102ee 0xbc40c781770aea 0x1c7c0c9898282ef) (w 0x5de0d0899b02ee 0xc0406f890709d1 0x63e250868705ce 0x64e35482bb0631)) (q (w 0x5220c6c18d010d 0x13f41f54149899a 0xaee33584ca8343 0x164469385830c81) (w 0xbd617a869085e3 0x153a18bc1bf1b6d 0x6820cbc51f032e 0x14e45f941a181be)))) (q (q (q (w 0xcee2bb865a866b 0x26ea1b5c48b0cc5 0xacc5d343a7809e 0xece3148aa4875f) (w 0x1cc43e855b0119 0x169c1438c730c7e 0x1ce2c185ad1746 0x3702143c50b0afd)) (q (w 0x14342bd43bb8ab2 0xa1c2c043cb8a22 0x126c0748472850f 0xf3e207874109b6) (w 0xe061ef83810809 0x160c1f983f90c9d 0xfbe395895487d7 0x253c4a480071285))) (q (q (w 0x3bac701894a87eb 0xb9c3538192880b 0x10141be83951272 0x1e444528b191596) (w 0x101635f86dd0692 0xfd4202871f12b1 0xfbc4ab894f12aa 0xf1a1f7c9550e6e)) (q (w 0xfd635c853103ee 0x1d220c2c1850631 0x3c620fcc43303f2 0x12541f984b30df6) (w 0xd861b08176880b 0x30d2169c2d302ed 0x37f41e744098bea 0x1a6c20783c511aa))))) (q (q (q (q (w 0x11363eb8bb4879f 0x34140ab832b1111 0x121c2fa83491d12 0x1096212857a890b) (w 0x1b8c33e86051155 0xfcc35c85f51e32 0x12b629886e28917 0x106a08cc1191d3d)) (q (w 0x14c458b44b78bbe 0xb841ca8b8e8993 0x140e1ae8834899b 0x1532285c32712ed) (w 0x74c38b82c5075a 0x4c6262813083a7 0x74e1b68b5103a5 0x12bc182877f0261))) (q (q (w 0x2d4439b81d3161a 0xc443c413186da 0x74e5718b0d111a 0xb1616283ad0aa1) (w 0x24b21d6c085122d 0x24cc373871b00d2 0x247400b86bf036e 0x14361d68931121a)) (q (w 0x278a1c2c38512f9 0x11ec22f451184f2 0x24f41aa851088bf 0x4042891708be) (w 0x167222fc13113ee 0x278a233c13108ce 0xd542ce85e71d12 0x27bc2338543127a)))) (q (q (q (w 0x21448b89f708be 0x54222fc1310002 0x1b5c274824d029e 0x53e1748365183e) (w 0x1a840a7845f0141 0x4c400086510aea 0x2aac59d80b088bf 0x1ad2233c45f002e)) (q (w 0x2aac2118b45098a 0x2cec487447b802e 0x5c555846708f6 0xa1419b446788be) (w 0x1c4443e837d05e2 0x142428c8517011a 0x2e942c885510cfe 0x9dc31583ed08c2))) (q (q (w 0x11ee6aa890c88c3 0x13a615b83d1036e 0x91c46281410679 0x22143de808d086e) (w 0x164433f82f110fa 0x1dba178c277174a 0x2f4460816b003a 0xd3c0db8c151aaa)) (q (w 0xa241c182f108f6 0x261413b846109d2 0x1f743fb87a710ca 0x22c44558481091a) (w 0x1e445fc8d71114a 0x2aac29185f50b96 0x1afc1a782b7002e 0x3554260840a8513)))))) (q (q (q (q (q (w 0xa26144892901be 0x64418082eb0589 0x284144893101be 0x14347a589308513) (w 0xb1629184ff098a 0x37c5a283231371 0x1c6c1628289125a 0x298477c40a18142)) (q (w 0x2d1435884c30de6 0x28459d83231226 0x2aac0a7813104ae 0x3b4c233845f002e) (w 0x28622f84670652 0x1baa0a7c0170259 0x55e2fe8157165e 0x24740038dab1251))) (q (q (w 0xa2439a892c8513 0xb162fa830a8513 0x28ea178c2ad071d 0x2aa2185ca2d0a62) (w 0x1c7c39b8e5d02c2 0x3bf219ec4130782 0x10c407281cb0baa 0x20ec4048ba1054a)) (q (w 0x532152c53312ae 0x3a1c4ec810706c6 0x10c444788071632 0x72c0e4812f006e) (w 0x12bc28283b2806f 0x72c62a8036820f 0x2f4c05e836f020e 0x14cc4ab82a51582)))) (q (q (q (w 0x17241f98e070a46 0x26f424a86851526 0x157437c833d118e 0x121c26984170b66) (w 0xde51d87351542 0x41e352823b1555 0x24a2097cadd02ed 0x2840bb414d8026)) (q (w 0x7261b88b3c8143 0x8ee4a185cf12a5 0x16dc2d884170881 0x15745d642a58736) (w 0x14a219ec6b90362 0x22021b1c39506a6 0x230c548438f8dc2 0x10c676e86b48737))) (q (q (w 0x110655180170001 0x117e4ec81c11d29 0xdc4230cb510365 0x10bc147842888cf) (w 0x31cc5948202851f 0x15742b084d50b12 0x18cc243848d0902 0x9fc32d42038b8a)) (q (w 0xd74195427f8cc6 0x130630c817688f7 0xadc24385f517f1 0x17d461344c38b9a) (w 0xddc0bb44c5890e 0x135662e817686ef 0x245a1b5c2b306d5 0x24ba274c933002e))))) (q (q (q (q (w 0x17e450045058e52 0x14461568db88a13 0x24bc389872b09d1 0x145e395892e89d3) (w 0x5da28ccbd510f1 0x1b04684451f86da 0x15164388e3a8a53 0x2f642a6c965151d)) (q (w 0x27cc39b84af146e 0x153e49680c70026 0xd742a8cd8102ed 0x22ac694870d13b2) (w 0x1cdc71c854f0076 0x24b40098e5d13e6 0xdbc17c454f953e 0x159c2758da085f3))) (q (q (w 0x3bac39b44eb9542 0x380c53c87cf1172 0x1e0470b4569872a 0x9a40f284eb0ad2) (w 0x7961e08e5b1c62 0x14e41f181b10f19 0x103c72e8e390e6e 0x28dc13483c10826)) (q (w 0x1344968e0314f2 0x9a417c895284d3 0x3c7c71881e51372 0xbe42a7895283cb) (w 0x3c7a134c1e5021a 0x104e01d88ab1a52 0x2f4271835d1c85 0x14f42df84130976)))) (q (q (q (w 0xd240d9441387e6 0x13e42d98a79033a 0x24b41e086291dba 0x15320cec1e504d2) (w 0x1de42578a370826 0xf0417c89531c72 0x6760ce86df03ca 0x24b40ce84671541)) (q (w 0x5c733419d84d2 0x1ca0d9c19d13e6 0x10a444a812108aa 0x2b0c45587a50e0e) (w 0xec41c8acb101a 0x16fc259882d1066 0x103c24a853107e6 0x1cc6d58a8e80e7))) (q (q (w 0x1c7453c898d146e 0x28640d9819d0882 0x1a841d1892d17b6 0x42039c19d0882) (w 0x18a476e85b30322 0x11041d1892d00e6 0x2cec5354011833a 0xe8c49686a10022)) (q (w 0x2aa008c19d0882 0x9cc0bb407386e6 0x4860088a9e8157 0x22142c081b5086d) (w 0x124c2ec863d0c16 0x216426683970792 0x22bc3ee8b190d92 0x67629982e1114a))))))) (q (q (q (q (q (q (w 0x5da0d9cd3b0dd1 0x333c0bb41b58dc2 0x9a655a817683cb 0x142a139c36d08c1) (w 0x1cdc220436d8242 0xdce54f871d153e 0x36b2209c12115a5 0x2e2214c6bf1aca)) (q (w 0x1bd419082f503d2 0x10a44ec81d90dae 0xb9c4a9808f14f2 0x104c009892d191e) (w 0x2a7c55086a113e6 0x24b42098f1314d6 0x1c7c53589f30026 0xfd451b408f953e))) (q (q (w 0xdb4496827302ee 0x2e6547812112ee 0xd540bb8d5112a5 0x286447e84b107ea) (w 0x28dc35c812112ee 0x2e44dc8bb313b2 0x34c474f40b9951e 0x3114455803b017a)) (q (w 0x2ad40bb83530a62 0x2ecc4ec8b4505ce 0x3c9c49640b98172 0x8e418a832701ca) (w 0x286447e819d040a 0xb8434c812112ee 0x20c2aa87cb072a 0x29e20cec8a51632)))) (q (q (q (w 0xd54611819d030e 0x1184193892c833b 0x254c0ce89d906be 0x110405c89b905f2) (w 0x2a841b9808f1546 0x2a7c535812112ee 0x2e61ba8176811f 0x5da0cec2d102ed)) (q (w 0xb340bb41d9859e 0x9ce1b2817683d3 0x5da166c25706f5 0x95c12942cf8c46) (w 0x19612b806484a7 0x5da165c2cb02ed 0x95c313424d849a 0x19e12b806685a3))) (q (q (w 0x5da030c06102ed 0x200c0bb42f596ce 0x5fe0bf8176862b 0x5da138c27102ed) (w 0x1f540bb42c38586 0x94612b82508643 0x5da1b2cd2302ed 0x251c0bb43758f2e)) (q (w 0x104e28d817686f7 0xd02214cf0302ed 0x389c0bb434184ae 0x96e12b825a88ab) (w 0x5da12bc2570e09 0x15c40bb415182a2 0x16002817688c3 0x5da16cc2d902ed))))) (q (q (q (q (w 0xe3c0bb41318262 0x1ce0398176871f 0x5de54f80171cb9 0x2a845518713153d) (w 0x13ec35a417782ee 0x12ce39b801713d2 0xf452482751265 0xf0c4f442758966)) (q (w 0xdee1bd859c8967 0x244a1a7c34f1a8d 0xc8c3b144e38bb6 0x108400b8ecb09d7) (w 0x1082285cb450e6e 0x9d228dc737060e 0x13d45cc454d8d4e 0x22ac01d809513d6))) (q (q (w 0x363449e854d1a52 0xeb44fb851b1346 0x25639b8729010a 0x45429e88311d95) (w 0x12bc03783c312b2 0x25f415b80050a16 0x1ca400b8aa9007a 0x1ccc39b8441012a)) (q (w 0x29c406f8274800b 0x25400b8aab000a 0x15444ec40058a16 0x27ba002c005012b) (w 0x1c74002414d829a 0x179c2fa8624800b 0xddc0508b2684eb 0x1406f8ae309fe)))) (q (q (q (w 0x26f463f897a8883 0x1c4c49883a30882 0x28426544418882 0x13d619289308997) (w 0x244c285c0b1134d 0xbac28dcacf0846 0x153e018888c8a9b 0x1a3c176844709fe)) (q (w 0x14050854d0a36 0x190a220c4410dbe 0x87c32f83190e16 0x2b3c5a280d90a9e) (w 0x146e17380171556 0x11022a6c7090c11 0x269c27144418a36 0x1b5457f44e38782))) (q (q (w 0x36006854e8a37 0x1a2c13981510f41 0x24c20a8c6d70d22 0x1dac49845699cd6) (w 0x14362b4850c8ae3 0x259c49a827912e5 0x15c42868329070a 0x8dc267808106f6)) (q (w 0x28422083c11732 0x1c4c2718c8f000a 0x2aac28d815113b2 0x12fc5cc4081802e) (w 0x37ec2718081168a 0x2b3c1b280b109c6 0x13fc1bb84ca8103 0x153c00280df15c6)))))) (q (q (q (q (q (w 0x20434782eb05da 0x28600b84ea8103 0x24ca0a8c0d90891 0x26fc08a814f829e) (w 0x5c040803d0142 0x432885748103 0x20400282eb04d2 0xd965a28420846f)) (q (w 0x38a41d6870102a2 0x21da0a8c2370102 0x1a641ca8dbd0aba 0x351427886c50a72) (w 0x6c4223884d111e 0xc1436e868f0d62 0x9a43bf8b0d15c6 0x8dc0a8851f0262))) (q (q (w 0x1544257800513b2 0x74a0a8c72b0263 0x544098837709aa 0xbac38f88788263) (w 0xbf406c81310102 0x2ae44f74131860a 0x24f44f182791d12 0x2e44fb8001075a)) (q (w 0x4c41a483770a3e 0x27da040c0050102 0xd241bb80b90006 0xc5a985188007) (w 0x141d6808113d2 0x259c00383848263 0xbac4214151802e 0x48400381910602)))) (q (q (q (w 0xc8c05081510e36 0x4820e9c131000a 0x243c48e871b000e 0x284009800503a6) (w 0xfaa0e9c1310646 0x2efc180423787fe 0xddc0e989310322 0x74e0988013060a)) (q (w 0x2d144d480071379 0xf438d812104f3 0x74c0988017000a 0x5444bd43eb86ee) (w 0xc141bb800507d6 0x2d1448941518262 0xddc18243eb8026 0x26a2220cb45137a))) (q (q (w 0x23441398d970962 0x1436f8b45134a 0x3662220c4411e96 0xfac5a2844116a6) (w 0x54609881d302a2 0x11544a484c51459 0x1c4c38d89ff011e 0x204002815114e2)) (q (w 0x3b20a8c131002e 0x2592076c1510102 0x1a451941d38102 0x14cc0db8d2907d7) (w 0x140e9894f1526 0x9cc4ec80b906ee 0x23c38d803c8883 0x5c0408441070a))))) (q (q (q (q (w 0xc140a8837786ee 0x299a076c13101da 0x6dc0344385829a 0xc8c5a289b480d3) (w 0x4c40a881d301da 0x122c42d40ed8826 0x223c29885a11086 0x392c38f872b109a)) (q (w 0x33c42a783bd00de 0x1407180b916a2 0x4c608680ed0102 0x5460008735011d) (w 0x74e4f1872b1475 0xbf2220c2ed04d1 0xbb400284410006 0x9a475744478026))) (q (q (w 0xc1c04082ed088e 0x110444641318262 0x20a220c51f16a2 0x2c6435284f918a6) (w 0x34a459b88a510ee 0xfa419f885f06aa 0x371c5b586c5111e 0x2d4430e844108c2)) (q (w 0x1428f871f0e56 0x4c407680bd0102 0xcfe0408d868107 0x28ec5f08b3517b1) (w 0x255c29981b7067e 0x3b406d80bd000a 0xb6c1ff81fc867f 0x250c314813d1d32)))) (q (q (q (w 0x1c4fd88df0206 0x3b405e8b3701b6 0xb8445287dd0672 0x1402d83230d7e) (w 0x77c5a8837706fe 0xcfc06d834f0646 0x1c4c040871b011e 0x4c404183ad0142)) (q (w 0xa74421437781da 0x22bc42c837710be 0xcfc298834f00b6 0x20438d808f000a) (w 0x20c1d680a10e26 0x3b406880db0262 0xd3e5f08a2c867f 0x214c56a8965058d))) (q (q (w 0x14e40db808f069e 0x25241a6894914de 0x3b400280db067e 0x28438980810e36) (w 0x142c0988083075a 0x4c404183ad0142 0x35141344083812a 0x4544df40a18106)) (q (w 0x40c35a4115802e 0x2f40028b37000e 0x323c00b8aab01da 0x4c62a889d90d7e) (w 0x25b429c84c31459 0x20400281311292 0x4c664780ed01b6 0x22c453a87f70c21))))))))) (q (q (q (q (q (q (q (q (w 0x16c59b82b7036e 0x4c45338973129e 0x142a889d90d7e 0x323c07680db017a) (w 0x1adc19741318102 0x226c1f483e700fe 0x2044b28130865f 0x2cdc5ed89b08263)) (q (w 0x24e41ad85511b2e 0x1c6c0478131135e 0xeb400b8aab022a 0x2f404080050142) (w 0x3b46a280db021a 0x18b433241318106 0x16ac0b381bd0346 0x2b2c3cf8ac116f6))) (q (q (w 0x10341e887ed0fde 0x1fc2c1837d03fe 0x29f433a831b063a 0x2414510810d079a) (w 0x172c15b81df0d4e 0xffc19986cc80ff 0xdf4198876f0c8a 0xf440b38133062e)) (q (w 0xec3fb87a710aa 0x1fc24a84b5106e 0x77c4828a21017a 0x361c15b81b70a66) (w 0x276408a871b011e 0x7942a88349075a 0x223c4ab897b16a2 0x140988a6f137a)))) (q (q (q (w 0x34406d810d0102 0x1fe04180ed1a8a 0x1cac38981150759 0x1fe086808300fe) (w 0x7a4303832f111d 0x1a402d4115900a 0x26f449c89a90a62 0x1c6c0478115135e)) (q (w 0xeb400b8aab007a 0xbf413489d90692 0x351403f8551062a 0x1408680db01a2) (w 0x20c07680bd0102 0x26bc0098912807b 0xc58a40699346 0x141d689e90007))) (q (q (w 0x4c336407f8102 0xa7448e41158102 0x14c402d88af10b2 0x1bc647890d012a) (w 0x1fc08a89231262 0x1c6c04780690162 0x204002871f0e26 0x1be01e808301da)) (q (w 0x20c48981e50759 0xf4040806f0786 0x2562278c3c80ff 0x28403480030965) (w 0xf403783c300fe 0xe04080050106 0x12d2002c4a706f5 0x3201ec4990186))))) (q (q (q (q (w 0x4844bb400d801e 0x29f435c8a7e801f 0x1be052849e80d3 0x1fe48e80131459) (w 0x206498801314dd 0x20e18080db0599 0x2050c3530005 0xd7418940a58e6a)) (q (w 0x1d2c2be80931106 0x14c435c855d030e 0x2c60e180028127 0x194439a8001002e) (w 0x5c0a740c38e36 0x1944052871b0186 0x30e1ae833c814b 0x412076c35d03dd))) (q (q (w 0x2db42194115886e 0x81c3b94131828a 0x180c1ae8594829f 0x17244b341c383ee) (w 0x135c0bd878483cb 0x2d920f4cdfd1bb2 0x3a0c30441ef8382 0x2fe445685c3103e)) (q (w 0xd6415885fd0dd6 0x121c2988003040f 0x250c20b894912ae 0x2c8c0bc8b3b0e26) (w 0x256455583a3121a 0x2944a9893d002e 0x17f413e82bc853b 0x170c21d8c810cc2)))) (q (q (q (w 0x9f624386b90c66 0x168420683ed0231 0x35240d4827d0d0a 0xec40f885917c2) (w 0x24342438b191016 0x229445588ad115e 0x7146228b231286 0xf0411488c50a62)) (q (w 0x256405289530dbe 0x167208cc29d0e3e 0xce2c68033096e 0x2947018efb0252) (w 0x24ea094c29d0e3e 0x252408c80a103de 0x46614e83c10252 0x464094c72b12ad))) (q (q (w 0x1b7208cc29d0e6e 0x253c00389490382 0x2944a983ef1286 0x1cdc09483c10232) (w 0x121417e4119853a 0x24f430a873705ce 0x254c2e58329064e 0x250c08c8935014a)) (q (w 0x25240e08ae28253 0x1cdc4ac800700ba 0x24fc46283c10e3e 0x46449a80a512a6) (w 0x4a448689430006 0x1c744448c348253 0x5c1ac89590656 0xab44a18129127a)))))) (q (q (q (q (q (w 0x254c2e580030bfa 0x4a608c8935014a 0x8e42988487040d 0x2cec49e89491286) (w 0x2944a986a10e3e 0x10ec4a441c58006 0x252c3528b3b1286 0x256435c8b2d0aba)) (q (w 0x46449a82ad038a 0x2944a980030bfa 0x10ec57c8948838b 0x15744a589430472) (w 0xab435c8b2d0aaa 0xc2fe8119126a 0x24f20f7c0a512a6 0x7bc4ac871f0652))) (q (q (w 0x46449a81c5121a 0x256400b893c838b 0x71438e873703df 0x1c741fd8684838b) (w 0x3bec342427d814a 0x8ec61a429d814a 0x8ee456881f1286 0x1ae414e8949095a)) (q (w 0x46449a82ad12b2 0x2944a980030bfa 0x253c0e2862904fa 0x8ec37542bd8252) (w 0x46449a82ad0a62 0x9f405289530bfa 0x1c7c49e83590c52 0x4a44a781c5057a)))) (q (q (q (w 0x1534387423b8006 0x252425e8efb03d6 0x71431482bd0476 0x46608c8129129e) (w 0x255c395871303dd 0xc435841198232 0x154a018c0df01b2 0xd643ba4129843e)) (q (w 0x46608c8954838b 0x462038c6b900e1 0xd7474441eb8c1a 0xd743be41ef8bfa) (w 0xc3958aa90bfa 0x40455380a51546 0x40409689f88203 0x4040968a488203))) (q (q (w 0x2c40424101954e 0x2a9c08089330ebe 0x4060e781188163 0x55a096cb510061) (w 0x17f466141cf890e 0xc84244423b855a 0xaf62fd8e3484fb 0x14e426880dd0231)) (q (w 0x1b8c1f683138a46 0x22245bd8ad50ba2 0x160c2fa86b91b16 0x15e440089c2862f) (w 0xeec32d8ce90822 0xd42d386ff1902 0x2c6440f8859058a 0x22b4457802b1596))))) (q (q (q (q (w 0xc4c3718e23114a 0x1a5435c83ed07be 0x16f42c185f50c66 0xcec371402b862e) (w 0x2c64455888b0dfe 0xac2c8886110ca 0x1ae42fa85830b7a 0x192015c6330d2a)) (q (w 0x6640b8807308ca 0x38540e8810b11ba 0x46406e81cb1bfe 0x148c29c831315e6) (w 0x2c8c5174065809a 0x207c0388d8b00e7 0x48445288ad1632 0x1baa085c475014a))) (q (q (w 0x42e08580ef81de 0x42c0ccc5fd0005 0x294058812100ca 0x207c101866080cb) (w 0x1a5445288ad1596 0x17a2085c5c50c66 0x28bc44581371016 0xfb458480dd0396)) (q (w 0x14e418985770232 0x207c101865a826f 0x3bc45288ad1596 0x23b45048199026e) (w 0x18a42e286330d2a 0x6646c58a2e826f 0x4dc66688bb103e 0x5c728896f0c52)))) (q (q (q (w 0xa7451941378d72 0x2c6442c8071063e 0x3bc05888a5115e 0x37606e82ba81df) (w 0x148c06e85390231 0x3740cc80ee81bb 0x72e05282f881df 0x126c3bd81590e19)) (q (w 0x15ec01a847d08e6 0x214445c80430afa 0x20e45808ad5101a 0x157435c883b107e) (w 0x18e431d840f0d2e 0x142021c5c70c36 0x10c1f180e501be 0x72c08c8a37081e))) (q (q (w 0x3c50c88fd0c52 0x374058813701de 0x1b7c052857500ca 0xac23a40439c06) (w 0x43408e80430162 0xae36f80a50aea 0x124c29c8b9d028d 0xdbc4d786330232)) (q (w 0xc738804d0c52 0x42c2a581188087 0x18a47388b2d06de 0x17f4021896d055a) (w 0x2942ba86b90006 0x38cc50288e90dbe 0x3c7c05880170056 0xae36f80a50aea))))))) (q (q (q (q (q (q (w 0x5c4f1826f020d 0x21401587368087 0x35d2015c0b1002e 0x299c03e85c9026a) (w 0x1574137858d034a 0x29ac67f8f21090e 0x13e476e8501145a 0x29435c802b09fe)) (q (w 0x5c727402b8162 0x29f2032c02b0162 0x1a9403eca3b04de 0xdc45508b3b0c52) (w 0x13fc1d68ae30e6e 0x294086802b00ca 0x29f2015c0b1002e 0x69451d826f1646))) (q (q (w 0x1cdc05880a51542 0x2c400b89f71526 0x2c400b80850e56 0x2c400b808480cb) (w 0x3be0cc843a81bb 0x2f442c80e50f15 0x2c0460588bd1742 0x12542ae80710076)) (q (w 0x14c451b8a2f0ca6 0x29407780718d2a 0x214401a815c81df 0x37646fa863b1072) (w 0x12542ae840f0c36 0x23f453c85c7030e 0x43403880ef001e 0x14c405286b9002e)))) (q (q (q (w 0x268408c40718d2a 0x2c4590807081df 0x196314802b00ca 0x2c400b87370109) (w 0x17f421d406580ca 0x1a2038c10314fa 0x1a605886b902c2 0x372083c467011d)) (q (w 0x17f46f8410b8e56 0x121c2ae86b90a62 0x4765198a751526 0x35a42fe84c9116d) (w 0x18cc034807d00e2 0x41c085811d034a 0x13e428080dd0006 0x12bc05280b100ca))) (q (q (w 0x3bc4ec40658056 0xc0c3835306ba 0x2dfc01b897a80d3 0x1a42698a3b00fa) (w 0x43400b83ad0006 0x1c6319847880d3 0x13e451d84870766 0x1a400185f914fa)) (q (w 0x1a4003807281bb 0x15842ee406981ba 0x1a439b407384b2 0x2c400b810d075a) (w 0xeb2032c0650056 0x19400b810d0e56 0x10e43df40658162 0x23c36f817680d3))))) (q (q (q (q (w 0x294032802b095e 0x19629883c68057 0x1ab4043821d0309 0x36c5ec8118810f) (w 0x14c437540dd817a 0x41e38980b081df 0x25e41b88961002e 0x243c21882068217)) (q (w 0x5c00980b11556 0x3c24385310006 0xaa08ec979014a 0x56648781378e3e) (w 0x25841b781191d4a 0x3c2fe8487023a 0x294085897b0006 0x42e4b3834912f2))) (q (q (w 0x5c08ec71d0161 0x1c74015415d92f2 0x57439b896082c3 0x452085c9790216) (w 0x1ba411f81410276 0x1f8445583370672 0x289c1de41158d7e 0x61620786d082bb)) (q (w 0xd2439b8e8902b1 0x25ec2fe836f0232 0xc052800f06e2 0x157439b415992f2) (w 0x2c20ccc5fd173e 0x5644b341a58e3e 0x25b4701897882b3 0x66c18841cb8216)))) (q (q (q (w 0x9441a081c70896 0x143c1da828105be 0x138c2d482cd0dae 0x2c4001810b12da) (w 0x5644b080171556 0x2cec0e586df12f2 0x5c555810b12da 0x42e4bc815912c2)) (q (w 0x2c4085871312f5 0x25e40ac8961002e 0x42c46482fc8217 0x4620acc10b16a2) (w 0x29400740e181c2 0x27d20e3c9790337 0x8ec4f941cb802e 0x27d20e8c9e313ee))) (q (q (w 0x1fc4f142038026 0x36ec11f80ce840f 0x17c42c940cf866e 0x13dc29742518b0a) (w 0x2940e5401b8036 0xc6c110818c8503 0x8540f6418d8632 0x86c2168a068443)) (q (w 0x91c0a08068853b 0x27da034c3370672 0x36443b40818102 0xb162a181188577) (w 0xb7e25186cf0e1d 0x8a42e3881d146d 0x3b84052839a85f3 0xc4e63289f28623)))))) (q (q (q (q (q (w 0xc5e49485cb1259 0x27620bac1750231 0x22542f381b51846 0x1d5c0bf8129063b) (w 0x46479e870d0162 0x2a940038a9f01b6 0x20cc56182e7088a 0x28e406e803b1156)) (q (w 0x5fe5a280df14da 0xec4161812307b9 0x147c17387570eb6 0x5fe647817e8247) (w 0xb940a0813b0c61 0xcdc05d81bd0346 0x22ac3ee803b10ca 0xadc3c88d71114a))) (q (q (w 0x2a7c776823d0b96 0x191409481ed06fa 0x26c4808a1d043e 0x1afc29e81df017a) (w 0x29ea094c58f154a 0x6f611c8c3d0466 0x29b405e88ab0076 0x2240948d2901be)) (q (w 0x27d405880fb010e 0x14f404d82290396 0x323c08c80df14da 0x27645a280db1e7a) (w 0xb9c2228aa508d6 0x12e451c408782fe 0x26e455803b10ca 0x1ce40588a9f00c6)))) (q (q (q (w 0x2f40bf80870246 0x46406f8a6d0a7a 0x2a945a280db191e 0x29ea043c2e7088a) (w 0x2f433a80ff1b5a 0x323c08c80df14da 0x11ac4ec86bf01b6 0x2d1479e8445154a)) (q (w 0x2cdc0de40fb85ce 0x22ac01d800514f6 0x29b429e80bd0d86 0x36c647811901be) (w 0x2a9423589d90d7e 0x27d40e580b1088a 0x3cf40438a9104d2 0x1607d82e7168a))) (q (q (w 0x23545a7813b086d 0x2b2c42c846d002a 0x22bc2f786010fba 0x192466c8831114a) (w 0x14f41ad81b700b6 0x160c34e86bf07e6 0x14740a9405b8b7e 0x3ee0028b5a810f)) (q (w 0x276413986d706e9 0x5c058837d06fe 0x5a43d3886a8247 0x179c02a8139112a) (w 0x1b5c0da8271068a 0x4a61758273049a 0x4a44ec805b0e41 0x25e40ec85d71472))))) (q (q (q (q (w 0x5c1ad80b101f6 0x144dd8901143a 0x14f405e812f1522 0x46404380df14da) (w 0x54c26a8aa50852 0x2b0c455831c80b7 0x14f45e888330076 0x3ee39c82d31472)) (q (w 0x240450e83551ed5 0x37451c41298d72 0x179c25688ab0076 0x25e409489d9036a) (w 0x2c435c80fb0bee 0x27d439c872305a6 0x2f406f8a6d00b6 0x2a942148119010e))) (q (q (w 0x4bc548815309aa 0x25e411e822080b7 0x22943ee8323066e 0x27d453681230d86) (w 0xbf4180851f01be 0x276417086bf06aa 0x2a9421481190aa2 0x144dd82eb09aa)) (q (w 0x101451c408782a6 0x3ee6a5844481bb 0x7f2091cd4b05f9 0x229409e87dd0372) (w 0x3a643c885f30046 0x8e35f85f505b6 0xc8c01185a11521 0x144dd837f05c2)))) (q (q (q (w 0x147c4fa827313b2 0x48c1a480b90232 0x2a7c07d8aa5010e 0x1650e890100b6) (w 0xfb46a58d1b0601 0x140e68a6d0a7a 0x22ac01d80b90232 0x34a407d8aa50246)) (q (w 0x4644ec81cd14da 0x2a9409180b904e6 0x357451c400581f6 0x22ac01d88650047) (w 0x21e0038a3880b7 0x390a05ccc991471 0xd4c2c78a390622 0x99a07dc5310d7e))) (q (q (w 0xb8c4c281e7045a 0x48e0fb85870482 0x12a094c7550009 0x12e170815b035a) (w 0x4be1cb81310671 0x7aa098cb5110b5 0x344098415386ba 0x15b405840d1860a)) (q (w 0x5a66ca86e48263 0x22220bfc00314d9 0x17e424185c910c6 0x60c4ec41ad86b2) (w 0x340456a86bf058e 0x28b424184871112 0x27fc389871d06b2 0x29b40528a6b04ae)))))))) (q (q (q (q (q (q (w 0x2c41e08a6702fe 0xde408c4183802e 0x60e4b28182836b 0x5aa0dcc3670231) (w 0x2c20dec0c70362 0x29450c415f82be 0x29449641cb943a 0x29447e41d9925e)) (q (w 0xe0c29041df9202 0x28e40528a3683cf 0x7e00f89f483fb 0x42110c18313d1) (w 0x38c41104011814a 0x8ce0018004845b 0x393a00fc423003d 0x11fc015424d8306))) (q (q (w 0x95e0c1875c8057 0x3320c7c68b031d 0xc1f040cd8006 0x9ce09082fa84e3) (w 0xb62017c689005d 0x172c28842b7874a 0xb1e2e585088587 0x2aaa16cc5c90811)) (q (w 0x10b40c640438086 0x6f629981bc831b 0x6120f3c34d03cd 0x17ac10941858d36) (w 0x56e1a8815a8427 0x34a16dc003071d 0x1a5c04940d386a2 0x4561a981148127)))) (q (q (q (w 0x33a0ccc3530331 0x1b5c05840cf86a2 0xc7635680b085f7 0x2c218fc6ab0161) (w 0x1b54058432b8da6 0xcc62da80b0865f 0x2c2199c7190161 0x1c8c058433b8e2a)) (q (w 0xcfe1da80b0867b 0x2c21a0c4190161 0xee405843458756 0xd3e1db80b0869b) (w 0x2c21a8c7250161 0x1be432640b18e22 0xdd637c857286cf 0x4620a5c14b0231))) (q (q (w 0x36c08c43778a92 0x35606a811881b7 0x46206bc0d70231 0x5b408c436f86de) (w 0x186030811882db 0x4620b9c1730231 0x554033411982e2 0x38e0aa80e280cf)) (q (w 0xb020aac1550599 0x35443c4171872a 0x358c39489f68583 0xb3600083f3049e) (w 0x8ba1bccb150841 0x44f783790692 0x7044fb86bf13c6 0x12bc00580e319da))))) (q (q (q (q (w 0x7061bc80bd010a 0x29244fb853d0915 0x4166824f06d2 0xb044f18379075a) (w 0x36ac1b289ef0382 0x12543c284d88383 0x9243de8cfc845f 0x2ed40d881b48583)) (q (w 0x2244173885905fa 0x121c2ae82c7003e 0xc63380010e52 0x1d9411042cd875a) (w 0xb344f743658382 0xb361b289eb13c6 0xb9c10d80b50539 0x258421080b5814a))) (q (q (w 0x2141b28417059a 0x13c45cc861e853b 0x8e4137804313d6 0x439489e3053a) (w 0x21463381c10442 0x270471689a2810b 0x10fc3fc870f03fe 0x105c137858d097a)) (q (w 0x13c427d89e313d6 0xeb404284970dda 0x319c0e082210002 0x6a44288bb4810b) (w 0xf3c6fe84731072 0xb642e8816307e2 0x58e2e185830bea 0x88427f801f122d)))) (q (q (q (w 0x149c212429d8382 0x28415e8dfd08e6 0x37f461640a18d7e 0x65c05842cd851e) (w 0x196c1a4862b0686 0xcfc16685fb057a 0x2844e082fb05de 0x224443483c502c6)) (q (w 0x245c4ef8875115e 0x121c04289f709fe 0x103c2e180430cb2 0x27ac00089e304de) (w 0x70411084fb09e2 0x236421b87ff053a 0x6a42af844c8143 0x9fc1f68eac82c7))) (q (q (w 0x9fa0d4c8870886 0x1c0c1c0427f9806 0x2b2c42c8c33078a 0x9fc44388911072) (w 0x37e41f680190226 0x27dc27f89170886 0x196427d8487010a 0x278c20780010b86)) (q (w 0x70411084f113d6 0x9ec330411393de 0x202c565888b0b5e 0x44a13dc635100e) (w 0x27dc31a827b0e8a 0x196427d8487010a 0x278c20780010b86 0x70411084f113d6)))))) (q (q (q (q (q (w 0xbec19f80b08227 0x15ec6c7855504ff 0x202456a8535057a 0x91a166c80b10aa) (w 0x2ec19c82e30052 0x9fc4e08d8f0d7e 0x1cfc0a283a10aaa 0x6ec3cd87c10fd2)) (q (w 0xb34239846d0082 0x9bc02189df11b2 0x39c074829d060e 0x202456a87dd0226) (w 0x2b2c1e288391866 0x19644f5840f100e 0x215419a85c309e2 0x245c04289f71016))) (q (q (w 0x13ec4f1848709fe 0x10600081c10442 0x162c2fd80f101f1 0x169c32d85af0cc2) (w 0x30cc1e280410c56 0x202c41c8acb1116 0x27dc4ef88d9100e 0x196427d8487010a)) (q (w 0x278c20780010b86 0x27ac074829d060e 0x88427f891709e2 0x1c0a020c1130382) (w 0x45c08f80a110b2 0x13fc48b86db1bf2 0x13ec243808513ee 0x278c20780010b86)))) (q (q (q (w 0x70411084f113d6 0xb3431587b081cf 0x2144fb88070082 0x278c1378043090e) (w 0x13ec27889eb0002 0x3c614e81c10442 0x37e4073811702c5 0x121c27f891701e2)) (q (w 0x103c32c800109f6 0x88427889eb13c6 0x3a40b140e78382 0x162c2fa81a681d3) (w 0x20ac365828f09b6 0x1b6c21b80a10ffe 0x170c24389df11b2 0x27dc32c840f01d2))) (q (q (w 0x27ac27f8917010a 0x88427d89e309e2 0x28607380010382 0x363c0a283a10671) (w 0x9fc3cc87e71382 0x19e424e855508de 0xf1431583350d02 0x215426c84db1866)) (q (w 0x1f7441c8acb0f62 0x277c05088071016 0x9bc2e18043090e 0x103c074829d060e) (w 0x245c04289f70cb2 0x278c27889eb09fe 0x40e0822109f6 0x1046fc404381ce))))) (q (q (q (q (w 0x245c27889eb022e 0x13ec4f1848709fe 0x10600081c10442 0x18d413d8c130351) (w 0x170c20780410086 0x27dc27889eb0cb2 0x13ec4f18487010a 0x10600081c10442)) (q (w 0x2144fb82750001 0x133c2ef825a8087 0xc02050c0a50b36 0xcd406b80e79c56) (w 0x21e406c80e681af 0xc4c4b085b3087e 0x8842788417014a 0x366020858d0382))) (q (q (w 0x21e4448885901ad 0x245c2d980430cb6 0x121c04289f709fe 0x36400084fb13c6) (w 0x163421f841b0c56 0x88427884170082 0x28416740438382 0xcbc57288a10b36)) (q (w 0xbcc34885e106ce 0x29400584a50446 0x106c21f8299010a 0x70411084f1082e) (w 0x7a005c0410b1a 0x10427f89170ade 0x70411084f1082e 0x21e45f8800a8143)))) (q (w 0x70411080430142 0x10e070845e8017 0x222456a847b0052 0x4052800303a2) (w 0x3640e0822109f6 0x2144fb800b13de 0x3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1121515617112293417),(1,2039852),(2,16644251692),(3,4612194980717128228937),(4,37782916774054981961932820),(6,1053962173263577153),(7,16107044904),(8,16711491696),(9,5704785945),(10,94905178138069340432818202),(11,1040449),(13,7932883670949271076960),(15,12886392857),(16,14093884494344469831742),(17,881516075815929504059232002089),(18,127241951433774327643832325),(19,129359674893746038485884964),(20,1711436585461309485),(21,1121514517266096281),(22,1477237857751474183),(23,7969961822626277384344),(24,117108861214785),(25,1121522214585770086),(26,945892580172179116144766713887),(27,41875732665112096228472486615717699669),(29,3449173),(30,1531274456545337363),(32,1121515617112612928),(33,117102283800604),(35,9740061028098951421956),(36,9740205143287027277828),(37,1925026924959332588467635950596960167104655222346650533892),(38,106115154387097),(39,16644497448),(40,972869888757645460),(41,11275534473),(45,115159334389798280096292905),(46,2576175538829464432596203228962822),(48,79724055724060),(49,14020097521898996146236),(50,309521885785522513701937455140),(51,112159648751645),(52,28683330122368432716989370272080975888956438888477),(53,703179261901438377002587602964),(54,111225344837137533896089645),(55,14757800630218742456341),(56,314470926117851349312487424073),(57,2531777677338124308798000946274002752234191408480288808966),(58,103366307266588),(59,7121235933955757695031),(61,14430150809),(62,76170222414210515675701345),(63,116558433681473),(64,1135023667216056444),(65,76169411036728538575347757),(67,9150148072642544672853),(70,1769972933713297474),(71,138554572963952),(72,15237474508084322050083),(73,63477776521384770808555773746424774662),(74,38386973855493776128344084),(75,12617719836),(76,100616656592982),(77,943385267948470857198757126164),(79,309519165702383344790020784148),(82,2040049),(84,16644743356),(85,1062952877965000748),(87,118210252169363),(88,9224480053219892379774),(89,7010587004609114628248),(90,75263528369287556689494118),(91,886468435086361993005005873190),(92,5030317388799327250339262286397469),(93,11584834534455803985946),(95,703177749821822151431014260755),(96,32522202727457796615533376603334396060916017995782),(97,38388006895679899315707929),(100,9224480051020600803506),(101,297096611490441260397041434127500537899092944210755590),(102,102814336778268),(103,3501383071578177821898116451357111458084290566),(104,125356943286372),(105,427415755685924351889047673847804501999620),(106,10000424988),(109,10268876828),(110,74958013011087725624483925),(112,14295408668),(113,954846693886672925),(117,111229919733256104396464201),(118,309521885896220992542704246813),(119,14020088505352818696252),(121,10256777031044749778962),(122,136350314700828),(123,126034501659974905484714052),(125,614056042144090772298063519785),(126,118210252169369),(128,106113677393948),(129,119307279974472),(130,15053106174029839482925),(131,16980582526),(132,136353737359509),(133,12684951592),(135,7140255034235639892578951104208921),(136,4686035998007800537113),(138,571695147480755868290649956702293539815430),(140,8117288053044910587932),(141,107603548093769141535285293),(142,16711139424),(144,16107511920),(145,68628616563011850228200275941207121955),(146,3925075450783618379819196245455508394859429894),(148,14020642472847876128827),(149,10805747849),(150,117110606045249),(151,2341888160740338342571292568035741725359508743705141051398),(152,122609975935072),(153,12987016787981436035104),(154,135253218680934),(155,16711688345),(159,304565894498710824090092585028),(163,14020088508101261893661),(164,32522202727454805609146516146780069234031938551812),(165,102815008776220),(166,1026926278358106197),(167,1052278654104520846009797214243),(168,1135044009523019840),(169,869278849111138349),(170,9298023808194400591901),(171,309519165813086324480763338793),(172,1376296),(173,52174774864004437486456014873999548422),(174,1126035160867315858),(175,16979574880),(176,16711360608),(178,279804977834492407918379769892),(180,309521886412761358951392968754),(182,88521089130524),(183,12544240884268099280916),(184,38388006967746290386395181),(185,8117414157133414563868),(186,8117414157133011845148),(187,16107143280),(188,136899466346592),(189,1585320401322631191),(191,14227767340),(192,136352394772576),(193,14227767361),(194,124825428261896389149376534),(195,4686035998007800537148),(196,13134563722822712401961),(197,9187442419644270665880),(198,7010587004608778993766),(199,117112149827753),(200,1253523),(201,7261711762037355160627880752193637),(202,136353737531554),(203,122609909063777),(204,5050797874552437060086470925541421),(205,16711024680),(206,106114751537196),(208,14295441504),(209,7221379652282700511306904238661652),(210,16711688318),(214,309519165702428374188687728676),(217,309521886043754412735398903828),(218,16980090908),(220,12685107228),(222,85837312243827926678839308),(224,136902083256384),(225,1032479775533247787902085439517),(226,14020088501504192290861),(227,11275206696),(228,139104865493145),(229,917571),(230,16644743321),(231,2535581006340987691637493727600681),(233,136897519747136),(234,106115691372688),(235,106113677795424),(236,10201464856),(237,107598235323386772274356229),(238,1711437685778645052),(239,917511),(240,1135009365041324077),(241,111225344855151933546635312),(242,756666866852470824),(243,94905178138068790072827933),(244,17678415029056564073721015143826688494899240676823771308490758),(245,12953264156),(247,37783101264007119117721625),(248,94905362591999278646140963),(252,16782842199721280374776780230104317958),(254,917576),(256,623959260669658789606316154921),(257,136352327442457),(259,116561118691400),(261,108203030288100962167349295),(262,2576175533992248354471762892849160),(263,136351657033793),(264,37783433354947741056475161),(265,37783101309060161714225200),(266,92919941062758),(267,106112804552732),(268,96218610196582),(269,100616656707686),(271,100616522457190),(272,14228652116),(274,13134590743870720811049),(275,12987016787981905403921),(278,136903425654868),(279,56826890396704449750812748861183016976),(281,1253420),(283,487303126885849986572636982142785829486598),(284,1630311),(285,111225787599524400567001129),(293,15369257106),(294,136903425753172),(295,34155881083312061513179161),(296,13134563722822712401956),(297,1053944579064422445),(298,9076856545638199115939),(299,116560916807738),(303,111225344864159680141041701),(304,7464241205069784993407111455547437),(306,15385147554160458309652),(308,12953468972),(310,16175112401),(311,4685981958111478079561),(312,12549718044),(313,131953610391664),(315,1603340847951945795),(316,76167787380929745774092342),(318,40877675845913709058460340638698373164),(319,9076870063034755113086),(320,16174809215),(321,136352059637788),(323,1585320401255923744),(324,75262753398838987359690776),(325,309521886228262385869476298788),(326,12544240887016878350356),(328,94019519832167),(329,309516143387834308217084026888),(330,999917878962176150),(331,14056981990751726837801),(333,4612221993516248834073),(335,742796666782232786991896141860),(338,132506923090022),(339,1135024216703516796),(341,742796666782169733297973993489),(346,125358822826132),(347,7121285486198660464684),(348,3166831053069703132748883200831401373210902534),(349,963887429118500950),(350,14020088508101597700156),(351,1878069770600275997),(352,311994441502579277911518699554),(353,13577312605488040747049),(354,121510733455388),(355,13577312600538829135913),(356,15827869416879370706970),(357,106114751733804),(360,9298240007368015970349),(361,132504104607788),(362,15237560108916392214578),(363,30529029805961730265759748),(365,1062952328208990252),(366,1783450743219552262),(367,1139531116543664230),(376,314474553079782138634568048681),(378,106114214592556),(379,4259615215970149929739173861203024712002945030),(380,131948442607657),(381,16845856894),(389,1135023660840230984),(392,15301681193),(394,16980000812),(395,8855464059665555726360),(398,16577388670),(399,16577650814),(400,532372554574119449421138886700),(405,16846250110),(407,16846119038),(408,16576921702),(409,16980123774),(410,12987070831176628543513),(413,16980516990),(414,16174817406),(415,105015911309438),(416,132507191197798),(418,106115691405438),(421,8456634464),(422,105015911112830),(423,105015911243902),(424,12953043040),(432,106115557187628),(433,314474552637028746871987167277),(437,111225344855152481691607057),(438,131948911976473),(439,12953559068),(441,16107044960),(442,1135043461646377057),(443,121510330736668),(448,32040223973972566092587012),(450,1026937276159164516),(453,1121521665836261524),(454,38388006967746290587639849),(457,14610105065593773359110),(459,945881095376874730880709836847),(460,945881095376780154737839562781),(462,132504104542374),(463,158475367750253137817556353030),(467,16643440680),(468,309521886043794948981476851748),(470,136902083084312),(471,111225344855152483302219793),(477,14093884494345342296155),(478,13221773458),(479,1393934065102628239501694128520255545387679750),(482,108203214796076295335501894),(484,945881095376874730880709836831),(485,1585320401255948368),(498,115758447680766126273667110),(501,115158596542552780430868512),(506,314474552637028745773414981673),(507,262473817026188621641226010630),(512,11953868503918762827780),(513,11953940561512800755716),(517,1026939476592181396),(521,12953223212),(522,3763523139640452431888),(523,1753287),(525,135255903748198),(526,58492968690803916469930165103328043077),(527,14295720089),(529,12214345753),(531,104465886945382),(533,1751925545827958790),(534,16577388646),(537,1765436344710070278),(538,1805968741356404742),(539,1841997538375368710),(541,314474553079800153035560886345),(542,7932969247040450445456),(543,135253219131494),(545,99136086636484344456749124),(552,12986944723789992402969),(553,12953542804),(555,124826203092707527279206455),(556,137455464013971),(557,7221280614359363798183568682098724),(558,9076770979995399643159),(561,37783433354946640403996697),(564,15369609357),(566,1837526928123854914),(568,7971868421699069449160649796501540),(569,262470491963644309505084358662),(571,3006801),(573,126035128849273408454991901),(577,111225344823623436009480237),(583,12396644407632368042000),(584,12396716465226405969936),(585,1720444884026351671),(597,137455464046739),(598,14020088513050138386517),(600,20771662138204163540961468759979401222),(604,7221379655909810011544118534676500),(606,125908645748947),(608,132507057823788),(611,14295523481),(614,11585127268431583174698),(622,519972560441794387891505622361117085007878),(623,14020088508100255383581),(626,999917878962077846),(627,106114751733918),(628,16979787800),(631,309521885859327508242703425577),(634,1134990677303107639),(635,119311441272928),(637,136903762026592),(638,119311307055200),(641,37782916742528134296084505),(642,139098422247448),(643,1117012018827821153),(649,10404346509174138716187),(650,124826092304153396034289690),(651,139101174169624),(654,1335444),(655,12953559084),(658,139104932765849),(660,14093884494345543704638),(663,65289927142860925175013524),(667,529884280681270071676941967384),(672,1603406818917769252),(674,38387564200851425773183014),(675,138551082582044),(677,14020088508101597437981),(679,89070643593281),(683,12885819456),(689,100067035111527),(691,16980123811),(693,136352327958569),(695,108863933407334),(710,16712130662),(715,1126004373065261226),(722,12953559098),(732,1121527162387873894),(733,136346220535877),(736,13134568225872583958569),(745,13134617770966043172905),(753,172884213875435734259517426033762584698886),(761,37782916638933249178353690),(763,1085473624411103334),(777,107598567396306946577735716),(778,106115086336028),(788,16711876710),(791,4259615215970149929737662445656066197924478982),(795,15053020599040051159106),(800,13503584176538450182190),(803,100616656568422),(804,309517654618958859791048974396),(815,963870936511217766),(820,9150557956289231790182),(823,277330608654923735874344075280),(833,869297544701984870),(841,108863933456486),(855,1121496923871846502),(867,1108018015256494182),(868,124826276785104381853261853),(887,139104731414706),(891,107598567364772951415431209),(894,314470926117855854011290730555),(902,14020097521897922068509),(915,135255903879270),(918,16980516960),(920,16980123744),(923,16711688288),(924,16174817376),(926,13208332683068834390054),(932,14499438098204019703812),(933,14093884496543493054526),(934,1825580282690812405835944039596036),(935,14647012050793696116740),(936,14794586003383372529668),(937,18777394204014338439406819459417350176),(940,1085463179050598553),(944,3514709),(946,136903627808870),(947,3252489),(948,3350793),(952,3350797),(955,129661279064764051601522700),(964,3350807),(968,14020088513050473963580),(969,3186971),(970,552159645417589399154955108384),(974,14610114067294798987270),(979,3547421),(989,3547433),(990,3219755),(992,3350827),(993,14020097521898190503981),(995,3547437),(997,3383607),(999,3449143),(1006,3383611),(1007,3416379),(1010,3547451),(1012,3350847),(1019,3547457),(1022,3252549),(1029,3449161),(1035,1107989974220087459),(1036,16644538392),(1039,3481969),(1048,37782326356633139330547744),(1052,3383639),(1057,10872832072),(1059,92369849565224),(1068,3514721),(1069,125355198398564),(1074,3449189),(1088,16644325522),(1098,13134568225872584286281),(1141,125908645748914),(1202,1876180),(1218,13134568226422339739683),(1238,117659958960200),(1260,1523770),(1285,136355147104460),(1288,111225344864159682825560109),(1291,99136086609449551411879961),(1312,100609542119447),(1365,16712130686),(1367,12987016787980898795549),(1376,3416405),(1378,99135643833548586854195208),(1381,3383655),(1384,14295687321),(1386,3416445),(1392,12987070831177568092189),(1393,14295728281),(1394,1053968221517553861),(1400,1135007169977524265),(1413,12987079838376689066016),(1414,14295728275),(1415,117110606282905),(1416,16980074644),(1417,136901949841558),(1418,1540279),(1420,3383679),(1425,16711868569),(1426,1728660),(1436,2576145827663652890332513010057222),(1437,136905708183705),(1438,16644538521),(1441,1107991623756079270),(1442,1499284),(1448,1540259),(1455,12987079838376621940768),(1461,12617719955),(1467,16980123826),(1469,3416421),(1471,34155881083312061513310249),(1484,16711876791),(1487,38388006945223344514359351),(1488,12618104422856248696854),(1492,111225344855152483302383633),(1497,1581243),(1498,12987016787982039982112),(1500,982944339723124794798035222532),(1507,2072827),(1512,12544240884268099248148),(1520,12987016787981905764384),(1522,105015307264163),(1524,136352328237097),(1526,68626385290013864731876430773832441957),(1532,309519165960714326864380264496),(1533,309521886228293921512698118192),(1534,15532644956004581916740),(1541,12544348973407935283220),(1543,309517654655852345188011106340),(1547,1711436585125814331),(1555,4612172460518827106333),(1560,14093884498194169839678),(1562,111225344855152483302449200),(1563,1080989263283986477),(1567,9076798002144061104275),(1569,12987079838376621506589),(1570,1711437685778513980),(1573,8191327264457341984921),(1574,37783433282889047305846804),(1585,1540117),(1589,1531274456545304595),(1593,2576128492272046993798200480104454),(1594,136349642842153),(1595,14093884494345543311407),(1597,279807093712908632553433726984),(1600,14093884496544566927422),(1607,1499197),(1608,14093884491596093177915),(1609,14093884482798926413883),(1612,2292179711696774761222180664901661),(1613,12544222866021097381913),(1615,13134568225872584187940),(1632,136349642924073),(1634,16644538422),(1635,14093884494344469569567),(1637,13134590746069945851940),(1638,14093884496544566927454),(1644,562999986905186364),(1647,136352328237224),(1652,500914421643819640010762882085025894088710),(1653,12617965716),(1655,13134644787066249257001),(1663,977398777151930452),(1664,309521886228262383120697229360),(1666,106115556016156),(1675,2535603290470878943056946704973884),(1683,13134568228071808999492),(1684,1711436583582261277),(1687,14462751817976563679278),(1691,1715922041267961924),(1694,15302287460),(1695,127246378976657376568582212),(1700,106390084321065884673318929),(1701,2031795),(1702,309519165554800378403080085529),(1705,37783433354953238614933524),(1707,309521886228275893918706802729),(1708,102262970490925),(1712,107599010100150317097525289),(1715,309521886228302930912586891324),(1718,309521885896220999688657412137),(1720,309521886228302930912586727472),(1722,2576168112700828914875934930878544),(1723,12987070831177568067609),(1726,135252682399910),(1729,309519166034501308108228821040),(1733,111225861386506744732852297),(1736,18777536198219978401174215792364224537),(1758,314473646569853338256736239648),(1762,1026939476592181401),(1768,2535581007550171788191001263603741),(1784,37783433354953239219109968),(1788,99136086636478846428848136),(1792,309519165554746328059786534937),(1793,16711868629),(1802,1121517267924459668),(1803,11437553315291882373142),(1807,4989925902354574382329440137682992),(1809,38388006967746293205270566),(1814,38386973832960382815485977),(1821,13208440776058035019814),(1822,172879561212315112242957625037848582643718),(1824,13134644792563942072356),(1825,2535603289261842402441629530554413),(1830,14093884491596093153335),(1832,1121513962476322880),(1838,136897520074816),(1844,35893476559417857741561012497716887612),(1848,116560850264148),(1856,37783433251362199170162713),(1859,14093884482798926389303),(1860,309519165960682791220285775897),(1864,1661896990164615260),(1866,12617998484),(1868,37783433377474536360345636),(1876,881516070650823149021578207252),(1891,11342758040),(1901,1711436585864364092),(1903,107599010140684363212816420),(1909,14093884498192760496190),(1910,1135043461647204461),(1914,107599010140682712871411717),(1917,16711852231),(1935,1581114),(1938,38388006967746290453422121),(1950,136350314733717),(1956,12483289211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e014854b0085 0x44b08693003d 0x13fc48b84f1082e 0x602081c10442) (w 0xeb40008b99003d 0x10619381d88003 0x34ba042c3711031 0x7c424982450e92)) (q (w 0x1f7458c8397099a 0x3fc02840a1872a 0x2a92028ca7b09e6 0x38b40ec40d79ab2) (w 0x24ba06cc9d914f6 0x80c0ec40e7803e 0x60a074c0a50ca2 0xe5406740f18026))) (q (q (w 0x34c1fe80ce81f3 0x6e418140d3872a 0x13cc20540ff85d2 0xd7c5a882a68227) (w 0x2a442e48a38822f 0xbac2a7411f953e 0xae20a2c10d05da 0x58e1c883931772)) (q (w 0x69e06d80e10709 0xc020d4c0031521 0x69e69e83c1034e 0xc6a0ddc4231251) (w 0x2a4a0e0c31d067e 0xc45a241d18dde 0x2d140938b988407 0xf441be8a911626)))) (q (q (q (w 0x69c1ab8161036e 0x6a40528a8f0562 0xfc1c041279522 0x10bc2218aaf0bda) (w 0x21444438663050e 0x13ec0c28487100e 0x102c07281ff081e 0xc6451980310b86)) (q (w 0x62c213818f1626 0xca41e8897306fa 0x24a41c2814d035e 0x69c1ab83c1024e) (w 0x2a3c15880171556 0x2a4417381a9014a 0x152c0e8403f89a6 0x63c018840b09f6))) (q (q (w 0xe1419489730316 0x69c0d483c11252 0x29454780171556 0xc626982e71522) (w 0x60c2998be11465 0x6dc2a58a930a4a 0x2b5442c803102c2 0x6a401f87ef0fea)) (q (w 0x2a440528a8f034e 0xfe7448a328063 0x41c08e8a93186e 0x2a3c00b83571252) (w 0xbf2093ca91014a 0x49c015810702aa 0xf04173803114ea 0x2a4400b81a70352))))) (q (q (q (q (w 0x14e41f5854a8057 0x6dc0528a8f1526 0x5c0d38161020e 0xac0dd81a91522) (w 0xac39589ee8057 0xfe01f8a8e8063 0x3541ae8737014a 0x2a4c61b82ed05fe)) (q (w 0x34449480030062 0x216c052802b13de 0x30dc01f40d196a2 0x4dc4948737014a) (w 0x27bc068834906de 0xc0188a930056 0xc607083048057 0xfe06f84fd0569))) (q (q (w 0x612015c02b1521 0x70418c80e503fe 0x34618e82ef067e 0xac18881e5001d) (w 0x12640ed8148824f 0x5265bd8ac10cfa 0x2a920a6c00113e9 0x60e0b0815f82be)) (q (w 0x6160098003125d 0x1414498418b829a 0x69e0018cc0831f 0x337a0d4c14d0466) (w 0x36c0b081af968a 0x70608e8cc08377 0x6ee0ac814d0376 0x180c1f9813f1c85)))) (q (q (q (w 0x74651c813f892a 0xa1424784770c81 0x116c0c486f7044a 0x1f1c43282ab04ce) (w 0x28440e288b11156 0x14f40e181571112 0x172c1ab82a903ee 0xac0af81898bf2)) (q (w 0x6ec0b080050442 0x74453d415f829a 0x1cb4552853d000a 0x8e433441c382c2) (w 0x70c09884f71896 0xd5c0af8a9f0622 0xac0b08be9000a 0x16110814d0376))) (q (q (w 0x4c0c78189034d 0x1401581bb03b2 0x160a682210026 0x140b080df0ad5) (w 0xcbc195800c800b 0x53400281c0801b 0x42c571400582b2 0x8cc0c2822082bf)) (q (w 0x626119892e830b 0xb5a0c2c1850299 0xa2c0b480a303f6 0xb8435f837f0be6) (w 0x336429d80ff13b2 0x47c1f9813f013e 0xac30180db1472 0x584480865106b2)))))) (q (q (q (q (q (w 0x37204fc69f092a 0x29ec4dd809f0a7a 0x27e0a6802b02c2 0xd2a06ecd370dd1) (w 0x584552409f813e 0x584027409f813e 0x27e0028229013e 0x1a3417d80831679)) (q (w 0x35c433b8d828107 0x352c5f2888081ff 0x4fe06d801b8036 0x219425c80bd0035) (w 0x14f40a388ab0076 0x18ac058401b827e 0xac42e4801b01fe 0xd643018c3f02f2))) (q (q (w 0xc7c09884f707e6 0x2a940418a390696 0x140bc814d0056 0x6e1108185013e) (w 0x4c041c11d125d 0x6e0a682210036 0x4c28286df0305 0xfc00d814d0442)) (q (w 0xc1c08e80e68037 0x4741d3401b8036 0x1600282290036 0x62200dc12d19d5) (w 0xbec2cb403f8006 0xd44002409f86be 0x3fe28f80a8800b 0xcdc122816f019d)))) (q (q (q (w 0x1ba401d88a50fba 0x1afc063853d022a 0x6ca067c60305c2 0x456063853d07e6) (w 0x26a2096c2150211 0x7dc047832302ca 0x83c01f80a502b2 0x884002802b029a)) (q (w 0x294100808e8263 0xb0c047413f954a 0x65a0b7c62b0682 0xcfc13f834701fa) (w 0x5e6173831d05f6 0x10dc0a1855b0591 0x21f4442874f08e2 0x2ea4161864110fe))) (q (q (w 0x49c46f81839dea 0x207c45780a5011e 0x48c2a085c1115a 0x9144558865114a) (w 0x22c43e38267047e 0x180c1548531038a 0x1435f806506b2 0x60a0c2c02b03ee)) (q (w 0x22b440f88af0b96 0x219445281230b82 0x99c11f82451156 0x14c40e288b10f8e) (w 0x7dc1ac86030552 0x27640c280fa8307 0x1f1c133823d02f2 0x7dc1ac82a91162))))) (q (q (q (q (w 0x22ac43285c102de 0x714456881f0c06 0x3ee01580050a62 0x261412882850581) (w 0x3a418b82c30306 0x150407d81d91182 0x219440f82670b82 0x22c445588ad0f8e)) (q (w 0x14c43018359038a 0x7dc1548221000a 0xac098814d0352 0x88400281a9027e) (w 0x26e2074c1590056 0x26a207dc9bb014a 0x2940fb89b9035a 0xac5f483230352))) (q (q (w 0x3a2098c14d000a 0x2472098c13115a2 0xfc0ec81f7035a 0x534002802b0262) (w 0x37c5a28af08263 0x4c449880e9029a 0x4c40af890e8263 0xca40a640e981d2)) (q (w 0x3a60ac80e90263 0x2a7a09fc2ed0779 0x153a0afc1070676 0x2dfc51c416f81aa) (w 0x88408380050056 0x6ba0bcc0e9007e 0x13a40bc852501be 0x4c4074815f01d2)))) (q (q (q (w 0x19dc5fe40e982b2 0x4c63758d171156 0x5e629c835b0dd5 0x8a40018325074d) (w 0x60e0a6803f01d2 0x5ee0bd855f1741 0x7820c2c62d07ed 0x7a20c4c3491d2a)) (q (w 0xea44d6849507f2 0x13e4081823f048a 0x20e442c8629066e 0x22bc74c81bf0fba) (w 0x3bc35f8831114a 0x28ec18588df13f6 0xc1c15885f902ca 0x210a0b2c2e106fe))) (q (q (w 0x11a0c7c191000e 0x349c31b81bf0ed2 0x1fdc5bd80f707a2 0x121c63d88931112) (w 0x28ec2e483f30906 0xc04175818f1442 0xac42fc816503f6 0x8a40c480130056)) (q (w 0x21c552404786fe 0x25c0dc89d9008e 0x60c00280e901b6 0x11e0158221029a) (w 0x24c407bc00700fd 0x141108013008e 0xe2a009c14d0056 0x120c51c404781c2))))))) (q (q (q (q (q (q (w 0x2a9409488ad103e 0x2b8c0dc89d9008e 0xac2fc814d000a 0x2472094c0130306) (w 0x22b4211881f0906 0x13d418385f9182e 0x38418281b913b2 0xac00280130252)) (q (w 0x26a2009c14d0306 0x9e41104129968a 0x1401580db008e 0x3a41148013074e) (w 0x88407b8080808f 0x207c241812881ef 0x4a62fc8c17115a 0x4a449881450601))) (q (q (w 0x38418281b913b2 0xac009804701ee 0x4e0a68183000a 0x9643a681ab1061) (w 0x19466c80a303f6 0x22ac01d83f317a2 0xcdc12086030be6 0x1f7417086bf06fe)) (q (w 0xd6429881c5114a 0x25c0dc89d903fa 0x2a9411483a70442 0x53400881cb03be) (w 0x864279852e808f 0x282c36382a5082e 0x15408c8377058a 0x15664f826b0662)))) (q (q (q (w 0x14d423e83f10eed 0x9743a7814308e6 0x6ac16e805503f6 0x36c1e8819f037e) (w 0x1fdc2f98139115e 0x22ac43288b10f8e 0xcdc1208245047e 0x180c60b88a50fba)) (q (w 0xd641bf82e10d7e 0xe9c57181b913b2 0x36c08940558452 0x327c19883410e4e) (w 0x4840fe805504b2 0x22ac43280db164a 0x305c45287dd066e 0xdfc17086bf0c06))) (q (q (w 0x77c57181b913b2 0xe9c01580050396 0xd6407482290022 0x2a940238183029a) (w 0x60c07480130022 0x13c073802b000a 0x3a411480130022 0x11e0da80968027)) (q (w 0x6d41828b5102dd 0x4e009814d008e 0x41c328811f0171 0xac2fc8013000a) (w 0x11e0c1815f0562 0x28e44ec837f0ea5 0x37c2928b11074e 0x57c15880470442))))) (q (q (q (q (w 0x6dc07482290056 0x4c0c18357000a 0x1562e48c98808f 0x24ba03fc4af00fe) (w 0x11c08383a7064a 0x1e72023c0e90452 0xabc120813d0196 0xcdc00a81e70542)) (q (w 0x1afc41882e106fe 0x1af40b4401586ae 0x164467481f3046e 0x17e42c185bd1c82) (w 0xd341a78758812f 0x27642aa82fb0162 0x5457083310682 0x1f7429c81b7112a))) (q (q (w 0x219445887a7114a 0x5e445788591156 0x107c0aa40158c06 0x54051c22115c6) (w 0x7f40ef81cb0242 0x445528229074e 0x8a4008804f01ce 0x2a942438dd08023)) (q (w 0x56328811f1472 0x1a741848389012d 0x49404c40978562 0x284431a80971352) (w 0x219440f885907a2 0x12342408acb0fee 0x22c445588ad115e 0x5e41098bf9114a)))) (q (q (q (w 0x326451d88df13f6 0x17e41ab81b70b7a 0x8ba04bc5330562 0xf440bd830f070e) (w 0x123441c87f710b2 0x309c45288b1115e 0x40c4d489ad02f2 0x1abc27c80551476)) (q (w 0x6dc29980970c52 0x28c15885f906ae 0x5540688a7c80ab 0x108c00d84271c06) (w 0x120c6c8888706fa 0xd5c4988a3b0b92 0xac42fc807f0442 0x108c40b82028037))) (q (q (w 0xf44241837d123a 0x22c445687f7103e 0x1fc110801b02f2 0xac400a8aab00aa) (w 0xac02380110bf2 0xd5c00281b701d2 0x326a008c0130306 0x440a64013846e)) (q (w 0x6e09b83a68023 0x28e2023c3330021 0x8240c24055834a 0x164432d83cb093a) (w 0x207c42c8a7b0e7a 0x13cc565845710ca 0x22ac45688af13b2 0xd241af8e69114a)))))) (q (q (q (q (q (w 0x2b8c06f8b250016 0x2404552800714da 0x1a7402a8487034a 0x17e42c183c10036) (w 0x11c19e800f0b7a 0x6e01580050022 0x2a7a02ac1a50021 0x222c11d807f867a)) (q (w 0x28e45528cef10ca 0x14023801b00aa 0x3ea00dc02b0022 0xc9c4dd4055864e) (w 0x26619e8010812f 0xb5456581f3046d 0xb8409888a51d32 0x160c1a980290d7e))) (q (q (w 0x28e34e85bd0bf2 0x139c182816d07b9 0xd1417483430296 0x14c405189d905f6) (w 0x2a941d380a914da 0xdbc0d28a1d1202 0x4ec21940a382b2 0xebc0b187490be6)) (q (w 0x7cc0fd820b017e 0x3a6456587a7103e 0xb8445288b1115a 0xe9c2a585390d7e) (w 0x160c50e8901154a 0x2c60d885bd0bf2 0x7cc00980a914d9 0x2764720859106be)))) (q (q (q (w 0x2c4565803b10ca 0x152c1ae88a51156 0x2874480892f154a 0x17e42de80a3034a) (w 0x152a009c583001e 0x2cc4dd40a3852e 0xba41a18291064e 0x276417d8345013e)) (q (w 0x21941b788ab0052 0x2a9454f8cef0146 0x4c11481a5125e 0x44002802b0132) (w 0x29b2009c0470036 0x2a94054801b810e 0x14015836f034a 0x2640078011008e))) (q (q (w 0x14043802a8053 0x29ec2af8434813f 0x121c1d782a31be2 0x47c00a86bf09e6) (w 0x2c944ec8dc51472 0x207c05480df06be 0x152c04f88ad14da 0x2404552835d0a72)) (q (w 0x43419687d9034a 0xac2fc80110782 0x11c04c800f0052 0x3a2451c4015800a) (w 0x694552892f06ba 0x3c2fc8029002a 0x44002802b0132 0x2945504015808e))))) (q (q (q (q (w 0x4dc54f4029954a 0x2640d28a9e808f 0xccc55240998022 0x28e008809f834a) (w 0x28c01581a50035 0xc40088099000a 0xe8200dc01106de 0x1242ad8231061a)) (q (w 0x50464d83390a2a 0x2343f484010492 0x22143fe87670f7a 0x19f4320887f10fa) (w 0x261414280590cee 0x9dc3098ccb0b32 0x2194161826704d6 0x12043b087dd0f8e))) (q (q (w 0x1edc4448487091a 0x9c45288b11156 0x152c23d8c0f17f2 0x28c00d835d0a72) (w 0x4c00883c1000a 0xac2e585f903ee 0x4e00a8099055a 0x560018d4b0629)) (q (w 0xfa00dcb6b108d 0x21a018c003012e 0x29b419e8a9f0006 0x28c002802b0152) (w 0x44009851f0006 0x461168a6c800b 0x1400b81eb0aad 0x5c04285568027)))) (q (q (q (w 0x126052810d000a 0x29401586491471 0x2340e68a6c811b 0x2360158603014a) (w 0x1a0418280a10b49 0xfcc06e803d03f6 0x77c0e581fd00ca 0x1a64455803b0c06)) (q (w 0x229404685f71e7a 0xac29c86b90dce 0x124014801306ba 0x1400b8557038e) (w 0x3a1c4ec403d814a 0x102c1af811319fe 0xf453680a9164a 0x71c04685f71e7a))) (q (q (w 0x2c6405280170aae 0x14e435c86e7114a 0x124014835d000a 0xfd451c403d8026) (w 0x23601580a500cb 0x34c0154099800a 0x114c4ec40a3800a 0x26453680df0146)) (q (w 0xaac2cc8c0f04a2 0x72c01e81f70622 0x29400b855703be 0x1f1c45287dd0c06) (w 0x1b9c45588651162 0x1401585390d72 0x4c024802906ba 0x14032802a807b)))))))) (q (q (q (q (q (q (q (w 0x1442ae841c80cb 0x19453680df03fa 0x35b42cc86710cfa 0x3ec11481f70622) (w 0x219442c803d074e 0x229445588af1072 0x1ae41ae85390dce 0x4c02480290c06)) (q (w 0x11c002802b014a 0x4e00280170aae 0xa400b872f0aad 0x11e58a80fa807b) (w 0xaa01ec03d0009 0xdbc0548a6d0236 0x17dc1414049814a 0x12b445588650092))) (q (q (w 0x2940e380a914da 0xf435c802b0c06 0x1400b855706de 0x35c17080a08093) (w 0x1a640ef81cb13b2 0x14046803c80a3 0x33ac02a40658092 0x194536805581c2)) (q (w 0x5c2ab836f0092 0x14052801303b2 0x7cc121814e8093 0x2094410874f0856) (w 0x16402b84910cde 0xd4004828d0cfa 0x6f42288b5f18d6 0x72c0638503022a)))) (q (q (q (w 0x6c435c860303be 0x22b429c801303b2 0x22c43d388a51632 0x22bc42c88ab0076) (w 0xf4024835d0f86 0x2600286990056 0x1d442c1806f08ad 0x7c40b580c500a2)) (q (w 0xe5405f802102b6 0x29b4054835f13b2 0x155c1d386990012 0x2940ef81cb002e) (w 0x30c29c81b10dbe 0x2c643ee801303b2 0x1f0c45887a7114a 0x1401e804906ba))) (q (q (w 0x180c01140098056 0x22ac432803b014a 0xac002835d0f86 0xc9c00440218a72) (w 0x10ca011c01303b2 0xefc0628749053e 0x6c40918399017e 0x229458c87dd0a72)) (q (w 0xaac45588650f4e 0x22c43e3860303ee 0xac002835d0f86 0x3a5410f810880a3) (w 0x1444ec835f0d06 0x84536802301f6 0xd7429c800909de 0x29401e86b90092))))) (q (q (q (q (w 0x1400b85570056 0x4c0ec81df0396 0x1b7c02a808e8013 0x4c0ec836f02ee) (w 0x1400b8557001e 0xdb402340218012 0x5c2ab802906e2 0x4c0ec8009000a)) (q (w 0x310c05383f68047 0x26142cc8167041a 0x49c05e804504a2 0x1e9c432885903fa) (w 0x22ac457835f1d2a 0x14438689d91162 0x8c301835d0a72 0x4840fb80210362))) (q (q (w 0x4c0ec8009001e 0x5c2ab81cb03be 0x248a004c0050056 0x12009c0db01c2) (w 0x2439c40218502 0x197c0ca40218042 0x8400483728047 0x860428aa48013)) (q (w 0xf61b78b510505 0x1ca023c5171261 0x82c32e865b0776 0x160c2de8e41199a) (w 0x1ae401585f90c66 0x229458c8acb0012 0x22b440f88ab10ca 0x772024c0050d32)))) (q (q (q (w 0x4ba028ce4104be 0x229402840558ab2 0x18cc2fc8861110e 0xac00485bd000a) (w 0x15e1b880a880a3 0x7ec1ff80390049 0xe5402580cf02b6 0x1e9c45287dd1156)) (q (w 0xac1ae87911162 0x14f400286b90012 0x93c0104025818e 0x534004802b007a) (w 0x29b451c8005002e 0x1400b814d0e62 0xf40a64039954a 0x47c0768005002e))) (q (q (w 0xe400286b90ca2 0xac0048a3914da 0x5c02b814c8073 0x12e01c8aa5000a) (w 0xfdc68082591dbd 0xe5c09e814105ee 0xcdc0f885290792 0x1f7458c88650be6)) (q (w 0x2294455839505c2 0xd241af81dd13b2 0xe9c34c80a9007a 0x287400b814d0bf2) (w 0x28e4328811f1202 0x12c35c802b0072 0x31d202bc009000a 0x5341af82e9161e)))))) (q (q (q (q (q (w 0x1744ec8039002e 0x12c02b8901143a 0x331400280090056 0x15c02e89d906be) (w 0xac50e89010096 0x1400b814d0012 0x17e403880048073 0x151a025c02b0012)) (q (w 0x24c4127805786de 0x1cac01b8a7d09f2 0xac243804b0c52 0x56401c8017029a) (w 0x9340e980050012 0xde0028039002e 0xdc42b38b0d1085 0xaec182404b9476))) (q (q (w 0x9bc03e83710ace 0x18ac2dc40598096 0x1b147168d7503fe 0x24c453e89d90aba) (w 0x105c02c872b022e 0x121c09b86991c06 0x19600b814d0096 0x1cac5f681171e91)) (q (w 0x221c25084f10d4a 0xac2fc8d8b00b2 0xe401b804b0012 0x1660028017029a) (w 0x13c477d80b51379 0x19402c86290e56 0xdc09b804b0b92 0x53401580090bf2)))) (q (q (q (w 0x56401c8005002e 0x5c0a680390e6e 0x24c0814037800a 0xe5402a404b821a) (w 0xd4c5cf82e1004a 0x1a644528b190fba 0x12b445788591a92 0xac2fc80050d72)) (q (w 0x24746358f1f0012 0x12431480350096 0xe400b814d0d32 0x229458c89fb11be) (w 0x22bc42c88ab0076 0x1401b86b9095a 0x9601580090bf2 0x191c10d84e1087d))) (q (q (w 0xdf45178c810c52 0xb9c48e8193021e 0x944d486a7009a 0x2b2c58c803b10b2) (w 0x229445588af1072 0x17e4516830b095a 0xe400b814d0056 0xdc35c86df02b2)) (q (w 0x3c7a012c009000a 0x5c0a6803582e2 0x1260048037000a 0x13e467f836304ad) (w 0xdc01280071ce2 0x124314802b0012 0x2ce2025c039000a 0x2fec6b385610566))))) (q (q (q (q (w 0x3c7c35c8353173e 0x248c2f185270a6a 0x5342fc80490096 0x121c2e48005002e) (w 0x9400388e9140a 0x1260158009006e 0xd4c2b0839f1901 0x35d458c82a30566)) (q (w 0x1a540288e1f1ace 0x1ae401585f90c66 0x8d2025c009000a 0x12c213821b07aa) (w 0x1244d786a705ce 0x1724243800711d2 0x534004802b004a 0x56401c8005002e))) (q (q (w 0x30c0214025806e 0x4dc48e8a2f0332 0x4d2021c017029a 0x121c6c5865b0b1a) (w 0x380c20b80430b92 0x2c456881f0bf2 0x1401c8017004a 0x10e01580370012)) (q (w 0x3bac6408765145d 0x1a9c173819306fa 0x1435c802b1352 0x244c19a86148093) (w 0x18a42788efb016a 0x10c02484871b16 0x2b2c58c881f10b2 0x2c45288ad115e)))) (q (q (q (w 0x5342fc8025026e 0xac0ac8039002e 0x1cdc0048005006e 0xe40028017029a) (w 0x5c395814c804b 0x11a01bc0050072 0x5c0e94043864e 0x10a023c039000a)) (q (w 0xe400b814d026e 0x1052021c005004a 0x22437e8cc718ee 0xdf40ea89d91926) (w 0x8c40ff8d7d1686 0x26f40228a170d4e 0x202c2e980371262 0x222c58c87bb16f6))) (q (q (w 0xb1c44388931112 0x10c09b8047090e 0x1400b814d0bf2 0x172c15681f70072) (w 0x1cdc004802b004a 0xe40028017029a 0x358433e8c0a806f 0xd7c74a8865017a)) (q (w 0x9c4ec88ab0ec2 0x28b4185805d095a 0x7dc2fc88df13f6 0x172c01b86b90dbe) (w 0x53401580250012 0x248a013c005002e 0x1c1938d5702a6 0x5c0a68027090e))))))) (q (q (q (q (q (q (w 0x172c01b80050d72 0x1e01580250012 0x207c11d83271239 0x1c09b800b115a) (w 0x9401c8017029a 0x1e0048005006e 0x237c4fd805d1e3d 0x94004802b006e)) (q (w 0x2e0028017029a 0x2c2438c8f1aad 0x2401580250b96 0x185401b80050d72) (w 0x2c2438d5706ba 0x172c00b814d000e 0xdc35c802b004a 0xe439b8009000a))) (q (q (w 0x1e0028017029a 0x8ca004c1d31471 0x1c00a400b800e 0x560038003154a) (w 0x141c28f802f05f9 0x5c0a680070472 0x540888a7b009e 0x14536800b125e)) (q (w 0xa5403b8794804b 0x12a405685070256 0xbd407a81b101c6 0x3c01284130bee) (w 0x53400382cb0d72 0x29ec34c8531002e 0x24bc00a83a70222 0x21c0028a6d0016)))) (q (q (q (w 0xc00a802b14da 0x3fa012c159000e 0x1c0a680278006 0x532017c005002e) (w 0x1cdc0c04037802e 0xc840eb818c8073 0x1f0412380ba8087 0x14a4317846d0276)) (q (w 0x2240ce83dd06fa 0x11e0028c77000e 0x1261aa853f0a5a 0x159417281f9181d) (w 0x1ae4015804700d2 0x30c40448c7706aa 0x6741ee837d0a52 0x11e0248005000e))) (q (q (w 0xac0ff85450429 0x387a024c235000a 0x140158e3b0456 0xac2fa80388097) (w 0x1460028017029a 0xc02ac7311549 0x3c04d86e280b3 0x24bc063873900a2)) (q (w 0x1ae400b814d0056 0x10a028c53d000a 0x8440ff8a7b1c46 0x1ce401c8eed056e) (w 0x1b7c00383610056 0xbbc497853d0d72 0x1400b814d074a 0x2dec0a480c080bb))))) (q (q (q (q (w 0x1961f985cb1582 0x1a668280cd0609 0x5cc03081d504f9 0x10b42b780f502ea) (w 0xc82030c2e71a0a 0xa4c6488a7b06fa 0x2b14031840d00c2 0x19469f88091156)) (q (w 0x341451c83f3008a 0x287449786b90202 0xb9c29585231202 0x2a7c2e586df1dda) (w 0x5c0a680070e72 0x276458c802b000a 0x318c7548a3880c3 0x172c030882d10c2))) (q (q (w 0xac39c8a9f1dda 0x5c0a680071a0a 0x1b8a030c6df000a 0xac39c8eed00b6) (w 0x1ae436f8017029a 0x1c0348061000a 0x26ec0028017029a 0x16e005892f064e)) (q (w 0x7541eb829b008d 0x12c4c281a30086 0x2b2c58c803b10ca 0x229445586b30fba) (w 0x84437189d914f6 0x16c29e80c700ba 0xb9c54f8eed0b96 0xc9c4dd851f0e72)))) (q (q (q (w 0xac00b814d000e 0x2c4978901143a 0x10e00286b90dbe 0x1dc4ec80490071) (w 0xe9c080827101ea 0x5c0a684130596 0x10c4bc8007000a 0x164005804300a2)) (q (w 0x1400b814d000e 0xbc0bf80070006 0x12bc0128017800e 0x2c4978097004b) (w 0x10e00382168073 0xac30083f91aa5 0x11e00b80050d72 0x34140218b5101e9))) (q (q (w 0x8746be4043800e 0x1acc17381d5087a 0x179c2dd8d528093 0x1436f83748097) (w 0x12c16d4051802e 0xd544ec83a5015e 0x6c404a8a7b0d72 0x10c06385310056)) (q (w 0x2c4978017000a 0x1c02882d30072 0x1dc41ff805e8073 0x12ec04584911052) (w 0x1e9c01d8451037a 0x99445888ab10a6 0x194401c84b10dce 0x10c063804700a2)))))) (q (q (q (q (q (w 0x1c50e8901125e 0x14c400286b90056 0x62c0058025002e 0x1c00180070016) (w 0xbc0bf4005802a 0x163c002c005000e 0xc040968ec6800f 0x2e08689791a96)) (q (w 0x2a00ac59d0009 0x12ac0ae400b812e 0x147412540178946 0x9600280df0322) (w 0x12005c00b125e 0x167c002402b8982 0xe62038004805f 0x100a01dc6210009))) (q (q (w 0x16840024043800e 0x12e3078004808f 0x12028c4690009 0x12f4002405995ca) (w 0x1764b2800480b7 0xe0202fc26d0009 0xcc0024007800e 0x1647580048067)) (q (w 0x1245d9807904a5 0x65410f81ed04aa 0xb9c134842d0942 0x8e0058ad10046) (w 0xc1c4fa8cc1074d 0x2e005802315a2 0x572011cefb0065 0x106c20b84a108b2)))) (q (q (q (w 0xe416885df001a 0xdc0528047002a 0x2cec01180030002 0x2e00580018b1a) (w 0xdc42b38b0d0779 0x36005804701ce 0x11c025801700b1 0x32200bcbc7002a)) (q (w 0xec02582e705be 0x2c2168bc7002a 0x5c000800b801a 0x6012800b0b1a) (w 0x2e0858b510035 0x4fa000c00100b9 0x3a42006c2fd16a2 0x2a7a00ac23b0bfa))) (q (q (w 0xdbc0064017839e 0xb9c1b782fc801b 0xbb406a82fe8037 0x28b40f789228047) (w 0x31dc289403394de 0x15843fd87930856 0x19cc00e804311be 0x6f46bb813300d6)) (q (w 0x6c474084631d12 0x14cc11386b9018e 0x2c643d388590512 0x17f445288b1115e) (w 0x76001854b06ba 0xaaa01cce4d0001 0x1d2421a810503ea 0x3cc3c187870f12))))) (q (q (q (q (w 0xe6419c8397027a 0x24436487c71c2e 0x22c43e587dd1632 0x14e46228395114a) (w 0xb84102869d0d7e 0xd41d3403b8002 0xd6000835d1e4a 0x11cc639817d1769)) (q (w 0x17fc2f682b309ba 0x362c016866100da 0x1a5431983bb090e 0x214c44488b70002) (w 0xb600085c31012 0x10e456881f1b15 0x2dc26d8a410e95 0x157441c8acb1632))) (q (q (w 0xa2025c001081e 0x210a02cc00100fa 0x8e1b78b510046 0x271c01c82bf116d) (w 0x26a40fe80231766 0xc14070805c8047 0xe74423406186de 0x9a405582ed0ac6)) (q (w 0x147c01582d316a2 0x38f419a402b8002 0x216445c84cd072e 0x1f343e887cf0fbe) (w 0xe546de82e106ba 0x6c434a86b90a72 0x1a2400240638002 0x1394283805b09da)))) (q (q (q (w 0x15540318e1701ca 0x276406c83951b7a 0x8e45d9839d03fe 0x6c429c86b90d2a) (w 0x7640008a1d1202 0x3c015815901f6 0xae03080230336 0x104c176802701c5)) (q (w 0x10a02dc06104d2 0xac02d81470bfa 0x401180610a72 0x17426383bc8057) (w 0xac021c191008e 0xac02080748057 0xc1ba404786de 0x385202dc6510dbe))) (q (q (w 0x24bc49289230026 0x185400a83270a46 0x9bc02d85fd0876 0x8c01586b9008e) (w 0xc9c01f40138002 0x10602080fa802b 0xc401540478056 0xc41ae81568063)) (q (w 0x4c29c8047090e 0x4011802b0b8e 0x3a1a018c1eb0027 0x4102855d07ca) (w 0x16e03d8a7a808f 0x11c02d803b14d9 0xd740868bb313b2 0x77c07d81370466))))))))) (q (q (q (q (q (w 0xac01880130396 0x8cc1ae81cf0046 0x171c00980310a72 0x4e00080230056) (w 0x8e00987370079 0x3e0098739001d 0x17f4122836b01f1 0x34a426f8a6d004e)) (q (w 0x1f9456a881f099a 0x170c45f88b71176 0x287417083550072 0x276451c89bb1202) (w 0x1ae40078bb30e6e 0x3e00080230026 0x68402e40238082 0x3c7a009c0230026))) (q (q (w 0x54000838d072a 0xbc200ac00f0026 0x26ec30a800306ba 0x3c00985c5002a) (w 0x1cbc139400f8002 0x4e021800f0052 0x32004c3c10011 0x984131824d037a)) (q (w 0x1640018e03005e 0x121c3308aa51262 0x362c2f386330b86 0x4009800f0012) (w 0xbb439588808013 0x24006c56716ee 0x22fc45d87a7103e 0x2ecc4ec80130072)))) (q (q (q (w 0x4e39b80548013 0x26f2004c00f0012 0x3c00489bb0e56 0x2c8c39580588013) (w 0x24086802102c2 0x17f40134009801e 0x28e46a68e8914da 0x69419e892f153e)) (q (w 0x2ecc4ec83550012 0x2404f400f80c2 0x10c0048351001e 0x3e0e48aa48013) (w 0x19a00acb150011 0x14c02f809d00a2 0xf645a281090092 0xb9c134801507b6))) (q (q (w 0xc1c1d382290036 0x117410640158012 0x29b428380c7189a 0x11411c86b3002a) (w 0x28e44978307074e 0xb9c134835d0d72 0xdd4004801b0a72 0x214200ac0010dbe)) (q (w 0x29ec010cb0b0096 0x1a5435c8539002a 0x6c451c8307074e 0x4004801b125e) (w 0x540068aa4802b 0x54400e8032801b 0x2417382690782 0x5600680610dbe))))) (q (q (q (q (w 0x9a448e80c3145d 0x54701806105ce 0x394200ec009001a 0x6c4700819b0042) (w 0xd7435c86950782 0x14e400482e704d2 0x762010c00100c2 0x380c00e80210a6e)) (q (w 0x56000800d002a 0xfb440f80eb005d 0x31c22884bb10ae 0x2b0412680570a66) (w 0x164243802d1c06 0x74c72e89311442 0xb9c13483c10e56 0x400a800d0012))) (q (q (w 0x61c5688010801b 0x2cf41e980fd14f6 0xd7436f83750ca2 0x340f582e704d2) (w 0x4600681370012 0x4dc008800f0019 0x7bc03f400d801a 0x28e41738269125e)) (q (w 0x27c00680090036 0x3e00681a5001a 0x2c17c80171471 0x14e4006833d009a) (w 0x9a400781eb06ba 0x694000800905ce 0x2e006809f001a 0x1ce40308035153d)))) (q (q (q (w 0x2c00482e704d2 0x2c1a8800b0e6e 0x2400580128013 0x532005c0370013) (w 0x13c00f400d8012 0x240018229007e 0x3c6608158801f 0x39a001c00d0006)) (q (w 0x240068329009e 0x2aac00286b4801f 0x340a2800f0016 0xf1400c8006800b) (w 0x24942078df90886 0x3b6c29185271c2a 0x2b5440582bd0dd6 0x222444580e11596))) (q (q (w 0x17f461a8c27110e 0xc15884af06b2 0x24742e18487001a 0x400281d9125e) (w 0x1e00284e91262 0x22b440f81e3040d 0x8841ac85fd01de 0x1c07881d90562)) (q (w 0x24000800d0006 0x1c07884e88003 0x40404003801a 0x600480070006) (w 0xe002800b0106 0x3c4497800b0239 0x940018001001a 0xba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h66 h82 h90 h100 h113 h116 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,Z4083,Z921,Z921⟩,Z1734,Z2770⟩,⟨⟨(R u71 Z330 71),Z3823,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z4147,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2025,(R u57 Z2928 57)⟩,⟨⟨Z531,(R Z3933 u60 60),Z531,Z531⟩,(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),Z2268,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z716 7),Z4001,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1555,(R (R Z2461 u44 44) u64 64),Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,Z4099,Z961,Z961⟩,Z1825,Z2796⟩,⟨⟨(R u1 Z389 1),Z3866,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,Z4163,Z1184,Z1184⟩,(R u121 Z2093 121),(R u121 Z3026 121)⟩,⟨⟨(R Z568 u44 44),Z3950,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1393,(R u101 Z2320 101),(R u128 Z3298 128)⟩,⟨⟨Z759,Z4034,Z759,Z759⟩,Z1578,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3454⟩⟩,⟨⟨⟨Z159,Z3722,Z159,Z159⟩,⟨Z1028,Z4115,Z1028,Z1028⟩,(R u101 Z1892 101),Z2832⟩,⟨⟨Z444,Z3895,Z444,Z444⟩,Z1209,Z2148,(R u57 Z3116 57)⟩,⟨⟨Z609,Z3967,Z609,Z609⟩,Z1495,Z2361,(R u128 Z3314 128)⟩,⟨⟨Z779,Z4050,Z779,Z779⟩,Z1606,Z2651,Z3525⟩⟩,⟨⟨⟨Z287,Z3775,Z287,Z287⟩,⟨Z1091,Z4131,Z1091,Z1091⟩,(R u101 Z1936 101),(R Z2884 u64 64)⟩,⟨⟨(R u90 Z485 90),(R Z3916 u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,(R u57 Z1248 57),Z2205,Z3178⟩,⟨⟨Z668,Z3984,Z668,Z668⟩,Z1528,Z2392,Z3337⟩,⟨⟨(R u1 Z814 1),Z4066,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1672 1) 37),(R u101 Z2740 101),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,Z4087,Z932,Z932⟩,(R (R Z1760 u66 66) u100 100),Z2780⟩,⟨⟨Z334,Z3827,Z334,Z334⟩,⟨(R u7 Z1149 7),Z4151,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2029,(R u121 Z2938 121)⟩,⟨⟨Z541,Z3937,Z541,Z541⟩,(R u28 Z1342 28),Z2276,(R u128 Z3239 128)⟩,⟨⟨(R u7 Z723 7),(R Z4005 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1559,(R u57 Z2499 57),Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,(R Z4103 u100 100),Z970,Z970⟩,(R Z1839 u44 44),Z2804⟩,⟨⟨(R u1 Z404 1),Z3875,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1193,Z4167,Z1193,Z1193⟩,(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨⟨Z581,Z3954,Z581,Z581⟩,(R u28 Z1411 28),Z2333,(R u128 Z3302 128)⟩,⟨⟨Z765,(R Z4038 u100 100),Z765,Z765⟩,Z1582,Z2616,Z3469⟩⟩,⟨⟨⟨Z163,Z3752,Z163,Z163⟩,⟨(R Z1049 u5 5),Z4119,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u101 Z1899 101),Z2850⟩,⟨⟨Z455,Z3899,Z455,Z455⟩,Z1215,(R Z2164 u122 122),(R u57 Z3124 57)⟩,⟨⟨Z626,Z3971,Z626,Z626⟩,Z1500,Z2373,Z3319⟩,⟨⟨Z795,Z4054,Z795,Z795⟩,(R u28 Z1612 28),Z2659,Z3545⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3782,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1100,Z4135,Z1100,Z1100⟩,(R u101 Z1941 101),(R u128 Z2899 128)⟩,⟨⟨Z500,Z3921,Z500,Z500⟩,(R u121 (R u90 Z1268 90) 121),Z2220,(R Z3183 u58 58)⟩,⟨⟨Z677,Z3988,Z677,Z677⟩,(R u90 Z1533 90),Z2404,Z3359⟩,⟨⟨(R u65 Z849 65),Z4070,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2754,Z3612⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3661,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z944,Z4091,Z944,Z944⟩,Z1787,Z2786⟩,⟨⟨(R u7 Z341 7),Z3831,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z4155 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2034,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u28 Z549 28),Z3941,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1349 28),(R u37 Z2287 37),Z3263⟩,⟨⟨(R u71 Z740 71),Z4009,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1564,(R Z2562 u58 58),Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z993,(R Z4107 u100 100),Z993,Z993⟩,(R Z1844 u44 44),Z2810⟩,⟨⟨(R u65 Z422 65),Z3879,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1197,Z2126,(R u121 Z3040 121)⟩,⟨⟨(R Z595 u92 92),Z3958,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1459,Z2341,(R u128 Z3306 128)⟩,⟨⟨Z771,Z4042,Z771,Z771⟩,Z1586,(R (R Z2641 u113 113) u116 116),Z3501⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3758,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R Z1072 u69 69),Z4123,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u37 Z1906 37),Z2859⟩,⟨⟨(R u90 Z469 90),Z3905,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1222,(R Z2169 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R Z647 u69 69),Z3975,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1508,Z2379,Z3323⟩,⟨⟨Z801,Z4058,Z801,Z801⟩,(R Z1630 u64 64),Z2700,Z3578⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3787,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u82 82),Z4139,(R Z1123 u82 82),(R Z1123 u82 82)⟩,(R u37 (R u7 Z1973 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z514,Z3925,Z514,Z514⟩,(R u121 Z1276 121),Z2252,(R u128 Z3199 128)⟩,⟨⟨Z700,Z3992,Z700,Z700⟩,(R u90 Z1539 90),Z2430,Z3380⟩,⟨⟨Z868,Z4074,Z868,Z868⟩,Z1724,Z2760,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z950,Z4095,Z950,Z950⟩,(R Z1814 u100 100),Z2792⟩,⟨⟨(R u71 Z365 71),Z3837,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z4159 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2074 57),(R u57 Z3012 57)⟩,⟨⟨Z557,Z3946,Z557,Z557⟩,(R Z1389 u92 92),(R u101 Z2310 101),(R u128 Z3294 128)⟩,⟨⟨(R u71 Z748 71),Z4013,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1569,(R Z2567 u58 58),Z3446⟩⟩,⟨⟨⟨Z152,Z3716,Z152,Z152⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z4111 u60 60) u100 100),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u37 (R Z1888 u5 5) 37),Z2817⟩,⟨⟨(R u65 Z431 65),Z3883,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1201,(R Z2142 u58 58),(R u57 Z3106 57)⟩,⟨⟨Z599,Z3963,Z599,Z599⟩,Z1470,Z2345,(R u128 Z3310 128)⟩,⟨⟨Z775,Z4046,Z775,Z775⟩,Z1595,(R Z2645 u116 116),Z3510⟩⟩,⟨⟨⟨Z264,Z3762,Z264,Z264⟩,⟨Z1077,(R Z4127 u60 60),Z1077,Z1077⟩,(R u37 Z1910 37),Z2875⟩,⟨⟨(R u90 Z476 90),Z3909,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1226,(R Z2194 u44 44),(R u121 Z3149 121)⟩,⟨⟨Z655,Z3979,Z655,Z655⟩,Z1515,Z2385,Z3328⟩,⟨⟨Z807,(R Z4062 u60 60),Z807,Z807⟩,(R u128 Z1647 128),(R u37 Z2716 37),Z3585⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3806,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z4143,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z523,Z3929,Z523,Z523⟩,(R u90 Z1320 90),Z2259,Z3211⟩,⟨⟨(R u7 Z707 7),(R Z3996 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u90 Z1545 90),Z2444,Z3386⟩,⟨⟨Z880,Z4078,Z880,Z880⟩,Z1729,Z2766,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,Z4084,Z924,Z924⟩,Z1735,Z2771⟩,⟨⟨(R u71 Z331 71),Z3824,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z4148,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2026,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z535,(R Z3934 u60 60),Z535,Z535⟩,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z2270 u100 100),(R Z3234 u64 64)⟩,⟨⟨(R u7 Z719 7),Z4002,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1556,(R u57 Z2490 57),Z3424⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z964,Z4100,Z964,Z964⟩,Z1830,Z2798⟩,⟨⟨(R u1 Z392 1),Z3868,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1186,Z4164,Z1186,Z1186⟩,(R u121 Z2096 121),(R u121 Z3027 121)⟩,⟨⟨Z573,Z3951,Z573,Z573⟩,(R u28 Z1399 28),Z2329,(R u128 Z3299 128)⟩,⟨⟨Z761,Z4035,Z761,Z761⟩,Z1579,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3455⟩⟩,⟨⟨⟨Z160,Z3733,Z160,Z160⟩,⟨Z1030,Z4116,Z1030,Z1030⟩,(R u101 Z1895 101),Z2833⟩,⟨⟨Z447,Z3896,Z447,Z447⟩,Z1210,Z2150,(R u57 Z3117 57)⟩,⟨⟨Z618,(R Z3968 u100 100),Z618,Z618⟩,Z1496,Z2362,(R u128 Z3315 128)⟩,⟨⟨Z780,Z4051,Z780,Z780⟩,(R u28 Z1607 28),Z2653,Z3530⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3776,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1092,Z4132,Z1092,Z1092⟩,(R u101 Z1937 101),(R Z2885 u64 64)⟩,⟨⟨(R Z488 u66 66),Z3918,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u57 Z1253 57),Z2217,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z671,Z3985,Z671,Z671⟩,Z1529,Z2394,Z3339⟩,⟨⟨(R u1 Z817 1),(R Z4067 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z4088,Z935,Z935⟩,(R (R Z1761 u66 66) u100 100),Z2781⟩,⟨⟨(R u7 Z338 7),Z3828,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z4152,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2030,(R u121 Z2940 121)⟩,⟨⟨Z545,Z3938,Z545,Z545⟩,(R u28 Z1344 28),(R u37 Z2278 37),(R u128 Z3241 128)⟩,⟨⟨(R u7 Z725 7),Z4006,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1560,(R u57 Z2503 57),Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3703,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z975 28),(R Z4104 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z1840 u44 44),Z2806⟩,⟨⟨(R u1 Z405 1),Z3876,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1194,(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨⟨Z583,Z3955,Z583,Z583⟩,(R (R u28 (R Z1418 u26 26) 28) u60 60),Z2335,(R u128 Z3303 128)⟩,⟨⟨Z768,Z4039,Z768,Z768⟩,Z1583,Z2617,Z3477⟩⟩,⟨⟨⟨Z164,Z3754,Z164,Z164⟩,⟨Z1050,Z4120,Z1050,Z1050⟩,(R u101 Z1901 101),Z2855⟩,⟨⟨Z458,Z3900,Z458,Z458⟩,Z1219,(R Z2166 u122 122),(R u121 Z3132 121)⟩,⟨⟨Z628,Z3972,Z628,Z628⟩,Z1502,Z2374,Z3320⟩,⟨⟨Z796,Z4055,Z796,Z796⟩,(R u28 Z1617 28),Z2660,Z3572⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3783,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1102,Z4136,Z1102,Z1102⟩,Z1958,(R u128 Z2900 128)⟩,⟨⟨Z503,Z3922,Z503,Z503⟩,(R u121 (R u90 Z1270 90) 121),Z2221,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z678,Z3989,Z678,Z678⟩,Z1534,Z2408,Z3372⟩,⟨⟨(R u65 Z851 65),Z4071,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u101 (R u65 Z1703 65) 101),Z2755,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z945,Z4092,Z945,Z945⟩,Z1788,Z2788⟩,⟨⟨(R u7 Z343 7),Z3832,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z4156,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2064,Z2999⟩,⟨⟨Z551,Z3943,Z551,Z551⟩,Z1358,(R u37 Z2294 37),(R u128 Z3291 128)⟩,⟨⟨(R u71 Z742 71),Z4010,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1565,(R Z2563 u58 58),Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3712,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z4108 u100 100),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R u37 Z1873 37),Z2811⟩,⟨⟨(R u65 Z424 65),Z3880,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1198,(R (R Z2138 u44 44) u58 58),(R u121 Z3041 121)⟩,⟨⟨(R Z596 u92 92),Z3959,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1463,Z2342,(R u128 Z3307 128)⟩,⟨⟨Z772,Z4043,Z772,Z772⟩,Z1590,(R (R Z2642 u113 113) u116 116),Z3503⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3759,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R Z1073 u69 69),Z4124,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u37 Z1907 37),Z2862⟩,⟨⟨Z470,Z3906,Z470,Z470⟩,Z1223,Z2170,(R u121 Z3142 121)⟩,⟨⟨(R Z649 u69 69),Z3976,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1509,Z2381,Z3324⟩,⟨⟨Z802,Z4059,Z802,Z802⟩,(R u128 Z1636 128),(R u37 Z2703 37),Z3579⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3789,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1124 u82 82),Z4140,(R Z1124 u82 82),(R Z1124 u82 82)⟩,(R u37 (R u7 Z1974 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z515,Z3926,Z515,Z515⟩,(R u121 Z1277 121),Z2253,(R u128 Z3200 128)⟩,⟨⟨Z701,Z3993,Z701,Z701⟩,Z1540,Z2432,Z3382⟩,⟨⟨Z871,Z4075,Z871,Z871⟩,Z1726,Z2762,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,Z4096,Z952,Z952⟩,Z1817,Z2793⟩,⟨⟨(R u71 Z366 71),Z3840,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z4160,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2076 57),(R u57 Z3013 57)⟩,⟨⟨(R u28 Z558 28),Z3947,(R u28 Z558 28),(R u28 Z558 28)⟩,(R Z1390 u92 92),(R u101 Z2311 101),(R u128 Z3295 128)⟩,⟨⟨(R u71 Z749 71),(R Z4014 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1571,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3449⟩⟩,⟨⟨⟨Z153,Z3718,Z153,Z153⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),(R Z4112 u100 100),(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,(R u101 Z1889 101),Z2824⟩,⟨⟨Z436,Z3884,Z436,Z436⟩,Z1202,(R (R Z2143 u44 44) u58 58),(R u57 Z3110 57)⟩,⟨⟨Z602,Z3964,Z602,Z602⟩,Z1471,Z2346,(R u128 Z3311 128)⟩,⟨⟨Z776,(R Z4047 u60 60),Z776,Z776⟩,Z1597,(R Z2646 u113 113),Z3515⟩⟩,⟨⟨⟨Z267,Z3763,Z267,Z267⟩,⟨Z1079,Z4128,Z1079,Z1079⟩,(R u37 Z1912 37),(R Z2880 u64 64)⟩,⟨⟨(R u90 Z478 90),Z3910,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1227,(R Z2195 u44 44),(R u121 Z3150 121)⟩,⟨⟨Z656,Z3980,Z656,Z656⟩,Z1516,Z2386,Z3331⟩,⟨⟨Z808,Z4063,Z808,Z808⟩,(R u128 Z1648 128),(R u37 Z2719 37),Z3586⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3818,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z4144 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z525,Z3930,Z525,Z525⟩,(R (R u90 (R Z1335 u82 82) 90) u92 92),Z2261,Z3229⟩,⟨⟨(R u7 Z710 7),Z3997,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1550,(R (R Z2456 u44 44) u64 64),Z3388⟩,⟨⟨Z883,(R Z4079 u100 100),Z883,Z883⟩,Z1730,Z2767,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z4085,Z926,Z926⟩,Z1737,Z2772⟩,⟨⟨(R u71 Z332 71),Z3825,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z4149,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2027,(R u121 Z2935 121)⟩,⟨⟨Z538,Z3935,Z538,Z538⟩,(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R Z2271 u100 100),(R Z3235 u64 64)⟩,⟨⟨(R u7 Z720 7),Z4003,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1557,(R u57 Z2493 57),Z3425⟩⟩,⟨⟨⟨Z61,Z3691,Z61,Z61⟩,⟨Z966,Z4101,Z966,Z966⟩,Z1831,Z2799⟩,⟨⟨(R u1 Z396 1),Z3873,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1189,(R Z4165 u60 60),Z1189,Z1189⟩,(R u121 Z2100 121),(R u121 Z3028 121)⟩,⟨⟨Z574,Z3952,Z574,Z574⟩,(R u28 Z1400 28),Z2330,(R u128 Z3300 128)⟩,⟨⟨Z762,Z4036,Z762,Z762⟩,Z1580,Z2594,Z3456⟩⟩,⟨⟨⟨Z161,Z3735,Z161,Z161⟩,⟨Z1032,Z4117,Z1032,Z1032⟩,(R u101 Z1896 101),Z2837⟩,⟨⟨Z451,Z3897,Z451,Z451⟩,Z1212,Z2156,(R u57 Z3118 57)⟩,⟨⟨(R Z621 u5 5),Z3969,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1498,Z2368,(R u128 Z3316 128)⟩,⟨⟨Z790,Z4052,Z790,Z790⟩,Z1609,Z2654,Z3531⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3778,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1094,Z4133,Z1094,Z1094⟩,(R u101 Z1938 101),(R u128 Z2887 128)⟩,⟨⟨Z493,Z3919,Z493,Z493⟩,(R u57 Z1254 57),Z2218,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z673,Z3986,Z673,Z673⟩,(R u90 Z1531 90),Z2398,Z3351⟩,⟨⟨(R u1 Z823 1),Z4068,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1678 1) 37),(R u101 Z2746 101),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,Z4089,Z938,Z938⟩,Z1765,Z2783⟩,⟨⟨(R u7 Z339 7),Z3829,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z4153,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2031,(R u121 Z2941 121)⟩,⟨⟨Z546,Z3939,Z546,Z546⟩,(R u28 Z1346 28),(R u37 Z2281 37),(R u128 Z3246 128)⟩,⟨⟨(R u71 Z736 71),Z4007,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1562,Z2511,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,(R Z4105 u100 100),Z977,Z977⟩,(R Z1842 u44 44),Z2807⟩,⟨⟨(R u65 Z415 65),Z3877,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1195,Z2112,(R u121 Z3038 121)⟩,⟨⟨Z587,Z3956,Z587,Z587⟩,(R (R u28 (R Z1420 u26 26) 28) u60 60),Z2339,(R u128 Z3304 128)⟩,⟨⟨Z769,Z4040,Z769,Z769⟩,Z1584,Z2618,Z3483⟩⟩,⟨⟨⟨Z184,Z3756,Z184,Z184⟩,⟨Z1054,Z4121,Z1054,Z1054⟩,(R u101 (R Z1904 u69 69) 101),Z2856⟩,⟨⟨(R Z461 u26 26),Z3901,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1220,(R Z2167 u122 122),(R u121 Z3136 121)⟩,⟨⟨Z631,Z3973,Z631,Z631⟩,Z1503,Z2376,Z3321⟩,⟨⟨Z797,Z4056,Z797,Z797⟩,(R u28 Z1618 28),Z2663,Z3574⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3784,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1104,(R Z4137 u60 60),Z1104,Z1104⟩,(R u37 (R u7 Z1962 7) 37),(R Z2908 u116 116)⟩,⟨⟨Z509,Z3923,Z509,Z509⟩,(R u121 (R u90 Z1271 90) 121),Z2222,(R u128 Z3186 128)⟩,⟨⟨Z679,Z3990,Z679,Z679⟩,(R u90 Z1537 90),Z2414,Z3373⟩,⟨⟨(R (R Z859 u82 82) u113 113),Z4072,(R (R Z859 u82 82) u113 113),(R (R Z859 u82 82) u113 113)⟩,Z1712,Z2757,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z947,Z4093,Z947,Z947⟩,Z1791,Z2790⟩,⟨⟨(R u7 Z344 7),Z3833,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z4157,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2067 57),(R u57 Z3010 57)⟩,⟨⟨(R u28 Z552 28),Z3944,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1367,Z2299,(R u128 Z3292 128)⟩,⟨⟨(R u71 Z745 71),Z4011,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1566,(R Z2565 u58 58),Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3713,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R Z4109 u100 100),(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,(R u37 Z1879 37),Z2813⟩,⟨⟨(R u65 Z428 65),Z3881,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1199,(R (R Z2140 u44 44) u58 58),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z597 u92 92),Z3960,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1468,Z2343,(R u128 Z3308 128)⟩,⟨⟨Z773,Z4044,Z773,Z773⟩,Z1592,(R (R Z2643 u113 113) u116 116),Z3506⟩⟩,⟨⟨⟨Z247,Z3760,Z247,Z247⟩,⟨(R Z1075 u69 69),Z4125,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u37 Z1908 37),Z2863⟩,⟨⟨(R u90 Z472 90),Z3907,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1224,(R Z2191 u44 44),(R u121 Z3143 121)⟩,⟨⟨Z652,(R Z3977 u60 60),Z652,Z652⟩,Z1510,Z2382,Z3325⟩,⟨⟨Z803,Z4060,Z803,Z803⟩,(R u128 Z1641 128),(R u37 Z2710 37),Z3582⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3791,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u82 82),Z4141,(R Z1125 u82 82),(R Z1125 u82 82)⟩,(R u101 (R u71 Z1988 71) 101),(R u57 Z2922 57)⟩,⟨⟨Z519,Z3927,Z519,Z519⟩,(R u121 Z1279 121),Z2255,Z3204⟩,⟨⟨Z704,Z3994,Z704,Z704⟩,(R u90 Z1543 90),Z2435,Z3384⟩,⟨⟨Z876,(R Z4076 u60 60),Z876,Z876⟩,Z1727,Z2764,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z954,(R Z4097 u60 60),Z954,Z954⟩,Z1819,Z2794⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,⟨Z1182,Z4161,Z1182,Z1182⟩,(R u57 Z2080 57),(R u57 Z3014 57)⟩,⟨⟨(R u28 Z560 28),(R Z3948 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,(R Z1391 u92 92),(R u101 Z2316 101),(R u128 Z3296 128)⟩,⟨⟨(R u71 Z751 71),Z4015,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1572,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3451⟩⟩,⟨⟨⟨Z154,Z3719,Z154,Z154⟩,⟨Z1023,(R Z4113 u100 100),Z1023,Z1023⟩,(R u101 Z1890 101),Z2829⟩,⟨⟨Z440,Z3885,Z440,Z440⟩,Z1203,Z2145,(R u57 Z3111 57)⟩,⟨⟨Z605,Z3965,Z605,Z605⟩,Z1472,Z2348,(R u128 Z3312 128)⟩,⟨⟨Z777,Z4048,Z777,Z777⟩,Z1598,Z2648,Z3519⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3764,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1082,Z4129,Z1082,Z1082⟩,(R u37 Z1913 37),(R Z2881 u64 64)⟩,⟨⟨Z479,Z3914,Z479,Z479⟩,Z1232,Z2198,Z3155⟩,⟨⟨Z664,Z3982,Z664,Z664⟩,Z1520,Z2388,Z3332⟩,⟨⟨Z810,Z4064,Z810,Z810⟩,(R Z1653 u92 92),Z2722,Z3589⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3820,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z4145,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2022,(R u57 Z2926 57)⟩,⟨⟨Z526,Z3931,Z526,Z526⟩,(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),Z2262,Z3231⟩,⟨⟨(R u7 Z713 7),Z3998,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1553,(R (R Z2458 u44 44) u64 64),Z3390⟩,⟨⟨(R Z885 u26 26),(R Z4080 u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,Z1731,Z2768,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z4086,Z928,Z928⟩,Z1755,Z2773⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3826,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1148 7),(R Z4150 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2028,(R u121 Z2937 121)⟩,⟨⟨Z540,Z3936,Z540,Z540⟩,Z1341,(R Z2275 u100 100),(R Z3236 u64 64)⟩,⟨⟨(R u7 Z722 7),Z4004,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1558,(R u57 Z2497 57),Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3692,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z4102,Z969,Z969⟩,Z1834,Z2803⟩,⟨⟨(R u1 Z398 1),Z3874,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,(R Z4166 u60 60),Z1191,Z1191⟩,(R u121 Z2102 121),(R u121 Z3029 121)⟩,⟨⟨Z576,Z3953,Z576,Z576⟩,(R u28 Z1402 28),Z2332,(R u128 Z3301 128)⟩,⟨⟨Z764,Z4037,Z764,Z764⟩,Z1581,Z2615,Z3458⟩⟩,⟨⟨⟨Z162,Z3739,Z162,Z162⟩,⟨(R Z1046 u5 5),Z4118,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1898 101),Z2843⟩,⟨⟨Z453,Z3898,Z453,Z453⟩,Z1213,Z2158,(R u57 Z3123 57)⟩,⟨⟨(R Z625 u5 5),Z3970,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1499,Z2372,Z3318⟩,⟨⟨Z791,(R Z4053 u100 100),Z791,Z791⟩,(R u28 Z1611 28),Z2657,Z3534⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3780,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1098,Z4134,Z1098,Z1098⟩,(R u101 Z1939 101),(R u128 Z2894 128)⟩,⟨⟨Z497,Z3920,Z497,Z497⟩,(R u121 (R u90 Z1265 90) 121),Z2219,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z675,(R Z3987 u100 100),Z675,Z675⟩,(R u90 Z1532 90),Z2401,Z3353⟩,⟨⟨Z833,Z4069,Z833,Z833⟩,(R u101 (R u65 Z1692 65) 101),Z2753,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3658,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,Z4090,Z940,Z940⟩,Z1773,Z2784⟩,⟨⟨(R u7 Z340 7),Z3830,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z4154,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2033,(R u121 Z2944 121)⟩,⟨⟨Z547,Z3940,Z547,Z547⟩,(R u28 Z1347 28),(R u37 Z2285 37),(R u128 Z3247 128)⟩,⟨⟨(R u71 Z739 71),Z4008,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1563,Z2541,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z978 28),(R Z4106 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,(R Z1843 u44 44),Z2808⟩,⟨⟨(R u65 Z418 65),Z3878,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1196,Z2117,(R u121 Z3039 121)⟩,⟨⟨(R Z593 u92 92),(R Z3957 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1447,Z2340,(R u128 Z3305 128)⟩,⟨⟨Z770,Z4041,Z770,Z770⟩,Z1585,Z2619,Z3495⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3757,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1067,Z4122,Z1067,Z1067⟩,Z1905,Z2858⟩,⟨⟨Z467,Z3902,Z467,Z467⟩,Z1221,(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z644,Z3974,Z644,Z644⟩,Z1504,Z2378,Z3322⟩,⟨⟨Z800,Z4057,Z800,Z800⟩,(R u28 Z1623 28),Z2666,Z3575⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3786,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1111,Z4138,Z1111,Z1111⟩,(R u37 (R u7 Z1971 7) 37),(R u57 Z2919 57)⟩,⟨⟨Z512,Z3924,Z512,Z512⟩,(R u121 Z1274 121),Z2250,(R u128 Z3188 128)⟩,⟨⟨Z694,Z3991,Z694,Z694⟩,(R u90 Z1538 90),Z2415,Z3375⟩,⟨⟨Z865,Z4073,Z865,Z865⟩,Z1723,Z2758,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z948,Z4094,Z948,Z948⟩,(R Z1813 u100 100),Z2791⟩,⟨⟨Z360,Z3835,Z360,Z360⟩,⟨(R u71 Z1172 71),Z4158,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2070 57),(R u57 Z3011 57)⟩,⟨⟨(R u28 Z554 28),Z3945,(R u28 Z554 28),(R u28 Z554 28)⟩,(R Z1388 u92 92),(R u101 Z2304 101),(R u128 Z3293 128)⟩,⟨⟨(R u71 Z746 71),Z4012,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1568,(R Z2566 u58 58),Z3445⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R Z4110 u100 100),(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,(R u37 Z1880 37),Z2815⟩,⟨⟨(R u65 Z430 65),Z3882,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1200,(R (R Z2141 u44 44) u58 58),Z3105⟩,⟨⟨(R Z598 u92 92),Z3961,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1469,Z2344,(R u128 Z3309 128)⟩,⟨⟨Z774,Z4045,Z774,Z774⟩,Z1594,(R (R Z2644 u113 113) u116 116),Z3509⟩⟩,⟨⟨⟨Z261,Z3761,Z261,Z261⟩,⟨Z1076,(R Z4126 u60 60),Z1076,Z1076⟩,(R u37 Z1909 37),Z2869⟩,⟨⟨Z473,Z3908,Z473,Z473⟩,Z1225,(R Z2193 u44 44),(R u121 Z3144 121)⟩,⟨⟨Z653,Z3978,Z653,Z653⟩,Z1514,Z2383,Z3327⟩,⟨⟨Z804,Z4061,Z804,Z804⟩,(R u128 Z1642 128),(R u37 Z2712 37),Z3583⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3801,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u82 82),Z4142,(R Z1128 u82 82),(R Z1128 u82 82)⟩,(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z522,Z3928,Z522,Z522⟩,(R u121 Z1280 121),Z2256,(R Z3209 u122 122)⟩,⟨⟨Z705,Z3995,Z705,Z705⟩,(R u90 Z1544 90),Z2437,Z3385⟩,⟨⟨Z877,Z4077,Z877,Z877⟩,Z1728,Z2765,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R Z4098 u60 60),Z958,Z958⟩,Z1822,Z2795⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨Z1183,(R Z4162 u60 60),Z1183,Z1183⟩,Z2086,(R u57 Z3015 57)⟩,⟨⟨(R u28 Z563 28),Z3949,(R u28 Z563 28),(R u28 Z563 28)⟩,(R Z1392 u92 92),(R u101 Z2317 101),(R u128 Z3297 128)⟩,⟨⟨Z758,Z4016,Z758,Z758⟩,Z1574,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3452⟩⟩,⟨⟨⟨Z156,Z3721,Z156,Z156⟩,⟨Z1025,Z4114,Z1025,Z1025⟩,(R u101 Z1891 101),Z2830⟩,⟨⟨Z441,Z3886,Z441,Z441⟩,Z1205,Z2147,(R u57 Z3112 57)⟩,⟨⟨Z606,Z3966,Z606,Z606⟩,Z1475,Z2349,(R u128 Z3313 128)⟩,⟨⟨Z778,Z4049,Z778,Z778⟩,Z1603,Z2650,Z3524⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3773,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1087,Z4130,Z1087,Z1087⟩,Z1931,(R Z2883 u64 64)⟩,⟨⟨(R u90 Z482 90),(R Z3915 u100 100),(R u90 Z482 90),(R u90 Z482 90)⟩,Z1235,Z2200,Z3158⟩,⟨⟨Z667,Z3983,Z667,Z667⟩,(R u90 Z1527 90),Z2389,Z3333⟩,⟨⟨Z811,Z4065,Z811,Z811⟩,(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3591⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3821,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z4146,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2023,(R u57 Z2927 57)⟩,⟨⟨Z529,Z3932,Z529,Z529⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),Z2265,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z714 7),Z4000,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1554,(R (R Z2460 u44 44) u64 64),Z3393⟩,⟨⟨Z917,Z4082,Z917,Z917⟩,Z1732,Z2769,Z3641⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
