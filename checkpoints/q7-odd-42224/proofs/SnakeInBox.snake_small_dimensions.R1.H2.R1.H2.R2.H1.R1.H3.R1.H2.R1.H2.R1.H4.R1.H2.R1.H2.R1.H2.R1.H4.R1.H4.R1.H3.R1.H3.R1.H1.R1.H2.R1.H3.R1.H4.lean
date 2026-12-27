import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2435310 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (lf 30239321546787) (lf 114912455614661) (lf 9003074085041039229124)) (node (node (lf 9961593105864873607174) (lf 125354526933016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 132505178579089) (lf 1941613)) (node (node (lf 47830433718291) (lf 123157382692916) (lf 47830433718291) (lf 47830433718291)) (lf 16443187381) (lf 6510288983) (lf 811091)) (node (node (lf 12819095707) (lf 15033172047) (lf 12819095707) (lf 12819095707)) (lf 12819325103) (lf 9298167940976811344028) (lf 16980599021))) (node (node (node (lf 4630683653) (lf 10200743943) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 876623) (lf 9076870068535266394310)) (node (node (lf 10805715081) (lf 117658213859356) (lf 10805715081) (lf 10805715081)) (lf 8781505959783715651750) (lf 14295916691) (lf 139104396091565)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (lf 135802505322663) (lf 119311441764505) (lf 1859795)) (node (node (lf 10805813401) (lf 139652204838996) (lf 10805813401) (lf 10805813401)) (lf 1515697) (lf 140202699612319) (lf 9408965512754617893054))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 128104984289447) (lf 6241755205) (lf 7584161893)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 11879653521) (lf 121510330785941) (lf 132507192058031)) (node (node (lf 88520954912905) (lf 139650460008506) (lf 88520954912905) (lf 88520954912905)) (lf 12416524441) (lf 14832853203) (lf 8523800679)) (node (node (lf 15235080355) (lf 131956831289446) (lf 15235080355) (lf 15235080355)) (lf 55530236715013) (lf 8302034753247350751392) (lf 3350935))) (node (node (node (lf 110512261111941) (lf 17046683655) (lf 110512261111941) (lf 110512261111941)) (lf 129204361732267) (lf 909391) (lf 128108474212521)) (node (node (lf 99516071190675) (lf 14362706006) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 4353854988144777674774) (lf 132507192074449)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 1482909) (lf 68725718556749) (lf 8255135803)) (node (lf 99517413499043) (lf 1630279) (lf 15772442787) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 128107668971721) (lf 9003074083391570215076)) (node (node (lf 1302663) (lf 139648178307096) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 132506252353681) (lf 68726792429645)) (node (node (lf 47832446984211) (lf 138550545711156) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680279) (lf 53332287332425) (lf 2023669)) (node (node (lf 14966841503) (lf 16107044943) (lf 14966841503) (lf 14966841503)) (lf 12819292319) (lf 53332690034775) (lf 2089087))) (node (node (node (lf 13221568645) (lf 11275395112) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 1794253) (lf 9076870068535266164902)) (node (node (lf 14027071633) (lf 131951865233436) (lf 14027071633) (lf 14027071633)) (lf 1369155862660497424) (lf 8043744303020015894674) (lf 130307497500845)) (node (node (lf 1253401) (lf 12482797626) (lf 1253401) (lf 1253401)) (lf 9076653869361651925142) (lf 123709622493385) (lf 16980549861)) (node (node (lf 123705863905425) (lf 131955757547606) (lf 123705863905425) (lf 123705863905425)) (lf 1597507) (lf 9371950412022486253726) (lf 8523751521))) (node (node (node (lf 22541666164741) (lf 14227767303) (lf 22541666164741) (lf 22541666164741)) (lf 128104447385737) (lf 15906513101) (lf 7584161865)) (node (node (lf 46732801122323) (lf 131952670539816) (lf 46732801122323) (lf 46732801122323)) (lf 8855234388183685070992) (lf 119311307415701) (lf 140203773452463)) (node (node (lf 7969714099905612644488) (lf 1597519) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 549471593488007194) (lf 16846151899) (lf 7986667575)) (node (node (lf 29139809902627) (lf 139654083887216) (lf 29139809902627) (lf 29139809902627)) (lf 97926681115943859833552900) (lf 1013430876934635680) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 11543969816) (lf 110512261243017) (lf 110512261243017)) (lf 837765199746654370) (lf 1958095) (lf 1080992019110232232)) (node (node (lf 86321931657349) (lf 16107536496) (lf 86321931657349) (lf 86321931657349)) (lf 12550824099) (lf 122609976631495) (lf 1085498367919587536)) (node (node (lf 14832345229) (lf 13893173320) (lf 14832345229) (lf 14832345229)) (lf 2072733) (lf 123709890977949) (lf 16980598971)) (node (lf 95119098552453) (lf 98531217821735768159698950) (lf 59930162520101) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 88859811120685952352403462) (lf 8560226109437932765320) (lf 4353927054535982596134)) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 1728595) (lf 132507057873069)) (node (node (lf 84023517546408279781031942) (lf 13087719478) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 531458844581576742) (lf 48933972287513) (lf 2007219)) (node (node (lf 18143888220177) (lf 17046683727) (lf 18143888220177) (lf 18143888220177)) (lf 140200551866551) (lf 105785658223678075989245982) (lf 140204578693311))) (node (node (node (lf 11074183301) (lf 12080701492) (lf 11074183301) (lf 11074183301)) (lf 468400752277372964) (lf 1794243) (lf 7047274597)) (node (node (lf 1812127763) (lf 98967321215016) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 51132995510293) (lf 1957999)) (node (node (lf 396334361072549896) (lf 13893058618) (lf 396334361072549896) (lf 396334361072549896)) (lf 12416639157) (lf 1008925627905638600) (lf 16443547829)) (node (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (lf 811075) (lf 123710025212113) (lf 3162371))) (node (node (node (lf 40134926016521) (lf 15033171975) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123428) (lf 13758931085) (lf 132506789404901)) (node (node (lf 46730922074117) (lf 12215222326) (lf 46730922074117) (lf 46730922074117)) (lf 3557187619) (lf 9003002018649834406036) (lf 9372026984762097385646)) (node (node (lf 7969822190145161560200) (lf 15033172035) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1532077) (lf 9224371956933029675162) (lf 16577781975)) (node (lf 55528894308389) (lf 125908377215173) (lf 6778806307) (lf 3326223))) (node (node (node (lf 112710479126669) (lf 10201096216) (lf 112710479126669) (lf 112710479126669)) (lf 1053944579064422562) (lf 44535388905489) (lf 7315742819)) (node (node (lf 117108257235077) (lf 102266661453876) (lf 117108257235077) (lf 117108257235077)) (lf 3557179428) (lf 9076770979996205891734) (lf 1085498367650955440)) (node (node (lf 2080595991) (lf 125357748158536) (lf 2080595991) (lf 2080595991)) (lf 1564735) (lf 139103322218709) (lf 16846250171)) (node (lf 125905424130181) (lf 8486466157489704943750) (lf 468429893160960036) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 647245) (lf 131407277777063)) (node (node (lf 5436088337) (lf 109961632350236) (lf 5436088337) (lf 5436088337)) (lf 16040452267) (lf 6107619411) (lf 139104396091621)) (node (node (lf 118208171548823) (lf 116560447045686) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091763) (lf 6510288921) (lf 2023603)) (node (node (lf 10805829785) (lf 125358553464916) (lf 10805829785) (lf 10805829785)) (lf 9371806279240076607646) (lf 140202833862871) (lf 1148555360443678910))) (node (node (node (lf 188423) (lf 12483354682) (lf 188423) (lf 188423)) (lf 97318121824421) (lf 1679437) (lf 62129454243913)) (node (node (lf 10403111059) (lf 109962437656616) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 414379549934518292) (lf 110621361578709332567638062)) (node (node (lf 119307280507029) (lf 125356808634426) (lf 119307280507029) (lf 119307280507029)) (lf 101717107875993) (lf 1794139) (lf 1040503)) (node (node (lf 12013838499) (lf 126459138850916) (lf 12013838499) (lf 12013838499)) (lf 1859779) (lf 123710025113761) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 15436144742) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 132506789404841)) (node (node (lf 46732801187861) (lf 13423181896) (lf 46732801187861) (lf 46732801187861)) (lf 3691405331) (lf 1761367) (lf 4169459615997977296944)) (node (node (lf 837756402579759250) (lf 15436636262) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550774941) (lf 51133398294557) (lf 8389615723)) (node (lf 10773348927598900822020) (lf 125908377182341) (lf 15772459235) (lf 3277079))) (node (node (node (lf 253969) (lf 13892780056) (lf 253969) (lf 253969)) (lf 15906218149) (lf 123709085556937) (lf 16040943843)) (node (node (lf 6641530511650192507012) (lf 12080242740) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557064724) (lf 48934106603593) (lf 974899)) (node (node (lf 10805829783) (lf 139651399532616) (lf 10805829783) (lf 10805829783)) (lf 69823216672815) (lf 139103322218653) (lf 68727732019293)) (node (lf 125906229436549) (lf 3246987285079943315464) (lf 130307497681061) (lf 3162443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 110514274869385) (lf 9003074085041039229092)) (node (node (lf 1187975) (lf 126454038577176) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 132506252353737) (lf 68727060930667)) (node (node (lf 30238650343447) (lf 125356405981236) (lf 30238650343447) (lf 30238650343447)) (lf 12148056213) (lf 5973401673) (lf 811059)) (node (node (lf 14966579355) (lf 15034081376) (lf 14966579355) (lf 14966579355)) (lf 12819325087) (lf 9298154428528259072156) (lf 16980599005))) (node (node (node (lf 4630814725) (lf 10201653272) (lf 4630814725) (lf 4630814725)) (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 9076870068535266394278)) (node (node (lf 11879456905) (lf 123155772080156) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 14698602707) (lf 132507057627309)) (node (node (lf 6715326495144419672198) (lf 131953610063926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 135802505322647) (lf 123709622509769) (lf 1859763)) (node (node (lf 123705863938201) (lf 123159664394326) (lf 123705863938201) (lf 123705863938201)) (lf 1515681) (lf 140202699579551) (lf 1040509))) (node (node (node (lf 1368199) (lf 647175) (lf 1368199) (lf 1368199)) (lf 128105521160359) (lf 7315497029) (lf 7047258185)) (node (node (lf 29138736029715) (lf 123156577386536) (lf 29138736029715) (lf 29138736029715)) (lf 16174686377) (lf 117112149942421) (lf 140203907735727)) (node (node (lf 119309428007061) (lf 13422362691) (lf 119309428007061) (lf 119309428007061)) (lf 833265998702641304) (lf 16846135515) (lf 8523800631)) (node (node (lf 12013887651) (lf 138553901154406) (lf 12013887651) (lf 12013887651)) (lf 55531042086981) (lf 1013431976714764448) (lf 3178761))) (node (node (node (lf 92919001391241) (lf 17046757502) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431523) (lf 1712335) (lf 132506789159081)) (node (node (lf 117108257235091) (lf 15033794656) (lf 117108257235091) (lf 117108257235091)) (lf 12550856883) (lf 119311441748167) (lf 132507192074417)) (node (node (lf 10805813397) (lf 17046683715) (lf 10805813397) (lf 10805813397)) (lf 2072757) (lf 68725718556701) (lf 17114833147)) (node (lf 125905692565667) (lf 56630687899719) (lf 8634112179769926238370) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (lf 56628540137507) (lf 128107668906121) (lf 9003074085041038983332)) (node (node (lf 1433735) (lf 92369446043676) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 8265082710607389065360) (lf 13429734148749317144652)) (node (node (lf 47832447049751) (lf 139650057355316) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 6510288981) (lf 2056437)) (node (node (lf 8191210140627843104918) (lf 16107823216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325175) (lf 69825498701911) (lf 8523735103))) (node (node (node (lf 10000375941) (lf 1409031) (lf 10000375941) (lf 10000375941)) (lf 1384489) (lf 1925325) (lf 9076870067985174806694)) (node (node (lf 14027202705) (lf 138548935098396) (lf 14027202705) (lf 14027202705)) (lf 97318524526761) (lf 1744981) (lf 139104127393965)) (node (node (lf 48929945346057) (lf 13087752250) (lf 48929945346057) (lf 48929945346057)) (lf 9076626847213796245654) (lf 123709622493337) (lf 16980549845)) (node (node (lf 15100813465) (lf 138552827412566) (lf 15100813465) (lf 15100813465)) (lf 565315) (lf 1843297) (lf 1024113))) (node (node (node (lf 40133852209157) (lf 14228185172) (lf 40133852209157) (lf 40133852209157)) (lf 128104984289417) (lf 14027432077) (lf 7584161833)) (node (node (lf 29139004497941) (lf 138549740404776) (lf 29139004497941) (lf 29139004497941)) (lf 1466419) (lf 121510330671253) (lf 9372026984762366017742)) (node (node (lf 7969822190145161576596) (lf 14228676692) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819325099) (lf 14967070875) (lf 17114783975)) (node (node (lf 55528088969251) (lf 139654889193596) (lf 55528088969251) (lf 55528088969251)) (lf 117111747322053) (lf 1859683) (lf 3244303))) (node (node (node (lf 6198790635083801870468) (lf 98966247473176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053937981860438178) (lf 1712209) (lf 1080992018976014504)) (node (node (lf 99516339658901) (lf 16912842876) (lf 99516339658901) (lf 99516339658901)) (lf 12550824083) (lf 9076798002144061571270) (lf 1085498367919587504)) (node (node (lf 8117288054694580748428) (lf 116561655005256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16980025517) (lf 139103053766869) (lf 17114816747)) (node (lf 125905692598437) (lf 127008023060679) (lf 59930162274341) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (lf 100616656707747) (lf 8560262138234951729288) (lf 4353900032388126785574)) (node (node (lf 3288473609) (lf 102265050841116) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 5839167571) (lf 139104127639781)) (node (node (lf 100615582834835) (lf 109963377180726) (lf 100615582834835) (lf 100615582834835)) (lf 531458844581576726) (lf 5973385241) (lf 2056439)) (node (node (lf 53328528777241) (lf 17047347326) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866543) (lf 123710025195735) (lf 140204310388927))) (node (node (node (lf 13221666949) (lf 12214255623) (lf 13221666949) (lf 13221666949)) (lf 468396903785332744) (lf 1925315) (lf 57731273498697)) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 414379549934633028) (lf 62129856929895)) (node (node (lf 396334361072533512) (lf 116560715481146) (lf 396334361072533512) (lf 396334361072533512)) (lf 101717107974297) (lf 977398781112287384) (lf 16443416757)) (node (node (lf 6644080675) (lf 131956428636256) (lf 6644080675) (lf 6644080675)) (lf 1614019) (lf 123710025212065) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 15033491552) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 15906611405) (lf 128108608659657)) (node (node (lf 46732801155093) (lf 12483657786) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 9002984002601856041108) (lf 9372022478413690945710)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (lf 1532061) (lf 1810525) (lf 16577781943)) (node (lf 55528088969221) (lf 117111478853765) (lf 7181492323) (lf 3178773))) (node (node (node (lf 112711552868493) (lf 13087473688) (lf 112711552868493) (lf 112711552868493)) (lf 11611234469) (lf 62128917192777) (lf 7449960547)) (node (node (lf 117110136316053) (lf 12080144436) (lf 117110136316053) (lf 117110136316053)) (lf 3557179412) (lf 9076798002144061472918) (lf 1085497268139327664)) (node (node (lf 4228112407) (lf 126457259802696) (lf 4228112407) (lf 4228112407)) (lf 34638576148527) (lf 123709890928797) (lf 16846119099)) (node (lf 99517413499013) (lf 1646665) (lf 486445941139210276) (lf 3227975)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 745549) (lf 128108608413863)) (node (node (lf 5436219409) (lf 10469629980) (lf 5436219409) (lf 5436219409)) (lf 12819226791) (lf 5839151123) (lf 132507057823949)) (node (node (lf 118209782161559) (lf 117659958689846) (lf 118209782161559) (lf 118209782161559)) (lf 105015642841255) (lf 5973286937) (lf 2056419)) (node (node (lf 123705863954585) (lf 126458065109076) (lf 123705863954585) (lf 123705863954585)) (lf 1564857) (lf 123710025162911) (lf 1148555360443547838))) (node (node (node (lf 319495) (lf 1105987) (lf 319495) (lf 319495)) (lf 92919941079177) (lf 5436448837) (lf 7047274569)) (node (node (lf 12013723795) (lf 11274936360) (lf 12013723795) (lf 12013723795)) (lf 11879686289) (lf 119311307530437) (lf 132507192090855)) (node (node (lf 88520954929289) (lf 126456320278586) (lf 88520954929289) (lf 88520954929289)) (lf 12416622761) (lf 6376104027) (lf 974951)) (node (node (lf 15235063971) (lf 131956697071716) (lf 15235063971) (lf 15235063971)) (lf 1613893) (lf 123709890961617) (lf 3260675))) (node (node (node (lf 92918464454789) (lf 16107233392) (lf 92918464454789) (lf 92918464454789)) (lf 1400875) (lf 663631) (lf 128108608430249)) (node (node (lf 46732801122309) (lf 1409103) (lf 46732801122309) (lf 46732801122309)) (lf 3959840803) (lf 4353854988144777773126) (lf 132507192107241)) (node (node (lf 981886983952629915) (lf 16107044931) (lf 981886983952629915) (lf 981886983952629915)) (lf 16980074669) (lf 53332555767885) (lf 8389615707)) (node (lf 95119098552483) (lf 7822338331541218279556) (lf 15369789603) (lf 3178789))) (node (node (node (lf 647185) (lf 116558433779736) (lf 647185) (lf 647185)) (lf 15906218125) (lf 132505178579145) (lf 16846282987)) (node (node (lf 7822230220957683957892) (lf 13893009460) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973740181) (lf 5973401685) (lf 1007715)) (node (node (lf 12819112095) (lf 14227767375) (lf 12819112095) (lf 12819112095)) (lf 69823216672799) (lf 139103053717709) (lf 8389501021)) (node (lf 6641602578041397330052) (lf 3837319124235667931144) (lf 130307766132901) (lf 3195211))))) (node (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 128107132035269) (lf 8707908163813707907236)) (node (node (lf 1302673) (lf 131951596797976) (lf 1302673) (lf 1302673)) (lf 7449468971) (lf 123709085524113) (lf 68726792478821)) (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 9002839869819446395028) (lf 48934106505241) (lf 679987)) (node (node (lf 12819095703) (lf 15301640271) (lf 12819095703) (lf 12819095703)) (lf 17114325179) (lf 9298167940976408625308) (lf 16980484317))) (node (node (node (lf 10000343173) (lf 10469212167) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 1695949) (lf 8781695141208057757862)) (node (node (lf 14026940553) (lf 125354795368476) (lf 14026940553) (lf 14026940553)) (lf 62125695688745) (lf 14430134419) (lf 139104127590605)) (node (node (lf 7895918115861830975622) (lf 138550679928886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7010591510958326464662) (lf 123709622509721) (lf 1728691)) (node (node (lf 15100813469) (lf 125358687682646) (lf 15100813469) (lf 15100813469)) (lf 1450145) (lf 8265145767599913156766) (lf 1040497))) (node (node (node (lf 1630343) (lf 1105999) (lf 1630343) (lf 1630343)) (lf 97318121808009) (lf 14027432133) (lf 7047258153)) (node (node (lf 29139004465171) (lf 125355600674856) (lf 29139004465171) (lf 29139004465171)) (lf 132503030800529) (lf 121510599237829) (lf 140203773485287)) (node (node (lf 119307817394313) (lf 13423370312) (lf 119307817394313) (lf 119307817394313)) (lf 549473243359494186) (lf 14832853147) (lf 7986798679)) (node (node (lf 8338730055520019054755) (lf 139653412798566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 55531042021381) (lf 1013431976714698912) (lf 3211529))) (node (node (node (lf 110511187435657) (lf 85772107743256) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498147) (lf 1695943) (lf 1080992019110461640)) (node (node (lf 117108525670547) (lf 15302230116) (lf 117108525670547) (lf 117108525670547)) (lf 12282388643) (lf 122610110881991) (lf 132507191877809)) (node (node (lf 10537312397) (lf 17047249022) (lf 10537312397) (lf 10537312397)) (lf 1417373) (lf 123709890978005) (lf 16980599019)) (node (lf 125906229436579) (lf 98530627489893313900199942) (lf 1876069) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 1433759) (lf 11544002588) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 8855378520966094717072) (lf 132507057873125)) (node (node (lf 84022336846697872777953286) (lf 102266795671606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638307581975) (lf 53332287332377) (lf 2007267)) (node (node (lf 1318945) (lf 16912449615) (lf 1318945) (lf 1318945)) (lf 17114325167) (lf 53332690001951) (lf 140204578824415))) (node (node (node (lf 11074117765) (lf 1409159) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 1794255) (lf 1908841)) (node (node (lf 7674638256168252833928) (lf 139648446742556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702701) (lf 51132995624981) (lf 8855504637150434525356)) (node (node (lf 396334361072549908) (lf 109963645616186) (lf 396334361072549908) (lf 396334361072549908)) (lf 9076653869361651826838) (lf 119311307448473) (lf 16980549813)) (node (node (lf 15100813457) (lf 139652339056726) (lf 15100813457) (lf 15100813457)) (lf 581699) (lf 3579091739248066953248) (lf 1024097))) (node (node (node (lf 40134925950981) (lf 14362001415) (lf 40134925950981) (lf 40134925950981)) (lf 128105521160329) (lf 14832738501) (lf 62129453998121)) (node (node (lf 46731190542357) (lf 139649252048936) (lf 46731190542357) (lf 46731190542357)) (lf 3691421747) (lf 9003002018649834406084) (lf 8855513644349823500462)) (node (node (lf 7969822186296669536392) (lf 14362001475) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9224227823600260169882) (lf 14698569883) (lf 17114783959)) (node (lf 55528894275619) (lf 125907840344261) (lf 6913040483) (lf 3260687))) (node (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064430763) (lf 53331750395977) (lf 1925227)) (node (node (lf 117108525703317) (lf 17047060606) (lf 117108525703317) (lf 117108525703317)) (lf 6863008549520194945170) (lf 8191327264458147414166) (lf 8892402629997261095088)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (lf 16979959965) (lf 121510733455517) (lf 17114816731)) (node (lf 99517145063557) (lf 7896134315035445444742) (lf 486445941139456068) (lf 3195205)))) (node (node (node (node (lf 1597603) (lf 3244399) (lf 1597603) (lf 1597603)) (lf 127004935774371) (lf 8560262142083443769480) (lf 4353927054535982366758)) (node (node (lf 5435957257) (lf 10469531676) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 6107603027) (lf 130307900350637)) (node (node (lf 118207768879251) (lf 12214460470) (lf 118207768879251) (lf 118207768879251)) (lf 531454995955236886) (lf 6510288969) (lf 2023651)) (node (node (lf 53328528744465) (lf 117661971955796) (lf 53328528744465) (lf 53328528744465)) (lf 140200551833775) (lf 140202833862875) (lf 140203773386943))) (node (node (node (lf 13221798021) (lf 12214919222) (lf 13221798021) (lf 13221798021)) (lf 468400752277372936) (lf 1925339) (lf 57731273498665)) (node (node (lf 10403094675) (lf 102265856147496) (lf 10403094675) (lf 10403094675)) (lf 16174686383) (lf 414379549934632980) (lf 69826572574823)) (node (node (lf 88520954929301) (lf 117660227125306) (lf 88520954929301) (lf 88520954929301)) (lf 12416639145) (lf 1008925627905540248) (lf 1135041811574325428)) (node (node (lf 11208532131) (lf 138553498501216) (lf 11208532131) (lf 11208532131)) (lf 1630403) (lf 123710025179345) (lf 3195139))) (node (node (node (lf 79790579942186610048679940) (lf 15301640199) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118005452542083208) (lf 14832738445) (lf 128108608659625)) (node (node (lf 29139004465157) (lf 1409091) (lf 29139004465157) (lf 29139004465157)) (lf 3959873587) (lf 9003002017000365523092) (lf 1974385)) (node (node (lf 50031738724379) (lf 15301640259) (lf 50031738724379) (lf 50031738724379)) (lf 2072763) (lf 53332555817045) (lf 16577650871)) (node (lf 55528894275589) (lf 125908377247941) (lf 6913024035) (lf 3211543))) (node (node (node (lf 918820095555379332) (lf 109961363914776) (lf 918820095555379332) (lf 918820095555379332)) (lf 15906218155) (lf 53331750363153) (lf 7449960491)) (node (node (lf 117108525670533) (lf 13087703092) (lf 117108525670533) (lf 117108525670533)) (lf 29140413874196) (lf 9076798001593970114710) (lf 974947)) (node (node (lf 6375596055) (lf 131954818023496) (lf 6375596055) (lf 6375596055)) (lf 34638576148511) (lf 139103322218701) (lf 2072701)) (node (lf 125906229502117) (lf 40136939708425) (lf 128108474425541) (lf 3260743)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 100617059360931) (lf 876621) (lf 131407143526599)) (node (node (lf 9731940489) (lf 13892812828) (lf 9731940489) (lf 9731940489)) (lf 16040452263) (lf 14430150867) (lf 132507057823917)) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (lf 105015642841239) (lf 123709622509781) (lf 2056403)) (node (node (lf 15100813471) (lf 131955623329876) (lf 15100813471) (lf 15100813471)) (lf 1564849) (lf 140202833862815) (lf 1148555359906676926))) (node (node (node (lf 581639) (lf 1597575) (lf 581639) (lf 581639)) (lf 128104447402149) (lf 6241787981) (lf 7047274537)) (node (node (lf 12013756563) (lf 13892911144) (lf 12013756563) (lf 12013756563)) (lf 16174686381) (lf 119311307530389) (lf 140203907735787)) (node (node (lf 119307817394327) (lf 131953878499386) (lf 119307817394327) (lf 119307817394327)) (lf 12416622745) (lf 4501428942933745877018) (lf 974935)) (node (node (lf 11476983971) (lf 138553766936676) (lf 11476983971) (lf 11476983971)) (lf 55530505183301) (lf 123709622460577) (lf 3293443))) (node (node (node (lf 92919001325701) (lf 16912449543) (lf 92919001325701) (lf 92919001325701)) (lf 1342130966160039970) (lf 647239) (lf 132506789388489)) (node (node (lf 83418980732527781374738436) (lf 1695916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282405043) (lf 4353854988144777773078) (lf 132507192107217)) (node (node (lf 981886983818403986) (lf 16107724912) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980074653) (lf 68725987057749) (lf 8389615675)) (node (lf 99517145063587) (lf 8412634141899923931268) (lf 15772475619) (lf 3326245))) (node (node (node (lf 647199) (lf 117657945423896) (lf 647199) (lf 647199)) (lf 8707655931444491223180) (lf 132506252353741) (lf 16040943787)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 12416622757) (lf 48934106603545) (lf 1007699)) (node (node (lf 14966595743) (lf 14228774996) (lf 14966595743) (lf 14966595743)) (lf 11732696719070832476190) (lf 121510330736797) (lf 68727664902236)) (node (lf 8412526040113556504708) (lf 3837319128084159971336) (lf 128108474179749) (lf 3244363))))) (node (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 114912455598217) (lf 9003056068993060733092)) (node (node (lf 1433745) (lf 138548666662936) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 132505178546321) (lf 68727060930661)) (node (node (lf 47832447000599) (lf 131953475846196) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 5973401625) (lf 549504032302579762)) (node (node (lf 14966579351) (lf 15302516836) (lf 14966579351) (lf 14966579351)) (lf 12819292335) (lf 1826911) (lf 1139548161054703836))) (node (node (node (lf 11074084997) (lf 10470088732) (lf 11074084997) (lf 11074084997)) (lf 8486322024707362447494) (lf 1679555) (lf 9076843046387410583718)) (node (node (lf 11879587985) (lf 126454307012636) (lf 11879587985) (lf 11879587985)) (lf 62125695639569) (lf 14698569875) (lf 139104127590573)) (node (node (lf 7896026205551422750854) (lf 139650191573046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076653869361651925158) (lf 119311441666201) (lf 9224480056518695862450)) (node (node (lf 10805780625) (lf 126458199326806) (lf 10805780625) (lf 10805780625)) (lf 104465954111648) (lf 9371954918371161129118) (lf 1040481))) (node (node (node (lf 1122313) (lf 1695879) (lf 1122313) (lf 1122313)) (lf 128104984289445) (lf 14832771277) (lf 57731139051561)) (node (node (lf 46731190509587) (lf 126455112319016) (lf 46731190509587) (lf 46731190509587)) (lf 16174686353) (lf 134705007239381) (lf 140203773485231)) (node (node (lf 6789122479188201341064) (lf 647235) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 549473243359494170) (lf 14967070931) (lf 7986798647)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (lf 97926090784102505085681668) (lf 1013431976446263456) (lf 3162383))) (node (node (node (lf 110512261177481) (lf 92369177608216) (lf 110512261177481) (lf 110512261177481)) (lf 129205167022243) (lf 1827023) (lf 1049465172316979368)) (node (node (lf 117110136283283) (lf 15436447846) (lf 117110136283283) (lf 117110136283283)) (lf 12282388627) (lf 122610110881943) (lf 132507057856721)) (node (node (lf 14832345237) (lf 13422420040) (lf 14832345237) (lf 14832345237)) (lf 2072749) (lf 139103322218715) (lf 16980599003)) (node (lf 99517413531813) (lf 98531217785703672605851654) (lf 59930162520133) (lf 3244351)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 7969930299079227113608) (lf 4353927054535982596166)) (node (node (lf 927837191354318982) (lf 98966515908636) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 8855446076609906966672) (lf 139104396091627)) (node (node (lf 84023517438318590189256710) (lf 12214362166) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 279253416822489110) (lf 5973385289) (lf 2007251)) (node (node (lf 18144022470681) (lf 16913129596) (lf 18144022470681) (lf 18144022470681)) (lf 17114325151) (lf 105785658228184424664121374) (lf 140204578824383))) (node (node (node (lf 13221601413) (lf 12080021511) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 1925327) (lf 62129454243941)) (node (node (lf 1543675923) (lf 11544100904) (lf 1543675923) (lf 1543675923)) (lf 132503030849709) (lf 46734814781461) (lf 9298226494919463764140)) (node (node (lf 396330512580509704) (lf 12482895930) (lf 396330512580509704) (lf 396330512580509704)) (lf 9076653868811560468630) (lf 123709622395033) (lf 16443547861)) (node (node (lf 8264866511433774596240) (lf 125359358771296) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 680003) (lf 123710025212121) (lf 925793))) (node (node (node (lf 22541666230281) (lf 14362402902) (lf 22541666230281) (lf 22541666230281)) (lf 6789194545579406164104) (lf 15906480325) (lf 7047028777)) (node (node (lf 29138736029701) (lf 12081004596) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 8117540287063797563540) (lf 9372026984762365821102)) (node (node (lf 7969822190145161576584) (lf 14362894422) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1532085) (lf 16846119067) (lf 17114783927)) (node (lf 29139809902597) (lf 112713432342661) (lf 7181475939) (lf 3293455))) (node (node (node (lf 7379454313395251101828) (lf 102264782405656) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944578930204834) (lf 62127843418185) (lf 7449976939)) (node (node (lf 99516071190661) (lf 100067638165556) (lf 99516071190661) (lf 99516071190661)) (lf 1482805) (lf 9076798002144061571222) (lf 1085498367919390896)) (node (node (lf 2214846487) (lf 123158724870216) (lf 2214846487) (lf 2214846487)) (lf 1135009372759752860) (lf 123709890928845) (lf 17114816699)) (node (lf 125906229469349) (lf 8486430125394151096454) (lf 486445941139456036) (lf 3342661)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 8560262142083443753096) (lf 4353927053985891008550)) (node (node (lf 3288604689) (lf 13087506460) (lf 3288604689) (lf 3288604689)) (lf 12819226795) (lf 5704933395) (lf 139104127639725)) (node (node (lf 100615985504407) (lf 13893025846) (lf 100615985504407) (lf 100615985504407)) (lf 531458844581478422) (lf 53332287234073) (lf 2023635)) (node (node (lf 88521357631641) (lf 123159530176596) (lf 88521357631641) (lf 88521357631641)) (lf 140200551833759) (lf 123710025195679) (lf 1148555360443678942))) (node (node (node (lf 73735) (lf 12482723847) (lf 73735) (lf 73735)) (lf 468400752277356552) (lf 1053962173398220994) (lf 7584161895)) (node (node (lf 14161191059) (lf 13087604776) (lf 14161191059) (lf 14161191059)) (lf 11879686313) (lf 396363501956268052) (lf 62129856897071)) (node (node (lf 84122774184073) (lf 123157785346106) (lf 84122774184073) (lf 84122774184073)) (lf 12416639129) (lf 1008925627771322520) (lf 2023543)) (node (node (lf 11476967587) (lf 139653010145376) (lf 11476967587) (lf 11476967587)) (lf 1728707) (lf 123710025179297) (lf 3227907))) (node (node (node (lf 79791760605864921497911300) (lf 15301927012) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034123400) (lf 15906480269) (lf 132506789404873)) (node (node (lf 46731190509573) (lf 1597612) (lf 46731190509573) (lf 46731190509573)) (lf 3691405347) (lf 9003002018649834291348) (lf 62129856946257)) (node (node (lf 120407194837147) (lf 15302418532) (lf 120407194837147) (lf 120407194837147)) (lf 16980074677) (lf 68725718605909) (lf 2056315)) (node (lf 10773348921001831055364) (lf 125907840311429) (lf 15504023779) (lf 3227927))) (node (node (node (lf 918828892453707908) (lf 10201194520) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611185293) (lf 101553901350691461298487312) (lf 16040960235)) (node (node (lf 117110136283269) (lf 109963242962996) (lf 117110136283269) (lf 117110136283269)) (lf 29140413874196) (lf 1777753) (lf 974931)) (node (node (lf 10805829787) (lf 138551887888456) (lf 10805829787) (lf 10805829787)) (lf 69823216705591) (lf 123709890863261) (lf 8389615725)) (node (lf 125905692565637) (lf 3837319128084159971396) (lf 130307497681093) (lf 3342663)))) (node (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 127005875298467) (lf 745551) (lf 135805726941383)) (node (node (lf 14026940557) (lf 116558702215196) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 14698586323) (lf 139104396091597)) (node (node (lf 118209782145171) (lf 125356540198966) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 119311441764553) (lf 2056371)) (node (node (lf 88521223381137) (lf 138552693194836) (lf 88521223381137) (lf 88521223381137)) (lf 1564833) (lf 140202699612375) (lf 1148553160883421374))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 97318121824393) (lf 7315529805) (lf 57731273269289)) (node (node (lf 7748434236364146507923) (lf 116559507521576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 121510330785989) (lf 140203907735783)) (node (node (lf 119307280507017) (lf 138550948364346) (lf 119307280507017) (lf 119307280507017)) (lf 101716973658265) (lf 14967087323) (lf 974903)) (node (node (lf 12013854883) (lf 139653278580836) (lf 12013854883) (lf 12013854883)) (lf 55531042054213) (lf 1013431976714764496) (lf 3326211))) (node (node (node (lf 110511187370117) (lf 16912539772) (lf 110511187370117) (lf 110511187370117)) (lf 96218878664867) (lf 778319) (lf 132506789388457)) (node (node (lf 86321931657363) (lf 14228488276) (lf 86321931657363) (lf 86321931657363)) (lf 12148170915) (lf 4353827965996922093590) (lf 132507192107185)) (node (node (lf 981886983952621714) (lf 16912449603) (lf 981886983952621714) (lf 981886983952621714)) (lf 1482925) (lf 53332555767837) (lf 8523833403)) (node (lf 125905424130211) (lf 8412670172895966150788) (lf 15504007331) (lf 3211559))) (node (node (node (lf 647215) (lf 123155503644696) (lf 647215) (lf 647215)) (lf 3288719399) (lf 123709085556881) (lf 9224444023324234498218)) (node (node (lf 30238247673875) (lf 117659824472116) (lf 30238247673875) (lf 30238247673875)) (lf 12416622741) (lf 53332287348809) (lf 1007667)) (node (node (lf 10671579287) (lf 14362001487) (lf 10671579287) (lf 10671579287)) (lf 12819325111) (lf 139103053717661) (lf 139105067180253)) (node (lf 1368103) (lf 3837319128084159954952) (lf 130307497435301) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p2435310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c243868ac08b1312642c484da971b20743d88002971701a412b4b89877612ca5c3c74b0d7e18825c2c74b0bbe1c9a18cc71f06321e6231cc63907c60fda533c33514cd05060508025028201b25c1c94106b623b25c0c0d916ff2d3c1794b7d89aa133c24e8534900320042114b7b83fe0cba5bcc2cd06292dde38b84cc96eb032c1794b73893a147c2684b718ad615425b7c47507f905ee1958329053605ea5b6c35f11d92dae192832904761c241824b6986ca23b25b3c65f137d2d96399830516c71c9426944d7819604ca267c4cf0e1e135a5b0c713064d2d7e1df84b696bb174c2ea89e896b7157425a4b598dfa12d25abc10301fe1ee25aac3bf16312d4e23983fe96a30bd45a7c70509692d36083874906252d2e1f1861296930aec156808e961f145c5874b47859e2cda5a2c7c901012d0e3b18b02968317343074b3f86c6242a59ec0cb13f12cee17980cb15fd2ce626a8b3781820bca59ac1d11667032c17a4b1d8e3a1c2c58e4b3183a227c20a1c71d0e1613340a184d4963b172422284cc95fb1d8c58e8afc965f045405f4b2d83fe0c42595c21b064d2ca624984b4964f11443044b258ca2180a591c0cd161d2c8608f832a963f1cfc49347fd8ffa108a58ec36b11d92c6e24984b2963317342f64b17823613c258ac5f10e0212da589c3bf09712c4608d8328961f064c58645118a222c360298132960f1cec4e24afd95fa2c1a585c1c705e92bf63b18afc961319543014b078ec6242c3b48b0592820b3c4ef88ac96070d9c4764b0181a60bd257fc8ad15fb0db4476413b8276093a57dc6630de52be6109832695ef0f543044af5840a0dcc1884af38e3a1c2c1e5851f099909c614a81bd04e12bc63be86fb0bdd2bbe56a81f104aa180c303844f00520f6a50cc19b14312bb608d832a95d7175c3a883eb0ca6189a502c74714092ba632a825095cf00e401d831495cb18d4104823095c7082431f823295c3227441387a30f561eb445688a9114606ac1bf83370e9e1dbc3cd83a70b3a2ae256cc56b15b12b7e06982f895bb069c1608341074d1f4e0f8825481bb000c06e87b1103a1f4a56dc3d509992b6624f84d495af175c1e886530c0d2b5639781f107b2181a569c6bf0e96276c31087970b320fb2568c6bf0e961bc455c838f0b3a1e7a567c7290ec6175c36286930c461e6433f8603042a08641c281eb04d12b2e35e8aca959b06740d68a7c95971a3c3744ac9822e023a563c5950f2d2b16159808e95871a342ec86009583086c3134abf81e2134a02fc05f07a6104a55ec71b0f312aee1c5879894f31d8c53c4ab9858e0ad40474ab7890e023a3fcc0a70526023a3d9c7b30ff2108a55ac5cd0bdd083618983110212083410587b89567207c3da4ab187e2196c1f6454b8cde19cc2f641838306152c2d34aaf89261372556c3fb012a0fda555c0d30a220bcc38284b695531b0c15986f0954f1d0c1bb8312954b0f443004aa385960bda550c5db0c051fee3fd8422953f1d3c1944a9d8b321d343cd4a9b8aba12e254cc57f0e5612742684a69859e0bda1c0c38114d12a5e54588d0952b0e441944a938e421342548c4790b912a3e1c6838f011d2a3612b81b504b12a2e1bf83289513085c0474a87857207ac12c4a8586ce22ba541c5d70c012a063a78397065129fe227844d0f0d29f6361808e94f71d8c3c34a798d7e1e623fac8170fe929de3b7834c94eb0fac3a884f094e71cbc1e8860694e3084c172832a94df0e2c3a7879894db173431885f094d7005c1d983b5082529a61c1808e94cf085c531ca63070e299638c832c85230a440bdc17b011d298e1c3832494c30ac410b825694bf0ac40474a5d84b2095c0da81fc94b7127c2684a5983560522520c72f0e42176c52084d294af124c25b4a558d3a0af4529c4830de529463a684ee949f0adc16188e8949b07ac3308252949714b4071814c9493157c28584b8948f079c472494b9296005a522c7210999290e425897d011d29060718016947f128405f4a3d925620e400b4a3b835626ba51cc2c30dd528de481865d120d28d616186f0946717843934a318102108c3e4881f0ff528be193832b030a0492516c57309a128ae2b884d0945312742784a2782fe02e40914a2583021542511c2090c2128862bb8569086d287e283896c943b12742754a1b81c612842684a198352023a50bc63d12e5278e1c589e2941f0cf450783a6942b0a8c37186df0462071c3014a13858606641d34a118e8e184438183148fa3029412947c181021f043e84a0f8332069c0474a0d86ca2262406c0030d161ec440e880c941706f41144a09833a06b40474a078d021df2502c2090621280e1288a01838e0bc24f1c341071e0b0c047806313c527fe34e81f50c05274e3a389d293fb1a7430149fb83a20bc24fcc2cf05e527de24485c493eb129c39349f38cbe0b1412c80a50de51ee600180810f6a207c3e447b780061ee43db49f1859e0bc24f7c2cd05e527b607e831293d70b3417a49e98006108c3db881b0ff9279e2b8878693cb10d42c149e384ae09640da822893c3122416286f093bf036417949dd8f5a25da4edc76b0eda10da4ecc6590436095a4ebc92d127224cc4eac3bf096510ce219801693a7082430887030621274626e87050625273e4e785010a2a25b24e7c9a30a0625ba4e6c3d10999) (q (ReplayFast.packedGroup 6 0x10943d58c1111092ee627d851310f916063aa81210651109617784ab0eea160458282ad17720af415d8be9084a0cdc601808f022e3004602c74f0b3a2a045fec71f0f352c163ba84ab084a16046028c070f460d445fe85b3160a1d3c3ce879b0e3e3034504829d07460c9a608c51318212ff63ba84ab180a301c1a88581160a1d3c6078583088e304c2a98bfc982713dc27d85130b8e166443e4bfd97fa30460698b7e981f150c29f879a97fb21945fe886e981b010402188630e9e0cba605cba70f36085c604c71f064d301e1bf838b0f4622244eb8940980b1dd42558bb9066e0e9c1c5837f160b1e8c5824c03801a0104002803f01f6051a600c7ab0f4627225ffc6c30ddd2ff616789de97d30e2c5e98ba10f56262a5e9c7a310c52e4e4988b9295a701a40a849e58d7a1e624ebc2cf17b125a622384530ddd1f260e889ba89e71a74302442f89e623441668bc10f562f4c27988dd11ae288421788d90a1e20b42a984ab11d20d4c3d188ed0d7a1f245d9879d151e21e616384890ddd1f26340868d13ad13ce5e9842f0f561e8c1b284f3112203641a889f9121907060e081bf0e4d13ce16684f306a20b345fe82cd17d21f244ef88268f931dd425589e5084a300415e8bdb17fe25a41d3850f059a1cfc57382f105e6036c06c80c901a6225444d8865068221e44458be3039222940018ad30f6a229c40f8a0504121f243ea837306ea0c54040810f00a20f8c11a809b07f9300616689df17ad25a65ed82cd0e7e0dc4547839b09121bbc35f831305e603f406080d901a6229c4328a05028e018c4b44bff8a1e154c25586810d3a275e3be86fd0eba275a5fec9df11312f4e5e987ad11c52fee35f86ea97a71dd42558bd297f3143c285896e97ef1a740f5860493b71b143cc492b907224ac4ed893489e7277c45444ed89da1c5c2794425884a10b42c147cd902e1f325fac6bf157a2e1a58fc739163d2fce0e888e497e30b345024bef8e7a1cfc48d4bed859a0c425ddc6a30ddd2eae5d58bba87bf0ecc1ef4be7970222325ebc92b1442224a5eac657175f1afc378442f8aa61eb43d587a3085e23444918927122220d448b891d057a2f6c2418bdf13b6288448d8891173f124c27d80d9096910be3d187ab0f5a1dd41668b9f11da238c474842f11ce2ebc5e0c9df11192ebe24188dd105a235c2b48a210d7a2f041638bae9783237446b8bbb0dde18b4331865d0d0222bc47281d115692e7e255877517ae2f4c5ea87a309561dd45f38b9f137e2f043d1856917d32f944564bc192ca120c15e82cd1776198c4fd88cc973f1dd42558be709062f0427b84fb173e2fa25f3c425085a2f9c5f5c1610b052fa62418bdb17d2171c2cc894e973f144c25580830116208c5dc8b9e97d30af42418bdf14420b345ed89db13be22825e0c2bd09062f7c5ea82cd1782255c4c38a2113be22925e0c2bd09062f7c5f28be7178220f4510882697cf0d9444e4bc197ca0af42418bdf17820d9444b4bc197b6154c5f2848313b62f0459480d317ce14fc2b485c70a5e21925f3c4831776198c5f1896897bf1af434886ee9783120c5ef8bc111412f9606c89ee97bf198c5f188c093b7148c4ed4bdb8b6606b45048a8f0d861e725ebc7a30f561eb42a98775139226cc5eb8bdf16522f6c4d44bdf8f562f7a5f1c2cd13f52f8606984b497ab1dd425587ad0f462f543d58bdb135227244d98bd70aa62ca45efc0d906ca22a25eec0d316512f6e3d5885b12ba262c3d689b30f462724166852313b606ac4428bd981a60bca5ebc85b12ba262c25584f709f6144c4d488851772276a5eac65d14aa2f4e1b2858097a3071c5e64bcf87d613aa5e6c2cd05e127b61b889ec9797124c27d84b29793099433f4bc783a20bd25e2c701095e17c25e1c11509dd2f062b48bba95130ca4193811715112efe32f8604977b085c1934bbb8de21bcc2298677086d2ee60d081ab0b012ede01880fa976b150429f84ea960f1ce45834bb1889a111c2064ba187120e1c04749db8e9a16642e38447090a276c5d0442f8e961afc32b8bb5085e2ec42eb8465170d10be35f874b176a2ec42128463085e1abc3744bb5808601143144bb18d7e2ec45684ad38d7e1d2c32885d70c462e1c02183b508ca2b4423e8ad2976716c42ce8ab90ddd2ec624485b1176125a645b8a21111521e6255862d10f225a435f8bb3142f285c327863b118d2ece35e84690356154c3ba84830a5e2ea42e386f30a7e1a042298583086e1df41a9875d125521e63168867104621e4327863d10ea220c2418ad097570ecc1da840c942f285c45c496992d2118c24484830b622eac5d8ca8f0f3925a60d58bb108ce22f42e3864f0a5e25a25d8c62d0de20b1c5d48bab175f2ae45d6ca8f0b3a1e725d5c8290c9e21025d4c1ab0a5e171c2ce8ab9007e011420a4a5f8582297a5d3c74f0f3a1e6c234871f0cf60c9c10d86cc974b0e541cb808e9747046c0a74ba1951e1e6a5cfc4f709f6171c23385990b3a213c047479f80c602b23cec79f0e261e725cec76f13b615dc1b749e588562792305c46908c61bc2302c60b0e1a18125cdc49309bd161632e86008b03161421485808fa701843e94b998df20bca5cbc5d7170d2e5616183a6972720e40474b918ede24ac4ed467d8bae1764369426b8cfa09aa131c26303892e3e03382569583) (ReplayFast.packedGroup 6 0x13c0c88132987b30f4637c6a10d5630ea634c6990d4a30ee4c580150016004c00b49879376261c34f8015001630ea62ccc5918d131b64838699120531663508c58955f1cf45574c6b89061712634c8e90d322392633c7650ece1f82632c367119d0dee1b8879886f30dec1bc8b44980707446014c6386ce234a630c1cb0bdd317e0e882f898bb07444f54c5b86ce21a200ec231003a08d260ac0530465243e60a82d5121d00de01c80370261316635389ba98af0edc1dc87268a7b110c25c453b896a110425b4155892a05542ac853b0a7931564d781f511c5314e1d783ab096d14ee24a853b09692ace5598110982b0ebc60a48bd917a002c00a80130ffd31461af88ea8aab12542aa84b4989f0f342c24c4d8bde08c42e581ff0c45235e00588d69867002c6194c4b807200dc0974c43988613c247dc5cd0c6a17ba3f0c8fb0fc131260608c4781fa04ba622c6770d99245e48b80150016004c4224c438242169c2754c41877617c261fc2930d9920061df85f08ab715542ad8800986b002c61a4195809e0654099464d80a6193411b4c3d91ba23a434f8c37801630da61dc013102d30e624b84b48fc30054009800b108119d627684ef008a128c2528015076d097633a800380061f8412e4c37802600543fd4c35802a004c51e4c33802a004c40d48d7802a235a618c20504022d5a617c6810bdd30b63038603089e0f6a3a1c743062130ae3a586c50c412ece385871d09a12eae24485c896e312243794b2f8d8a177433f4a938e1a2a4a567c8890a3226da558c8890a3625e250fcab1143e21d2558c5030a3621f253bca0b10fe146c4b74a0b8a32145443a49e389da13bc3a883ee939b1cbc2ec872692cb0b8c1c88a7692c30bac174843092bb019424380ac92b31cbc4e6495781c62cba4a9c3cb08f215bc22c494f85a20b4c3db494b88a6113c26a405b80b602b24a4c5d10e0d2516397860892571c2c38e84d29223222c0e888a491eb0b3418946258c4a1c5431448d78026209a45bc38d13c5225e498892a90e71954567401790b6005a427c85311e9212e42f88d6908f208c4394845906a22da420c831112d209e425894a903f213c40f481d90b2207240dc8271035205e42b88169013218c40447ff90521ffa3fdc82d0ff51fce42087f290771d9c5b8446588ca2ac221bc847086d1fa642287e8876b01141da43a990760ea241ec04314150fc623283f087db11941f643ef88ca0fba1f4c45d07d10f9e22e83e687cb11741f243e9875a0fa21f3c3ad07cd0f961d683e4886f20f421b4015802a10da005c00b086d004e0098436802f257400b48f592a6005a46bc961002d21ce4398016916f244400b489791ea005a40fc94f002d20764ac80169037225c00b481792ae005a404c965002d1ffe45b80168ff7235c00b47f3928a005a3f4c949002d10c62188016876b0ed400b43a98752005a1dbc3b7002d109e213801687670ecc00b43b98772005a3dfc7e90f7d1f763f487dc88472024211408190120202001c80900051eee40b87ba8faf206c3eb47ed90361fca3e7c81f0ff51ed640f87b48f97207c3f647c7903a1f1a211c7ff084502063e780808f8f1f1c04047bd8f960202001c7bd00051eee3dd80028f7f1efc001420d8e8a08325d4c46717652a2619c8a8896bb120c5d4460b8c162eaa5abc03916ad2bbe0058aee959f1d2c5674b2387622d72284c5091645301627d8b2894830ee45204397872e301258ec56f1639284e1a08a1297af24c45eb4b71893e2dc218cc7190631017e296805e956b18c455a4ab1876a2ac2553c2d5154d2a1e32f8a8694c30cd45304a558cba2952108c03b0421043601c810c841f00ec10746b988c21ae22c8c45f0b21163e22f858e87930eac1e443c787560f1a02bc03700ad015601b805487d300f41f443e7807a0f9a1f2c03d07c911de22d8476822300e4088410f8072043a4ffc73113fd19f6234867c8ff311a43fc4ad78e5e2b5a56cc72b15b10f6e1d983da80df00fc037406b807e01aa036c03f00d91236231848c8917118c245448f88c6123a092c0410249049e0208126824701040914a0b852a282a113c043044d089602182248d9b11a436642238086088a114c0430451169e23385a689530edc25443dd87660f72365c4690d951b3e23486ce8da311a436845e38772178a2d4c4670b51169623385a487e30ed41f843ed876a0fb2369c4690da50fbe1da83ee84d70a641354141807e05020c1c4670305289e0208a2698531ad4613c5cd0c21309649d863b1259308e1c583a6984316642e14c1f8ea20fac31047cd8f9a0202559c00315661f5260ec5631701306e0698b9898331c5438486088f6b1ed40014c17841208ca60ac3b10e0d304e322864b13750a461df83f6814f029c1484c118bb60712603c7030bdd1ec600181d70f6220743ed4c038bde2f9e38182f4952f166424185230b7d279615f82af011d10be13281c4884b10942178a9710d110be217842513ca223406c855317392a5e217842513ca1dd4177836f152e238427d8553085e10944f28be6952f0b8c19b83070eaa046c54b4be980c61e7c0a88455005601da5cec51316fd27965f489e49443113430449e591ba235c3ba82ef0f461eb447687ab11c61d3c5ce88e913ca28825f4c38b160b1e8c4764425885e154c1b28b05057a))) (q (q (ReplayFast.packedGroup 6 0x1afc49d863d0d7a2f5c1bd892d0aa61cec35883e315a10e5e08b839695a3183c44bc6fb0ef90dee2a9893110722ae40ce8b5d06f6225a371c1010f4625043d5893d0f5a24dc371859515a2120c0e986f295a3166449a849309f61cf42ca859d0b0e24c441c892d18d62b4449d8cb587c6136a635c92d126220e4244847d151e023c5c88c350d861bac3cc868d0e9624e449d8c2516a91b8e08087a312821eac49e87ad126e24c441c86e3125a143c635848908fa2a3c5c88acd0f3a1e6c54e86b10d7e1cdc3a789351276309448683e31a5a18544378209068222d2635c92d09561e8c4a087ab127a1eb449b893110722b4437886f3127630941f786b10d7a1b0c39d8a090b8a171c2a9842508a62f5c4788b91186a1504507837107161e4c4868c6b116e149445a89350412343a635c73b125a143c255886f0a66033427a80fd169e0c4a507ca0f153a14ca371c1010f4625043d5893d0f5a24dc498883909061b8c378410b819a2ca2080c7a312821eac49e87ad126e24c441c8205021624b4331848317aa22d449d873b02020dc41c5838d151e2434504820918d627dc2e388970a5e12044374c6b8f4625043d5893d0f5a24dc2ca87950a2104063d5893d107224c43d689370f462504102810b125a197449c848317aa24ec33188b5175a161c2ce85950b3224d408085118dde074e469893117be34aa080c4fb0b9a1cec41c8931040a18b441b8929125e1ac43618a09011e0e9c048851110de2abc3088c53156a081c0e98100975b120c49888390f3a1b8e35e86c3141231ac2e38553112e2f5c297837b980a03344374205858e2ae43718bac82171eb449b87ab127a143c1bd886f0a2206ac3d18941074e308c1b8890d021623c41b088930ac6143c69f877d077e1bfc49c86510cbe24ec50288b482171eac49e87ad126e06ac3d189411846243439f883912620e9c547848901220dc441b8929125e109416689f7190a161c49a8aaf17da0bcc07e810b015e030406d8147040a018c45a4511866e0cf448688f1059a234c17980d906ca224a1bdcd3b0a22143c31687a312821eac49e83310676243445a8cb51272194449d8d2d126a1d3465f877d0dfe1d5c37d837a997f158c65f4d3f89661bf43be4cb58a1e327465a4aab877e2aaa69dc8f101a6143c5bf856311260d9446945118f4625043d5893d126220e469d88b5194223c40698bd90a220b340c6890d0e9e2aec6114d3d8aa61df2566c3a7159a1e7269dc62d0cbe196449c8b55127534e615c86ea9a6f0b345a64d35900e163a3dcc38d1411081610282010f7134ce3a381070a0a0f8c18a8d318e0a137a697c685039627a2696c747020e0f8c5cd4d2b8d4630d2694c5d70bb608a2693c71709a5349665586b89a47032c17c4d21968a1ef43da894f01860bca603cc0705e12aee1c58ab90dc62aec3ce871f030e2a0266dc3bf19b5347e0e885f29a3b071c06082f89a370eec26a4d19804a00c412a4a3d947a234a614c62f1851345e06084d09a2b0eec2f64a3d83c607dc51e4d1385ca1d4c10f832e957b1d2c35f8abd0c55344627884eb030e02cc0914d0f87c6185267cccf90c0134361dd86009a17124c26d4d09893a1332683c04707f9341626d8d038e02183a680c5dd0e4d33fe07884d30052053267ec3d3157d33ee0658b0e91f7074447d4cf9806a0f6a67bc3e30c1d33d63df87ee99b7034c66d4cf38062181a678c3d900621812674c9310ad633a2677c1e303ee10ca672c30516ca0b8416f8ce499db175c3134ceb968631ca674c57b1869339e29684d299cb0f641d94ce3862a0c443dd81730fb2043a670c29b053a1e6237bc6f70926125c3098cdf8f6a1fc41f24cdd83aa0bd2562c2c515892a2e1718a8a99b707445f381d10be13366241841699af133466ac4d119a700cc1ee4cd18ade11f42e441bf837e088a667c5650b2a170a666c92b089a2eca564c33717420c9c19482211591332e24c849b13d1332613381c4998f0b9417383b28203041408087b897770b5c16c87b48903041c18b42bf857e12045dd4cc58e5e0f4466086069987166450e4cc18e1a1c842694cbf86c2224a65ec6c70f310dee3a382090c221ac41bd8310996f2e5c35f8cb699770a741114cb983ea13ca65bc4e50f3932d61df8647196717b438084b29963238c1b288a2995f07e43fd4a57823e129453a44fd89fa295a594c4fd16510dd616a837714090dce1ba83730f7932b634d868d186927fe2eb89fe92930fa41fe42db85b62522655c289050608c2654c0cd19192bd616a8af498f30b540818c78994f1c043094ca58d7a1dac3cb4ca387ee259a2e8c7fd0ba21eda643c599190d32861af88d2993f0f140e98b14993b158c6464c9b83921ed264cc8cf06ca223a408c2d51409108e34584231021325e04b8132992b12542594c9390c2258c5184c9180a60fea647c51b12d52a7e1c58a9e991b0d841af888c9917014c1fe484585c22112630c3af075612ca573cae71065314e2e88c609897312c6298a3099130e2c54e4c878a46170a3f1c7e3055130c61888c31062532162cc85c49907176c3044c818cba0f6a63fc04903a608da63ec731137931ee0c9812c98f30dd41894c778e9e0b74198838b064d31d64c780150016004c425497d86ce237a46bc97d11ad31ce39486990f0d261e634898698e3) (ReplayFast.packedGroup 6 0x85c1588d5f004e0942517cd47145d0fb602283ec9abf021c0368a609abb2e842c0808e9ab72f9c03682549ab31334268803301660ee26abc72509d52d2e31985cd169511d623a83fe9aab0ef41e089e89aa700cc1ed4d518ac61df26a7c2e7024935361f1887c9a9707740f683b69a93134c268844d07b9351e020804306550e5610b8395064d3516128802704ad350e0f4825895f30b9457c4ca7894202cc26a417f994e137a05cc0b902fd35060f882589a77113c1ef4d2d87d6104a695c4d1099a039c1d94d0d871a1b0c3cc4d058d0e18be2e6862f0bdd336e3a08c28995b0b9c5d08cad011d32fe33b86d2995b04741944ca180d20962635c06704b105fe0bf81248097033c0258132945714745154c638b2a1db43cd4c3580de053a619c14b004a053a30dc61b07dd30be01483de984b158c5944c1f85ca0ed25ffc64719b52f9e12880a304a92f5e06c80cb10f52c861738b2094cb175c0f881df076a189a44ec89d18650c965328324964f1ebc3d289b68c531d4432d83eb0c51145e02985170265115e22b8b26975b10dc0098015076e0ed440f85990e9a13d427585250245174600a85d0816b129c05a8550972f004c00580f88ba3004c005843705da315a2e7c5cf0ba10cb61a082c105622e84047811706592e460898a4a9703046c3aa852114510bde06082f6956f1d2c55b4b7198c604025aecc2f13cd2b263a98ac894f31af453746e38ec6055c3a58a7915720e343714ad1899a13441dd80c117ce17c2566cb8d078f1fac1e34ab78d920e343cc4aa581b20be253ec50b0abe2e02510c339022e053a507c15102f20532080c101127d279e39589e685070a0c13f861093ff143c25b49f78e9629e24aec0c505e5254e17887030be124a60e687b6907319442eb88378e5218023dcc65113fd1dde35d85dd183d1b8e5ea8157156d17a60c6812c86f719445cb42fd8b321e5a0e9c72f1549055e35f874b0f2e06243cc41018f5a24dc3d5893d0f462504080877b02ae074c15e88d283a722d41bd8681126220e40e985870b3a16542cc893505fa2dc453e86ea85fb20e4498868115a218b417e892d09061bbc35e86c3186a023c469836500e60d7c449895312ba23c4499886f0196301217ec73d1262140c17e86ef08fa2e443cc874b0e9e24ec48683e304120c0665384da85fb140c39e86b10d7e24ec1f18d0483a720e44988ad1159a22d43ce86bd0d861afc2f486f30b8a171c0e98933084a2eb44788667141e0c0417e871b14422e422f4c79d0d7e24ec31e873b0d6224c4241847d125a2e4454e879b126a1d3c1f1890d0873082430a41578f5a24dc3d5893d0f462504080837b0d0224c441c82c3159a0cd44868ad116ba2ff435e84390bd2023c37186f308fa2e4461a87b90f36224c5eb871702ae1542371c335121a1b842e287b917ad17a641c893105862b445668335121a27dc3718bd688731e8c4a087ab127a20e449887ad126e0404340837b05862b345ae8bfd0d7a0cd4486833b11e20b3439f8777106e24a4497859d0b2a16640478c35126a2dc421c865f05e224e42f481d5039a1a14665870697fb1bbc3ce84890b3a023a5aec68112621b0c37786eb0f3a11f41218595054230d413088d295a3282436186ef0b721e72566c3a7159a28242dc8bfe8f730cec1a088f10a2221ba371c1ad15ba0e9c437833b11e214461668b7486f71a044988839071e0e345478ab91412122437786bd0f2a27dc0e98933084a328447841d3926215bc2b28c3482031e8c4a087ab127a1eb449b89311072040449981d312761afc1bd838f151e2ae424487b90a210dee3a586bf126220e43ce87990b3a16545c88ab908fa14420e9c83912621eb449b87ab127a1e8c4a08101126618341bd893503a624b41f18503184a1cec3718ad116ba161c2ca84db09221bf43be855317fa11ac244847d0b6a0fdc5478b9107761e6438484cc97fb22d4161851096bb040449987a312821eac49e87ad126e24c441c879d06e20e2c1c68a8f121a282424489f70b8e154c295877d10de1bfc5a64ad1820224cc0e986e3116a20e449887ad126e1eac49e87a3128218341bd8935125a0f8c2818c250e761ac4361860f15a228242e587010b9a154c26d89390b0e1cbc32f85c508d61b7468683f68dc720e449887ad126e1eac49e87a3128218341bd8935125a0f8c2818c250e761b8c358860f0c2a1c040ff820909b6137c486858701fa1d3c1c58bfd065d1b8e41c89310f5a24dc3d5893d0f462504306837b126a24b41f18503184a1b8c49c872f16ba11ac244847d07ee2a3c5c883bb0f3a1e642d885b516ed2d7649888390f722d7437482050ddd2d764988cac8f7316542b2879d0f721712371c22b0c1a3094496873b0f5624f42f285cd156a199c309822d11a60ff415e846b0de1074e41c89310f5a24dc3d5893d0f46250408089330a52120c0e985bf0b9216742ca8a0915721b0c28841d38f5624f43d68937090604044998529107224c43d189410ade15945ed8c350b8e1af42ce8ba91572074a1bdc74d0b32147450e83ef0906171c5ed85be82031e8c4a087ab127a1eb449b893110721b8c1638ab9151e06742ce879d0dca17142a98101126a2a743ab877c82031eb449b87ab127a1e8c4a081010dc624c441c8ab9033a16741638a8f0f3a1b942e282c3116a)) (q (ReplayFast.packedGroup 6 0x15ec5684da58e7a22844d2851781962f1a0dfcacf0df206fc28b8b751155145e39f873d0e761cdc6ee8da50a2d37766e4872f1362268c48e85d7093a0e2c53787270f361b1417382e50b3e002c4274dc98e5e15ec3528a7a8a2f1cbc39f873d0e761cdc6e4849d1bba15ec2b58de3114e064c28b4de38bae37840658b0f167a244c6e5892c9bc322744488ddf8d8a29ba6eec6f914f61a9c6edc2f31bb3032c4464dc9914233ec4b64da58e7e1cf439d873902520bbc1e88dc90f5e369449089c1134e29bc34c8c730cba147c35e8d2b0af62e5c6aa4da587a2175c329883903a626a4634849d0ad636926e4c9b1134612746d2856b1b9106fe397873d0e761cdc1b489b5138626ac24e81bf18c31ebc4e34acf8e7226dc4d08acf16863182567c739136e2b3c630c7ad13952b3e39c873d135a04a456789b7160e2c7c39b8c6112f2014c26b8afe98c31cac24e8c610a3e0fac3938a5715de0b942b58dad101106fe68685d70d7e1944393862314de06fa6ebc3d50d521812624ca291892134a6c3c3eb0d7e195c6c342fd8d7e0bf254ac2e315292f3e2918bce82c71cac2cc849d0a3a15c45158a511b5a170c059816301f1375605980f8945f087c5174dd38d7e195c37449fb93f626ba6e8c6f913f626f26e7c3d3099d372e3b78dca9b9b00543f94dcb85c61c9a54cc49d0e561bd409680c101962a6426988a5122231026e4c3eb0a3e127439583d11b4a194c269857b0afe30ac5cb4dc7808201142784dc5919625dc4de8bff133d370e02080430649370637c89fa9b7f265c2bc889e9b7b175c0f586069b7706d41114db98d7e188a4b9c36711a10db60e88bf312220db44de451792e6229c065851697e72fcc4574db785d6213a4fec1eb0bae27f26dac57314bf12746d2442d885a297a326c42d0c9935b62168d6c865b10b41964b97885a2e5a5d6c42d1759174621685d0995b10b46564d5d885a357255dc42d15750816216820497fb10b45fe46e3885a1b8a564c42d15912b162168ac4801710b40054013885a004a5a4c42d169119d62168674802b10b400a4ba1885a2e82053c42d014d2e962168ba4951f10b45474bdb885a2f6a544c42d1511279621689e482f710b40bd4ab9885a2ae250cc42d143128262168a08870310b41c048b7885a22da047c42d011d36ce2eb869d03a50f3e03083cf1a5936c6459891f123236be0698bc69583196c1f58ac09b5719546d54dad899a00cc2684cd3899a134453f8cd29b57175c53287d31ab536a605280ab04ad369e2a4872685ef1be417b84d09b4b147c4ac4bc78df22f1a6d1c0fd151536864dd897517fe26726cfc4350ad6366a559cc5911d61a744e34037806e2acc0984d9d87a2133a6cdc99f115615f42b68c7499cb15fc2b5857b113931862ef872107d6147c53a8a1d15de010429f8ce493ab1efc3fb498f8926275246ec52118c110b621687ab131e0d9c46e45f38be60be26ccc0c905e52c460f281f9132712841db498b837a088a26bc19309ad260e07e84e092631c7427a446982260caa233c7551621118e104830e885b10b44c5846308d21bbc15e88dc885b262c46e842d0d2e3564340846308ce11a43d187ad1326260c1a8879d12620e7c3ae8d3d0b89327e057831498c303cc64940ff85b203fc18a462f85aa18ba18bc99901a62202187c3170df20c3a629c59907d92dbe38186f50621253e63080c90f691f0e5c687c284c7085413147c991921f24483474383c61aa457b464d8d2a1aa400a464b80a22dba317c3770e8517ce06a894e878301bc0a440d181a2327a108c64b00a61934119862f0be6314c15283c10f6a1f7c1084d978e3e34326cac76f1a19364e37884490dd5364634686bd0ddd2ebe3288bae9b1f1af43ce484585be211240cc04f0261020604088189b1b1c6c3cd4c818c12180c2268c809b171a343014bc3894a2f0a088c7cd0fb204426c4c1cf03921eda6c3c74b0c4a188438d85df14de2adc1114d858d361a3463a4d83866e0ca26c0c5990a4a170a6bfc6a90c11098e17485df03b6098a6bec2cd1af71d1c10483149abf1b0c3754d598d461a4463a4d558e5e33043004d2b96861cac2b587868def0d040318146875f0ebc37b4abb8e9e2aea672c70d19c928ae24e8a2a9933178464c46f78e021bda4e8c3ab1aa91d863a489d089031d2424041558ec20552681c7451a0533963908d5899971ccc6954cad801a32b2566c3ab159932de3288cb699930ebc6654c938e5e3392621c99119252bbe3aa8c4282f7351c0bd47d38fa62bba532c65514c92fd619a8d5e96ab1d2c5fa46338c662d52515c72b14550e563a7839485fb1d3417e4b178eaa2c5a592c5d7164932661748cc8989f1a6c6274aaf89f62aba4abc4a512ad2c863aa8b208eef195c3bb48398d3220e2637cc8d19311a5e34b8c6e98d31a4c6344b2f8ed62cba615c5dd185530de46e8c368c37010c30d4465808a11921f8c04507e10fbe02283ee9af314fc2d448018b9a18cc4004d778e121c546164d7581de07b41824a0f941e049a6b9c0a500d535c61e884d299370bcc17880d5193534ce1048d329adf02140318127029d35b62b2856f002935ae222848c9a07340c26f4d698e2a1c243014d6784361d4c6764d6586fe0b8c19347d38cc21f4a6b1cc65121133b632a8cec9ac30eec1fb4d5f94c2) (ReplayFast.packedGroup 6 0x280e2bd84d6937326e44dd864312e9279e1c882e3065d26e6324864112e1231e10d816319d923063b68577966a181a0dfc739163e048c583821b066a1be40df89cb0f5627245278659140508163978daa837f1ce437c8b3a82d71294393416385ce307a091c7390df21cdc09188cd0e761cf439f88c7118222cc1c581630b32318c54e82f70f3a22f438f86c9181a28245ae82f301a622fa0b1c12311861eb409188cb06d2222c1aa815f967a2dc2091c737037e058c091815f02d61cec39f8425040a0e2c5f78921123216642b2847f84221dac3628796840b109439d873718c608142cc8a9d0f3a1dac108899b0d7e0db63d5899c842315bc28e8d6d0016004c1da8a1c840b1cf4102899482d706fc0af812302d60e2c1c6873f17de20d42cc8a090b8614746d8416b837e057c09181630e7605ac10880d313361eac23f4211837e058c091815f0e7605ac10885990f3a2f1c1b6447f837e057c0b1812302d6084454e871f0b321e7439f87390d921afc6d88da1181a2824643436d93721afc3d589ba84231cf44d28daf132905ae39b8c6302520bbc1028599153a127428e879d0ed630846e38bb3034a05ac5cb42058e7e1cf439d873718c61ce45f7884d129a269c4d282f703a234b45e380c10196030c45081a513ce0fb44b6821106da26a438f870b0e3a1afc5aa8abd181a252c102822117f905ae38e85990a3a2d740b586c914110bde3b58dde82bf048c0df87390df226fc0e882f702be15cc59988ac85ef1ce409189bf1b5e26820afc7390e7a26b428e815e84231a1c108415f8c8a074437c82f50dea030462084ce8247058c0df82f70e7e048c3b5876d02be1e441c5838f071a2fbc41a8917011e28245ae847f123210942e2415f85ee048c3b6876b0ede1c743858163037e04a4177815f145a10945cc893311ae15dc59e889e973315bc2b9851d166a2a465cb84d2945b06fc17b815f0b321e74091876d0ed61dbc385871f0e7e1cec0b187390e6e28b40698b990d7e2a445e7c7ab12452a466068a90973327e449d4a918b321e7436486bf141232143d58de3187528b651685990f3a266c48c88d70d9230346f18a090b8928b628e8b351a11057e17b81230eda1dac39e8163037e34b40af84251459057e39e82f702461db43b5871d0e161be40af8c1b1329057e59a8b3882471cfc0df82f702c604a4177873702be10945488a9d0716048a548c73d191228b62b7899482bf06fc17b8c1b0e7e04a4177873702be0e2c5f7812392321274091415f8e7a1cec39c8737153a318c3cd879917de269c64489950b3a1b241ea872f145a16dc5cc80c1019613540af88a0945b13345168725181a282225ecc4709e905ae27585bf08f20fba091c51d0b3229446e3872f153a0e2c1c78385071a048c50480bb1842333c4e6856f0ba1057e39284a1097a3034047807102d60d4c0af4a2d8ade1724266847f0e4a303404749e78ade14a454842f7837e1ce417b89e70e722f3c45687390e7a26b428e870b0e3a28b45ffc0c117312f3e37c8b7485ef1ce40df816305ee279e60d89a085ef1ce439e89ad160e175c58f87370e5e127428e872718020b9c172865110120f6467984d282c706fc39b89e705ee1cec39e873f02c624944e189ab10be0e2c2cc8a9d18c61e7438e876b0d9231d45048b5d179e37125aec51d1639058e39f812905de1d8c5ae859902c62a741c5838f071a247c48c883517fe28240478913090a32de29185c696bb1cf437c89a503a219145ae8b0113292d763b186f516b90bde0df89e70e721be44e589bf0e7a07444d682f71602268217bc5710e56127428e82f693cf04a417786f9196e2f644f34de388fe1124222808f1506048430c832e9b8302f40ac4c898e7a1cec39b8bef134e0e2c5378c630d8a34b24f3c73d13ce1c2c38e87630ed61db44cf89ab18ea2cd428e856f0999279e39f873d13ce249464489aa93cf1cfc4f38163153a0e2c48c49e78e7a1cdc4ca8bef1b92279c1c5869318c634b60058013002a207a65bc739159f2c0c4e544d78026002c00a884e837f306c56781bf0ec6135c4cb89fb8f5a267a26bcacf037e1dbc3b1873b0df227ec6d284d71a5a37043d68cb69b8324441784d2d959e06fc3b189fb0ede24fc59e88aa89af2b3c0df876b0eda2cd44fd876f0ec6135c3d688a3196f2cf449b44d78e7a26d44d588ab0a32135c023805312ee194c28f8d2c93f732dc37c8dc10f5a27ea6f0c46b0ddd3776327864512e1370656781bf0ec60d944754cb7959e06fc3b1873b196e36966d289c2996f2b3c0df876b0eda2cd43b787630e3a1c2c38d873f0e7a37043d689a3123a24dc1c587ab1366194465b86071256071c0608a689ba3002c0fd4dc1966a058463a8d9b09aa03d4072884b0e8623aa0dfcacf037e265c39d899b0e7e246428b87af133936963d689b086db1cf45f78517135106fe0df8acf0e7e1cec1b689b1123a145c609c7ab13652cd61ec83d5161f10dc568c013002a0eca54cc36511cd0db63d681bf959e06fc1b68dd08a2f1afc537436d8df20da41b688a3166a26ba1b6c36906da145c0658bc7161e25c228bcdc111490db61b4873b06da26e428b88a694eb004c00a800b10390db61b487371b4a127428f83eb1b0e29d450e8c1301fa167c39583691b4a127428c873f1532064c6f0836d114a)))) (q (q (ReplayFast.packedGroup 6 0x8246134caf83ca32ba6abc7191aad280e2b58a029be708245a5430f807200ec18749d593aa0f9a65dc6270c4206d465d4df191ca0efc46c4def9a9200d42694d99900226fa6bac2d31b31264e034805d007e03cc399830503ba07bc4c98d489a9703cc399814d060a35d402081dd1a960ecc2694a4b949603c41da4ded80d20f4433084129bd3198c6f44deb8922136a6f4c4870829014602883fe8be725742f94de787a2197420640a18eaa046c0a6814b014205ea566c443159937963b4872b0e4d35c63978d709bc70d6c4674ddf8e4a058c58b4dc78e060bc26e2c49b015e137a0cfc7a9002d065e02e80e9033e051c0cb808e833f018c0cf81469b831e8c4cf410d8fb204326b6c55f173d353e1f188988b17162c5574cff8f4623aa2f9cd890be52576169895c98370d644714b0786b224da55fc7a3121128be3d188aa8be717cc1784a098b4e13d24b9c0df01d2212a490c0df01d2207a2d1c733060a07b46a441af8bbe2822091c011145d048609181af0e761cfc49081211106046c583873707160cdc6c18dc30e3e25cc53385a292e71cec091873f1242048444181af02361cdc583838b1b060cdc172871f064a338411248c787f62ab402a45a395ba353c3cd4517823614845c08cff076906fe3888723043606fc463447f8af62ffa091c1230e7a048439b85a312e611fc1c58abf066e06ac6e183a70a2e306c689ca5713552afe43e88870b321eac55f879c88ff25cc09185a30e7e048439b8bef10da24942cc8525035630842128919199e11fa60dc11b153a149460d45a38e7e25cc2d1891d15171eb449245a38e7a25cc6e281211b82048c177873707160cdc6e1811b1516360c689832502d61c7c1738221074e35b43cd81470b462d241b780e90ff537164d187ad1355370643f8db18f5a221a6d7c8eb06ca22aa642c11b0a422e046198162964f00cc3034973964e32146d7873f12e536be0918763156e1be439b838b02360cdc6e18ced1ada2cdc0a34c858242316a5ffc00b002a3212593c73d06ce238255fc6bf110901162cc8b3b0d8a011250cc47d0b7d19d63b5876d002901162cc8a5109da128c0228a191b0215d4005867494c711ac1fb44e38e5e2afa0c0c6951289048e58f873902422224431873d135a046c091816b866e33b41108a6282471ce409088890e7a26b458f811b10c61cdc19b8123119a086c6d08da516420cac5d082e500c61bdc0c0880882471ce409088890e7a26b4271852712f214844d081230e720484444873d135a2c7c39b84e30a42268429289b70f5a272c0b58b27139105ae57e816a89c72c7c39c812111121cf44d6811b066e2ffc0a5416b8bae1944394816b05ca087c39384e30c4d05ae2eb88630d3220e43948b43164a00d44048cc702d5048e09189be9b4b0ce410d8324957f0f6455f45178a2e2ae438f8a81822e2a026d0c21b0659276e3b589da9adb0e9c3cd80a31a9f168c0474d4584360cb412b4d39834e066409e808f04420c92679c3d903ee2512676c1a70332023a091c1d10245323e0148d489517046c5454c898cb234e2643c76d0b3e1e5a642c013108d311e0a581510232018c0474c418016004c00a8816983f15b459a4bad80162eb260dc71f0e3a0ca43c884ee98131b242324bc78ed62cd25ccc6e9015702ac375440186f61a6441c83ed0802374a5aec76d1669282610f8626939b351c5d28a88903b273459a47d386e21ac4323c5870f39016602c8150837f19543e941818062093a091c6f5077e191c2f841218e6e048c090873b0e7e06fc0c081af124216641c583350f362be438f881d1411060609081bf0e7e048c09486f90e6e30242cc8b9916ba1cfc39b8123037e04840948c090b322e6437c8bc70301302639b8c0917dd28261ca8d5d14120b046114c0984360e2c19a8b99064a0c9c2ce8d4e97fb2a3c3ce4bc78a3a06942b98c209733086c1c5833518121e6a5aecbd912312cee3b187969667144c6474a578f5626a2232c62b08ca188a108c5650421252632c86bf0c490bde36285dd0c550486090873b05ee252240ec00d000a207217bc73f0242295c17b4ac186da267a52bc7370246086c0df838b066a0c9c38f832500821be455b879b030e10b404783a70142280412749499836266a17bcc1b12310486090873b1b4a1cec1b388e6840b1a4c30441af8e761cf44d34121837e048c09482ef0e6e2b0439f8121123a086c1c58a57066a2c8419382050e3e06bc28b8c13136904863d6873f0df20484492836903032dd444841218e6e048c0df8ac10e7e060428c84d90c1a04a417786f904360e2c52b8335064a2be459083270082048438f842d0a2e26e40d7895f10ba212c4bb89bd138e006423982f301860bc40e381cd049e1efc02387f7129106be19a821b07160c940208121085a0c9c38f871115f2295c24e836906ce0bdc3cd83a7035e167c27380a119a6093c2bd800b03f92586391821b0c4e35140b14181893a19542eb872f15aa2ccc49288350ec60da44398dc90e4e245c2cf883b12c20602599c21b07160cd4463832683031e6c0c08dc0958306fc09181290e6e2fbc10d838b066a0c9c192871f05ce04940c3879a957b1dac4e64a578436127428f8ac114ae0fac32d86291b8e13ac3138c2b0b3e1e3439185df18ae0f3c0054a2d8caa175c56a88c70e4d) (q (ReplayFast.packedGroup 6 0x63c0964cb7870a1dbc54e4bdb8e2a363254bccb717b62a5a744c74d0f313a1e2b18c049d0b0d7c4734e838eda1dac53a4e818d1a1a6c0054b458c9a320a548c5651521163639d863b07c61f4a180c64f0e7a08241f183011cb6162430a858d0e0617542e98b6f062a0a2c0848b449a031d2c6804e7f86e223d2721c1c905a20bc270ec0c31c392c2627d8e429497175c584445180d2148419c875502362e045388a4b029900be017845107bd332632c896103e530d6252811509e12d163258a31168a11b43da804d07f927466198c348933126c24c8cc913a21a22087c315062205cc0874c81801207946404b778e122dda73ecc6905e12b463928e4687a70f4c1e58ad0997b1dac65e4e7b9a9619846f68ad503be0ed273cc1ff17d939de090873d11fd39d64468b3d11a539ce33b8e6e9ce30bcc16688d09cdf10dc00a800b00260ecc1db84cc854f0a9c11a4e6d8eba1c1a272c4e507d938be2cc8ca49c1f028c2084d318c7e383a3e9c1071a62340c3e984e08ee31dc47174e6b890e1bc223fc56b08fd38b63598e2c958f1db4563434b86960a5c1344db98e9636e2734c6a90d2a004a733c429086a1ab2732c51d1a112abe21484350d5d275627d8493155e136c08489d49c07197c70149838e9e1e6438f8983065d2e1e32c8b86941f283c0a64c09843230225aec74b19752af626a8abd16ba1c9a731c75d11a5398656b81e503f20ed272fc179024934063b58d008bc716942a484350bc539760f7865f04b1396e39e83e30c76184a4b2c2dd06620c9a040c46101021ae2135c74f0ede09ac4b24e598d361bca60fc4d3183e13426ffc6951bfd1e8638f87a0984314746104d1b8182346a155cbe70556094272bc0fd0b0e1382719cb351c65252610d894891831c8c2ec8e468afb1cbc38d88c08adb15f42b684d69987167c59a4c3d8a3a330a494c1d512512b1656282b9001a001400787fa8d2f1a5c61e868f11d131f62a485a88e5b1cb463e8908984b03346124afb890e2bea72ac0fd092213d2729c68f165d31a616682cf1219261e63489870d1e26ea698c7491a612b2e32e8aca9ca3019c2084e4f8b421e6a726c76b0fc132de2418599196d392e34d865d0dd10b2e16582f29c9327bc49245e38bc61c9a723c4371c8d125624a84b49c8f004c62b4e4588be342a697c97f1a5d342e22e8d0b12fd17c656285f09c871cf46854e41818204b271fc75b0e0d34be4a6884d146109ae135879898b31d3c57c45f180ce02b21d8cc95076217c469785ec98071a0462c8645180533e667c86029c7b24141f588fe992b155c64a4847801a00144234b0f9b5a13341e58b0e998b0f44209840d014a01ac0138025198937ce38e87650ece37ca71dc2d5169938e645088911a66229a71bc539166938d63e3880308ed38ce34d86009c6303dc073884e9c5f1dcc59a4e2d8ba6183a698c1071a6138a671484d09c57039407a884e9a6334c45a64ccb9b5a332a714c4cd1b5a03941d94e278e2e335a6c5c5d91b15352e1e8866114e6352c6624e258cc62b145464e23843a0c926e7c0f11b9d38861ec80f1099d06be2eb8651164a18040d787bb806a0eca086c7bb0219387e24f8b35099e03c41db8743002937ce59a84cc993303c400b405981e20162133cd8905e1089e1338c990cfe0a741134d4980d201746a440ef81de07e41824d458c7618c44b846898d1217b269cc9ab0236221a62bc00b002a315a396c7290e5a240a4a7c0db129d01163a8804499a71d4c66945a38e66168a516c72f145918d63a38634939b1d3c4e641238ea6048a3a1c72f0e850836187820c86031d1418040458a4a0112669c3351a892c463958cd28b9f1cbc58845a3867e168a1d8c3b10b9d28b63a98a2c8a2f127428b4c27866e34e20cbc005032d18d631a8c269bd31d246f949cd867227326d0c7531b41048e172812292c31c644b043cf8cb60f3a6e5c12116f113e63a284f899fb14b467e4dbd80ce37a25a5c745169506fe38c81be93fb19444fe4db38e9e372a6cfc6551b7936163288db28def069c37b47438bb61d0a47ac12111e92fb60908bec87f31d541fc4aa18e622a82501c571140508163948204990f1d3464349e78e9e279a54ac74f1529276e3a589da85ef1d2c17b41af8ea606ba559c5e5156535662558d9e93171a846ac48458d32361214ac29513150d7616e884486b70d6c1ae888c9c3b0b4c1794de386ae378a155c2ab011d2bb63aa8aec9c371aa434a87e09c331a043744e178d4a30da6e6c0130016373270ac0130fe5384e3b28767113938461d583b10bd9383e02982349c1b198c5628c6b042e0942635c663158a31ac0474d5b9a32356a705c06302a1382638a867e9c0f07940fc801696570eb41d8860e89f3124c27c8cb483e71d4c59541e183c2079c0ee81ed0ff5078645781f303c21ffa550c1e51541381601184b8822300e40884e038d3a1bca1fcc4a5023e13ba11bc0530c9e08da1f4c3f907fe18ec1f44e0185321b4a6ffc5d90c0537f63d1888696230f4456b8b1109a5352e0788a4093270b840708304840b176410245a381e6264c6a584a1060a07bc2d14cd599aa34225a0c6311681337606d8cdc89ff07ac6b4430189fe18fc1f183009bf703044f74df98bbe0ba46f24df78926125c0874c39819230e26fac11909d927d617589f4984f) (ReplayFast.packedGroup 6 0x26d64da88e299a72a3c727808e961f2e943934a038e56280c5874cd180c6053a544cb87151130ae2968c2a813b0d041098af9065a0e1c5c38a8d175e0274052879e999f2ebc0a749b586ce26d22efc5df0d960b94393445188a2010c5c04ccb81962c32664cb3d10fd331e29f84d6997f18b43188852956f2adc0318b8699772e1c1d34c3f871630fa649c33718453226547879a98f727c449b4c6b979a2472631c0fd11e9315e08b832485d30ba46db4c4d867207ca623c117011d3116160879e85d70ba41758016800b001474d413d800a04f261fc0051b2d19f6002867c952f001454b43d3800a0f4a3ddc0050f7530ae0028e7a855700141554c27800a315a60bc0051c5117c600285f0981b00146a54c09800a387a5fec0051c492fee0028c6a835f00140d74bd5800a332a5e9c0051c19173e00285ce93fb00144fe4baf800a33b25d5c005188d05ae002816a933700144cd48e7800a239a46ec00511b910b6002842c865b00141964ba9800a357255dc00515751b8e00286e2974b00146634ba1800a33ba42bc00510ad2e4e0028c92969300145a443b3800a0eca1dcc005077110c6002843094d700145354433800a10ca1dbc005076d109e002842693c700144f14b87800a2e82053c005014d2e160028ba4951f00145474a89800a2a224f2c00513c91fe600287f89573001455c4381800a0e02520c00514811b3600286cc811f00140474b5d9bbe046c19b8c3296ab1cac2b88e64965f147c2754b25819631ea504c755162e046c2928a089307198c2438e508c8f191c4c14b1d8d860e343ce485996b21df2044c08910b118363068cbe8cfb183433e4af78c1a30fa575c60d1c012ba65c3885895af2d7442c45e38c1a178a564cc0910b1292e5258858958f340442c4ab79992216254cce6110b12a0e6dc885894eb18346224a659ca621624a4c94910b129663068e38844f183411341af835e21620f9c1f310b1290e6b388588b9f173c42c4a2d9bf2216250bccbb10b127f66d088588247048c42c41bf837e21624b0c96110b10116022885893ef322442c49db93fa21624eccda510b105ae0b58858938b276c42c49c3950621624e0cdd310b10bde17b8858936328b442c4401880221624d3cd8710b10bf617e88589337309c42c49059b3e2162473ccd310b111962328858879f0f3c42c48b79b0a2162453cdab10b1098e131885891072ebc42c46298c52216243cca6510b121ce55b88588f731ee442c486396aa21623bbc77710b1217e592885890b727dc42c4839907221620abc15710b11b8e371885886f70dec42c485795922162429cbfb10b1211e6268858907b2cbc42c483598562162418c60d142d20b65ea885890532e1442c482395ae21623a9cae910b11d4657588588e9721cc42c42218442216210cc21910b1085610a8858843f087c42c43eb87d62162360c6c110b1186630c88588d931b2442c46c58d8a216235dc6bb10b1187630e88588bbf177c42c421b84362162369c74b10b11b463a888588d9b183445b46598cb2216232ac65510b1196e32d88588ccf183433346cb8ea62162329c65310b1195e32b88588d7f183441e42258c1a0892334c60d0d9908a630682288c5718ac42c46258c4a2162311c62310b1189e31388588c43188442c46658c1a1b2a328c6bf10b1187e30f88588bbb183436845d78bba216221bc5d710b10fc630683f087df183436943198c1a1992021c60d07dd00fe4ec8858801f194442c400d8c1a19a2002c00d001e00143fd803f06be20c201fc31910be1eb44298005001a003c21b881b00860b3401f82f2892b1a34374443786ca20b2045c341049d02263a586bf158d020e161865f0de501062ab8494807f03040458089010600fc02080d90196290c411852b14b1024e118809304650d760298c16830307d42ec8180808720d4021874f10c6003c002800d0ff61e8c1b3885e8087010c18cc3671059010e43c883501160224041800f000a003442f835d10620b3c021884714861eb43d587a310a6216c404838b1b863034631833506321c8c38888290d7a10dc17881c703a2215c3fd869d15ed010e02180411105211e0078bd9108d0d7641a800506ba0cc46a34883866e0c941c58bd290f320d402080430112020c0458b9313ce218c3d1835510bd216647389c311ce3a344d88e85120a21643d187ab138a27044418425133615942b78a750d7a1a445d4887917f9220e54c899b1d1a26c43d189c5110606ac6c089a711ce3a1448283651276229a54cc7ab13821e8c4e288e71d1a26c444181ab10b214ac58e8ccf19a22a645d58a75011e1af434882611c12343254cc59d0b8524ee2b18b9e855f0abc6af48839d0a24144418a99114e032c74988e71d0a2414167893a963b3a344d88b1d1d053a6e034811b1746299c6764e998e9e1d8c1c5879a9d2f13142658150827b33b409e8a669bdb14b46f64e9580d20d0412c49c386ce270a5d1c52717453a4e74282f3120932fe24380870cc61bc465f8afa9b2f0cd41618c230e9e2b746768d971399350602e8d408cfb0b0c34c865f0dd61ca40898a6719da308c1d386d30cfa2e8421586f715f6038c67c4e91893a14842684e8f859e0d22746c8e706ce1eb44e1493b86a224ea745c65d03a5363624185291bcd289e51384ec9033064440c418f8206))) (q (q (ReplayFast.packedGroup 6 0x148443f8053132e18f439d89b509ee08cc0e38d310546238c22589b30d3a139c19986110d621bbc23583ff0776251438d879704e10cce08289a303ce060c28f896f0116230c290887f00a6265c31e873b09ee03f409780c10466071c69882a3093a1cbc471844b13661a742e58703128a0c541dd83d9098a24741ff8ba5023e11ac55e8727109e1bbc33d8aeb07de0a7460841838116230c4cb81050c7a06441f0873b03ce268c24e872f11c6112c4d9869d04fe25bc0c1887f14ee014c69882330546071c19983bb07b20ffc23586ef0de61ac42fa86110e060d6407e8315025e24740608755174a13445da8727178e2bba1acc1e7136a28a43a68270866712743978c19189109fe32e83d11d16104c6628d55004a2fe20c8c9970e76238c22589b30d3a079c0c8896f1d16172c30941918116230c1f9818310fe014c471844b1366265c34e8a770c2a34c41fe86b1054637820c1c04303ce04144d1849d132e112c4d988e31702148448e84e30306213c0c885db03c61a743978c830e9a09fc50e86bd198509fe3a181e30e5e320c643867517922cd20c8c8e3136e18bc04f41838a42127461a811501c61c643a68a3f0306278a082c9970bca238c1ac896f020a06440e38c5503ee078c480884f13e224dc13f8dc71cb509fe04588c3136a07fc104891d0226279c1384191932e136404588c30c7a0d644b783e3139e09fc0c883bb07ee2ab420d41918322022c461827f04122474082899703ce1cbc471844b13661a744a28c8318321c8c279870505e224041998db689e7022c4618209123a07fc3a2899709b20d644b783e3139e137c07e832f07360caa20dc08b1186081c4cb84d90c7a0d644b789cf11c6112c4d9869d136a2604428846b08361ac427986ee88371d141f1860f1a061c0465a81751c6a1f0420d880b0f46163a279c44b13660af4471419184fe022c461822d032109fe3a2899709b2022c461863d06b225bc1f189cf11c6112c4d9869d03ce396c30a85cb0d6225141dd83f708d60af437741918e8a265c26c808b118618f41ac896f07c6273c471844b13661a742f281e70956254442883fd07f610ec1dd8023128a0f242e587eb0fde396c3ee820303b22e341698dc505e504164cb84d90116230c31e835912de0f8c4e781e70e5e238c22589b30d3a1794255898110a221fc29a805307fa0fec21d83bb020a071c011894519060f2466087cb018238ac40281331146064423b410588d6014c1f1863d046e08cc151827f01361bbc71a86b1020a340a1acc1e711c6112c4d9869d0cba0f447458cb909e624040e381f717f227c449b887f11c60d6417c80cb11452fe61e8852d14812ade008800901f1265e4d788e306be240470f893701161f4e59888c28bc71c2469344d787a200320f3c1e71366112e3d589b483cf079c65842af857a324a138c7a3136d079e0f38e251201079e4da89970ac603640f38b9d10fd079e0f38be51239079e4da80d90ac6079c138865d17f22dfa138c8e303ce1a7415e8d810dd626dc3618baf1925079e06c808b1186317c4d7413b975e085c09d8a66807f2adc01f409f86a224da045c9b51826387c49b88e303ce387c49b8e091146022c19d834119922402045c09f0116387c49b8e091146238c72782b7034e018c13d82590dce02b204fce2911c6022c34886a309ae1db471c89af1c3e24dc70488a3056e2a3c680835f120233241a08ca1142609d44b7808f163a1b0c2cf8e010541022e70f89371c12228c471835f1202022c1a08cc88117238c714808b06be240404f874d0e9e247470488a3056e383454783a71942284c5d78b1d0d86169437784290915022e714809f0e9a268c3a7891d0da61cdc47182b71c7226bc65f8afb12de273c1f18b4b0fa607fc045887e813f238c04f825f86be240204fc09f11c60adc7148e1f126e38244518b3d10fe0d0461f8add00c624741b88e79049d027e04f86631c52387c49b8e091146238c15b8a8f06be240459e887f1426023c3618cbd0dde097c225848a84bf38a4547809f0cb2198c0218e391c3e24dc70488a311c60adc13e835f04e2240459e887f0682284c1d3824f011e01740a2825f163a3434427871f0e161c7461a85e2813f38a470f89371c12228c47182b7055e1bac37986bd013e2a3c0478a131c9f21fc1af8b3d120138e67148e1f11c60adc0f5869d0cbe13cc70182af0dd635a422286bd09ae334c04fc09f014a09f4138825299a71db46694e299b0226da712c35f11c5387e1a888e29c1b144443f4e0b85aa0c441a281ff04b60a82704c36511c538060ff8b4b134532863318ca09bf309c413e41e7838e079c4f8890088d30b9c2344ded886e3a2a42cc56310b1377e16e83310609374e32e8a729b870b7c0ee833b060936e6275879d008619426dbc7331c620c126d5c2d51cd936960d38e0a9b4317b42e585cd15d1367e64383ec9b2f351c21b88530c06361e1478dba9b0b018c12c4b6b85ba0ccc53386f7175e2e1c5b581469b031e8c4da48e78cb601a44734d678e3e360a6afc28b0d7135761a081a1074d30361e8872f00d230346f681df03e20fc4535849d1a97038c2694b8b86822e2a6a3c00f086e2a0a680c6d30ca21e62045c063011533be21b87268593045c4e8429385260b2254cca9901ce173a077c33305ba03ba676c6510f2d) (ReplayFast.packedGroup 6 0x21dc08f83fd07ee01341dd808912f60efc7228985008a00dc0f388390221011602a8211107226243d280550da2264457e8599153a2cec1b8829f008a03f408d88f5122908460b78991042227c465b892e8423166429280550242071c117822d0422278c07e811b16f22452108c43708c2116c387871d0c120bf434086d91311022609083bb128e1064421845f08ba12ac1088991065e00dc295808909b61c1424d82f103a207241ac432f8422264402a83790f5a26343d789890802216c4c2838503a20cba1bcc1e7093a14844c8872b16863424269857b0ad6038c07887e90f5e20a400a898903862992108c12102de08443d3803684231cac22f845d0a562d542b8897f1bd6133208fc45b08ba027c43b83f300aa13dc28a85030a1e00dc4bf897b0da21274044899102de1cac2b88a2b143636b406087e9145a27e4497408980aa25fc24e859913c6046c4bf849d0da216644f18119023e26240448e2f175a084450c411f8f5626340d5811e813f193c04f435999ea0f22199c10709c10cbe4f8892e85d3136c141c7010115015602a803704e31eb412fc12f1319079e3d6898c82231ebc4c44055822217344c281e71312015452a88da80ab04440c189910baa1c04381894700f6210c22f846108ba116c090804312ce18ec04c897f0e9a30f44bd850f05e218541798bd91aea0ff400f87b5045a1f1402a41e782221c0c0f3887711b60d945ba889a83cf18dc230845d0242097c48a81e7068209c20f3c25f122a06ac0c189910daa04442e689850e06079c046859d071e1e741d38af714ea1dac3cd8a9d12fe0a0c500845b183235a41dd866112ce140c31c42838c6e118422e812104e310e445d41e783ce09c407e8e7e84e3060c4c881110e06079c1b88a8f140a22ec59b86f683cf079c1d3425f8356060c4c8833718460e5c0f3cb4911b5060e097816e8223048408889850c62022a097c36711b504460908111131218dc045411f8ae23082088c1111176197c230845d0242022c30b863b03fe259c08f816f032204bc43b416f8f46263208fc65f02420bbc4c8816f030621dc08f897b0a262a5c722416f88be116c01b81e710ee14643d6898d02de33aa0f3c1e704070ae446d41e780d2293446d419185862e2a0c1c65f0a5e01a466c82c314a617fc74a416f8aa60da42d68193113504be1aa8369125e2cf444d411f8e5e047c1e88d8d0a5215bc68483f0823f1cbc1e88d8d0a522b0c1f8849d14be36d45484111824218f404541058cba2fe40e9409f8a36322a04cc5031969022e22e84610c1d01e63d1888880970744691403791c6027c471825f011600dc3e989ae806f012c47181e70e5e112c4d980370d3a217c3dc890103ee071c1748c7a8097079c471872f089626cc01b869d10be003c4e187b91202071c025877118f5012e0f388e30e5e112c4d980370d3a217c0f1800f13861eec25081c70f72240421b87270d9631aa01bc44b1366079c04588c311c6265c34e81051346060c0ff8209123a1d5401b84f70096197452f83d11d16355467887230bb6213c05983f9065e14fc1c4838b0b4d012e0218b8114ed00de04588c30306082448e8997020a268c0f38037045a012c03c896f0086014c5c0887e80f3238c22589b30d3a079c32e83d11aaa32e406082f91201012e0f3808b1186147c290896f00a621fa01bc8e304be022c4618997020a18f40c18209123a080c10381ff03ce268c39780370096265c082808b118618f40c182070406082401b89a3123a1d540ff81e7093a1cbc471898112a221441ec83d1174a010c5c08a2910fe03f408f8191025e213c45180c103c6176c2178c1e809726d40f3849d09a603044fc87a3126e26dc4f380fd023604bc43f40379346079c04588c311c626044a888510a3e148443f8191114600dc58381e70e5e238c22589b30d3a27c44fc81c7018225145be85d90ad900de4d181e70a3e25bc1dd83ff098a1324290887f12a2387408880790132012c01b4111936a3874235891d03ce0f645d289a30eaa127439788e3089626cc34e898112a2214408880cf1a4205b44f286f30bea09c2088c133025e05bc0884191819617cc6388133025e05bc3de41838116230c4cb81050c7a268c0f388e3089626cc34e898112a221440c184f70a3e14844b7887f00a634c411981c703221d343aa8c19136e24741dd862f07fe0d7c49b809b1202306c5f682cd11460de44ae8c9a8323022c46181051346079c0c1851f12de148443f8053132e18f439d84f70466071c69882a303220f8424e872f11c6112c4d9869d13022544428833309ea106c21e861105061ac41ac80c1099204cc641809702de38ac71887bd114617cc480443d8116230c08289a303ce060c28f896f0a4221fc02989970c7a26d427b8233038e34c4471844b13661a744a888510b961c0c37d85d5128a0eec1ff809b087a38941798900887b02bc00f8b8d100611dc21f843d0ef9106e0f381051346127404588c3132e18f40c883e1066613d40c1851f12de148443f80530e7626d427b8233038e34c4151872f11c6112c4d9869d025e03041ac86b10c2228442e5891d128a0f642628ba504e32af4138435992de022c461887f00a6079c39788e3089626cc34e86ef08d60ffc1dd894516fa17644b48cc68667022c46181051346079c0c1851f12de)) (q (ReplayFast.packedGroup 6 0x259c0be88bb0c9e011447c873100ce25ec287843708ba116c39f818307fa09c44c888770da639141fb852508720eec5e181e50c0e0444007898883cb07e4405417d8282259c02288f90e62019c21b865503de30b43018183022226444c4865106f6367c740414182fa22ec3298421083e106403f807d00f6050469786d107d61d4410a82710a46060c4c88835087213ac25184a5076e0f3c0f3417d825e1f4c210807b00fe01f420c841f028234bc115812f131a269c2e7414180ce1702045c1ef1325019e138814100ce23e40888989008a259c2418055030626442258ab91059019e0f28985011618b408886450c8618c44c488bb12ce120c03386bb04061bc2033c28309060844399814102fa1bc456282b3087e019c1e9841682fb0a0c24182110e66050430f86c10c3a019c20b83d30a9214fc2a3843f14b61c9c5ea82fb17f9019e108814100ce100c04782e902fa079c200856e8507120c10881411b7a103420a83cb05061b0435d808f087e079a141c6f1047e18920b7c483042215b41f5877707a61032045c14108c204444c48141050607944c2812f08be11744bf808b09ee097c10884e510ee259c36c83fd117613840b781071322252448a408b92fe050414181e5130a022c4b387dd09b517260d5814a811704444c48141050607944c2848303062644225808b105a279446d408b8b9a022a2e2c48301e60cf40d5814b0ade061c2b28ab90c1507960f2867488c3060c21c899083cb050423081e512cd1186397821107a2197456182e903ce10045228c4e85d314fc2a384cc83cb05040f288bb0c9e0fcc0c18991087225fc1f6850305d20dea1fec45d08b6027a141c421083e106403f807d00f61ce439e85c5132107960a083fd0cbe0a0c0f243fd87e613dc28e84e50b9225fa141c045067623e20f2c04511f207bc1f9846108ba2e4c07b80f301ce356c3f481ff042a1cec31d86148283117422d867507fa1dc43a4872f1006259c02288f9100a20e414181e7093e15942b98bd5099a13441dd814107ee011447c81e50c5a1fac31d88bb042a0952141c6751006259c09782830fa520e64b3804511f2108420f841900fe01f403d85030a3634bc43b849d13c6138c46e8115101707943f448059006259c33a83fd0e921cbc3b88183132220140f38283994a1b4c3a68282900b127c2b282ff09a1200e3a4872f0cea0ff43b8848307a219742b88ac30aca079a3f5c63d0c9e104c4b34749930a1d243eec6310b9a1cec0454749825e263433a83fd0ee21d2432b84830ae200dc2b281e70c161aec053879d0cf91d2633a83fd0ee2108420f841900fe01f403d87490e6e1ce439e89911a5e32943288c8703cd1d264b3898507fa19d402288f90e6604bc3b88421083e106403f807d00f61d2469786d10f9615940f38ca50fa705bc4c847cb893a33523b8c41b080215c23a4c3fd0c86136a31cc79d09122a3a26dc503008a23e4399812f08be117422d84db02de0fdc248863913210ff633a812f08be117422d84f70a3a097c108897f10ee259c1f6873d0b92261432186d909c205bc1fe81071322014c48a894911751b6632182e88b931724097898d06f619f63d189908c730eec31c44138ca6104a33dc8f906be236a2e7c7ab1311104e1088a9907a2208c2e78413081a07bc0fc80f31ae5074e329843703a519d64c48111825e044231cc4d3099a03dc07384010aca1fa40f382df158d02a62b980a90ae1185e3a685ff887232922fac5af023e1a3c3c345f1845e15c424186990dba2c4438b87968b9318ec17445c18b8225ea174c74508be117417445c789061bca141c97f0c76140c3a2845f05060e422e2c4391a5d170e22e845b0099170622f845d161116fe21c87968b7b023c55c86c10de116ee29585b9835615ba2dbc74913a916360078d968a0b14142c645b5868219f204cc74501310d7631f835c8b6710a4719413b868204ea01fc341007d16c62968c0c8b5f084450143918e8a32d2135c39104d516ae04285f08323198c0c845a7868236922d2c1a71889001619b80048b3b11ec725411f8422047a2cdc087175d166632f8bf68b2f14b46e74595845e36fa298c5ab0a6114de2d585368a6b16ac29a448b8b56122a247c5ab091d164e2d585a68b1f16ac2d240378b8e00da2bcc5c1006d15d62e280368ae7170c01b45718b7e00da2b7c5c9006d06a60d48036835b06b401b419b833600da0cec19d006d15b62c980368ad315a401b45678ace00da2b2c565006d06ae0d580368a5f16dc01b451d8a3a00da292c525006d148e29180368a5714bc01b45298b6a00da279c5bb006d139e2de80368913122401b44c58b7200da242c485006d120e241803688fb16cc01b44798b6200da23bc59b006d112e2ce8036887f165c01b443d8b2a00da21cc599006d106e23e8036880315bc01b43f98aea00da1cbc479006d0de62b980368347068c01b432f8af200da17ec5af006d097e2958036845f15c401b41a5834a00da108c529006d079e00a801300161fa208fc71d0eca1d9c501404584be1eac02241118f562632044c72f03d6292a022c089006e011445d83f300aa262432c8183132219444f08a8f0ca2218c629879c81131e9c0888991008a22ec02a86590f5a263416188530d42236a026c643052101161f9805508ba116c090864f013e) (ReplayFast.packedGroup 6 0x19ea36cc43d08451abe6c2808e8d4b214c3288d930de21abc2448a8f138905f655c839d02f919f62b383f911ad11de0ce8477006d19ee2418439009a2c7402a80368ceb0b7454046258cc62aa230fc6630586182a30ec573088e00da2ffc3f90f0d160e1af88de889b11342c145cf8d86023a2e3c43909d5170e1b88a8f140a122432886ee8b83069421c85748b7b148c2b84577820e28422adc19d035a023a2a7c13918e5153624480368a93021c24544e78912139c65d41538d461a4446b400395ea0b3c225879d0d62194410483150c2203f42e9818b0006054c74745478a060f8c5a581ff1a0e093a26dc6630b8d129e3a684390f35126656286f0892b141c4ca42c9810a0b2223fc11b066e06ac0a78b5d00ca2e1c233447b81e60cf40a5446181e61ccc19e8def02a2323c5b2445f835a06742de445d8e5e362c2bb43eb893e15944ac416f893a1b441f58b2f0cae05ba22dcb3f15fe2cf45c144578d761252211c6d319d9108621b858d15ae1944346869b07da321c009441f8e6e2c7c2ff8bee883310042b2891686033a4450d8a0e808b01141804417808a12621d8c0450761100e02289e887fb01142ad4373808a0dca1ebc04518610f3e0228a30879b011421143cb808a312a1cfc0450f650dde02287ce868f01143e04345808a1f3217dc0450f8d0bd602287fc852301143de4283808a2c8a138c04516ad0836022820c84db157c5a8425b836a08920f2c41b0add067e0d5857282730d8c1b38139119d050e521821b16420fb209cc3690286071c09c876905e20b3c0f282f882e32e1c6c1414386c631943b387650e361ca40b88013002a002c1d981430c1105c638d87290d4a18241e683bb02721da40b882f30e0a0b3c49989ff125905c609c876902e20b3c1b481e482e31c6c39486a50c120f5c222845702722d0c3b4817106d203043ab871d0e3e1c6c0f2819f0b4a09b4101c7130e3e2a220b8c3670e521c6c352860907ae0f34301813916861d8c3b387650ed20da40cf81e5018211143ab87130e3a1c7c38d81710b360e7c1d183a5175e080c12d8857064e003414e86ee82e30794060844d088a1d5c38e871f0e3605c4136c20304b7224406c891882e31c7c38d833702e2045c08d811318fa0ecc2ba853102a2096c03781c5010e09b212dc21f063e003455c83a682e30cdc389871d0e3e0ca4195814b0712186c5048c7d0a6215d2086c03902e20432101caa706ee18bc07e8347068a07fc0a9825b038a02fc21341e592660364449419f97ae050644f8bd910c904e63b387650e361ca459a819f0e521d943b38b350e3a04e42bd84d5060605045a183690f4e079209cc7650ece050409c41f58af6135209cc1390fc207d461b41418eca1d9c59a871b02821e0441b41e782c203e20a0c7650ece2cd438d87290282067e3c086088283197c0f881df03de079c09481410af6067c63341e78eca1da40f3857b19d2339423f8b3d18cd079e3b28767166a2d0c38e872909aa34743d28906833f04e432f8b430f0605043d2888482831d943b38b3516861c743948df309aa097c071819e827305040f3813882831d943b38b350e361ca40a0860906ce385a0a0c1410e521d943b38b350e3a339426a80e501821da40e382f5059e28f20a0c7650ece2cd4394871d19ca135406087690e36384c44986a5059e2c2c4a241398eca1d9c59a82ef028204e4007876902c20794138820312790796394822f03ca097c6f942718f522d0a101c2cf0eca1d9c59a871d0e361ca44fc82f10182071c26a877f0c1107ee5a384d483cf05845a182ef02521e9c0f2c7650ece2cd438e871b0e5208bc26a8b97156e1a944a2803106ce07ea0a1c6a7186d04e63b28767166a1c6c0f28699128a316c0e387650ece2cd43b487130e3a1c7c39483670f0637cc26a8143027200c40fd81b5065639f20f2cc5b0eca1d9c59a8141001a1c74296878312b105063b387650e361ca441b86070d4a1a9c00a8dd0825f1c0c185861282331c0c1858e5a82231214207407f8a8e369a03ec54d0a9e1c9a03dc1ef148d01560ce808e808b011402a867a80cf148c03481ab029e0e9c08c842c809b12140d68036808b04bc4c685cf008a019c4bd8421083e106403f807d00f6013427b84fb0a16143c697896707d6195c2418111082a30bc226844f0ae215bc37486f308ee1fe2026c045130a019c4bd845d08b6050402689668283050409781e71319050610181e504e205044b34271808a261403385c312f507961388203008a2614033897b0dea1ce40f2899112ce194432183bf1c3217b2138c045130a019c4bd845d08b618b432b829112cd080e22e845b0776080c31686571945080e10186f1057a236a101c12f131a194433e41e78f5a120a0f2c6570842107c20c807f00fa01ec39c873d0e7e264469789150ca20fac3bb8c8710c6079c5c2847b1c1e364a088c65700ce25ec210841f083201fc03e807b09f6142c0888d2e828309c4241865700ce25ec22f81411a15060e1c7817d88961e720a0c3eb0a461032088c3eb0a46120c2064045886e05044b3804511f21cc410189150d960b740888989001e0a0c0f2817d1586180434d81e7094e1c9c3b68183132105f60a0896702fa22ec327806712f6143c22e845b1ac10a0e4b3804511f21cc40338607185a00cc6ef42038282))))) (q (q (q (ReplayFast.packedGroup 6 0xac22a86cf0fba236c4048c3f063223e60f587fa91c71d3c1c58c3f0672302c1d3858f0355236e01f802b03b6077c18c8c3f11d91f76367878908aa00fc0218b810056091c19c87a70356097c35b8a2101da1f7421885a911461e9400b48a383561e0c2a68b868fbb06ac0158247007e0ce40ed81df06321e0c5c3848917d215ba367c02b067200c435b803f005607c418c8c3f03d21e9c47646b78356097c0a844558226038c0b242418f4e097a11fca67199d059619c8a67175e051a0aacb87058200ac5338baf067204ec0a3803109ce1e7c13b816508a904ee01583390476018c5c3832480570904015815502761e944d4413b848204ec4718339047e053c3d385248c1b1e944ce424182aa04ec4718339047e053c46d82408057055409d88e3067208fc0a788db005609064d68525032f1eb4567402b8f4e0ce446d813b1146084c471823f029e051c0aa82c3074e2e1c29284e712421e7c01584270f4601dc0b1c3671355055609d88e3067208fc0a3814f114607fc46d8163007e1834367825f04820e7412c8155032e25e44e48b4b16cd065e0cb8155067204ec471860d0d9e1adc3ee89748d6f065c11f8339027600fc0b188db1146238c0a3814f0c1a1b3c12f8241073a2e1c26c81ff09ce1e7c01586b7084e2d2c03b83670ffb1e8c4bb46b78d6e065e0aa813b067200fc0b188db1146238c11f8147029e1834367825f04820e745c38213042e065c0b280df0b4a139c00b47dd807e228c0ff8b4b02aa1adc3d1874191d21ce61b389c68d6f08fc19c813b007e058c46d88a311c6051c0a7860d0d9e097c120839d04b22e1c26c84e70cbe1e8c3cf89bd00560d9c22ac077084f11543fe4155847e0ce409d88db11c6053c306825f02aa1e944d04155867204ec471860d0d9e08fc01f816311b6228c0a3814f09ee097c120839d04b218b45c3809106fe030410981ff0f4a25e40748941115a0f8c249874510ee0e44716861502aa14ec0ba86b7188509060ff83a706520b0c12087390e82109c3d289be884f2d2c213474192ea2d2c4dd47398e121c543a0423f914604ec19c8063047e32ea367c0690a56053a306c03f11c6228c109813b11b60ce43ee873900d2053c0a3852d0c1a0e9c16189c9133a1e8c4e388dd06c61b3a306cb87073a183445d48e39146085c47148a38672228c473c42d073a315a471c117063e2b74047473989b21f743d3813b11b60ce44e482c311460e9c1098b87063e018c37b8739029d23761b489728f531ea440447dd91b61b5445d413b8fba04ea461c33911860e9a46dc163139a0e2c56e48c3944210b243bc50307c618ec0bfc73b02fd0cfe19c806900c60cfc4b64753975e0ce42d38c4702951d065938d768e7314c407884648d9f22a46b6890688cb038c196442792ea25c466d8978865b1e9c404431d8a7e163a0b1c33902c60c74127813b06360e9a195c99f01e2212a18ec71f0e3210b41c4832b063900ce0198ba4865710b4527879b0f5e112a18ec42d0332058c19c8117028e1c641968241056e1c44391803f063a00cc30388ed0e821c6419681ff056e293c4728c29007d0c7615b82e505ce1fea0b1c71902c608fc196416380c62e1c19c813b074d00fe19c88e70d96086c4fe803f02c6093c3a9813b00ba018c42b8b870e461c4439282e705ca276440b84330fe610c421380fd022e046c09b813f1a5a12340478d490a062b2441387390b520efc24984b30b1621da0b1c9fd0672058c031824912c2215a0b1c163189a0e2c18e81db13fa00fc232431d84360ce40b18aed189a0e2c365832b0226230c04389fd007e0c740f4846591d20ee63d288ec863b10cc1dc86cf08c9058e46181a7010a0ce439282e705ca0c7408d89d9028e0e2c01881630862282218ec2e505ce1c8c46181a7010e27f401f821b0d960ce423288db07160c743678147006210ca46dcadd11871b2c42b8b870e46276408b811b011e2b244fe803f06720e9c0d588bb8f5e1e9c4e448a38672093c09d8063197503e626784451ad60f7404280a50e5e05440a48a1b1d220cdc093406180c201a407c489b842226e4603487f93e224f22e3c51d093a1d342e3419b8352066c04743b789420eda43bc5530af12146242808e909f1a5c3a448438352121401b4839890a15ba41bc50f16fd20d612f87d3091a15c2402c80509a5202e07e8dca900b038c64c48038422120c2b747fd8852106c2ba81890b511fe62958ad289bb137451747eb8f66224a3f4c8ab09bb0d9c446449b8936042426e47e3927e0d4447547dd85622eba3e9c52d12b11f3e452836511c91f3621b86028f8f0bec3f143098e0a0c2426e47c191e20d5448447bd80d214b40a847b386a222323c1c1ab074d1e0620d83da8eff23b41a889408eef1a744fb42a7839e033c4f5404f809e0a9a3b4c483034614ac2b746d78196158c5ce46338cc229ca307c6710cde1cda2cdc6b10e6d152e1f18dc501b90cfe3aa8b87177a2ea2159c28f045102061f185cd077e13e45cd8b4b0c1e18cc55683f702ea0a242a586d7010109565d1811b0b3605ea077c1ef0e620cfc004805d1a8203bc12a82b304510386070811316d51ce639c8a888ea3008c01082f881171cc419f808a81d303a406f88088e931cac11787868e730b9417388088e6f18ec67b46f58c021114374467b8a46) (q (ReplayFast.packedGroup 6 0x1d2452d869683c3120c2b841df8bb618ca0eec4830422104c1f88de683870da444641bd89f6143c43488e108fe23620ddc57f182d06e63948cee836f1a4c70b41a38ad61d9c24f8b1080231e143b284350da62714362883d0f2e06241a581c3002220a40de82f709d20c7411784a88323097c2e441698346097c1bc857281d30844074416588821df20aac4870b5504fe39287170942127472f8328827b14745144055827a01541d3413d835a0e9a09dcdad1baa134209bc3a7034a0dba074c6630906136c378840d155e19dc1e940e1866a0e245c3842d171d027654186510cae0fb4315407f864a0ca412d86ca80ef0eec531405f86ee34d201ac983006a2fea02dc0630352053a01fc42b089e01cc6fc402d9cb62d2c2ea87b080570bcc16788d2802f01746a14005807e00ac0028069002e077c6a28339007e0014034813b01fa046c09b802b048a018c5c380170372076c0ef823b0582023c124809d0e2e04fc3848def11be06dc15086b1038e00b419f8801134900b627d8d0307c6236200bc02b000a091419c813b00c62e1c09b813f0236044c07e823b0582023c0138069007e1cec3dd881f08661fcc31d83e30a06340c3588b9b0542209c139826f0bc63592002c02b007e0ce402d82c1002e001408d875515da2c840218165047e0c94538872509ea00c4292838b0862164a00bc05b06720b04216805f0056005c11f80fd022601dc016807f006210c440f858b11c6202203fc02d00be01dc00b823f02260ce40158151034201fc0f781f11082207c6b6881a80ff005c016805f00ee08fc08980fd00b600fc01581c701c2064461f832d03d201fc47040e1802e169c19c802b047e044c01687bb00ee00fc1f8805b058210b412b8319081e123c21488e3117500b603b8017007e0fc402d8339058210b412b805f095600ac00481b70372077c0708663005a1d4c2d38387072a0a84332842b07be123c207402d80b60ce4160842d04ae03843318077002e08fc09a802c81c3016c19c82c1085a095c01581df007e0c6461f805f00ee005c11f80fd038e01fc3d389ac80ff01fc3d38d9880ff162c4bc4077802e016c19c82c1085a095c015803f035601dc0ef807f063230fc06fc8a30f0616a429f8b87016f12242b7407f867200ac00b81ab02a208fc089805f095601dc0ee8bb7067206ac0a888c3170e059c41c40778056005c19c81ab02a200c411f8113007e0fc402d82c1085a017c0e387bb00ee205c40087f3081e121465d4077805600c408988f8802f016c19c82c1085a095c01f802b00ee005c07082e7022611a45338165064a2a7c38a87090e26037c1bf807f0bba02dc295831903d617ec134867f080a0dba05bc05b067201dc00b81130582299c04780e1000e04f4216825700be12ac01585310cc210240fe82770f3d01fe03b801705ce0ce40898a9f00b60c9402f84ab032214c40aa4077827a016c19c82c1085a017c255802b001206e40ed81df03ba06ec05b8191187e14c43c184e702aa2e1c191879f084e01dc1b481690e6a15d403f85a8816f00ac0ef813d00b60ce4160842d04ae00fc18c852b005b0e9c1c588ba802f04f402d8339058210b412b805f095600fc0158017197607c401684090a62122418c4017816e0bbc02d8339058210b412b802b086203a4471884b10120d9c3d281fd0cbe005a074c7a30f56202461f8016816f00ac11580b703c2210205bc02b03da07a4467405b805608e419c8217175e02dc18f83a6805b00b402d40b780560594181820306420c6c1bf838b170e00c419c8217175e053c11c823d0426017c255824714ba02dc07487a311b902de0158303007e2edc05b836f02721ca42da8727117617e42ec84058f0e0fe42b38012848f085c5d7802b04720ce41b382770f3e091c3d684e71801091e4e587a70f4a139c4e342038056085c5d7845080bf0ce41238a61175e101402f8203104e038408988fd02ca030423284550649119601581c706fe29a449944558056114611c8339074d080e1238a6100560ce40188165022e10b40478257063e2b7202fc405005600fc19c845100be080c01881e902ca03f408b842d04ae07fc470887711b110160158339036a239c54642c18712315a101c40504be115401f843308ca0b0c1608af7002e080c53787a888cb017c22a840504be298401581c70672095c0ff860d010a045c0b28303018221042328aa31399183622a803f08a2207c21884330fe60ce42c7887701fa05942328c3f07161d3c54f86690f41101602f8455007e11445308baf067208fc51080fd085a2a3412b87f3103e07fc43b405f807e11441f8845514c22ebc19c852d00be2884535842d1519091e01f802b0672091c11e860d000a198c36788db1722101448a89011175245601f800507e214b420781ab090a2e1c461423f867208fa480c33907161d3c1928af9022e10c4471440586722e44296866300561eec202890111760e2c62c4901867206ac74b856e91b718343318661133a266401581c7007e34143eec97d133d1b3e1f88035006207a446f852d0b2e1adc2d3840f088e123a306c02b047a091c01f83390d9e18343ee81f1006200b418c8c3f13421e9c0d5878302a22e1c273879e8fbb00ac41381db11bd183619c82e702262c845338325153e2ebc4d0814f0f4e055430646cf807e) (ReplayFast.packedGroup 6 0x18a20dcc1b90ef22d620dcc8d511da010403882f5079a06e44698207069e233a0dcc5e50d022354415821d11b237c40dc8b5f0c862c5446784971251087601388d105aa23a439f84831382173433d8707092623820dcc5e51be212e4091c563024506d60da8041043906d6336868303720eec3d188ed153623a427e84b911c2154c0da421d8f4601c446a88ed0f5623a41e685e50f5a1dec60284b911c219ec6f84207804e39c203dc02711a22394340807b037b27bc467407b8e6201ec52541b98d0a239434188e90cde19c401388d10d021cfc07388cf0e6206e40de88af1446003c4e141bd80f62efa0dcc8e50e6218b430289c300f618f445741b58e9a10e41698b1d091205e620d8cd3186d039e34288e50d0623a433786710d02009c468873f13d6071c302862d0cbe003c51188ae80e3158429e4027804e01c419888cf066e21a406980e716fe275c469835506a623ac2b1888c82db193c60a412386c2223207bc139037101c603880e7804e13dc289850b037901c6038838b06fe23b44698249004e0b3c67f8369178101c60138071119e039c44680d901ed039e07388cf004e0da447584250f461eac3d688ed11d2069409b817d15721b94225857481ef01c4467802b01cf0b8c1aa88eb0f461eac3d688ed11d21d3c54f8d950ede1e6c02a8187157101fe0bc808e80e30d8c475807110d21e8c3d587ad11da23a43c18675157101c61b188eb05ba01c454f8b0480e303f401382ef18de03341b188eb0ac60b743d588e900e22ae42c08c0511c101c601382ef18de03340fa88ed0bd2308a013c071119e05b403888cf06c623ac03f826b11be1ccc19880271bbe03dc07387fb043a1eb402a402785ee22bc09188d90c9e07fc0e381b5004e3054434402780e2233c181836311d6237c1988026824701c4467836311d6237c3998331024621a40798ddf036a009e3d686b70322009c08987fa824701c4467836311d6048c09fc7ab11d1048e3d6812900fe09ac46f8071119e1ccc19880550422120c10e829d074e0d3c377813f11a61a045ea875d1a7901fe17b88af04d6237c03888cf0e660cc416e82a3063a23a455c82c70b0201fc1b18ddf11d603cc07b80e7074a21a43fd806b02460fc43d6820703fe34c446c82110906200c265840e840f01c4467816d86c623ac63b8b0480ff09ac03888cf05ba0cc418e88e915721604470816d056a0a8c17b88af06c2223441581c700fe03f408b811d10d232bc28388e50c8a08c40ff89650d96206411b8c7f14da2ad4103844305f60f1a18ec0710637233c18cc36304250bde03888cf06c623ac135833105ba1e8c3d587ad11da293c1ca805484d701c4124c8cf0716091e47681f58f4602e61b188ea80e3237c03880b911da0dfc4698b87070e33fc3d288e90f4e08bc2ad84890ade097c0f8c1f110d1038610d865b01c102e603888ed05de237c124826b11d61cac05c81f5000a293c19a8369074e04fc3d3822f0422015409d8a6683eb237c12488e904d623ac03888ed017207d4120c72b0a9e19741e8857b0ad62b0c61b41f5915e237c03888ed049209ac47580b907e620ac4728bf30c8a07d205cc8d905ee22bc120833710d2091c5f980b906d222340658cfb18061d22123c13906d2091c67d888c8483236417b88af11d20c641518ab9048221a411b8bf302721e9c1234241833209041644319915e0e9c0c68369111a0c6443487a703550c6628d8cca85ef00141aa83691cea21a2135c0711609096e0d283791005092603883b8848f1cac11783690f0e0d5444681b711a62cf424f82cf10d20bcc12f8d1683e32cf40e140b98e261c6c38e871f1bca27c4469407180e223a40f880b90ec6084a05cc00510d223a405c88d3059e091c47583691bb5091e3ba821281731d3c1c5833515f2001454a835511d61eb425380b904d507c60f8807111d2237c12388d306aa084a123c8e9048e084c3b582cf07161cac53789c50cf219dc17881c717e6081426b8602848f0b3c474874f0f1230dc24f876d04261cac2b58d2b0d5a2ce42fb83d9161d07c603881f111bd08fe216805483e323a41c587af0f56100447587630e563a6453f8dc90e92129c22588e50d0211241aa88d3059e2ce439284a103e215bc1d181ab027d07c612f889b024a2fcc19a8a9e80e31d3c1c582ef11be07c4475823f04b609bc61b87ad0802106c0fd824711ca2cd434d824900e211620fdc40108360b4c38e876f05a2234c22781fa85a72c742ad857485a31e34225827395721bba123c74f071604846808d0d14de1734358824680e31e6c686844b011e01c41b742498e9e0e2c3cd85871a021a6c1248e8b1b662364248849d01322382124ca6f0d621d3c686838b03e223ac09085cb049109be3b58a7884b707c4475874f07160484385872f1a02343453788e50d621af42e68c3704931eb4123cd01094e156c200880311c21cdc46c423f91be1d3c1c5876d0f3610f40f8823d8f5a23aa0f8c6d507161e2409087631d32216c53786b10d7a080c47286310b9a08ec695859f0b421a0447088fb0e6e22bc60388d9066a07c211dc72b0d2e30dc2bd878684731ca41978a7a84271eac475420391da1a646e48d2b186d07f63d288e883eb0bc44a98c0705a20b4c3a88acc83e3071c5e941ed8e3a1d943b383d303ea30da0f4c22f0422))) (q (q (ReplayFast.packedGroup 6 0x48c475872b1a1206e43e584450b7106e63958d09093a153c09c83d50e9206dc2b680a9106906d628a822f11d6048e0918b0483671cac09ec13d1d2105a601388d1027b030407981bc824703bc46f850311c2146c434851509ee0fcc21c874d143a010c21c81230d921b140cd8573026f100409ac565186d048e24e874d087213bc64387970ed630dc2008ccd026a15ca077c50f0055036e32886590f3a218c21c83ec818f071c01388d10e7e07340d881b3039223945f68611115e1cbc32f83710d62362c2be879880a3007c0b0802711a200ac46f88d510560de4028825b11b2010c063837117da23d40d880fd015e030c06e80cf8a0a2382063c01f0182237c06480cf176606c40d984a7018d033e06088df004e234439f88d5105603245d984a711c214142a540c9804e234428e825f11c2141443440518182237c369865100a20dc4680879d0e361c7c385871d17662af45f98ae904221392028c6d5004e23443ba8bed03fe351c5f98a4f0cb21a92001c02b11be1eb412d88d90182009c46880510006022c10585d50086372c07e80c3018f396c47040c38e9a04f2045c7ad1a022714385876d03f630da028c379004e23441b88a8f073623d424480fd0b820644470810710d1000e01588df0f5a096c46c80c1004e234446a882b000608ac0638869019e030c3da87df00a2238424e874d087214746dc4051859a041c5a685051b960a1c107400386a6234c3ae802b11be1eb40d2802711a20b3417787750e7e235441588af01162f8c17888e5003e1cbc02888690686387409b80031571014646f83790182058401388d10e7e2354415812902d23a4406e858709362382020c6810cfd00ae0158041119e036444680d310d2030402888af0f4623b4063c02711a21eac5278d5d01030dc454788f501fa1bda028c02b00a2154c25685610aba155c09f8041119e009c4688be30056036444680d30192036c16688d510560204133812281032394434802711a20b3439f88d510561c1c14182f103921ed43ea87a30ed223b46a3837b03fe0fb426c810e80a30104467802711a22f8c472802b01b222343d188ed0f5623a43d6835311a61d740288651001e05f4503885280a3235401388d10082233c415873f059a00ac3d588e901b2223406988690f5a10943b488d917c6032410482f1039236244a7880f17e2372c3ea877d02e637dc087860f0d16110c25940418056030401382ef0082014404088e50e62031c3d188ed0da631bc06688690f560cf447483051a8e1c7c16f8ce10445031e582808111ca32bc0288731004e01043d687ab11d219440be800f0842120c41640818056020406384b10bd603ba091c7590eb60bd2063c02b0102007c02088af0c8a235441580c7024612ca063c701092e06d2040c041115e19140158bc5010232742594081808222bc32285e500a21dd46f880810f4623b43d687ab0da623a432b86510d4a0a8c42340818bca37c41df83c30056008402088af0c8a2f1434386850bce02040dc80c7191906e602088af004e234410088e900a21cfc46a882b0f7e100c3fb875b07ce1c1c18587a3173623b44d388e0810301442f28df10d0e23a432b8681008222bc32282310546214c5824051804e234402088af00561cfc46a882b041218f4038801b00a2173431a81b5095e0f0c0408d0515ca2ad40498cab0d0a0aa43f28377177638fa0dac6890761020601388d10e7e00ac02088af041218f403888d5003620ac02881cb0f6e1f9c31a85cd024612bc2f587a30102281418a870702e60a2c3ae837c81031bfc3be401b8036007c119407185b2327a028c123004e234439f8041115e18f4104802b105601c40408a05062a05cc0da84b30e02124c10e8613051632a408787d90fea0d141f2847100a106d622180ef869e398c3be408180e2107401388d1008222bc31e82ef11aa20ac38182d7177608745c688130fb61e8c0ec87ab1a4901c6091802b00e212bc04040e7887223b2040c02711a21cfc46a882b069e234c16a875d0e0e1eac3be85d30baa2032038c123004e234439f8041115e082401588d51056325425982830e0a124c10e8ca9021e1f541bb866f1a7d010602088e506760bbc01580c10f5a1e8c3d588e9149e0d3c469875d191a033443481ab01021fe4038408191da239401580c1004e234439f882b03561e0c3fc8c6f151e23642b184890b4e1df4292868111c21bcc040865880830cec177802b018207bc39883051b8631bc17087fb019a21a402e87ab11d2293c72e402b808200ac42c888c811718b4322864f0c7a239446c86d30ca2120c2ce84570de230dc16382b519a500ae0b08c6f06a600aa03dc2a3046901063d580410d0a239447481b510d21a0401388d101ce01ec0de865f154203bc04587fa82f31b341618add1426173c375407b80821a1403d80e780821a14472866f0ce223a4340802711a222bc10e8437001e05e454d83bb01ce06e20bcc02711a20104338866f115e087434288e50cda23a43408b050ca2351c00786d30dd62e64374828f02f1087639f863d1445081e241852b006d06e63008731119d01063d1804080e3190c46c40418372157447688e9036a009c468873f11aa20ac020807115362d6c60282f5079a0efc1e28705092e23843eb88d90f6e043c01388d103fe080410588af0ca2) (ReplayFast.packedGroup 6 0x340438d809c80c3009c4688003119e0044028886911b201842b7822f080215944758c370f4623b409a876b11c2141400fc01f1a01018601388d100a221a446c8123031a06b423e81a311d61e8c07388ed11c22a3c282810701b604c402988ae80a323643998027067a03cc09f825f035606442008565006e30dc0c38ab900a2134c2308b930d1a17f437940518942127409340118006233c01388d1002223a40288061090603a4434833d01e606ac0c8834f0ff200dc07e88d3115e171416a8d7b0cad03a600888e900c2120c0288003119e009c468873f01d22384283810702ae08bc20085650c3e23ac61b88af0f4623b43b586bd003e34043ce820908c6161c09e415791d2009c46888e1020e141c2418733100615c40c6819d0ab6161c55c81570b52390452d4157804e2344083850711d2120c39f8625105a22bc1048481027b0c2418a40e9802223a4030848300a2000c4678733093a04d447680e90ae215b42fa8cfe81d30044474805100c2120c09a88ed045e33fa030c003119e0d8c11e40518006233c05c87ad0421007e01388d106e20e140d940118636000e177815711da000c00888e5003e0da43b1805111d21ebc3208211045e1d243408e67011621cc1c685cd11f6129c45783f1018e32f435685af07a60e5c25084cf00c2103a063cd1516ed022e2ad85730ade112c428405182ae23b400f876300060044472802711a21b540288d2b04761af40de86d5149e198c375405182ae23b4001801111ca007c37185cd02d21b54395802711a20b3434086970f0a127c0f8401f82ae23b4001801111d61eb43d588e9003e195c352808b071e2ae200fc00311d61eb43d588e902ae23b4113801111ca009c46883f117c622bc52780e880231cbc1e8801111d61eb43d58211040223a432e8ac3044e120c61b8de70d360fc46f640118ec6090447487af0e9208040db400382ae23b401388d1059a2364091801111d60144474801f027e21a417980cb0006223200fc15711da0044475801f00a223a401388d1059a1eb404584010aca0e3c5478c371572122430b85d711060fb45748bf305e101460088212803f004447587ab004e234446c812313de0044475815711da23a400f813f00063764434401f82ae23b4474802711a20b3446c81230c760bc439f89ef003e030400888eb027a032402884010aca223461b80cb018a19b430b86bd10d223840d583e303621dac1dd85e3018d06c61fb83fb08d6011c01b8e570291031e01388d10c76235441580c70f2e1e645c6858706e21f6c04c8bf103ae1c0420b413d847a004646c812302ae23b401388d1059a1cfc1b48763111a07a417889ef019603540628869027a15ac117857b186e19b400880430f5e23a435e81b111c21d342908a2913da3a220d8c1c7004e234439f88d51056011401683e3115e06c42c48a4f06821ec4201846d0a8d00462b5857b186e1cac00841e991da190c32786490c76239445788e90e96080a0b4c6370c6223a412088e482af055c3d188eb0e56009c46889ef018207b43d387a503d1055e3d188eb004e234446c81570f4623ac3d3822e82af04f40b4815710d1089e28f8483026b10e430b8771026a15c2111c4a7019f033c680420f893a1474268420b8a1600aa100c21107d507f661c87b5129e38144f541fb98ba346c68f41f19a2a2ce20f7c483006d06e6631814a836738ec46941a3804e234409f886902ae05a41b188ce82d304fc0f8415791a6378c288835a827f04fc474813d042503e607c856e827b04fc47483b902d2055c09e88e50e56127c0db8a7a82af1cac09f88e90366134209ec72b027e23a432483f3027a0fb401388d10bca068c476876306aa0d8c53d88cf0d0227bc06081b9077629fc2f683dd0d5a1734003800902ae0bb425d8ac68373133c0d9c7af04bd068e09f81fc82af2c4438b872103461cac01384c314fe30dc1ee8677005218ac3108301048619aa09fc157119e0d8c09f4157827e1b541f9813d07da009c468854f11ca190c5f188af13de03040ab88ed0f4e097c5d981a3109d055e39586d514f61a0434b8ad90776368209fc8eb0f5a20ac01388d1027a2384475813f11ca055c16681230c860bc43d188ed039a27bc00f80c117c622bc1f983ed0252235412f8a93099e0eec0018ae9111a0f8c06287c3118d055e09f88e50c86048c01388cf02ae23b43d3833d04be0fcc39980f309a21c942d184cf07760c04023802907fe01bc23581a90add055e467813f11ca23ac3d680f30e6604f447083f3004e234412f8bb309a22a4c39287170b4622bc6f48157013a33840cd80b7011d04fe47583f3027a0fb4470872f027e233c07981b311da0dec3d6825f09a2133c52d84910e2e0f5461b8ca5036b161c04c41b381e61cbc01388d10f4e097c7108a1b1766134454984cf14b61fec657872507aa30dc22e85a30d1a003c4578375044e234a09fc8eb027a0fcc1f6813f03660dec58241b38e5e04f447081230f5a097c0d584d10ae612442c38390827f009c6fd88d0827b009c468813f0e5e04f209fc1b311d604fc29083f3036a1f2c38581b3037223aa0decbe3115d06e63d687a301ce23b42448a8f094d06d629081b502d2133a0dac1b311d6148422280e78f5a1e8c07385708367009c0d988d082470fcc27b85030a3614544708869036a)) (q (ReplayFast.packedGroup 6 0x35fc03c40c3943e030c3d18ab080f30f441008079030230ea04dc51309ee2ccc4ce84830cba1052024c63d041200e400e82810206026c1f287f10fee1ed41a380490036325a04dc281020600e4104863d06ba1f1c04bc053012e026c58683ff00361efc5c687ef0fb6076406983c90886059201ec001041e03bc28d803c81df083c064895f10ba013e31e80010412013c36a82470bca08ac39f803d01fe087450883f300a634c41ae85cb0ba6040c00682a5038e0a4400181370fda362400c802307d21cb42378c2d0c0e37fc71b83ce807b18f4104804f0e7e03fc595821d0c2a28442ea803d003a0f9408182a501dd09ae1ba825b86aa24d2107c2470bca0004115830704b61cbc13583f306ba010c0e38287045e04e463989a9001a127428e820f1a2235a44c3856d144e20ea143c24704b609ac4d583f30086171c4e583750fc50a0e055800284b718f41048001048e096c115873f060e0a0c4af885d133e087438085d50ba603fc4e98a110c2a0dc4081801d05460a0414388ab034a0e9c1b08342850f033463884b50a7615641e542838c7a0824000824704b61ca414182870a9e0cbc2a9821d0e020a3c2c185950a2223f2147cbe1096a03341b1888e850f091c000822b12ea00341ae821d038e172c55986028507091c09c8001041218f413889a900a2116c1ba8355127909c609c87290d32153c32e84830dd20fe42b386f3142a1c54460425b8a36096c135c271045e04e4639826a84e31cbc4bb89ab138e19741e8820114be2b0c2008c7484d726a452f897484b7144c4ce8b33133e1a6432e84830e52153c37986e90cfa19e450a4247848e096a0cac7f10fee1ed41a3801b0329096e31a80c91379091e00087a30f5a0874104863d0e7e1c0c2e689bf16de0c5430a837101fa041c1f089a5094e1d3421c8930803b34c400e8cde8003091c62d88870f56221462d88870f46222412d826b000221ac16682090c7a1cfc18a821d0c2a03f42e583e105e2277c0e3887b1ba6030c6a6887484d72194133c3650005096e62d8db08483006c06ec07101b901e632e8cc48003082431e822b0e7e0d8c44386351102090410e861507c2096c000887b04ce21d41f1887d0b8e01e2133c211198a197412a40018e06174c2ea87010df6172c440873105de2084438800110ea0d8443285630f5612cc3be888507761a042c240018e7e18f410483e3000212d400d80af80e2338a000c3e30e7e082418a85570ac20ddc1cf87d50fb6043c00080af096e0fd40ec8ae284b70d8c6d8424186c6221c3d68363110e090412ac7ab1109090631a888106c6221c12a824100f109565dc8a1f03ba21ea120c67b10ea010c28782408493156c6868b1d098a0b42123c6351101055e1db82e70e4d0386070815684870f8c0f642418b8e21ea11fc3e307160fcc2f285cd0b36364c32386670486085c02a423d8d46000a11dc00f046f1a6c37a4227857e000a111c21112b1084e355800283bf127425083b707da21e40ef420b86d6000a101c3e30c9507d615186f303e71a7400141f18aca1f820f6c73b168104ee241813a83d71a8400141e98cbe13fa0ebc66103d63a520e1c8b7000506fe24185ba837b117c3798575087e2ae20ddc49f12b106de0f18002836735c46ce87250942127c2298c2683630aec1d180ac834700540058013076903a63b6843d01d1067e0f58002830f1bc46c9848b1b52021c052816f951a08a20b4c3410f05055e0df81f28277066c01b411f82361c2438883371b0609540328b86806713dc28c850711fe144c47e851b11ee05a41178a5f1206055c3958d090776047c09487870d0204ec0198b190da104ee395811f045e1e1c34088ff14be240c0ab8d0907762c6471e40338e5608bc6848b73023e12742758a291a2215b409d80330b5e28cc0dd41698a3623dc28988fd0a0e23fc28c8abf121601443b5876d0fc2100457941578c6205bc3208906827f050c10d88a6827b112c11f413784121d1c5118a110baa09c209ac81111e104c615e800282470d4400140ef8fda0a42074c04d1911039e1af8002819f03243d588aa81930d9c00140b9856e000a055c35106ce24fa04ec51d1439019e43d851d10f90186241878080572e8400140278d4e000a00fc0ab0915004626a84cf093a14d2001c003002233fa001c00311be007c47084fb0056009a00fc8ed003e009e47580118006237c01388d10022233c5f281c280a3148c21c84a7009a2a3a00fc011119e000c46f84250056082c27b85130872067c43440118006237c1b188eb01de00ac10588d909ee144c27d886911c20cf40d581f511da19ec21c804d151e019c1d382930f39000e00188cf01721eb400188cf00220c6447440118022236400188cf004e23441b188eb003e106c2448051026e30dc09f88690f4623b4547876d0445014600f84890006233c00888d900a204fc434824711b2009c46886170ed62a3c0674051803e122400188cf06c623ac23c87a311da2a3c6c7401f8006233c1b188eb00c2014400f80370ab62c74582405186c623ac09b82d31609007e00888d90006233c02888690a3a23841b188eb0f4623b43b580c9003d018601388d10006233c008805110d22364030851d05fa238408388e10b0e048c01388d10e7e1d84270837106120f8c18a81ff034623ac3d188ed0da6) (ReplayFast.packedGroup 6 0x33449e8103138e0d8c4fc89068207248c3d68103019202ba081c33507160e5409e8ba681ff178421740f3868202340cc8baa81d70a241458bec81bb19842d84033806621aa059c00306ca1fa2052c12905aa0c5407e822b016601ec0d5825f014a11ec44740a584be0de4076856f099e052420380a5005201ba059c2d5060e2b9c4fc89f1039e072406e404f809e000a04bc49d0a3a1d3421c84ee809f1e7421c83650033219408388a08003000404b833d003206ac00d8525041218f40278371074e0a8c11a8047029e03f450840af9802271a04bc097000200640d5801b0a4a02bc48587a306ea1f02057c4390ae600dc22380af06e20e1409a40af8e9a129c6078e4c81571cfc03cc2cd00f207241784097859a000400d84d90252082431e873f060e2b9c59580ae8127053c05981508037006c104873f012618f468780228127000c00d801900020d9c1af80ab12ee36bc48482d50a5618d44de8be5133e03bc1e8872f05e227bc0e380c1128a178c49586950365008e0b1800280371eac049802300360fc400c8001041218f439f81030bca03ac0798097146e14ac24181bf081a379c2a983bb179623f2079c0190036008c049810301d61cfc31e82091a1e000419e873101e614ac10e85cb0e0628141b8878301fe1e8c4bc40f38206000419e80190036008c04980eb0eea0fc40798001003206ac104822b0e7e08743818315140a03f41b8814f13a2028c3c140f38356120c32e81bf03ba00dc206853f06c21132075c001003206ac39f863d0412343c4ba89070a560cf4079899d043a1c0c18a80fd029603040758e87115103ce0798b931ae2128470341038046039c31a89028127008c4d488ff012618f410480010032274c1b8821d0b961cc40d5833d074e0d3c49a8375135a03fe50a817c8047006c1f88023109a2534000812904121cfc057c21d0baa01e616682f113de073c05740458906197437940238006011403c80ff0002006439f863d0412343c0d58079107e18d44b8869d1286097c1158dcb17e2087407e81730212172c0118d8906a233cc49689ef06e6030404883c081ff0064000852b0906379c31a8019000203fc1a889bf06ea24e207fc483037e0af42b2840117be3102022c079043a1734022407981fe01e44ce40ff8c7a000439f82091a1e18d44dd801912ea14ac1e8820101de030e001809b018503be397872119fa2fe2061c72f128a33cc0f183b71009026e34a86a9187501e616689df04ce22a2022c04500f22662022c73f0c7a082468780190002000c34e807912d614ac241865d082a0114379407980061cfc31e82cd0412343c00c800113be10940df8a0c80370fc400c8001041218f439f801b1356271c68789770a56120c31a89bd0cba105402381f50469006e3a082090e7e006c03c809b0c5e096c31e8d0f06aa24b204dc26b003200040df8553045e0cbc26e8b9f06aa0dd449940798c6a082431e873f013601e41b1809791fe343c47b40798032082431e82708037006c4d68019041218f439f8d0f12f218d413889be8037006c0f580191686082431e873f0e9218d404b854f047201e4061867d1a1e25ac2418aca818700642a78553041218f439f8b9f04e2353c30a40798032153c2b383f90aa62d0c3948749041218f439f807b092613ec10e82710b96185425983e3077623dc3048c8100f207e470a409780321d2400082090c7a1cfc4cc861507c625c404b809b86c6240a04bc0970ed22f9445240978aa60cbc5cf88a4812718d44d2401b800200645a1801b132a07ac31a89a50a9e08e41fc8567114234b403c8be511fd01e62ec8b430d7a19fc394835706d63204134834b051a1e7423c8d908037097c3a485f10d1e1a7c21e8d2c803308ac00d84f70a16145428087ad0f5e00641f8899512da26ac4d4836311fe2f8c4d2869904fd00663d787ad0036145428584f7000201e42f2801900f612742718093121223dc4838c6d0209024e07983631ae225da03dc58311f9006603c87a70f5e006c3d685150a1613dc00082090e7e0b3418a80fd0fba032424e84e30e5e25dc4e589c707a22fe452880191d1501e600d850b00f218d44cc407980f203f4104863d142101e63d3801b09ee082431e873f0c2a12741f084f10e9a18d44df4071968a000a027c63d13a50116023807a804708c404982810f8d006e011821d0ba6175438087030b96082431e8a1100721cfc59580010252013c4f782f100e2006c00181c70f6a1efc3ea810f008a1eb43d78ab30e720d9c4bb8e8b0cba267c30283fd171101ae5f2899e809f1eb4024c0c9007b314448440238c6a007606487ad1379006617488448003000401e80190a32091c104863d0e7e03fc5088b2b043a18544e9803901fa040c2e585d507c20074140819507ca0fcc029835d038e008c0278ab3009211d41dd8c19128a182429b870f0e5213c44d540498502040c01c87c68047082431e8a1100021cfc595803d0032146430a80ff0072040c10e85d513a60074140819507ca0d7402986fb048e1794024809716a6008c09b403d841218f42bb4019800200f43d582470bca082431e822b0e7e03fc5088b2b043a18544e9803901fa040c2e586fb0baa0f8400e8281009213dc28d812b07ca08cc3f887f7038e1ed41a38019054e0244019800300d61cc404d80c307a2)))) (q (q (ReplayFast.packedGroup 6 0x8fe21f8a2480ff0c9c194822100fd006e00d878283f722c459e88b483df039c48389c7084a26720efc7ad119506e624e851f1ae106961e8820100e1065e55c8782819f1944067417d8aca22f20a0c6d9008903b603180931add033e2b78d79006d02960768018808b033c5678141119a04a40528b6d12160b34090896310c22f8c17889ef137e071c0e48c010f561eb40f98131008a25e4327817d09561cbc1498241018a01e20becb6d121602944d0817997ca026a0a0cb031396050460041698e5e0f4461580e30942339a0a0c19703562db44858197014a0b340a0825f1342277c5b4801882830d0416183a706e22db448580a513de03040dc40df9486195410d84370d9626c456a81de81b70de400c40a5814a23344938005019f0a2444440a5924e1dfc0528b6d1216065c11580c913963004144813111120cdc0d589f90f0603045c3814b02a2046c03280de814b2db4485819702462504144888904be099c4fc89a101b2006204dc2670031025e28580d90aa902060d28018809f2cc45b8401b86820cf445840198032033c45440198fd20a9400c87ad0fd10066040889f02fa224439f801b1116013c1b88385071a2a3c449855b05aa0c4c07e809b012e006204dc25f06823342027c01b11160b0c0be88910e7e020444f816910ca013c2c3843d0872228400c850709c2026c6a780da8137084424186250c3e022a027c179114a020444f8b1d0f3a156c358865103da0adc4508d4f042207ba00dc13102f22294322817d1122020444f81231126006c385871d0eda1dac44e841b08020b4c16886811296026c0fd825705fe223a00dc17d11221cfc040889505aa05042538d010036082435880a5009e0c520a0c17d11220dc42e18a05047a05940a0417d84de05f421e889d08361d3c11f8d0d047a0b4211fc17d0872228439e8081113e09bc21e889d080204c41c58179114a156c0f2880309ee226411f82a682fb04c43a7838b02f22c743cd80550ede0cd41988893111e24444f841798102227c39780c911561eb43d187ab115a22a4157817d07161d3c0bc82c715720ad41d0844b19a62aec5ed82aa82f30ae406488ab0f5622a43d188ad0f5a05f43a78249071605e444582af0bca020444f8895104a0a44022826b192618f415b88990662219450f88a107c6223c029809f1c3a390c1fd843b0ea20d620bec17911160ae406488ab0f5622a43d188ad0f5a020444f872f112a22442c6873f041200043d982b70d62224c0be80a5008a09e20bcc2b9019222ac3d588a90f4622b43d68081113e0b0c32f84db01060a440bc889909120adc4328a8f11420a2c282889085730abc06488ab0f5622a43d188ad0f5a020444f869b113a159421e82d30dba18e215bc5c70cf6010a157c0c911561eac45487a3115a09bc44887ad0c2e22843468081113e1764745889907da0dec2828865083e1af444a817d0dd6197c44587b30412029444942ad880215d2155c5b3113909064f7820904810aa6239851507fd017e02f84de852707cc42f41418282108a0ebc0b903ad020606488ab0f56020445482931116196406488ab0586137445686511b261bc41548a8f0f5a1222154cd01138a1db444e42938526039c44742a78ca234044e2879d0eda2274225823d083609ca149c2931152032445581f3010204c414882a58f4622b2149c22b122227c44498adf10ca0bc406488ab059a2b84448405f82ea017a040c08118dd09ae1d3805504922c7434d8141887a2272040c7eb019222ac21284ab112a20944f882cf13f205045ec8d750f5a03040d587a3115a1eac454813104d6224404081bf111601e444c4081810205a203cc73b1b1200041048bf1102a01e46af86731cb50a460078852851f15243764071836e01c2144c28916da242a146c41b1cb10a2e161865f066a2fd402a428984ce22b406589f90efd0a1e091815e85031a046a8406f800e01bc04940df83560b2455c80de84ff18fc67b40a7814e1bba12bc2d30f2214bc1d3416f82de095a01ac08515f6260c01a8d3a84fb02bc46441d98bc2076433f427b8cbe362a13cc89914b2219204dc44f08a61332001c09b000507a60f4800283af075c00141b18362000a00bc017000509de70d8002807f00fc00142758eee000a0a9c153000509c6679800284d70abc00140898112000a134c9050005098e131800284cb1ee400142619cd2000a07fc0ff0005096e7018002848f0aac00142399bfe000a11ac599000508ce60480028463375c001421d93b6000a107c98b000507e6326800283ef1d0c00141f59692000a0f5cbdf0005078e543800283bb098400141db855a000a0ecc265000506ce13d8002833309d400141958d2a000a0c0c27d000501ce039800282e71aa400141658d22000a0b1c2790005053e0ed8002829309dc001413d83ee000a09bc2b9000504d615d800282071d342df40af80060d4405780c9020902be057892301f224f4002888504ce2cf445440af815e03e60738906815f040c09a80c104ce22a4065888503560d043de86b700ba03e412f85a705de0dbc15b83a7151e02ba07cc1ab04be08bc07c4135927a0b54179412b853e19a2082c7ad138d040e49e810305aa267413388a901ce277c483410392460014442893d04ce22a408182dd167a241a081c99d1246099c4548005110a) (q (ReplayFast.packedGroup 6 0x47401b84f7014201ec48c851110f502862a980a1135624245ee88868143154c21288ff021621aa02fc01301ce1b7c33b86db0016120c22980c918ea182c3f08211084a235a009c00b002614fc1748483002a0b5c0a3803715721bc420581b30159004e0b28012802b156c16981668027004c00584530d02310400a86570cc622f402f8ab4802b120c19440138016120c229868d0cba3a040d1801500261bc41d9840d08220bf40518152801707cc005402183e201ea005c4530d02154c064800b067203544b889990a1e008433b80e71882240c60e80188043114c06a815b001626644b8850f12aa154c04c89a50e7a30142498b1b00420a2427c83e30b0e137c17480a102ea0dc448f8119041a02440a3428988a605040b28c4081ab114c06a862d1a8a190c6ee82b902aa0a2445c40d5801603544b580c90aa61a0419c80e7084a23da19fc2a9054e373219ec1ab0679035606485530d02002c06a8338867b00dc36e848902a7051c17440d58d02154c708833d077e0ef403d8849067e17bc0e681530a7214fc2a18019064624643be89ef0eb2035219fc6810aa6225a19ec6810aa6225c2f6433992ee26f44cf86430a1e0efc659400b8aca002c107409983060a94022400b801637742b2845302ca310422985650d02154c578805f83a2039c3f0400b8aca114c340855302ca083c62081a3001600540098dcd117a0cc41d4881f0c861df43ab86fb0dfa1d643ad85ed00be0ae4144405f8e7a140c1f183bd00be0262198c183054a02720b3c47d02ce156a197c10b135509be39d826f04122d3c188432d9666143c43a432982621bc2192c8cb000224920b7c29f05fe05bc031814682a3051c24481b30b49051e16b82d3011d017633184831469001e003805d049e00c40a881470a4a049a144c659055601141768479031212620b3c2bd05d1056e15482a71881028614a804480b306ac06482bf170e0e2424480370a7e0bec5ae80a102ce2fac260825f03560afc5c3838906fe122402c815b006e0bec1448c85162e2bb44ab8043043e0ed2191c295057e0bda190c7a3063f30144d5415585561c6c15482a70346188201ac91311de246448f8aab10d900be01a8983074600bc0aa431d8cae39aa18dc56316250c6612f80a501b6134218bc1d90c3203fa18ac56514b50c2e2eb82e1008a18ac0c183ec848f071c123842d04321aba095c04502560bda184c479060b05941394243857a0bb20b0c6b104860ae2053c70b0e121c3415d867f05da0a5c0478489014e15ba07dc16101f501d60b0807482b705840ad415982c205620aec16102b900662b4801881eb03d400c416782ce00620d0c1a100310c0e2bf801881cb039400c43018f120e6217fc78907dd0bee3c485a8808b1e5c02242f78f360112176c79900890ba63ce804485c7112c02242e18d8a011216fc5a100890b661c9804485af0e3c02242d3871a0112168c59f00890b16364804485830e1402242bf8716011215ec6c300890aee35e80448573194402242b78f26011215ac79500890abe3c7804485571b4c02242a98eda0112153c76b00890a963a68044852b1d3c02242918ede011201ac2c50069033e37080ce827f001409f4233894208ca03fc6cb00fd09fe3a2827e84771924154413b886e08ea097c52b0275043637c812e816302c4086428f8ee627d20d2c72f0349038619a80e085170b0c26d42898a5611fa12dc52b108504de09b825a850b00145fa40bf8bb202fa081c5e5020507a60f981e8800707cc0014279866e0b02133c0af0f91010628d804084bb1c5c38484790a52335a0b4c0ef02d104260848d8884930edc6a5423f850a0972117c43d0089035606a80c5080500ee397842b0b6500e601c803b1b9620ca110c6bf030107ae397820104220f44241865d1bce2b0c0d185b30e4201420c1c43900890536405814c81171c7c5b040798f561eb4212808b095601e44f78a3b062d01e603c8179133101e616689bb0f1221544aa880312e20bc4133812300320bcc0af80c1018a220403c825f0da619442b78bb31a1a060c244808e803f007c37441bd893e097c2b284d0835f2e1c1ce84890de50476291856d006d02fe0ca827080fb1cbc4e183d90f9a10dc36086bb0ab62cd424f8565037a1224372808f087e15cc12f851d09920fb40f586cb174a06bc08e807d017d07ae50b83430e2608fc02a41e19b0e0a3c6dd41dd852a19fa081c987108a271a078c0c912ed03a63658005018e2ebc0d3822110ae1c8c392862b0c4e138c360866a818f03c419b805902a2215c014871116c5022e3d180448083010402280c90ff90146397840115b5010628d851909ee010421c80511666171c021808b018e15942008dcc818f02a42b98a8f0ab61b243ce408b8ed61b1408140518a32010421c874d0a2613dc028867b01d21c2c38e87630ed613ac04581a308022b02045c571072e39bc46b40418a0e008c0f581290a0e287c28c84f7008210f40f08a56808313dc2838519049204a450f8279006607ac045838d024624d402083d3168e133a020c76b197a1b1c4e287150e2e25644d286310b9a077402080c683d704a42838a1f049214642b28401045e34b46898483026207aa13cc2ef0252039c019426f9232246c612886c84d7077433f42578ada16f2124c5130929090606680cb11f9) (ReplayFast.packedGroup 6 0x60c49a8507020e1d82053c4f70ade15cc2418183143d01fe053824b02fa067449281ab052a0afc19b83a7026a07d40ed807f044b045c13c822505ca360a125c8b310ce08b614a82bf066e06ac116417d814e05f400e80e710d6090e091804e82fb0074073809b02fa1eac12588ef0486241a125c7ab03560744125825f04ba0ba42b98289066e0c8c067871f054e04d40ed81310cd2215a144c9230576106212ec1ab05c607d41d38123066e39f2125caa512322674121c13100f1083642b82e30e3e0c8a0bec2c1057e243459888ee82cb0b5c55c81a8814f007405388cb01ce083206bc2ab054e0b8417640a781ce035c12188670f5606ac12f827d026206a40f280a705d215cc15d817c814f0794171822f117a0a9c10381650576029c17688031c4d079620081e4835306ac16b81a9028d090e00e80d70c8a1eac1218be3048b12ac483819700ee0ba420082070041090e16082d7028e07d40d6804f0489035e04d80d7117e22c4433856301b210943d5883704fa06fc45c40d78136007412587ab0246090c39f8563009e23cc41788f1120e0b543ae819705d2161c0c188ff092613ec6028b1b01ae0efc38382db0b9a16da125c01d05ae051c0fa81ad0f562f8c12241a9891206a40c180a0848b241c0cb8489044e0c140cd822f0fc1090e5f188fc84770b8c0c5422d819e07d417181171ace0c8a0d4c1a90a99085e3d580ae841b2f8c484420785760b8c18441f18e3a02620cec0c9110d056e15582a70615049614882d90485017e32b831d1b2603a200ec01d019226f43d1805e81170cd404580b9019d022e15f8335000a0a540ce855b042e299c193808b05ce0c8c0c1812480bf07c402f800502b507c648f80e71206017c05c89ef00be1f3c07389030182032c06c888113320d0451d825f074e169c0a3405f819226f43d589bb00be0afc098807902b722043e780e7050e240a03cc3370f05017e46280c9137a039c481891f00f226640ad82110f5626ec0cb8483019226f409886ef00be059411e81f10ae1056e48f80e712061f3c2888881123e231406489bd01ce240c03c89991476097c3d589bb032e04c40ad82ab0cce1bac3788d9304ba0cf20adc20d0ade0794244815b040d08364b4801502b61bbc23c8044831b0b0c32c818c840f051c17641f1845e3102069c0d31651072e0a382f6838b08bc19140a1814215ba0d7c2b50ae906860cb8489033715d402f86ee832f1ac400082b8831b0ae43788d93091203a20c2c19b0a9a023a0bac49f0fc101de17482e3157208bc03b88f709061bbc0b2823d0fc101de17482e3157208bc03b82a70fc205ae20d823d0ddd01de174818311fe140c73b858705da04bc15583e302ce06ac12f856f00ee2dda0b3c8ef066621aa0abc1ab006d054e0d58063028e0e9c161842d0562092c12282e305d229d43348d6902970a9c17b412f857e0a54176412d897e0f645d2881c824f17640db827102ae00aa074c2ab0572051c0aa80e8823b14941718df48233060c19882e907c21ac40f682b8822b060c17b410b80a608ea07ec2ab05c20a9c0ee862a81e7188404c83ec81ab0cdc03f81a7026a033a063c2c7074d01fe059885705ca0b9c42580d501e6031c12f807f18c103ce42b82dd1212267c06c82ca81d30ae417640d590ae0b94173884b05ba24243928711170e04a40d0816b0356266c69c811b1ada267c67e83ed01d103466b6899e80ff1b2c19b81310f4e0ae415f82ed074e1c7c0d3807e819f0afc1d340a3800a0cd44438b3d164a368c49f406f801234641598d4080c3132c6a9405983560054161800506820e9c02c80830cbe12242798a391a82051c1c0829f060206140a5806f00c208d2037c72f099629043004059819226f400a828b12ee154c02c84f704be14944cf898f135501660648005124a06ac1a082c3074e0054145805900de0e0c0c2893f0296039c16a80c105e6242202cc1ab06820b0c1d38015051601640c4818501e630cc4f180b301ce127425280fa80b303244de8005124a1cfc0d5834105860e9c00a828b00b211e4244808f028e0e0414f829b052e24fc375800705aa1d7c32c85cd00861c1c2768d5709220454275884b0e2a053c0e24059832e2ae40d58015006e1bbc0c1829f02460c0200cc1ab002a001408d8b5d15da0b244e8801908ce0a6c55c848900b20afc0d786ef08560bfc007406f83562ae41d380c90142106c03780591249028600a80370dde14fc17d82b480df0c1c0d5848901422744037812681432ae400a81ab074e122404780c9052e0a6c20d8307000e02cc073807512122f440c04019835600541648ab9032e01640d789690cce186457680ce802b005402f820e802b005429f80190356081a02fc7a30025006600987a30aca1a042a980c9003100562b280130d02154c06480150f4600660f98338802b159400980c91b82004c0648dfd0906006400986810aa6033400a805d0652144c3d180c91196217424183f30c5a195c32e89bd06422ad408e80d10396063409984b5045a0eba00ac0130aa6144c3d18019019a120c2a085450a8614fc06480e71212005414f8299065e148c08e818d167a04b449f80fd069a1c6427740158026154c3d180c900320334241855b023a0c7a009c013057a002c02f853f025e00642b285430192039c24180150646))) (q (q (ReplayFast.packedGroup 6 0x7cc00340ad8cbe001a053c729000d028e1e88006812f1984003409593e6001a048c72f000d023616481f481170aa40e24011800e1cbc0084089800e1b2c0708335027d021e00382ab086e1cbc00781f305720a4c01d81e10c4501ce00384370e5e18243e68b3501fa186c0ad403d85520a9c3f04013807a004c073807300fb1eac483407384561eb402ec00703d6003c0f9813100fa1baa00ec007086e003c01d82ab057203a40aa86230c42011404382c7063a36ec1f682d108b9004e3d5827d000e07cc04482651161001e02e809b0026007400380c91b81007607380730192007401ac0350339007607380130f46022c6b182430039022e00987a31ac6022c5f2806681170014024c0c91195001e039804900261e8c003801d03a227c4141408181c6044c0c8400780261e94003405981ca03d44254037824622d2003c0130f4609f406488cb026200dc12f81ab0682001402c809b03ca15cc1d3856f037e0624244808f05360a5c003807507ba133c071884b029e09443738180806f032444380c901ce00da039c7a30025019e064892480bb1e9c0094057816e2742025c2a505520b4417b402180ba019c046812f00e60ba2009c021002500b615e86ea8027039c00e80c90026090c48440138192026c484828700ae032404d801d0026012c4658887017200b46308341057219646c98247010a03a2016c9091196221c1a081cd03aa071c0028925059a02e4090895f10ba02043d7897704fa27bc06080c50f6a1f5404581ff005a043a045c3410172093c0318147074e2ebc0a282bd05420664377848b088a25a4267408180d214b412781ff13de03040a6404b81922424091804a80ff0aac2eb82e10c45015e009801d01360324484899f00fe221c04080130a1a00744658057124a0a54051405792be2174286855f059a3374069819301b2292458083bf039a07f4099818f012e015a03fc90900fe02060e8805a80ff242406c88cb000a392202fc2b90262017a03dc8bf000a2462039c71f0552119c2c74067857a017619b82bf052a2ebc0638225011d015e3e2880700ae164404a85ac80b7142c06c826c80431eb4009c0c90042022c02d805d0042004c05c80e70136048c1d38909035601ca02dc0e70042004c02e80b3028e0b041b889251212019c02d807382be221a02dc52518c6016a033c925135634dc0ce804f00d50176010801306760d0402ac887006f026c01ac287121100be152811480270084045803700421eac05782c3002601543c183a7011a0af404082e9098a0b0c37782e9045e039c182802e802700843d580af006e0e8c009402f847a1f845ff8511122d004e04d801d02462dc43ae83410676063403f801309b20a940c1811905ee0ba438e86b103da0f842758523006a00bc0af824111ee0c6c03d402f80ce2f9443540138586026c1a0833b005e0ba405384db0906004c2ba402f831a1cec00e82c306760d0404d8b710b0e00bc15e805d00e6057c47b88ff07c6059a039c87d10da21d470583e316960c34270402f85c606341f8834106760b0c00e808f091201cc04880a7042200ba053c01d014e057c47b816111fd029e43e816110e9024613986f1036609340564073891208bc171818d07e20b0c2b78dbd002a081c13986f3049a06c40398d2d02c2373203fc3410676063401980a7002a10941458043143e0104198887a806f01fc0a381ad00420b5c21682d3057e0b041b8801d016a0634244819b0e76173401b8575055e0adc15d80150516010c1cd80e7024a0244292803516e20b546d58e550625024621680ed012104962b284c708021742076c1ad00c6013c3cf873500e605242e8824f0a82070411440b5842e0082027c1ad009d01fe0a38021056a08bc0c182d7057e0dc4073807f0f5602bc2448107044e0c146968d370fc102460d6842d042e14cc24480a080ff01fc10b404f84be013a03fc2d7085a051c24486ef044e0c140a88bfe80ef0aa42b2849f062a02d40ac855080bb0af402e404f868203b2025c9f1127d008601080e7121201fc04d8b3d0505008603f80210136048c07381fa804301fc3d5809101ce00841918291009604c4483826710fd012e0488323054e0aa415f82e901ce007404d804b120e1f8415e82b9047a106c2ad85750de600dc2a984010cce01ec1208523180a23fa025c291009d008603f87ab0122039c14a801d0c8a0b8c0fa809b00ee156c262804b120e049415e88f1004209cc3ae82808097007403f804b013501de17181f50136039c0c1822f0c8a048c027890711fe309403d8021057605843f088f704220792010c07b057e04bc03b82a712d20082048c01d025202440d082e9048a156c0be813112462f8c07c42458d620af416280011245068609482e3045e07d40be855b098a068449182bd04e60c1411e89168343191406680e70136060c47f8245184a01ea0bec3a701ce0d0a066c5110135024600e812906e20b5c0a381f5035a097404d809112461224083817d033600dc2ba82b90aa6005414486f300f6199c066852304dd041e244822f056a089c18289168123051c0d6809105ae07d416083710c8a1cfc083830f034224f416a8c7915ea1f1c63f895b07ad041e39f83710c8a0c3c08382d50eba31e457a87c718fe243c1eb425d8582074473e417d89ee013402041078b0e) (ReplayFast.packedGroup 6 0x2d4015405f910a30ec06580b505f2000c0e38112804b0164108817d0146024404d81a116ee0544390871d0942079c01280310222103c0898147072e39cc176405180b21e8c108849d00a205f41988183054a01340d181470295016607387ad00b226ac04d890901a21eb402f890901de028c0488123127e27e44f880c1038e339c089849f0075016e29680a3012205cc2cb81bb00e20eda02cc05f0f5a039c04d890900b60cdc02c87550236047c5d781a702f60e1c71182e70a2e29f44cf405b801e24241f9885d01362494032899f0a16157c06c81c3119618f4104805b039e07241d784b480cb24946fd81b880bf039c04d87ad00690176074805c80b30cdc3aa811b1746149c0328b5d02e100ae01580da805b2ae4016808e803b1c6c38581148023057408b823a801f0324073800f003a004406a83370f5a06ac0678135041a07d2008c09b00222afc3d18013933e036409189f9127d003e02a80850022026c0098059001e01dc36b825480b329f44fd401380b2004400e805f00fe004a02fc05f0f5e241a042c09b0f4600d203fc6cb0436059c0b08089050a0cd41f687111752050c08c8be680e70aa4117825b039501be09c80a7042617fa00ec0c9003901ae04980fa803b039c00e809b00de01cc035800f179e2f9403bc011001e0db2035c925002201aa039c06f00221e8c4cf8179124901be00e8909157e01663d580f9001f003c02f805880bb120c09880b30de5016602c870b02be0ae40c6815480b30aac0af82b901e5007607380c91516007404d8be5004f1eb4484401d802227ea009c8fd10d623dc28488b080230324009814900220cdc15f801d04be06ac1d38011066e009c0b1808c803b004c0a480110f5a0352009c149002202440af8013003a097c02e80590356018c01d81b700e601fc0d680e10492212a01dc0e501ea31d200ec013029200ec63040138026052400e405d8022097c155809102be05a40b3810f033e065402e81b301da029424f82a9045e159403b8551010a05dc246857880bb02440af8167021e067c0cc826301da0a3c1d9403b812206540a78086803b004400e803b0f5a097c0d5812300c61eac001805c80c708bc2b2857280bb24f402c8c690022024417980c1037a27c40e3807280b30aac008815f0a5a056c0ac807f142e06b409e849f076a0116071819c80770aac008809102be0d040b3810f033e02e4076825904a2127c1548063043208543938147011e2ebc21880bd01760b7c0c54027800a004200fc08509120b1c05040118076009c008888700260bbc3d680448023004c17781410076024415f80890022022c02e80d7003e039400187ab18e9007e048812500e2004c365815f032206dc05b81c7003e232c4bb8c75109605b420082e7194e2dea00fc125012202dc0e38071036e0edc4f887ab02650046048803b011205040ef80d301ca03d403787ad003e25dc63a8cfb0216127c1548d590776177c02c801081a7024404481df0d9612ac0af8191036e1eb400f897702160eec05b8cfb035a212c02c83b705ce135439382a71b3503361d583ad12860104069402798b604e40138749019a04e406f815f004e06443658091150a1e1c0138139012215ac2bd8303025a33ec05b81271b99033610581390122033409082e5043e06b407f81750bbd03360af8027036e082c36583b710820b9c07b404580ba095201dc0c9002600ec44380cd1249007e155815f138e0ae4007813b02aa007c022862102060b441f6401d8572062400e41418292009c09c87a70e91034e3278c9080771dd401d40ad815a02ba01dc0d3038e1eb4009814900762f345e7403b82be003c01d82b900fe05540a040d3802602440c7809b0f56075203fc13d035a067c155815f0122285c1da814d01a6049415382e103ba01fa099c93d05d60a4439340db8122044c269892b01ea2b42052c25f02be0244052831901b606f4392871d076e04cc07681b1062d05263d1801305de1e9c02e87a5138d03b604880ed0292049202ec091032a01720eac9230a2222120b1c19100df058c0ac400780de001a0e9cd29000d054e0a98006825b04b40034127824e001a01dc03b000d01460288006817f02fc00341d183d6001a081c103000d020e0418006839b09ec00340df81be001a0b4c169000d07161468006837306e400341a5834a001a09ec13d000d067e0cf8006837706ec00341c383ae001a077c0ef000d00ae0158006804f009c00341c183d2001a0dbc271000d04ee09d8006836708c400340038006001a0d8c1f9000d030e0618006835b06dc00341a18446001a0cecd71000d06661348006832b0874003419384ee001a07bc0f7000d06460e98006831f0a4c00341398272001a0c6c237000d062613a800682fb080400341738fa6001a06ec0dd000d050e0a1800682cf195400341619486001a0afc437000d056e329800682b3208c00341519b3a001a0a7c1c3000d003e007800680e301c4003414d84c2001a09bc137000d052611c8006828b08d4003413f99f2001a099c233000d04be1028006824b2cd4003412183ee001a08cc879000d0456627800682272514003410f95aa001a07ec1e3000d03d60ca800681db181c00340e98cba001a072c173000d03862fe800681a7180400340c78c06001a05bc609000d02d62ec80068167)) (q (ReplayFast.packedGroup 6 0x441988183054a14942758d570c3a1c84387871d0946391c09f86770131004e00180668023001c064800f12ee0c9446589ab0d62082400b400b802a001400480030022003c1a08013028e0b5c21682c118d20b4c1b881530456000436a81ab000e026c00c89250016013c4ef807a8033003c1a0873b05e2071c596824e80270d040d580b9074d00460018d628017003c037813900860cc40c182a50a4a2eac054812b186a004c030812e8003003c003804301e2002c0248067001e082400086b1002e008c0c182a50a4a07c42754003802a002400287ab0022003c00381ab0086026c00182d7028e07d400c8923020e122400f819a8033003c00182d703ea0dc404d8bf1001609f40d48be504be22fa001c00f0136001c0d580430032000c48989230262006c358801f0b0e060c48d85030039007e49182bd003e246c49d891904be0a242b9401f8a4a04740c2401b81660ba4377822f05c6122420d8917003e023a001c00f0412000435882e9045e060c1718003003625d400b89a8803709cc244841b011e006c00b8d2d003f02d4153826a80370cfc6e680b504d5006600581ab025209f412580b317ca22fc048825f00c6079445e82bb054e02fc0ec82e90ffe081c50d400b835602b41a080af00162e52008c7ab001e23bc00388f7120e00444588209032e005c47f81830a4a05941744017801e18ec39d83e30a0605fc08683111cb60dc438081b505d100460d5822b015a0b0c005801a801300843d58015000a002400f8025013600444428123004d004600780070032390c39d8c1d01160c1c00b80430006048c0158027104221ec4378331059e1d744f889f90022071c0e780c507c600a42c3801d09c208fc058834880530afc174832305761c6c0928112804f1dd459e8100804b001400a801f01160a5415f8007003200244358907001e001c47b80530086064c098809b004a23fc61283e311fa027c23586ef0d620aec15e801d0fc2156c2c382ac804b0cc40c1802f04821c7425e401f800e00540028009003e003c0038039002e010c04d812318d239f417980cb018a2f5c43a886d00520cc410485d31cb6004200fc00f11ee21ac48388ef041234cc0cb8d3111fe0264151816b007900660078043143e0cc4013400b8586001c0a3848901061bc400581ae8013002413e8015000a0064433809b167a00da00cc0b3015a04dc0e0819f0912051c01682e305ee1c6c38580c68013003c13e800711ee22c4019863b002a0022002c015000a00943d187a51ac606ac11580c9138e04c404d8031066e048c00c8079127e2e1c167801f04be277c4cf4031801e03241158325124a1e2c5f840198356001c292811b0032015a012c7a30043026c0648034802f03344384005802a00843d280c904fa00940078131016602b409b809b000a0d040cf8017038a12241288075044100863d28020805721d459e892c8013002404d402780820cb443d40258f46232a010c00f04fa04c400a8007008600840208a1f10ea219c28780ad0382067c43d81c5012202740e6856d17fd008604d80150f46003c13e80c9000e25dc465863b0013003c09880b3015a051409b819f0dd607141dd846b09120ffc02380fd04a60cd435f829d045206040048074802b1ebc06487a7002a0094082800f057e0cdc0028020804b041400787a7002a009c04d8129000e009441887ad10ba257c4bb8925119614541668209024624fc50285f30156080c1b94029801e3624000881501d61ae2012c00f000e0d0405682c3004a061c15e8bae804b003c0038341015a0b0c1d38187057605ba00ac007141600542558029004a026c01381df183a277467d88868053005404d87ad12122f944924015820a001c04d8015004e27744fd80310166001c19a80ad033e04dc04a81b30915005600387a70052026c4fd8027002a04c4015803183be33ec6d8402b81660244056819f026e06cc37580c709160af40e987d08053001c4ee4025800e0cd405780ad0586067c0a280fd04a200a4091806d007e0f6a00ec00f07221c0413f401584fa221467d8974802700c407d40078192001a008c87d167a24d2003c0e7001e004c012801d12be217402c809b12120044492802b133e012c00a800701b226ac4e388cb064a13ec24986b3096e2e7c220855905ea35f408489ea805703bc0be852b034a00ec0db83b7008a212a009c0e7003a026c484802b0025001e0028006802b003c012801d00b2013400a83f08057003c00e802500b203740e889c70d6a0c9419b808100b610040be8c75014612ac29581a5065600aa00ac0e90906148c23b8ab90de6005412b820e804b039c02a801d81ce00943d1801c802306ac19b82bf052a022c067812303b604d40fa8cad0021007602887ab0039001e0078059035614ac04d80970682001a025c059035614ac04d8183054a15cc30e807317d50076007809b003a0fc4026899d0096241a028c0590a56028c0be81d101de1eac061400780d21fe4003806a809b0164295809b037e120c0748bb102ae14fc5f5404b927626a2012c7ab004a026c025805101f21b5c442404b80b201744ce401d80b2148c0c182a5009a051c025802f0e3a0a9c27581a3072e00740f7857080a3016402e402581ce003c02883f100b207440be80a301361e8c012840100fa1eac02f402b8bc6) (ReplayFast.packedGroup 1 0xe7002a0014004822d001e005400481ab000a001c021800300021b54005800d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2435310 : (runProg 6 (evenMask 217) (s2435310,get4 s2435310 0) p2435310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h58 h60 h64 h94 h96 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2435310 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,Z919,Z1845,Z2588⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3954,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1137 7),Z2053,Z2753⟩,⟨⟨Z497,Z4027,Z497,Z497⟩,(R u94 Z1327 94),(R u60 Z2229 60),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z745 71),Z4118,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u96 Z1581 96),Z2378,(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3895,(R u1 Z44 1),(R u1 Z44 1)⟩,Z961,(R u37 Z1880 37),Z2641⟩,⟨⟨(R u71 Z365 71),Z3972,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1177,(R u121 Z2100 121),Z2794⟩,⟨⟨Z538,Z4045,Z538,Z538⟩,Z1385,Z2253,(R u121 Z2942 121)⟩,⟨⟨(R u96 Z796 96),Z4139,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u96 (R u94 Z1643 94) 96),Z2424,Z3263⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1003,(R u37 Z1910 37),(R u60 Z2658 60)⟩,⟨⟨Z440,Z3991,Z440,Z440⟩,(R u96 Z1225 96),Z2150,Z2839⟩,⟨⟨Z583,Z4064,Z583,Z583⟩,(R u96 Z1437 96),(R u101 Z2307 101),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z853 65),Z4158,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1728,Z2483,Z3328⟩⟩,⟨⟨⟨Z183,Z3937,Z183,Z183⟩,Z1053,(R u37 (R u7 Z1974 7) 37),Z2689⟩,⟨⟨Z469,(R Z4009 u22 22),Z469,Z469⟩,(R u121 Z1271 121),(R Z2195 u171 171),Z2891⟩,⟨⟨Z652,Z4100,Z652,Z652⟩,(R u96 (R u94 Z1538 94) 96),Z2346,(R u57 Z3124 57)⟩,⟨Z895,Z1765,(R u121 Z2532 121),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,Z1861,Z2592⟩,⟨⟨(R u71 Z327 71),Z3959,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),Z2057,Z2770⟩,⟨⟨Z509,Z4032,Z509,Z509⟩,Z1353,Z2234,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z751 71),Z4124,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u96 Z1585 96),Z2383,Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3900,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R u101 Z1891 101),Z2645⟩,⟨⟨(R u71 Z369 71),Z3976,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1206 u22 22) u32 32),Z2112,Z2798⟩,⟨⟨Z546,Z4051,Z546,Z546⟩,Z1390,Z2260,(R u121 Z2977 121)⟩,⟨⟨Z802,Z4143,Z802,Z802⟩,Z1659,Z2434,(R u64 Z3272 64)⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,Z1012,(R u101 Z1934 101),(R u60 Z2664 60)⟩,⟨⟨Z450,Z3995,Z450,Z450⟩,Z1231,Z2158,Z2850⟩,⟨⟨Z594,Z4083,Z594,Z594⟩,(R (R Z1472 u30 30) u157 157),(R u101 Z2316 101),(R u57 Z3015 57)⟩,⟨⟨Z866,Z4164,Z866,Z866⟩,Z1737,(R Z2487 u128 128),Z3384⟩⟩,⟨⟨⟨Z187,(R Z3941 u22 22),Z187,Z187⟩,(R Z1070 u69 69),(R u101 (R u71 Z2000 71) 101),(R Z2698 u124 124)⟩,⟨⟨Z477,(R Z4013 u22 22),Z477,Z477⟩,(R u121 Z1279 121),Z2207,(R Z2906 u128 128)⟩,⟨⟨(R u94 Z698 94),Z4104,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u96 (R u94 Z1542 94) 96),Z2359,(R u121 Z3138 121)⟩,⟨Z902,Z1791,Z2548,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,Z943,Z1867,(R Z2616 u179 179)⟩,⟨⟨Z334,Z3963,Z334,Z334⟩,(R u71 Z1163 71),Z2064,Z2783⟩,⟨⟨Z519,Z4037,Z519,Z519⟩,(R (R Z1363 u28 28) u155 155),Z2238,(R u121 Z2934 121)⟩,⟨⟨Z769,Z4130,Z769,Z769⟩,Z1592,Z2408,Z3253⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3904,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1898 101),(R u60 Z2649 60)⟩,⟨⟨(R u1 Z398 1),Z3981,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u96 Z1213 96),Z2135,Z2806⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4055,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u96 Z1421 96),(R Z2270 u124 124),(R u121 Z2981 121)⟩,⟨⟨(R u1 Z814 1),Z4148,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1678 1) 37),Z2463,Z3317⟩⟩,⟨⟨⟨Z160,Z3925,Z160,Z160⟩,Z1018,(R u101 Z1938 101),Z2674⟩,⟨⟨Z455,(R Z4000 u22 22),Z455,Z455⟩,(R u57 Z1244 57),Z2166,Z2857⟩,⟨⟨Z598,Z4089,Z598,Z598⟩,(R u96 (R u94 Z1528 94) 96),Z2325,(R u121 Z3039 121)⟩,⟨Z879,Z1752,(R u57 Z2497 57),Z3390⟩⟩,⟨⟨⟨Z288,Z3946,Z288,Z288⟩,(R Z1075 u69 69),Z2024,(R u37 Z2706 37)⟩,⟨⟨Z481,Z4018,Z481,Z481⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2220,(R Z2910 u128 128)⟩,⟨⟨(R u7 Z716 7),Z4108,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1553,Z2367,(R u121 Z3149 121)⟩,⟨Z906,Z1817,(R (R Z2565 u58 58) u178 178),Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,Z950,(R u37 Z1873 37),Z2627⟩,⟨⟨(R u7 Z343 7),Z3968,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1171 71),(R u57 Z2076 57),Z2790⟩,⟨⟨Z526,Z4041,Z526,Z526⟩,Z1368,(R u60 Z2242 60),(R u121 Z2938 121)⟩,⟨⟨(R u96 Z790 96),Z4134,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1605,Z2414,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z997,Z1905,Z2653⟩,⟨⟨(R u65 Z424 65),Z3987,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1221,(R (R Z2143 u58 58) u170 170),Z2830⟩,⟨⟨Z576,Z4059,Z576,Z576⟩,Z1428,Z2276,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u65 Z845 65),Z4153,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 (R u65 Z1704 65) 101),Z2470,Z3322⟩⟩,⟨⟨⟨Z178,Z3930,Z178,Z178⟩,Z1022,Z1957,Z2680⟩,⟨⟨Z459,(R Z4005 u22 22),Z459,Z459⟩,(R u57 Z1251 57),Z2170,(R Z2882 u184 184)⟩,⟨⟨(R Z646 u69 69),Z4094,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u94 Z1534 94),Z2336,(R u57 Z3110 57)⟩,⟨(R Z889 u22 22),Z1758,(R u121 Z2519 121),Z3427⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3950,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u94 Z1120 94),Z2048,(R u101 Z2738 101)⟩,⟨⟨Z487,Z4023,Z487,Z487⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2225,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z736 71),Z4113,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1571,Z2371,Z3166⟩,⟨Z910,(R Z1840 u164 164),Z2574,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,Z1848,Z2589⟩,⟨⟨(R u71 Z319 71),Z3955,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),Z2054,Z2755⟩,⟨⟨Z499,Z4028,Z499,Z499⟩,(R u94 Z1331 94),(R u60 Z2231 60),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z746 71),Z4119,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u96 Z1582 96),Z2380,(R u94 Z3194 94)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3896,(R u1 Z45 1),(R u1 Z45 1)⟩,Z964,(R u37 (R Z1888 u5 5) 37),Z2642⟩,⟨⟨(R u71 Z366 71),Z3973,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,(R u121 Z2102 121),Z2795⟩,⟨⟨Z540,Z4046,Z540,Z540⟩,Z1386,Z2254,(R u121 Z2943 121)⟩,⟨⟨Z797,Z4140,Z797,Z797⟩,(R u96 (R u94 Z1644 94) 96),Z2427,(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3917,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1005,(R u37 Z1911 37),(R u60 Z2661 60)⟩,⟨⟨Z443,Z3992,Z443,Z443⟩,(R u96 Z1226 96),Z2152,Z2841⟩,⟨⟨Z588,Z4079,Z588,Z588⟩,(R Z1444 u124 124),(R u101 Z2310 101),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z854 65),Z4160,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1729,(R Z2484 u128 128),Z3351⟩⟩,⟨⟨⟨Z184,Z3938,Z184,Z184⟩,Z1054,(R u101 (R u71 Z1988 71) 101),Z2692⟩,⟨⟨Z470,(R Z4010 u22 22),Z470,Z470⟩,(R u121 Z1274 121),Z2198,Z2892⟩,⟨⟨(R u94 Z690 94),Z4101,(R u94 Z690 94),(R u94 Z690 94)⟩,(R u96 (R u94 Z1539 94) 96),Z2348,(R u121 Z3132 121)⟩,⟨Z897,Z1773,Z2537,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,Z1864,Z2593⟩,⟨⟨(R u71 Z328 71),Z3960,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1149 7),Z2059,(R Z2776 u22 22)⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,Z1355,(R u60 Z2235 60),(R u121 Z2931 121)⟩,⟨⟨Z754,Z4125,Z754,Z754⟩,(R u96 Z1586 96),Z2388,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3901 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,(R u101 Z1892 101),Z2646⟩,⟨⟨(R u71 Z370 71),Z3978,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1209,Z2117,Z2799⟩,⟨⟨Z555,Z4052,Z555,Z555⟩,Z1391,Z2262,(R u121 Z2978 121)⟩,⟨⟨(R u96 Z803 96),Z4145,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u37 (R u1 Z1666 1) 37),Z2435,(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,Z1015,(R u101 Z1935 101),(R u60 Z2665 60)⟩,⟨⟨Z452,Z3997,Z452,Z452⟩,Z1235,Z2161,Z2853⟩,⟨⟨Z595,Z4086,Z595,Z595⟩,(R u94 Z1475 94),(R u101 Z2317 101),(R u121 Z3036 121)⟩,⟨⟨Z868,Z4167,Z868,Z868⟩,Z1749,Z2488,Z3385⟩⟩,⟨⟨⟨Z188,Z3942,Z188,Z188⟩,(R Z1072 u69 69),Z2011,(R Z2699 u124 124)⟩,⟨⟨Z478,(R Z4015 u22 22),Z478,Z478⟩,(R u121 Z1280 121),Z2217,(R Z2907 u128 128)⟩,⟨⟨Z700,Z4105,Z700,Z700⟩,(R u94 Z1544 94),Z2361,(R u121 Z3142 121)⟩,⟨Z903,Z1799,Z2560,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,Z1868,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z340 7),Z3964,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),(R u57 Z2067 57),Z2784⟩,⟨⟨Z522,Z4038,Z522,Z522⟩,(R (R Z1364 u28 28) u155 155),(R u60 Z2239 60),(R u121 Z2935 121)⟩,⟨⟨Z771,Z4131,Z771,Z771⟩,Z1594,Z2409,Z3255⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3905,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1899 101),Z2650⟩,⟨⟨(R u65 Z415 65),Z3982,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1215,(R (R Z2138 u58 58) u170 170),Z2807⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4056,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1423,(R Z2273 u124 124),(R u121 Z2982 121)⟩,⟨⟨(R u1 Z821 1),Z4149,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u101 (R u65 Z1692 65) 101),Z2465,Z3318⟩⟩,⟨⟨⟨Z161,Z3926,Z161,Z161⟩,Z1019,(R u101 Z1939 101),Z2676⟩,⟨⟨Z456,(R Z4001 u22 22),Z456,Z456⟩,(R u57 Z1245 57),Z2167,Z2858⟩,⟨⟨Z599,Z4090,Z599,Z599⟩,(R u96 (R u94 Z1529 94) 96),Z2329,(R u121 Z3040 121)⟩,⟨Z880,Z1753,(R u57 Z2499 57),Z3412⟩⟩,⟨⟨⟨Z289,Z3947,Z289,Z289⟩,(R u94 Z1107 94),Z2028,(R u37 Z2712 37)⟩,⟨⟨Z482,Z4020,Z482,Z482⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2221,(R Z2911 u128 128)⟩,⟨⟨(R u7 Z722 7),Z4109,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1564,Z2368,(R u121 Z3150 121)⟩,⟨Z907,Z1818,(R (R Z2567 u58 58) u178 178),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,Z952,(R u37 Z1875 37),Z2630⟩,⟨⟨(R u7 Z344 7),Z3969,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1172 71),(R u57 Z2080 57),Z2791⟩,⟨⟨Z529,Z4042,Z529,Z529⟩,Z1378,(R u60 Z2243 60),(R u121 Z2939 121)⟩,⟨⟨Z791,Z4135,Z791,Z791⟩,(R u96 (R u94 Z1633 94) 96),Z2415,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z999,(R u37 Z1906 37),(R u60 Z2655 60)⟩,⟨⟨(R u65 Z427 65),Z3988,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u96 Z1222 96),Z2145,Z2833⟩,⟨⟨Z577,Z4060,Z577,Z577⟩,(R u96 Z1431 96),(R u37 Z2278 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u65 Z847 65),Z4154,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1712,Z2472,Z3323⟩⟩,⟨⟨⟨Z179,Z3932,Z179,Z179⟩,Z1023,(R u37 (R u7 Z1962 7) 37),Z2683⟩,⟨⟨Z460,(R Z4006 u22 22),Z460,Z460⟩,(R u57 Z1253 57),(R Z2191 u171 171),Z2886⟩,⟨⟨(R Z649 u69 69),Z4095,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1535 94),Z2340,(R u57 Z3111 57)⟩,⟨Z891,Z1760,(R u121 Z2523 121),Z3488⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3951,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u94 Z1122 94),Z2049,(R u101 Z2740 101)⟩,⟨⟨Z491,Z4024,Z491,Z491⟩,Z1317,(R u60 Z2226 60),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z739 71),Z4114,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1572,Z2372,(R u64 Z3172 64)⟩,⟨Z911,(R Z1842 u164 164),Z2580,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z1856,Z2590⟩,⟨⟨(R u71 Z320 71),Z3956,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1145 7),Z2055,Z2758⟩,⟨⟨Z500,Z4029,Z500,Z500⟩,Z1338,Z2232,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z748 71),Z4120,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u96 Z1583 96),Z2381,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3897,(R u65 Z63 65),(R u65 Z63 65)⟩,Z966,(R u101 Z1889 101),Z2643⟩,⟨⟨(R u71 Z367 71),Z3974,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1189,(R u121 Z2106 121),Z2796⟩,⟨⟨Z541,Z4048,Z541,Z541⟩,Z1388,Z2256,(R u121 Z2944 121)⟩,⟨⟨(R u96 Z800 96),Z4141,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u96 (R u94 Z1646 94) 96),Z2430,(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3919,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1008,(R u101 Z1932 101),(R u60 Z2662 60)⟩,⟨⟨Z446,Z3993,Z446,Z446⟩,Z1227,Z2154,Z2843⟩,⟨⟨Z590,Z4080,Z590,Z590⟩,(R (R Z1469 u30 30) u157 157),(R u101 Z2311 101),(R u57 Z3013 57)⟩,⟨⟨Z859,Z4161,Z859,Z859⟩,Z1732,(R Z2485 u128 128),Z3352⟩⟩,⟨⟨⟨Z185,Z3939,Z185,Z185⟩,Z1056,(R u101 (R u71 Z1997 71) 101),(R Z2694 u124 124)⟩,⟨⟨Z473,(R Z4011 u22 22),Z473,Z473⟩,(R u121 Z1276 121),Z2201,Z2895⟩,⟨⟨(R u94 Z695 94),Z4102,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u96 (R u94 Z1540 94) 96),Z2356,(R u121 Z3136 121)⟩,⟨Z899,Z1787,Z2541,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,Z1865,Z2594⟩,⟨⟨(R u71 Z330 71),(R Z3961 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1158 71),Z2060,Z2780⟩,⟨⟨Z514,Z4034,Z514,Z514⟩,Z1358,Z2236,(R u121 Z2932 121)⟩,⟨⟨Z758,Z4128,Z758,Z758⟩,(R u96 Z1588 96),Z2389,Z3251⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3902 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,Z973,(R u101 Z1895 101),Z2647⟩,⟨⟨Z386,Z3979,Z386,Z386⟩,(R u96 Z1210 96),Z2124,Z2802⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4053,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1392,Z2264,(R u121 Z2979 121)⟩,⟨⟨(R u96 Z804 96),Z4146,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2457 u176 176),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨Z157,Z3923,Z157,Z157⟩,Z1016,(R u101 Z1936 101),Z2666⟩,⟨⟨Z453,Z3998,Z453,Z453⟩,(R u57 Z1239 57),Z2164,Z2855⟩,⟨⟨Z596,Z4087,Z596,Z596⟩,Z1499,(R u101 Z2320 101),(R u121 Z3037 121)⟩,⟨Z873,Z1750,(R u57 Z2490 57),Z3386⟩⟩,⟨⟨⟨Z189,Z3943,Z189,Z189⟩,(R Z1073 u69 69),Z2022,Z2700⟩,⟨⟨Z479,(R Z4016 u22 22),Z479,Z479⟩,Z1282,Z2218,Z2908⟩,⟨⟨Z705,Z4106,Z705,Z705⟩,(R u94 Z1546 94),Z2362,(R u121 Z3143 121)⟩,⟨Z904,Z1813,(R (R Z2562 u58 58) u178 178),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3821,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,Z1869,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z341 7),Z3966,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),(R u57 Z2070 57),Z2786⟩,⟨⟨Z523,Z4039,Z523,Z523⟩,(R (R Z1365 u28 28) u155 155),(R u60 Z2240 60),(R u121 Z2936 121)⟩,⟨⟨Z776,Z4132,Z776,Z776⟩,Z1597,Z2411,Z3257⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3906,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1901 101),Z2651⟩,⟨⟨(R u65 Z418 65),Z3983,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u96 Z1217 96),(R (R Z2140 u58 58) u170 170),Z2811⟩,⟨⟨Z573,Z4057,Z573,Z573⟩,(R u96 Z1425 96),(R Z2274 u124 124),(R Z2998 u124 124)⟩,⟨⟨(R u65 Z840 65),Z4151,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2466,Z3319⟩⟩,⟨⟨⟨Z162,Z3927,Z162,Z162⟩,Z1020,(R u101 Z1940 101),Z2677⟩,⟨⟨Z457,(R Z4003 u22 22),Z457,Z457⟩,(R u57 Z1248 57),Z2168,Z2859⟩,⟨⟨Z609,Z4091,Z609,Z609⟩,(R u96 (R u94 Z1530 94) 96),Z2330,(R u121 Z3041 121)⟩,⟨Z884,Z1755,(R u57 Z2503 57),Z3424⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3948,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u94 Z1111 94),Z2029,(R u37 Z2716 37)⟩,⟨⟨Z484,Z4021,Z484,Z484⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2222,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z723 7),Z4110,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1565,Z2369,Z3158⟩,⟨Z908,Z1822,Z2570,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,(R u37 Z1876 37),Z2632⟩,⟨⟨(R u71 Z361 71),Z3970,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1174 71),(R u121 Z2093 121),Z2792⟩,⟨⟨Z531,Z4043,Z531,Z531⟩,Z1379,Z2250,(R u121 Z2940 121)⟩,⟨⟨(R u96 Z794 96),Z4136,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u96 (R u94 Z1634 94) 96),Z2418,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1000,(R u37 Z1907 37),(R u60 Z2656 60)⟩,⟨⟨(R u65 Z430 65),Z3989,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u96 Z1223 96),Z2147,Z2834⟩,⟨⟨Z579,Z4061,Z579,Z579⟩,(R u96 Z1432 96),(R Z2299 u173 173),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u65 Z849 65),Z4156,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1724,Z2479,Z3325⟩⟩,⟨⟨⟨Z181,Z3935,Z181,Z181⟩,(R (R Z1046 u5 5) u22 22),(R u37 (R u7 Z1971 7) 37),Z2685⟩,⟨⟨Z462,(R Z4007 u22 22),Z462,Z462⟩,(R u121 Z1265 121),(R Z2193 u171 171),Z2888⟩,⟨⟨(R Z650 u69 69),Z4096,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u94 Z1536 94),Z2341,(R u57 Z3112 57)⟩,⟨Z892,Z1761,(R u121 Z2525 121),Z3496⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3952,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1125,Z2051,(R u101 Z2742 101)⟩,⟨⟨Z493,Z4025,Z493,Z493⟩,(R u94 Z1325 94),Z2227,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z740 71),Z4115,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1577 u32 32),Z2373,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z915,(R Z1843 u164 164),Z2583,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,Z1857,Z2591⟩,⟨⟨(R u71 Z321 71),Z3958,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1146 7),Z2056,Z2764⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,Z1341,(R u60 Z2233 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z749 71),Z4121,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u96 Z1584 96),Z2382,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3898,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,(R u101 Z1890 101),Z2644⟩,⟨⟨(R u71 Z368 71),Z3975,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1201,(R u121 Z2109 121),Z2797⟩,⟨⟨Z545,Z4049,Z545,Z545⟩,Z1389,Z2258,(R u121 Z2945 121)⟩,⟨⟨(R u96 Z801 96),Z4142,(R u96 Z801 96),(R u96 Z801 96)⟩,(R (R u96 Z1657 96) u128 128),Z2432,(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,Z1009,(R u101 Z1933 101),Z2663⟩,⟨⟨Z447,Z3994,Z447,Z447⟩,(R u96 Z1228 96),Z2155,Z2847⟩,⟨⟨Z593,Z4081,Z593,Z593⟩,(R (R Z1470 u30 30) u157 157),(R u101 Z2313 101),(R u57 Z3014 57)⟩,⟨⟨Z864,Z4163,Z864,Z864⟩,Z1734,(R Z2486 u128 128),Z3382⟩⟩,⟨⟨⟨Z186,Z3940,Z186,Z186⟩,Z1067,(R u101 (R u71 Z1999 71) 101),(R Z2697 u124 124)⟩,⟨⟨Z476,(R Z4012 u22 22),Z476,Z476⟩,(R u121 Z1277 121),Z2203,Z2897⟩,⟨⟨(R u94 Z697 94),Z4103,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u96 (R u94 Z1541 94) 96),Z2358,(R u121 Z3137 121)⟩,⟨Z901,Z1788,Z2547,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,Z1866,(R Z2615 u179 179)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3962,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),Z2061,Z2781⟩,⟨⟨Z515,Z4036,Z515,Z515⟩,(R (R Z1362 u28 28) u155 155),(R u60 Z2237 60),(R u121 Z2933 121)⟩,⟨⟨Z759,Z4129,Z759,Z759⟩,(R u96 Z1589 96),Z2406,Z3252⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3903,(R u65 Z68 65),(R u65 Z68 65)⟩,Z982,(R u101 Z1896 101),Z2648⟩,⟨⟨(R u1 Z389 1),(R Z3980 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1212,Z2126,Z2804⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4054,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1393,Z2267,(R u121 Z2980 121)⟩,⟨⟨Z806,Z4147,Z806,Z806⟩,(R u37 (R u1 Z1677 1) 37),Z2462,(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨⟨Z158,Z3924,Z158,Z158⟩,Z1017,(R u101 Z1937 101),(R u60 Z2667 60)⟩,⟨⟨Z454,(R Z3999 u22 22),Z454,Z454⟩,(R u57 Z1242 57),Z2165,Z2856⟩,⟨⟨Z597,Z4088,Z597,Z597⟩,(R u96 (R u94 Z1527 94) 96),(R u101 Z2322 101),(R u121 Z3038 121)⟩,⟨Z878,Z1751,(R u57 Z2493 57),Z3388⟩⟩,⟨⟨⟨Z190,Z3944,Z190,Z190⟩,(R Z1074 u69 69),Z2023,(R u37 Z2703 37)⟩,⟨⟨Z480,Z4017,Z480,Z480⟩,Z1288,Z2219,(R Z2909 u128 128)⟩,⟨⟨(R u7 Z710 7),Z4107,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 Z1551 94),Z2366,(R u121 Z3144 121)⟩,⟨Z905,Z1814,(R (R Z2563 u58 58) u178 178),Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z948,Z1870,(R Z2620 u179 179)⟩,⟨⟨(R u7 Z342 7),Z3967,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1169 71),(R u57 Z2074 57),Z2788⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,(R (R Z1366 u28 28) u155 155),Z2241,(R u121 Z2937 121)⟩,⟨⟨Z785,Z4133,Z785,Z785⟩,Z1598,Z2412,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3907,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u60 Z2652 60)⟩,⟨⟨(R u65 Z422 65),Z3986,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u96 Z1219 96),(R (R Z2141 u58 58) u170 170),Z2813⟩,⟨⟨Z574,Z4058,Z574,Z574⟩,(R u96 Z1426 96),(R Z2275 u124 124),Z2999⟩,⟨⟨(R u65 Z843 65),Z4152,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 (R u65 Z1703 65) 101),Z2468,Z3321⟩⟩,⟨⟨⟨Z164,Z3928,Z164,Z164⟩,Z1021,(R u101 Z1941 101),Z2679⟩,⟨⟨Z458,(R Z4004 u22 22),Z458,Z458⟩,(R u57 Z1250 57),Z2169,Z2862⟩,⟨⟨Z629,Z4092,Z629,Z629⟩,(R u94 Z1533 94),Z2335,Z3105⟩,⟨(R Z887 u22 22),Z1757,(R u121 Z2516 121),Z3425⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3949,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u94 Z1119 94),Z2035,(R u101 Z2729 101)⟩,⟨⟨Z486,Z4022,Z486,Z486⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2223,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z733 71),Z4112,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1566,Z2370,(R u64 Z3160 64)⟩,⟨Z909,(R Z1839 u164 164),Z2573,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z958,(R u37 Z1879 37),Z2637⟩,⟨⟨(R u71 Z364 71),Z3971,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),(R u121 Z2096 121),Z2793⟩,⟨⟨Z535,Z4044,Z535,Z535⟩,Z1384,Z2251,(R u121 Z2941 121)⟩,⟨⟨Z795,Z4138,Z795,Z795⟩,(R u96 (R u94 Z1635 94) 96),Z2420,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1002,(R u37 Z1908 37),Z2657⟩,⟨⟨Z436,Z3990,Z436,Z436⟩,Z1224,Z2148,Z2837⟩,⟨⟨Z581,Z4063,Z581,Z581⟩,Z1434,(R u101 Z2304 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u65 Z851 65),Z4157,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1726,(R Z2482 u128 128),Z3327⟩⟩,⟨⟨⟨Z182,Z3936,Z182,Z182⟩,Z1050,(R u37 (R u7 Z1973 7) 37),Z2686⟩,⟨⟨Z467,(R Z4008 u22 22),Z467,Z467⟩,(R u121 Z1270 121),(R Z2194 u171 171),Z2889⟩,⟨⟨(R Z651 u69 69),Z4099,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u96 (R u94 Z1537 94) 96),Z2342,(R u57 Z3118 57)⟩,⟨Z894,Z1763,(R u121 Z2529 121),Z3500⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3953,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1135 7),Z2052,Z2748⟩,⟨⟨Z496,Z4026,Z496,Z496⟩,(R u94 Z1326 94),Z2228,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z742 71),Z4116,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u96 Z1580 96),Z2374,Z3192⟩,⟨Z917,(R Z1844 u164 164),Z2586,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2435310 ok2435310)
