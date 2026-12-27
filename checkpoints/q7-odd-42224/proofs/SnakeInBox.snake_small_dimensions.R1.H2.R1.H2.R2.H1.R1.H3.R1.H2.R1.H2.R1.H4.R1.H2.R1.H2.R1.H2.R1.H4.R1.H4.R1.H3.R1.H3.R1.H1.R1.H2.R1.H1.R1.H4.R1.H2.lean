import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2292555 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819267) (lf 155653) (lf 155653)) (lf 8486322024707362447494) (lf 62128917192721) (lf 8523800631)) (node (lf 1433745) (lf 106114751783085) (lf 14967070875) (lf 3178785)) (node (lf 88520954929289) (lf 69823350956079) (lf 6913040483) (lf 819207)) (node (lf 53328528793625) (lf 3837319128084159971396) (lf 68727060930661) (lf 12886310976))) (node (node (node (lf 9463472261) (lf 126457259802696) (lf 9463472261) (lf 9463472261)) (lf 1400875) (lf 51133264076869) (lf 68727664902204)) (node (lf 11879456905) (lf 3959873587) (lf 51132995575837) (lf 3195205)) (node (lf 10404368998033204142098) (lf 105015911309487) (lf 4353900032388126785574) (lf 10201096216)) (node (lf 123705863938201) (lf 8560262142083443753096) (lf 69826438324327) (lf 12214362166))) (node (node (node (lf 1368199) (lf 1015887) (lf 1368199) (lf 1368199)) (lf 130303739125901) (lf 999917878962077846) (lf 140754603065534)) (node (lf 46730922074117) (lf 104465886920854) (lf 105785658228184424664121374) (lf 3318163)) (node (lf 51129237069845) (lf 141300197744801) (lf 62129454243913) (lf 102265050841116)) (node (lf 11476983971) (lf 5436448837) (lf 508967238012370992) (lf 13893058618))) (node (node (node (lf 7379454313395251101828) (lf 139652339056726) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449600047) (lf 48933972287513) (lf 3260675)) (node (lf 84022336846697872777953286) (lf 4501284810151336230954) (lf 123710025212113) (lf 12214255623)) (node (lf 4228128799) (lf 55531042021381) (lf 132506789159081) (lf 102265856147496)) (node (lf 56627600613411) (lf 8707854109071898083468) (lf 1007735) (lf 123158187999296)))) (node (node (node (node (lf 1335429) (lf 16107044931) (lf 1335429) (lf 1335429)) (lf 3288670245) (lf 132506252353737) (lf 8523849851)) (node (lf 1695903) (lf 132504104607919) (lf 68725987057755) (lf 3309861)) (node (lf 119307280490633) (lf 69823216672815) (lf 6913024035) (lf 16107044871)) (node (lf 53330676293661) (lf 114912455614601) (lf 13429734148749317144652) (lf 1409103))) (node (node (node (lf 10000375941) (lf 688207) (lf 10000375941) (lf 10000375941)) (lf 102815948431523) (lf 396363501956268052) (lf 2089087)) (node (lf 7674638256168252833928) (lf 1351829) (lf 123709890863261) (lf 3342663)) (node (lf 102814874558611) (lf 140200551866527) (lf 130857454854342) (lf 13892780056)) (node (lf 106113677861009) (lf 876623) (lf 140203907735787) (lf 13893025846))) (node (node (node (lf 40134926016521) (lf 14362001492) (lf 40134926016521) (lf 40134926016521)) (lf 792728653582860428) (lf 1777753) (lf 141304358904033)) (node (lf 10268876947) (lf 532535) (lf 123710025162911) (lf 3309935)) (node (lf 88521223397525) (lf 1153027620231053472) (lf 7584161893) (lf 109961632350236)) (node (lf 55528088969221) (lf 7315497029) (lf 132507192107217) (lf 12483067962))) (node (node (node (lf 112711552868493) (lf 15033401440) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 5973286937) (lf 3350935)) (node (lf 118208171548823) (lf 12752216234) (lf 123709890961617) (lf 12886007872)) (node (lf 10805829783) (lf 112163408068740) (lf 1925227) (lf 109962437656616)) (node (lf 88859811120685952352403462) (lf 778319) (lf 1007699) (lf 12885917760)))) (node (node (node (node (lf 1335443) (lf 17046683715) (lf 1335443) (lf 1335443)) (lf 97318121824393) (lf 8265082710607389065360) (lf 8523833451)) (node (lf 5435957257) (lf 106114751766673) (lf 68725718605853) (lf 3178801)) (node (lf 972865490711134356) (lf 106115691405487) (lf 59930162274341) (lf 17046683655)) (node (lf 88521357631641) (lf 128107668971721) (lf 131957302051020) (lf 15033794656))) (node (node (node (lf 13221666949) (lf 15033172047) (lf 13221666949) (lf 13221666949)) (lf 1053937981860438178) (lf 4353854988144777773126) (lf 572024230804963390)) (node (lf 10134659219) (lf 4228309015) (lf 53332690034775) (lf 3260747)) (node (lf 120409073901723) (lf 9371810785588483047582) (lf 1071984270166769830) (lf 10201366552)) (node (lf 8264866511433774596240) (lf 1794253) (lf 9372026984762366017742) (lf 12214632502))) (node (node (node (lf 110511187370117) (lf 16107044948) (lf 110511187370117) (lf 110511187370117)) (lf 1062944631225090188) (lf 48934106603545) (lf 141304291786976)) (node (lf 10268876933) (lf 4362412057) (lf 9371954918371161129118) (lf 10200743943)) (node (lf 121506572230805) (lf 581699) (lf 7047258153) (lf 123155772080156)) (node (lf 11611185315) (lf 15906513101) (lf 141303419314385) (lf 139650460008506))) (node (node (node (lf 918828891648401540) (lf 1015908) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 123709622395033) (lf 3260687)) (node (lf 118209782210711) (lf 35738222026781) (lf 141302345474209) (lf 1105999)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 16040960235) (lf 123156577386536)) (node (lf 100617059377319) (lf 1827023) (lf 679987) (lf 1695811)))) (node (node (node (node (lf 1089541) (lf 13422461000) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 6107619411) (lf 68727732019261)) (node (lf 9731940489) (lf 132504104607913) (lf 68725987057741) (lf 3326269)) (node (lf 1269787) (lf 106115691372703) (lf 486445941139210276) (lf 11543969816)) (node (lf 123705863954585) (lf 7969930299079227113608) (lf 69826572574827) (lf 1409148))) (node (node (node (lf 319495) (lf 15435874383) (lf 319495) (lf 319495)) (lf 97318390292621) (lf 122610110881991) (lf 141304358887615)) (node (lf 1220629) (lf 104465886920854) (lf 69825498701855) (lf 3211601)) (node (lf 981886983952621714) (lf 35738356260897) (lf 7047274597) (lf 139648178307096)) (node (lf 2886000675) (lf 1794243) (lf 1974385) (lf 139650191573046))) (node (node (node (lf 110512261177481) (lf 14362116182) (lf 110512261177481) (lf 110512261177481)) (lf 4228243499) (lf 53332287332425) (lf 3187075)) (node (lf 47830433718291) (lf 1531963) (lf 436900847076180000) (lf 11274616839)) (node (lf 990879889489084564) (lf 1630403) (lf 7047028777) (lf 10469998620)) (node (lf 11611185285) (lf 13758931085) (lf 8892402629997261095088) (lf 12885549120))) (node (node (node (lf 647199) (lf 139653412798566) (lf 647199) (lf 647199)) (lf 1450033) (lf 6376104027) (lf 3277077)) (node (lf 3246771085906328846344) (lf 1423172670715281436) (lf 9445746397716005191840) (lf 14362001415)) (node (lf 14966841503) (lf 8486430125394151096454) (lf 1941613) (lf 11275305000)) (node (lf 127005875298467) (lf 62128917192781) (lf 974935) (lf 1597524))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597540) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 101553901283135817486237712) (lf 7986798679)) (node (lf 1695889) (lf 132503030849709) (lf 122060556427418) (lf 3326241)) (node (lf 119307817394327) (lf 69823216705591) (lf 7181475939) (lf 1106020)) (node (lf 53330676293663) (lf 3837319124235667931144) (lf 62129722662989) (lf 1409091))) (node (node (node (lf 10000343173) (lf 131954818023496) (lf 10000343173) (lf 10000343173)) (lf 1342130966160039970) (lf 51132995510293) (lf 68727664771132)) (node (lf 11879587985) (lf 3691405331) (lf 68725718556701) (lf 3227973)) (node (lf 87421711769747) (lf 105015911309471) (lf 4353927054535982366758) (lf 13087473688)) (node (lf 106113677893777) (lf 647245) (lf 69826438291503) (lf 13087719478))) (node (node (node (lf 1630343) (lf 1695868) (lf 1630343) (lf 1630343)) (lf 97318390243469) (lf 122060287959190) (lf 140754602934462)) (node (lf 46731190509573) (lf 104465886920854) (lf 123710025195735) (lf 3178861)) (node (lf 51131384569883) (lf 106115624206496) (lf 62129454243881) (lf 105563585773596)) (node (lf 93469629776035) (lf 6241787981) (lf 508966138500743216) (lf 12482936890))) (node (node (node (lf 86321394720901) (lf 15033204832) (lf 86321394720901) (lf 86321394720901)) (lf 11879702699) (lf 5973385241) (lf 3285391)) (node (lf 100615582834835) (lf 4501284810151336165402) (lf 141302345490653) (lf 12214919222)) (node (lf 6375612447) (lf 97926090784102505085681668) (lf 131957033582792) (lf 105564391079976)) (node (lf 56628540153895) (lf 1695823) (lf 974947) (lf 12885721152)))) (node (node (node (node (lf 1597573) (lf 16107724912) (lf 1597573) (lf 1597573)) (lf 3837138962656239321096) (lf 123709085524113) (lf 8389615723)) (node (lf 1695919) (lf 106114751766697) (lf 53332555816989) (lf 3227943)) (node (lf 119307817394313) (lf 69823216672799) (lf 59930162520133) (lf 16107233392)) (node (lf 53328528744465) (lf 128107668906183) (lf 13429788193594314408012) (lf 1695916))) (node (node (node (lf 11074117765) (lf 1695828) (lf 11074117765) (lf 11074117765)) (lf 129204227498147) (lf 414377900465750036) (lf 69826438225983)) (node (lf 1204243) (lf 1343636) (lf 123160135155916) (lf 3162443)) (node (lf 120407060603027) (lf 140200551833775) (lf 130857454854310) (lf 10201235480)) (node (lf 123705863905425) (lf 12175328519692063703106) (lf 140203907735783) (lf 12214501430))) (node (node (node (lf 84122371432581) (lf 15033172052) (lf 84122371432581) (lf 84122371432581)) (lf 1062946280693907620) (lf 53332287348821) (lf 141304358904001)) (node (lf 10537312403) (lf 3691323417) (lf 140202833862815) (lf 3252619)) (node (lf 88521223397517) (lf 1153027620231053472) (lf 62129454227529) (lf 13892812828)) (node (lf 1315073083908046852) (lf 7315628109) (lf 132507192107185) (lf 126456320278586))) (node (node (node (lf 95118293049477) (lf 139653010145376) (lf 95118293049477) (lf 95118293049477)) (lf 11745452199) (lf 123709622509769) (lf 3162383)) (node (lf 118209782161559) (lf 12752216218) (lf 141302345474265) (lf 13422362631)) (node (lf 12819112095) (lf 1630279) (lf 7449976939) (lf 13892911144)) (node (lf 96218610196643) (lf 909391) (lf 1007667) (lf 139650862661696)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 128104447402121) (lf 5839167571) (lf 8523833435)) (node (lf 3288604689) (lf 132504104607917) (lf 53332555767885) (lf 3244349)) (node (lf 972861642219094152) (lf 106115691405471) (lf 486445941139456068) (lf 17046757502)) (node (lf 106113677910173) (lf 128107132035209) (lf 130307833036972) (lf 1409124))) (node (node (node (lf 13221798021) (lf 15034081376) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430763) (lf 4353854988144777773078) (lf 572024230268092478)) (node (lf 10403094675) (lf 34638307680295) (lf 69825498701915) (lf 3293515)) (node (lf 120409073868947) (lf 9371806279240076607646) (lf 130857387475110) (lf 126454038577176)) (node (lf 8265006124671624773776) (lf 1925325) (lf 8855513644349823500462) (lf 126456051843126))) (node (node (node (lf 110512261111941) (lf 1015892) (lf 110512261111941) (lf 110512261111941)) (lf 1062946280693858444) (lf 53332287348809) (lf 141304291786944)) (node (lf 10537312389) (lf 532521) (lf 9371950412022486253726) (lf 10201653272)) (node (lf 88521223348365) (lf 680003) (lf 57731139051561) (lf 10469802012)) (node (lf 11611218085) (lf 14027432077) (lf 141303419314353) (lf 12885450816))) (node (node (node (lf 918828892453707908) (lf 17046683748) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 123159866687688) (lf 3293455)) (node (lf 7895918115861830975622) (lf 68723839311931) (lf 141302345441489) (lf 1695879)) (node (lf 14966579355) (lf 98531217821735768159698950) (lf 15906726059) (lf 11275108392)) (node (lf 127005338443943) (lf 1958095) (lf 549504032302579762) (lf 1597519)))) (node (node (node (node (lf 2483200005) (lf 117661166649416) (lf 2483200005) (lf 2483200005)) (lf 1044928033423917192) (lf 5839151123) (lf 68727731888189)) (node (lf 10805715085) (lf 132503030800529) (lf 53332555702301) (lf 3277119)) (node (lf 50031738724379) (lf 140200686117047) (lf 1892455) (lf 100065759117336)) (node (lf 123708011454623) (lf 8560226109437932765320) (lf 69826572574823) (lf 17047060606))) (node (node (node (lf 581639) (lf 15436734566) (lf 581639) (lf 581639)) (lf 130304007577771) (lf 122610110881943) (lf 141304358756543)) (node (lf 46730922074131) (lf 12752183462) (lf 69825364451415) (lf 3342673)) (node (lf 1286173) (lf 4362592305) (lf 57731273498697) (lf 92369446043676)) (node (lf 3615787041520735256611) (lf 1925315) (lf 62129856946257) (lf 105565599039546))) (node (node (node (lf 110512261243017) (lf 126458199326806) (lf 110512261243017) (lf 110512261243017)) (lf 7449468971) (lf 6510288981) (lf 3195139)) (node (lf 47832447000599) (lf 34638710399027) (lf 436900846807679008) (lf 11275395112)) (node (lf 990879889489084556) (lf 1613893) (lf 132506789404873) (lf 139648446742556)) (node (lf 774711505958748292) (lf 15906611405) (lf 9445818464107209818288) (lf 13893107776))) (node (node (node (lf 647215) (lf 16107143280) (lf 647215) (lf 647215)) (lf 62125695639569) (lf 4501428942933745877018) (lf 3211543)) (node (lf 88520954929301) (lf 1564735) (lf 9445746397716005126304) (lf 14362402902)) (node (lf 8191210140627843104918) (lf 8486466157489704943750) (lf 62129722712165) (lf 139649252048936)) (node (lf 127005875364007) (lf 62128917192777) (lf 974903) (lf 14362001475))))) (node (node (node (node (node (lf 1106053) (lf 15435874371) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 123709085556937) (lf 7986798647)) (node (lf 1302663) (lf 106114751783081) (lf 1810525) (lf 3178789)) (node (lf 119307280507017) (lf 69823216705583) (lf 6778806307) (lf 15435874311)) (node (lf 53328528777241) (lf 3837319128084159971336) (lf 68727060930637) (lf 1597612))) (node (node (node (lf 11074084997) (lf 13422788680) (lf 11074084997) (lf 11074084997)) (lf 96218878664867) (lf 414379549934633028) (lf 563017030879117372)) (node (lf 14027071633) (lf 3959840803) (lf 68725718491165) (lf 3211591)) (node (lf 102815008792731) (lf 140200551866551) (lf 4353927053985891008550) (lf 109961363914776)) (node (lf 123705863938193) (lf 745549) (lf 110621361578709332567638062) (lf 109963377180726))) (node (node (node (lf 1122313) (lf 17046683727) (lf 1122313) (lf 1122313)) (lf 130304007577765) (lf 118761685827734) (lf 1153061708313116862)) (node (lf 10182728842672787832836) (lf 4362526761) (lf 140202833862875) (lf 3309933)) (node (lf 33537319477269) (lf 140750441922736) (lf 7047274569) (lf 10469531676)) (node (lf 1351717) (lf 7315529805) (lf 132507192107241) (lf 117660227125306))) (node (node (node (lf 95117487743109) (lf 126458870415456) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 6510288969) (lf 3293443)) (node (lf 118207768879251) (lf 4501284809600976371738) (lf 123710025212065) (lf 12483354682)) (node (lf 6375596055) (lf 97926681079912863791333380) (lf 131957033582760) (lf 11274838056)) (node (lf 56628540137507) (lf 663631) (lf 974931) (lf 126456722931776)))) (node (node (node (node (lf 1204359) (lf 1015875) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 132505178546321) (lf 8389615707)) (node (lf 927837191354318982) (lf 97318390276241) (lf 68725718605909) (lf 3326247)) (node (lf 720660063086346376) (lf 96111964126363120197550110) (lf 55531981545509) (lf 1015815)) (node (lf 53330676293649) (lf 119310502125705) (lf 132507057873069) (lf 1409108))) (node (node (node (lf 13221601413) (lf 14362001487) (lf 13221601413) (lf 13221601413)) (lf 129205167038635) (lf 414379549934518292) (lf 572024230805094494)) (node (lf 1543675923) (lf 1499191) (lf 121510666272924) (lf 3195211)) (node (lf 120409073885339) (lf 140200551833759) (lf 1071984270166769830) (lf 117657945423896)) (node (lf 123708011454617) (lf 1695949) (lf 132507192058031) (lf 117659958689846))) (node (node (node (lf 92918464454789) (lf 819284) (lf 92918464454789) (lf 92918464454789)) (lf 8707655931444491223180) (lf 48934106603593) (lf 141304358772929)) (node (lf 86321931657349) (lf 450601) (lf 122610245099679) (lf 3187075)) (node (lf 121506840682651) (lf 140750441808032) (lf 62129454227497) (lf 10469670940)) (node (lf 95119098552483) (lf 14027432133) (lf 141303419363505) (lf 131953878499386))) (node (node (node (lf 112711552966797) (lf 15435874404) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 123709622509721) (lf 3211535)) (node (lf 100615985488019) (lf 104466155389082) (lf 123709890961569) (lf 13422878792)) (node (lf 14966595743) (lf 56630687899719) (lf 7449960547) (lf 11274977320)) (node (lf 100616656707747) (lf 1712335) (lf 811091) (lf 13422362691)))) (node (node (node (node (lf 1597603) (lf 13422420040) (lf 1597603) (lf 1597603)) (lf 97318121808009) (lf 6107603027) (lf 8523833403)) (node (lf 5436088337) (lf 132503030833297) (lf 68725987057749) (lf 3277117)) (node (lf 972865490711134344) (lf 140200686117051) (lf 486445941139456036) (lf 85772107743256)) (node (lf 123705863954589) (lf 128107668906121) (lf 1957999) (lf 15436447846))) (node (node (node (lf 7231862348606289805445) (lf 819279) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064422562) (lf 4353827965996922093590) (lf 572022031244836926)) (node (lf 10403111059) (lf 4353710854812276670486) (lf 69825498701911) (lf 3342667)) (node (lf 981871590655615122) (lf 1581121) (lf 1908841) (lf 131951596797976)) (node (lf 1335331) (lf 1794255) (lf 9372026984762365821102) (lf 131953610063926))) (node (node (node (lf 92919001391241) (lf 17046683732) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 6510288983) (lf 141304291655872)) (node (lf 702645114753925252) (lf 532505) (lf 1843297) (lf 10469212167)) (node (lf 121506572181645) (lf 811075) (lf 7584161865) (lf 126454307012636)) (node (lf 95119098552453) (lf 14832738501) (lf 9445818464107210014928) (lf 13087801408))) (node (node (node (lf 647185) (lf 131956831289446) (lf 647185) (lf 647185)) (lf 16040583343) (lf 123159866572952) (lf 3326223)) (node (lf 7896026205551422750854) (lf 68723570860061) (lf 9445746397716005191888) (lf 688135)) (node (lf 12819095703) (lf 127008023060679) (lf 16040943787) (lf 126455112319016)) (node (lf 127005875314855) (lf 1712209) (lf 1040503) (lf 1695939)))) (node (node (node (node (lf 4630683653) (lf 123158724870216) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957384) (lf 51132995625029) (lf 68726792364093)) (node (lf 14026940557) (lf 132504104607889) (lf 68725987057693) (lf 3350935)) (node (lf 32437673615379) (lf 140200686117039) (lf 4353927054535982596166) (lf 102264782405656)) (node (lf 88521223381137) (lf 8560262138234951729288) (lf 62129856897071) (lf 102266795671606))) (node (node (node (lf 1122439) (lf 16107044943) (lf 1122439) (lf 1122439)) (lf 95119232770189) (lf 122609976533143) (lf 140203773386943)) (node (lf 46731190509587) (lf 12752183446) (lf 69825364418591) (lf 3211615)) (node (lf 18143888236565) (lf 292768064666468384) (lf 57731273498665) (lf 11544002588)) (node (lf 11208532131) (lf 1925339) (lf 508967238281003088) (lf 13087752250))) (node (node (node (lf 6198790635083801870468) (lf 131955757547606) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243495) (lf 53332287332377) (lf 3227907)) (node (lf 47832446984211) (lf 34638710399019) (lf 436899747296051232) (lf 1409031)) (node (lf 990878240020267148) (lf 55531042054213) (lf 132506789404841) (lf 11544100904)) (node (lf 1368103) (lf 14832738445) (lf 9445818464106941382832) (lf 12885590080))) (node (node (node (lf 9961593105864873607174) (lf 139654083887216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215908654132681310224) (lf 14967087323) (lf 3195163)) (node (lf 84122774184073) (lf 69823350956091) (lf 9445746397715736690848) (lf 15033171975)) (node (lf 1318945) (lf 1646665) (lf 68727060930667) (lf 12215222326)) (node (lf 6715398561535624495238) (lf 53331750363153) (lf 8523800679) (lf 14362894422))))) (node (node (node (node (node (lf 1204357) (lf 15436636262) (lf 1204357) (lf 1204357)) (lf 3288670247) (lf 132505178579089) (lf 7986667575)) (node (lf 1433759) (lf 132503030849705) (lf 53332555817045) (lf 3227941)) (node (lf 88520954912905) (lf 69823216705567) (lf 7181492323) (lf 15436144742)) (node (lf 53328528777233) (lf 3837319128084159954952) (lf 68726792429645) (lf 13423181896))) (node (node (node (lf 13221568645) (lf 139651399532616) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 414379549934632980) (lf 68726725247036)) (node (lf 14027202705) (lf 3959840787) (lf 123709890977949) (lf 3227975)) (node (lf 120407194837147) (lf 140200551866543) (lf 131407143297191) (lf 10201194520)) (node (lf 123708011454621) (lf 745551) (lf 132507192090855) (lf 12214460470))) (node (node (node (lf 40133852274697) (lf 17047347326) (lf 40133852274697) (lf 40133852274697)) (lf 130303739076749) (lf 122060220711062) (lf 140203706269886)) (node (lf 86321931657363) (lf 4362526745) (lf 140202833862871) (lf 3285391)) (node (lf 51131384602653) (lf 140750441922720) (lf 7047274537) (lf 13087506460)) (node (lf 55528088969251) (lf 6241755205) (lf 141303419363565) (lf 123157785346106))) (node (node (node (lf 95118293082253) (lf 131956428636256) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 6510288921) (lf 3326211)) (node (lf 100615985504407) (lf 105015911211163) (lf 123710025113761) (lf 12885426183)) (node (lf 10805829787) (lf 112163609419970) (lf 131957033337000) (lf 13087604776)) (node (lf 88858040197222780681601030) (lf 647239) (lf 1007715) (lf 131954281152576)))) (node (node (node (node (lf 1335431) (lf 1597564) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 132506252353681) (lf 8389615675)) (node (lf 1187857) (lf 132503030833321) (lf 51133398294557) (lf 3326251)) (node (lf 7969714099905612644488) (lf 106115691405495) (lf 59930430971973) (lf 1106044)) (node (lf 87045020344130017658339344) (lf 128106595147913) (lf 132507057627309) (lf 14362706006))) (node (node (node (lf 11074183301) (lf 14362992726) (lf 11074183301) (lf 11074183301)) (lf 102816082649251) (lf 1761367) (lf 572024230805094462)) (node (lf 1812111379) (lf 4228309043) (lf 1826911) (lf 3244363)) (node (lf 102815008776339) (lf 9371810785588751483038) (lf 127558852591782) (lf 123155503644696)) (node (lf 123708011454609) (lf 1679555) (lf 140203907735727) (lf 123157516910646))) (node (node (node (lf 92919001325701) (lf 15435874388) (lf 92919001325701) (lf 92919001325701)) (lf 1062946280693907596) (lf 5973401685) (lf 141303419248833)) (node (lf 10537345173) (lf 450585) (lf 140202699612319) (lf 3219847)) (node (lf 86322065875085) (lf 565315) (lf 7047258185) (lf 117658213859356)) (node (lf 11342749859) (lf 14832771277) (lf 141303419347177) (lf 12483264570))) (node (node (node (lf 918820095555379332) (lf 16107044964) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 119311441666201) (lf 3244303)) (node (lf 118209782145171) (lf 12550750362) (lf 123709890896033) (lf 1695751)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 4501501009324950700074) (lf 117659019165736)) (node (lf 127004935774371) (lf 1695943) (lf 811059) (lf 13423370312)))) (node (node (node (node (lf 873787397950718084) (lf 13893173320) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 5704933395) (lf 8255135803)) (node (lf 5436219409) (lf 106114751733905) (lf 53332555767837) (lf 3309885)) (node (lf 972865490711117960) (lf 106115691372719) (lf 468429893160960036) (lf 92369177608216)) (node (lf 106113677910169) (lf 8560262142083443769540) (lf 62129856929895) (lf 16107536496))) (node (node (node (lf 188423) (lf 1695844) (lf 188423) (lf 188423)) (lf 97318390292645) (lf 4353854988144777674774) (lf 141304358887647)) (node (lf 84672462880915) (lf 105015642742935) (lf 53332690001951) (lf 3178833)) (node (lf 981886983952629915) (lf 4362592317) (lf 62129454243941) (lf 10201563160)) (node (lf 2885984291) (lf 1925327) (lf 9372022478413690945710) (lf 12214829110))) (node (node (node (lf 110511187435657) (lf 123159664394326) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 5973401673) (lf 141303352131776)) (node (lf 1237015) (lf 335897) (lf 436900847076180048) (lf 10470088732)) (node (lf 720662262378037388) (lf 1614019) (lf 7584161833) (lf 131951865233436)) (node (lf 11342749829) (lf 15906480325) (lf 9445818464107210014896) (lf 109964048269376))) (node (node (node (lf 253959) (lf 15436054630) (lf 253959) (lf 253959)) (lf 8781505959783715651750) (lf 1794139) (lf 3195157)) (node (lf 1253401) (lf 68723839311901) (lf 8302034753247350751392) (lf 1106004)) (node (lf 14966579351) (lf 7896134315035445444742) (lf 130857723322538) (lf 131952670539816)) (node (lf 100617059360931) (lf 53331750395977) (lf 974951) (lf 688195)))) (node (node (node (node (lf 4630814725) (lf 13422592072) (lf 4630814725) (lf 4630814725)) (lf 1044931881915941000) (lf 46734814781461) (lf 68727664902236)) (node (lf 10805715081) (lf 8855234388183685070992) (lf 68725718556749) (lf 3178821)) (node (lf 10404224882845128286226) (lf 140200686117023) (lf 4353927054535982596134) (lf 105563317338136)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 69826572574767) (lf 105565330604086))) (node (node (node (lf 1237127) (lf 16107823216) (lf 1237127) (lf 1237127)) (lf 130303739125925) (lf 122060287959238) (lf 140754603065566)) (node (lf 46731190542357) (lf 12282282134) (lf 105784551419033653416149022) (lf 3277151)) (node (lf 33537319477275) (lf 141300197744817) (lf 7584161895) (lf 100066027552796)) (node (lf 11476967587) (lf 1053962173398220994) (lf 508967238281003056) (lf 109963645616186))) (node (node (node (lf 7379382255801213173892) (lf 14362312790) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468967) (lf 5973385289) (lf 3252619)) (node (lf 47832447049751) (lf 2287666513556575436826) (lf 123710025212121) (lf 1409159)) (node (lf 990879889489035404) (lf 55531042086981) (lf 128108608430249) (lf 100066832859176)) (node (lf 30239321546787) (lf 15906480269) (lf 9445818463007429755056) (lf 117660629778496))) (node (node (node (lf 1302673) (lf 17046683772) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 14832853147) (lf 3277083)) (node (lf 119307280507029) (lf 69823350956087) (lf 9445746396616225063072) (lf 15033491552)) (node (lf 53328528793629) (lf 44535120453701) (lf 68726792478821) (lf 12483657786)) (node (lf 8486285992611741450374) (lf 62127843385361) (lf 8523800663) (lf 15033983072))))))
set_option maxRecDepth 524288 in
private def p2292555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28e6257863080e701544eb811707ba00a40394a37889e118c3964a3581e20af2519c3db07ba093a220c0eb088128c64a68110945f016c08b4a2d845a0ba2515c6090c3d28a63288346944f160430f4a25814200d250eca1d1401288e09a82ea944312f425d88bc943f27dc2124a1d862a24d409282ea9437117c22d881c8d0301f40c7866b0d9a1a0250cc08100fe0cca50bc1e30b36148a50ac5ed084d284e1d683b50959284606b81108ce319c403e4a0f8af2094a357c5f50d5d283622d84630e5d282e22d844f10ad282623f82ea940f1f1c3e884b50f89229e20688a6940b193c1a649ed8b1e176a4f0c9e113d9280e0ea821e86d30d5c1b44a01862a0d224ffc13b095927f62d4858d0bb527ee209844f084927e62f4861e93ef17b420f851693eb039422149f381d6110a483c2bd0576039c48349f181c604324f7c1f1057527b62ee85df07b615c41df49eb85f627a62ca862e93cf05d4046495b8bea256a4f2c3d5079e0e5a469c347069a05d446949e386320c5c04649e186ae0d641cb49df852e234a4eec32b065a02324edc40b09f92766075811493af015405449d587e60fb42ee49d38c4627462f48424939f104c21a49cd8c12188a4e5c575046127260e682290491271e11481c2938b07cc2d6852a93870a6c4e0c059043926fe3048630937b019c4de49279246249c4dec19d02bd1a8e36586a2937326e43f149bb80b608724dcc7e70b021f843ee84550a92104c24a861f1332179c4dbc0b90a2a26d60e282aa936716ac29449ad85160d124d4c09f0046041c02f446982d605a423487eb059226b24d2c2d50e7111a604389a9104e11a40cb89a49363183c4d7c49d0c4511a6389884708d2119439c88af10d51ad635a83aa935305ac0b489a9135b0af43dc49ab8ef60b4c3f549a9859e0b3439c805b0ef50e161fe838491b30afc15e827111b126964d289a9004a0aaa1c6c443071a111a4d4c713013e01744d289a792ea0aaa4d2c09f02fa011439c8713108e02e401180f900ba0b3c16a80d70f721fac46e808d02d60af24d1c41313312686307861e92f715e44bd499f882611344cec35d0851266e02d839c9333125421349978bd2109a4b7c35d12dd26560f08520932707b445d499186da1482348c2910502023213ec27d0d2201f2336c66d00f9263e280851c931b05cc09c498b81d6044a4c4c2d30ef5261e0fa82ba930b09c41994983892e109a4c0c413084d25fe05c842692fb0b5c3bd497b84a61e6a4bcc0d705f60af24bbc3fb09b925d60e9879a92e703bc15f46af8bf61ee2355c6af0755162e1d5858b0d5525c6209842492df1404289496d81d611124b5c35d0a9614624a6c0b5129925a624b896492cf145c2f6842892cb11644b0496386ba23324b0c35d0859257e17d82ba92bb067c0af495b8bee21e24acc0eb0579255e17d827906850406080821692ab15842ef46b183da0aea331c3ab0cc61ac24a9c1dd0a4125460368252929f09ac0e08234929b05bc09c494b8bce1452457c199115d252607582be928f17fc3048914928b14544a1c5e70c411a6e18782ea8ce319c4363869a92831604310493f82da24f6051808c927703a4221493982f2023249bc0e701190a1e143808c926b0a74144808c9267028c134808c8cb3196435583aa9263166c25a85e0925f140428a492d86f6157c1bb492b8c1218822b6c56b0ada144a494c1730902134231ac413086518ce1c180910701178631a85e10c65249e0338922924b067c0d087e0924724740468921824a0c8c175491d844e2472356c6ad0755247e0e98718923b0c84174491b864e0ca40464919892a10b248bc22905dd237e18888de922b12d4318491382ce23fe17582ef02d623fa488c27f0119243e19282bc921b0c7418f808c921708740de821e92130c3c15e490783e20232482c2290495240e143821c920311c40d0811491ff09b404648fd8e3223ee0e9828f043d23e619682bc91ef07d410d48f586ea1112479c26b11c123c6307862291df0a2c476c1d3043d23ae0f682be91d30c6c32048e78a0214e428b48e586ae0d641ce48e3869a0d0c18d865091c3092412583df00dd237e189808c91bb07c446b48db84ce23660b5808c91af0c5c15c48d587da0fbc1cf48d3850a0232468c31505d50f361cf839d079a0da2467c44f119b104c21448cb86ea14ba33ec6cf0cf9232614581d3042d231e463828b051e1f9a463c78105321e5a462c49708b610b2461c1d30f251fe63fc8016912310241cf47bd8fde1bb444846e58f7a1b9400b48c18532177245fc173026922f603e83ab0cda1b3c35648bb85760afc0ba80f29173125c45bc18909b122d60fa852e916715e431048b18946188a457c1ab011922b625184269157121430f46758d5219a603e86690ce922a624e84d8914f019c05448a58382080a451c19b035e0232450c35b0851227e129824f037e08d2361c2d50e49197e03382528b171964361858a8cbb000c32f865c913b000c1d5865d0d961aba44dc60f0c412266307889785e61882348c66b0d9a1a4244ac2e7049d224e29c8551104207d43b44891839e075c00b488f8aba07d410e488d86ba10921ddc3bb002d222e1fc849b09b9122e24584b109b1222642484551095221e442886d0a7e21ba442c5490a7221d2441c7b10a921ed2440c2c90dd1) (q (ReplayFast.packedGroup 6 0x117c51b84210e4a144c28c8501038a082439982ab0b7e0dd4566859503f214ca000c6b50002199c048c3610392259a000c6590d3e1ad43468ab700020a9c20b811d085217cc13d88bd012e02441ff85bf06ca166c28681e9041504761538307023a0b9216ec60f0afa187c24a872f0c9a1ce42fa82dd0e61298e53187568d8b0c0c17245898b120eac3624afd95e2057a57dc41508492bc603389e315e12be62cc862e95ef0d0c51a869085bb140c2cc856f05ba18ba57ac31b05792bce3a880cb01a61d1a578c2ab04860d0a577c49f0b0a187a576c3e507d2135a56bc353069e1092450c50515ad200605c88a08e0320d4400870111792bae573877895d3165c28e4ae785ae1cda572c65f13c52ab61a68aad068d2b8e1b7852095c30c6c15d4adf9086005400580130e451f5641587d495bb17e431a4adb85ae1c7256cc30b061219b256bc1c70a292b560c384dc95a7063c26e4ad183a2254400a4acf85a61c7a566c0cb01a61c0a565c48709b12b2620184dc958f1ad432c86670d3e2b1615287ff06c92b0e1e4842c9583109c1e38428828f051c21344bf88f212fa55fc2fb14ad2af61a9834f085111e620a8479084d2aee20a8487096611ea0b0c16102c618c255cc3eb07d218b252ac35314a92a8e30a84b915452ade30a83050b3e18ba558c76b15612ad60ec82aa9567160c3554ab18016005400986c0955f0bf45464aad863224d2555c59b0bfa18b2554c57b0a061452553c415090e109a552c5990af616fa551c3070c611f5600587d495430d341a383190d212a7e06b82c294fb1f6c53e4a79801629e254ec36b0b2a14a254dc94d02b52a6630a82fd12292a5e2b885b2952b1ea400a800b00261bea549c45d017e260a548c27103fd2a3e30a8914951b185452b4a8b8a5214bc13985b495130d7428b49158bfe245252bc5fd14ad2a1e33286a106e12a1630281e30a7a14042904a838aa60d744b34a7b801629ea540c4b3097222f253fc417084d29f600a801300161bda347c3f91179088e347822294f7005400986e494f3005400986cc8fab00543ea4675895e1362163c3e70cea0dca162c2c5058e1c5a53bc07f053d29a643185510ee103d60b780b501e9287618783430d22039c15e492d85160d0a472c83308aa20ba452c2e7067e093a409c057081a02a2120c241047e00d2407c7f305d5202e092832305d9201e19282e89007013405447f985020a443fc47ff8a0a17ca3fec7730b021dda3fcc8df011a049417644a58c4e188424884a50c161aaa3fac47f05dd1fce09983b88fdf20ac114822d00161f5600986ec8f47089c11483bf01191e163258a1c8ecf11944bb4085810a2392385c60714d1005e38580168e8f1bfc3ea47238e1e1e8a381c6d30e451bee37187848def1ba43b346ed8dee1fe236bc6fb0e8d1b3e38386ce8d9b1b5c36646cb8e061b2a363c7130d8d1b0636d86c08d671b7c35946ad8dda1ab2378c3ef12591a76378869c86b3010c1ac46a7808222921bdc3ef06f50dde1f7837686f30fbc1bc43bf8de61a9a1b9c3e706e50dc61f3837086df0f9c1b7437386a20dca1b8c35106e10dbe1a8836e802b00541df400b80160efa009c013077d005e40580168fab1ffc00b47a3901e005a391c723002d1e163d180168ecf1f5400b47478ffa005a367c807002d1b363a380168d97200c00b46c79026005a360c767002d1ace3c280168d5b1fbc00b46a78fea005a34ec7f3002d0ee61dc801686b30d6400b43af875e005a1abc357002d199e34e86668d331a7434c468f8d3a1a3a346c69d0d191a0e34e868287571b041d5407d8d8201f2001c6c10005198636386608d171b2c34546878d961a1a350c6cb0d4d19de36786ac8cb71b3c32d46738d9e1a82337c6cf0ced19ae366866a87571acc1d5407d8ce601f2335c66b00f91996337807c8007199400146618cc2000a333c6670005234e01f88d293c327544f04913889e2602472c08912250f3647283cc94d3114453449c38ac2270a497c539125d24b61ac892c9127153c44941e9807207a20f3c03903cd038601b80e08b4b0fac2d2440387ca100a1b2c34f06c912fe1f484be89830fa42604363869e0d8a1b9c03b06e50dc601d837086df00ec1b749c58aba2712505c3250c8d24ce1f98932927f0fc449f4061807a018202ec03d00b9017e01e805e88230fb420840f3807e03ca07ac03f01e9229613588a48403010410041ff808207fa2d9c3f30b6507f602081fc84070104101488994162222268c3f109a10d9e1ab83668b630fcc2d845b587e616d2269c3f109a50dee1ac837a86ef0d641bb45b787e616da1bcc35906f1272e13789ca935300f44d4492987e224a252dc3f107da296a53ac31b0c960d2a539c59b14e3140428f4a6f932e188a536c4a3139929ae1ba852894d3104c533c0db08652996187834293370dd44cd4a638c9e1d42338c4170be50c36338830c8cb7196c0014a61895e26fa52fc04d042d29762bc8a4e94b713dc4194a5986ba0e0a52bc59b0c5d29561aa85f294a715442ab886e84f716f42e1859904f622f2528c22b0495293e24a861e949b0d741c04a4b86ba1462524c60f148d236e05188da948f12543114a4581de0af2521c35b13a5290624a89f913310a0e14a8283011928fe2ba8234947b08a417448a780ae229a51dc22b0385) (ReplayFast.packedGroup 6 0x93c12981bf17e11fd6069829302aa1fd45f9824e8feb0f6c2c68a950fea2fce1148bf181961bea5f7c2270491018e0d1806302bd2fb6004800702761df40ec8b0505552fae2428a2a93cf00f41a6834704ce02844f34a139426296a5f4cbbf0576070c136832e972312bc5054b8d83a2076439149c7839a271a56fc58f0b1a2b7a5bfc12d09052df602a810c93db0d444f64133801a04ca563c34f158d2cce2258b8c960f0fac599468f87ca1a3a510c3e9144117fe2ff862c95030fa454049ed87d227b252fc00d16f9268e22589a291b32ecc46c4469813e11a24c9c00f132526c617a89b08c2f1834583411b8c2e046a4b7c28d14bd14ee29d896e91ab2dfc46a4add8c962e4255dc61315752b362278adc858f00ec163408580fe021253dc0cf15991bc63e08a7a8087010c378437b80860dea1bcc04306f12f9e0af815900d604a4363480f908e002c4074ae9882a105c3338ae897cb07040ff4ae98d521ad41b78ae897c7089c1744be188fa134a544c5010a762a225efc0b902252f7611682ee97b70fd426e446988d206ca5cac28f0bb12c762bc8626901f211c00a80130d8d10f640f8b6910b10f8603280070066009411b823f05d602a41f0814d026910ee21e843b073104ce0998011000e0ef44078b9505dd15062a0836d163a10d25ecc29716f12f5e18782ba94bf075452f438b888e0e2c22148cb83ea157c46549ed896a12cc4f64bd597962c6c4f148bb976622ea1bbc04306ed2f4e4f18a3501192f460f8832105752f3e5bb82bc979b0a5c026821e97970d141a3828516912da62a0859b16d12f2605f8968932700444c94bc783ea14b42e6821887fb03bc223418d87fa063426e4bc587fa136a5e1c12902b92f0629d89918a0226425dfc2bf02ea0aea5dec179088d2eee4948446977318243164b9d8ea6034c5ce4bb7864a19025dac34d068a0c745a442b58c0a0ad25d9c03f00820afa5d8c2f50e852ebe0f8832b05752eb6146804d14052eae05882bc860f0c1c21a46258c1e18925ccc1f5057d2dde05a8b768d170c3c15e82bb03e22e6414b808d02de1a6a29bc59b0b0214dc2df45258a0217f430488bd0cca15fc2d0856f0d1614940dcc1b903cd0c062fe83010b4618ba5d4c0ed11f12e9e24b84d8974b182452b4ba38896125425a86090c3e135c2dd8b0a9743073c0eb86c6973f16044954b9d8d96032c3a94b9b85f618c25cbc4b5172e166c0ee8b2297332d241a14b978b3617fc5c04277868609dc5a44b9584da08c25c9c30f06892e4618e85af0c812e3e2c085010a6e14525c6c5ff096a18d41588914971716045154b898bfa29ca5c3c0ed0e052e162c08a4e96fb278c5be808c970715c42db4b818a0214dc28f4b7f875a0fb41f78027072d2df607682bc96f7016c10f4b7980b2087a5bbc16f01e52dd6295838b0a652dce0fc82be96e304440118114804f009c1b44b6f8eda1dc4225876e96db128c58149b98fbe26e43f44b6b8c1226ba53cc74b14f12da61b685ff096a14742f3862c927b059c49e45318abe0dd42984b678fa20bd43ad4b6584da09c40e14a518b1a29425b1c9970c3d2d86325831b06892d7e305857f0c4110a62148b5d8bda144a5adc51f03ba085a5acc3fb09ad2d5e0e0821684f7140c13d4b55852e0a144f1808d0583039c1604b538b02189a59ec45f06ba128c4e9449189222cf25a8c0e702292d3e08b816902252d3612982490b1a08d25a4c1a316912d2e14c82189693064c0464b4791d20c6c1a38345166e24ca59ccb390c41049e0938482968b0db42184b43884a17a431246bd851e175a260c6bd09812d0622e849509b12cfe2bf81c71139196e05d80c10cb52cf6306862296770bec0be83429673179c2894b3782d20af2594c1a30326278c5944b359656144a599c59f0b3222f2598c57304692cbe0c288a88a47077429140e1815a0382596c5370bfa166c4c74a738a6e29ca595c5e70c3d2ca63488344964f0fec26d4b2594ae179c28e4b2385760bec2f04b1f8c222c7a590c41308612ace2bd8ab2963f184c45e4b1d8bda1472347c4010d1d2c6e0d18b19852e0d3258bc49713012c560eb83ba96271e7430787b6961f09ac5874b1182520baa587c1c104610a1e14d8286961b07744af49ed86de1a84355493793c60aec15e81fb126d101e14a840713d92c2e2ff84b50c592a762ff8431153a18b2584c5130bda1092583c48d0c452bae3aa80d315d52c1639f80d30df50b4616582d10f3d2c0e228898096030c0c547439189f60e4427c411b82362aea57fc29306992bf60388afc800300042a882d70e612bf6065815e95d71d5406586ce95cb02fc56dc4a314dd259e148865e8fff019c0af46d3868e0d34148890c8003000416b8acf0e521b4c38c8aa10d3f0b3438d457d893a1d32286c0d301961bb2210c2a50ffd0a9e153867087ff183c17a88b086cb140c28943078bda148216ec381102909ee35585050cb9088e24a89cc8003000456d42098ab607a60fc852a80032bac16b872b159e183c00086210c461254397864f0e6a16043984001859a1c6c39486d305ea1c6438a873115fa02e456681b503a200042bc85810e6a0a4c08ecae50685000616682f50e621c5439386d10e42183c30f8495091a127c397864f0c9a1cd439c82dd023a17d455b86b50446000208ec2cd0e36))) (q (ReplayFast.packedGroup 6 0x164c2e9864b0c9e211c41988d5100e202c41780eb088d202e25a891516761362403c3ef07e21124472459380ba20fc1f683f31392176a02ec05d110620fc2bc805d1016173c42183b7075a164c48883b5076e0eb411d88070c3e20ac2518aff034e29e2403c23b100d271e16b8728900f201c419480b8af220fc4e389d50c96193c42388331016210a4eac3ed07e617744e4c2930f15271e441805c91cb110447249a382520efa11dc3b5076e0fc41d683f30c1e18243788a0b108d017641f878b106e1dac2bc805d051e0fcc1f685dd0ac2205c2ae883b0a7620aa02ec76b107e1e2c1da8adf00ba0a3c2bc823b0f82183c30f862105e61f6c327883311ab1254415423b83a60ed40448083049208ec4708007026a0bba11dc1d305de053c1554233829e0bba02ec05d0f1506fe0d384fa80bb08cc41f88430af208ec0df89d500ba192c32788471066202e3048807949e20aa02ec23f0af2017441587db106e14042bc83ef07da14e429d8513102e0d6c1cd805b05aa1ca202ec8370ed614f4415850107de020c1f6853b0a26205c1ad88d507360aac084802300b906fe41f81bf0466146c2e7823b047e08a4403880b17261f6c16a87290556032406883be901708fc3d486a70592202c3ed488385a61f6a119c83f037e0edc1d6883b0b2608ec11985cf0aba201e3b582cd05a61ea45c987da84670fbc1f98528837f210c04583b7046a08cc0df81c1100e220c3ed4911859a1ea2441c84307de202c3b582ab017220ac16682d70f521ca415f80cf01fe25b407d8a13134620ba405cb4b055623242b085cf13522bfa403c57911321f0221ec86d087a218a3facbbf17a20232162c247180e271c48b82c50b631d8c168c2c90ebd0b161238c07138e0b440e882ab019e2b3a13bca530eed091e0078229048e0b143fa880b0b6209dc17d8a3c8b630a0c2c7824e84ef091c11487f51016244440382c507662c1400785b104ee0744124888305a61f943f58ba50fcd09de1878229048e003c3fc8249037a09da3fac2c5160a003c114824714fe28f44e488db0fea07344888251024a2ff24e4c2291392093c2c78c0b0eed220e141888294ff08143fac229048e074412481c304ca0802162c229048e29fc123822905de049448882c50fea271c3b147f5848e08a400781d104921fe411481d10386091c1248279058a1fd458287e31822304e166879e9823201c0fc87eb0a6e1f923fac2c50fea00542c689c70fcd0b163fa80150b1a091c11482ef024a24441628c0f85a61dda162c7f5002a1634123822905de04944888a3d160a0b4c6058c070ebe07441628c0d819e0aaa605c7730eea302c0e28b8e98170bec11481c316ca08044038882981315340e483610709301e11481f903a2070a602c76d0aa22132600c25f04ae082a5fec3db02b52c165828229048e0b4c3bc8911024a0bba582c9c70fd129fe0e88250938f003c11482470ff207441244247848e28f248bc1ef138d244600789c9051a2442441c7770ef62e943ba457790fa251c43d42478452003c3fa806d00ce005446f891b05de05c4491833116ca09d41238576870b160428c404980920e123fac12d122d03060608090817702ec53f47a18cc61a5417c412b8f5604643da813b0f6e1ec4441858117f21ebc0d38bfd0fea1ee4095875f1802187c577848d0f420aac05c80cb160a10a41ae87a518061ecc4abc59b14ae255c2df4c0383de157c0e182190a560a142ba85b48f431e9c37087a1038a073c0eb85151552146437d85050d6a0d84055866698031124231845f0e361e940678a2e8feb1edc3d8811911061ed42c08bf90fea1eba5fec7b70f62046444187b50b022fe43d786090fea1ee25fcc45b17eb12544dbcb2b136e2d8a5f6c0b913691fd637187a9034e1934369877c82571edc08c87b50f6216043dc8609149e1ebc3fa81a705561edc08c87b10f6a2fb40af877d0486019c095834297db1ee430485811155286618a82e892730c4417646c9844a092208cc1190f521b8c5a4813b0d9224e415580cb160a08943be49398232067c38d877d03a62fe2364c119033e1b8c3d48193126a1c6c16b875f0efa074c1558153049104663be829306861b243be829302321b8c3d488df00ce056c44a812d0b1e163454a46c98efa0a4c08c86e30f5224e45f686c9068628640b8812b011a053c5fa826d049124e63be811905261b8c3d4815b02b200a4036806701962fd437d8a51152a0d0c5b28939090504ae37187a902be0564155806d00d605c411e81d1048e023437d8275025615dc54a4bfb85f626fa5f9c54f140b0d7422f84288feb0b5c067871a82332fcc08c81a71409046637187a902321ee4364c64b176a2fdc0c9893488ef3004155411997f60464600875e82331b243fa8bfb0c521abc3d787ab0f6e1824242813b066a1e9c3d0820505ae1c6c0cf8119139a187c5fe84770d6a1df434c829303a20be41a186fb05b20bec50c8915137e1eb425780e5021a0e340304c0183a61df25ffc9ed132911de2c387b0823311dc55d84ab02320f740ab4bfd8afe1ec2130c63104c218b25fdc7f505551b263fa82ab03b21df203ec07d0d912fe616b875e97ef0d341a3829d12192fce149877c97e30a641a647f58efa1fd45f88b1317e52fd606581d10df52fce3db857911552fc6069829302aa) (q (ReplayFast.packedGroup 6 0x33c56882aa97970aec17d82bf01d611cc5e5859516e92f2e31785e10c1212d442f423b8fbe12d40fa895f0bd208ec2194bc58e52085a4afc1f512be24525dac18717892e4e25a8b20950f0f9c5434b7f806e00ec4e786f896af12745aac2f713992d2642f8a990f9d2d1e03586ec80430afc15e810d03f6008259dc4d1088d2ce61ae8a1f12c90086197807f02e20082594c8f70abe11ca582c07f02d60434012806095fb088c3b64af782062bc2490c0e3025202da161c2c312420232161c1fb06420b0a578c19d0b092b5607780b712520ff2568c79b03a22b3e0ec86c6955b07d40e78be89177004445d4aa1933221c2504c00b002a282253cc31b121a2d1a46bca2703f6235a52fc1f50571296e07388f8908f07d44234a3387aa12aa513c1a9032e023250ec5810f251af62ae86bc9413004c38149e7833a02324f1ca0916fd277e143888e914f0a540ce88a693bb07e429749d5811a1bcc51a49c997661bcc2e949c7938e112c22c881a938f2124229881893472ecc37982bb057a07ec073808c927b015c49e494d80ae023249ec19d022d14ae4a08872808714cc021852a926f15742d5852c926b192c14c83448d171a2c0208bd6924f07c4046411982321ed2491c40309ad22ee0fc88ba923716ac2ad85d492230de421f490d807e010415c490783ba23fe17d82b891bf16ac29547f5836a005a02ec05d0fe90b1602e82c4848f017412348db80ba279a46cc05d13bd234e02e8bb4915f01745fb411d80ba0472451c05d1279211e02e8b54908701745e5468b80ba1a2a41dc05d14bd20de02e8bd2906701745ea482b80ba2ca240bc05d16911b4e02e86d28ff3017449b428780ba0a1a3f8c05d15a11f6e02e8af68f83017457847a980ba2ab23c5c05d1541002e02e800a80270174009469180ba1a423c2c05d0ff1005602e80148ed7017450e474b80ba278a394c05d11b51bce02e89dc8de3017448d46ef80ba2432354c05d11a51a2602e87848ba70174483428380ba0a0a2c2c05d11b1155e02e89268a9b017449a440180ba22ba1f9c05d11450fc602e88fe87df017449143ed80ba237a046c05d01190f8e24a888c8787055c0af847f02710efe0368249146600bc0af43b78a9a14521d6c36b07050ace26c83c309b508ee06b82be8467100456a41bf8cce1aa202ec05d108501c60eb87a280bb20ac038884704661f6c1f9860f00ba0ffc3a581bf076e187a0dfc071108e08cc3ed83ed07e2121424a88330c9a06fa044cb63010702e4155407180ba20dc2c085b90c5208ec32884d500e211240418beb14b5020e11987db00ba16e4314823b0ca206b42e9872880e308cc3ed808900ba15242c085b90c5208ec32884d50bea182430f882b090a128c3a581a714b601c404182ab0172032c0698429077e0d7420e881708d6300c4c9883b0f52166c2808a5717020acc2f940838112020c1d681cf03a6075c57e83be80e3022404183ad019e3034417815f03ae01c211dc82b00ba08ec41988370c122e1211dc2330fb60f8c04481a704760d321f1c82b0e96128c02e8a2b076f160441b423b85161e2a001c0030d12072a119c23b00ba16e41db83ad0b22022417982f70f821e2c3a581d304660aaa044c0890ed508ee56788370476250402e43b58b0a189a045c0d300d60572044c83700ba210c1d683b5076e0b5c3948089019e29e441584a3059a1ea411d8a268113022437982aa8113022416b82cd0e521ea406480e3016d022641b884300ba16040458089076a04d405583ad076e29e41f783e305ee1f6c1f9882b108e12962518a2a87e70edc1da83ad0de20fc41f983150c8d0f8e02e85571086160445087f10dde0f8c59c8945094a007c32e408b876e0ed41d683ef0de2271c10282d3059a1f6c3d4830f019e01742dc808b0106067c1a182ab13460a7a1f7c9c7076a022416c8137027225340638011000e08141f7808b01060fcc16982cd0fb61ea40cf82bf021a04440ff8061072a14a246ac4a316c500860ab802100c1220e0cf8342828f12d431a4145828a051a41fc4b511711e8e06882aa837714140dd41fd838207f2128c0d7086d01761f983ed00ba20fc12885d50bb21e8c327888313911e8e3c5883f04a201741f683f30bb217543d187a905260b243ed480781c60afa3d1c843047620cc1da83b707e20eb41f9882b092a1e2c31182930fb619541798a0b0de11bce403878a8b27179c28f425184a2210a278c1d30495094646a88330b260ed41db83ad12220bcc17b878b0de229e402e883f07da0fcc11982ab03b207441df812905de08dc11e85db02ae13c40ae42338de6022404180cb01a61e8c1df81d104660942488c83f00ba0ed41db83ad05a61dac2b08837102e24443c581d30556275453c8b3d105527560e98083019e032c069805f077e2d5c12548d58b26275442388d5159f0b243d44a7f892a284e1ae89d291ab0fc41f9823b14161f0417988d50c45275626a8593066a017441f83ed07e618a432a89d50bb5268e11b81d103b2268c17649d585a627263b58911851e1e2a2c9c05d107e0fb41f987db0b261dac2ae8561053220dc41d88170bb6193c4198843105612541ae896517da239a472c1d50052094a417c1d30555164e2c987da900f07440ec83be8ba7118c4154593907e0fbc1f882cd05ae1ea439488430476) (ReplayFast.packedGroup 6 0x24843f04247848e18d437e87df08aa02e40678743162e1f7237ec635048e146c00c80eb088a0dac1bc86fd057e0af4138832f02f2110a37ec0eb01721d8c2a386e90a360afc54882bd03ba07dc191808d020a04540ce87430fba116c24b8a150a4118d6123801913061f7c25a87dd13061f7c56680d712990b0e42f8b6b0e9d091e16186fd048e290c00c80eb088a0dac05c80cf057e077431a46fd858602e400c86fd1112290c0678b55096a2f2a37ec51b01d611145d982bf057a2a441b5837903ba07dc191808d020a04540ce863510a62d5c3a646358c6a1de437e873a8c6b116c2a385210bda140455042c3803218d2123c24715322122123c889169210dc12382c28c6b260c444863514870b4c3b646359306146c52184b5172618d421b8bcb06da035c4128111127a1612521c2ab0f1e07640e88a9101c61b5a4c1c0eb129b044c088809f0b09136e25a84328837025c26d424785fa1f1207fc4b31595006607f8019048e1fac20d886110d6112442a8413129a02e406789830eb5253612380ff129a038c4f3cba10555253612380ff00321fac20d847300b6043407f886b048e00643f5841b08e6215402d8af10eb6125c1bd84490b0a029443f82f7129a290c1cd494d8ac221f45a98872887b073410b827f051a023220dc86b089203ac237885506f2106c3ad89e7117110de25a8b3a830710f443740ff848e060c21b80e301fe2e9c15544378306091c21b80c90dff03444758746886f060c00c82470fc210dc02d810d17ca1d4456a894d0dfe0af443488630e5218244a0821f0ac2219a5d3c1cf03ae1d1a56ac2f710d110de1bc843708e525360e98790886f23ac21b80c901a21d1a21bcad50e8e075c1554183830610dc06b80eb0fbe12d44a687dc886f060c1238449086e1f7c23987dd08262e9c05c80cf13061d0a5d3c7dd00b612d4224810d02fa2f945d3874297cb016c57844378032091c224846f057a1f741bc87d705f6106c3a18497086e10941ae87e28307091c0c180d701d6038c07f8bd595fa2a745e982aa95332a643e14bd3839e075c3764afd85560ce60e781d70dad060e57e824703060ce425a884900b62bc45aac74f092e2d5442f4bbd8192034436b433980b611245788bbd1796214c3a6833916d52f2e45c8b3b0eb12ef642488b90e9d2bc60678af102192dd60ee8bc095fb11cc0c1c247003211bc15e83790836060c4f3c4af088d060e17d89e7109e20643a687f70dea20a42248183093a214a4f3c9e70c62182443b49e7889217841f589bf101a1c344128759092e060a20dc0cf0835253656687de920f10c42f485ed0c62241c2904929809e0334493810d03220232493c055033a0432418c19113cd1bf617b84971399155e4868927057110de2f48a39088d106e0758bb3057a0afc57b8271021a01545de808c848f26ac12387dd048e1f8437387d9089203dc3f48609092a2dd431187df096a104c0a2c4d9028a10da123c94d0ee20064494884b10ca151c434842f082611cc1be8247139a128c3a880cf093e123424286090dfe1bf441882ab038a218c5af85010a2e0d843c885570f8e0a9c563424790d21e4417982f70f8e1d44123841a9253253400c892910ad2536169876d05a600643bc8b750ede2bf417982f70ec21cec4a6875c86732a6425a88530f86251c19c82f705f612143a6878d121a033c2ab4b75803224a6075846f057e0af41bc827117ca111c494817905de0cba59dc223092a0ce2594c28304a52a4615f8a9105792c5617482bb15a309ac5f2494d896a1124123891d03fe0afc06b8634886f098426c84d702c202543404339937e0ce426c418d86a20d4c3fd84b50861060e0c684d909ae18c42f0818307ee168c58f4187953a1e3a0bfc36d0e91051e01b803b086d041601e894c80332ecc00c81f5057e0aec5df80eb01c604144ef804304ea16d40a381cf1629051e0fa82bf020a03ac594402184ea010a00cc1470fc21fac00c87430ec61b9c3ec8449055a1fa4304849d13621eec01087df096a251c454826102fe061c18640218fc22ecc22480eb08de0af45b987dd0fae0c8c2ac80210556071459c87e2940f032406886f6828f00640a38751140e21aa536c6230946212a4dcc1d90e8d051e4c489b9003229b406b81468afb0bdc4d741478892051c2be82f70e9a1d3c54ec4b5159915f60a389cd044615f20a3c85f028e214a536c9b9057a0bec1698779128e1dba4dcc98908de006422489b90ea2281e425886905ee29b24dcc2d30ef21db43b4873b0ee60bdc53f4021819203441ac83b91675006600c87eb00421f843ef84b50fd2182422487dd08e6104c4dc855b1539006600c892185a61dc220dc0cf055624843a381d90f21006656881f9003221fc42a8bd3019e0aac49086c703b21e6a00ccad100422dd41be801916920b0c17d82fd057a281c3e287c301ae2b32161c609137e251c503884905e6291a00cc1f903ba033c28d8449055624840e282c301ae0adc1748221179612d42198acd086e17c41a9841b0dea1bb44268371037600640df4bcb8dae07643c74b7588e6008656881f915ee033c075846f00420b0e57b80cf021a2ecc16189210132012c0af83af077212aa568c2bf057603ac17d8ad110d621a4304862f0b2a2dd42394ad197962b425e9c7d105e62922568c2bf01c6)))) (q (q (ReplayFast.packedGroup 6 0xaac06780d1057a0aec17582e901ce07041dc8134962f038c15e433b85f60bf417f833706761c7438d871905a6243438b81d305560af415d8bd10d620bac39880b103ea29ec0b787030e661c540468b3d175a14dc39285610e692abe5578629066a006416a872e955f0b545578629066a006439b4aa195421d6257ec2d50e6d2abe16a84950c122abc0e283350c5200645068731149e1444578c08308592abe3148335155d2b560778442955f0064557833705aa088c39b4aaf85aa195400c87370e32283416982c90e2e1c6c0e98aaf03121c541558a7b058a2ad60f68be8955f1c5c38c81d3092a0aac05c873117b612543048b63120a18bc2bc85810e4a165439a85610ba92a86069872294b315fc30f4a338b0e187a50ac1d7039e005a508cbbf050e085a491c0cb01a6005a35dc5531671197e0e781d70e050fbe3348a810d76248a14ac3ef052a197a1e3c613096618c2161c3c70585279e2338a0d0e5511a64bf879a803311a43f5801905921ee24e3c0c901a21b1a4dcc59b164911a600c846913231ebc16487e088d30064234897792c61eaa2bec27105d111a623480190afa1fa4304899113721f5c3c087e300b6074c15580c901a21bdc19887bb05ea25043f3856111f50cc61148a3d05de2d940b883308afb0b243cf87b70c1225dc2be873e93731f8c3c081d313570aac05c896893231d0c067898f8556074c3c0497f83a630324bbc0cf08ed258e16487dc92bf14e44c7490588b6153c59c48f787d60fa42f0485793720aaa229c4b508a62d6223dc41908f51c4e174871305dd162e1e2858a907f11644bb471382e204d237ec0d1156903162a980c48cf704a45ee801283c7078c538467983a22412337c0c901a21bea330c2d30e7518d61e68033073908ee0e4823a8b6318742124469803210de2d8841b85a6304a0dfc1bf06e10ce63048aef160d03161ae8b3912ca10940e381c9082e198433c80c485870f2c28c4247838a145a049c093083508ee1b08516830701ac0af8157006a11fc51941458f260d743c341138f320bcc3bf40e185fe0bf43ce4021977602da00cc02100322152056c38f06f1006601087eb10d61c4c00c8145015a1d6c0c484970226013c02a805b08d2209c070845b09b212bc4f9886108260db421389cf01722842089c021028a006454c886b015a1d6c24b845b0dfa2184209897f0042051400c8a9913cd02b622d8713055a03dc09d80cf130621fc43084950306013c02a805b104e02b4070c87903ea017415f8aad022502b6209836d086a10c4213842502ca02b400e80e1018a19bc33d4183819e1c4c54c8117169e2e840ce808d03e2085c39482ba828b00844d5411381c61b1a010c0210fc2051400c87dd08b6044c50a823a822700843f087dd08b6051400c87e50226016c3eb83790c6a25b43ef41138032051454c80210fca1f843ee845b0dd21bf41bd87df096a241c3eb899115422e5c3f34021828a0064089803d00aa060c50a81f50ba62efc010808c8307051408980550032060c06480e30b0a04420c1c019028a044c02d837912da01140c188651096207442b8863111214e41b68a588307016c02a804f007a091c25a89c70306213c48388188307174c17d81830d9e07b402e8a8f0f95060e25a89c7120e1ab40c18b1711d5091e02786d711d603f457e4113828a006454c81131766091c2af88b511ee073c0eb8358848f07d415d8a99142a091c425881d10ae2e9c4318889042e1ca408b80b912c5091e0fa8a15057e035c15d8a99138e257c424881b0672216410b8729022e02e406789690e9d044e0898019028a2a645d986fd06f62644123886310ce21945d3859b17022abc0ee87c7042e01741468790848f20fc22a82c3096a2a8421b824710a110de5cb843710f52a8643788870b362c8c0ee851f0bce2aaa4c8c56113220f340eb821e907f0dec1be8a99105a1be43fd885b1092216444485010a722bc457e874f017203440c48497079a1b5c2168561036a109c26e83c106c22ba442e46fd81d6260c4b688eb107d0b0e4278875174621da0c1c0cf11721d22089c3790032051454c896d03062194425881d10ae22241b689cf01ae1bfc0894183803205141bc896d1766271c37e8183058612d4550884f104221d41fd84d7092a21da550caa1172e208a37ec9c715321bf44c8821f1216075c19c86cf0d962a843564a998192038c0894991850e0a6c073858516a11bf637e886d10b6213c41084b506ba2b3446780d717bd1bf629a8ad5058612d454c89910e921bf440c4991969203244c880e717820a1c59d4991857e07744c84b49969e044c14380e317822cee0ee8217038a2a245e94a99819e2a640898b1781ae2f52161caf105861d3a578c0cf15322bf256ac9c710b218d440f495f896a10cc2f4895e867b09e419e4acb86d6254a31ac5450c692a8629c863586da12d431a4a9981c6031c08949078a8a0db431a46fd889622e231ac251120d091e2cd8b81161a24c20a2c635048e006437e87e5142a1f7c3ee84b50dce1f6407b845b08261fa43048495028a088a50ac0eb130611145b98921819220fe06883588dfb091c00c86fd05a61dd406480cf01a2248439d876d0ede2dbc41f492181d611145b983588dfb006416989830ede11543bc84370ed90b0e09d885f05ee0b0a123c2470c6b) (q (ReplayFast.packedGroup 6 0x17617b86090eda1fdc41485f505921eac47b8849173e214414789bf0c5e24ac5af8491097a16542bc85870d6a017420485610bb1017634685f50c5e1654424876d03a61eac37a882910320ddc0f3884f06022d5c0dc866903ba1f0c047805c83cf24a435e41b9860206e45ab82a503cd22d62468afa848f17d412340e181c218ae2fa8629066a0064557872a8a4b016c47d43378bea22d439540e185fe0bec2fa82d301c20cdc395876d109a1eac4298959130e21244278501173e14e442885251032115c1b6862b120d26561b78994977716843174ba7802e07443cb4b9783ba2e225c6cb8d0f312e5620c843297271b340fc8754806700cc1ab452588e2016c4ac89870a4918ae315851c83730b845ab830103712df61ae89fa96f30324367481f8a8a14e440f4039807600e42904b758b0e144a5b7c85f01d61cda59cc46b06f12ba62fa88b48b070324356429586be160c14a4a11882628421f0c3b107c12a8622c8b388c0b153c52541e38c0a078a4cdc55f13350fbe57683ee9423179457443218bf20c821f0c07f07c124365d98a108fb724343ed49b985ee2a822c5c3e50b150d562fe89b884f70d5413d4b0582ea2c1253fc45914fd01765d9805c8a83180c2a04b5d858a2f9a494c55d178d000610280008a7b001449441e38a7a078a21ec00f0879266e237899a915f192c457444d8c061132543c03b150d2d5e3018bc093cf06a45be426b89aa279a0fec26b03f92d5602a821681e317b4215403f807e03c40464b49964a0aaa55ac47115692d1643b879903a6245c1558b3d81a203243914ad581ae273a550c2f315412ad602d833a95431d044bf811294e72c8c58b8b249467127c51949e9819e04424edc9410e6126f62bc85d48bff20b41f583e90bfd24865e1806d0cf524063ac80cb154123f61a783550a2522d616a824691671584143870f03e20862091c0ed024602da387c561050e2de404645b183da086219dc1a1019e045a14acb5d0855091e12382950b620cea329c2c90f6514961bd85248b63100416486090efa074c60685b10e7d178616487a488030b243db433b848e0b46164871a852b091c133c33508360b42123c29501c22abc31483350676091c13388f70bc207d45d982bb177e010c2ca82750802023402a89df0b6a0ef426986530e1e2094448c6090c5d1c3e23889da8bc32abc102882108e2016c54c88770c1216c43aa8b251819099e1338890864314cc1b5843484cf038414a833b048e2abc30482d311fa1da43ba8bb30bc21c3c0fd82bb0642099c13a876105e625043bb84090ab622cc2ec470f88e21004088811701ce04122f0c0cf0b621cea123c37d155e091c47b83770bc221dc0fa80430a5e165429a862f0bce21c442f835d0a2e2fb446745e1955e23dc30485e103ea27a402145e18c1216c41c8c755070725fc3ca424785a61dcc3bc854f06ba117c169837d155e18242d8873b048e1d740d080cf0bda30342128b2503b2121407189bd00c2043219dc29501c20e0c45a8aaf066a224447b89010c2a146c31488f706f61c3c438885f104a1f3c227847100b6149443d859b14e617840ee84af0676045c0d5805c867711c402d85250ca62a6438780b901a2265c1e68723090a073c1c88bc5067523de23680eb130623dc4758920920324045574a3794ae1e5a48fc4a106be1092480c51b06f62094238805b0a4a295c43d48b58706146c14a8aaf06fa0de445a88f788da25b245ac45f10be104c1b6843501ae0afc5ba887091230b4c3bc4383852a03845d2891f0706182428d8aaf0b622244238805b153222d4292837b01d6260c475890101a21b3245ac757142a3032448c74912fe1e1a292c56111210e0e28d837d06f2247c1028609052a0ab40708aaf0a8a117c47b89bf060216c425788b516fe14940d080cf146e104c1b6843501ae0434022838306ba197a51bc85906ba239c0e28c0c8a4b1d4c3a2874f06ba14ec1b684bb097a161c3198524923f0a5447e85390c122abc48f85b105a61da439d84710342033c606811101c62c9248fc8fd0a0218242d8824786ba0b4c39d8247181923f61698772916b11b4220465f8ea625fc3c945b185ee22c2226c413089a2d1214ac73705a61c5c14a873303ea2ecc5df85b10e6a1574143891f043116c60fa82bf01ae16c4392855f116a0dac1ba872d146e273a2d8c45f0aaa1cc42c0835d0a322fb4214429585a61c5c0708aaf16921cd45d987310b620a5439285610cbe07b40f888fd08d6014c02c8ad50e050a56314833506ba14ec4738579038a1c6414a871514f70bdc59e429597660a541558ab514f516c655789930e32074c2d887250ac2102447d8b5700a60bdc38182ab01961c522d8c731146e1cb42098b5506ba16c429d465f977e25cc143865f04312b5604684c915a92d5e304862f0c4216542bc8b950e312d5651b872d0c121c8436889070a8a0db431783010c46168424f8a210c660d743984b498c12038452b4a23961e19be1de8a228677034406486b10e450bf639d81d70d99038617e82fb01c21cdc5a482ff0f6d0cc6169871681c30bfc17e82fb0c520cd419d8b49083603843be875f03a60cc433782aa96932c5c5a482ab1646034437282bb05a607b43b04b49962e0b4c592cb251677074c0e781d70d652c963ae81d903a21b02591cb17121a) (ReplayFast.packedGroup 6 0x19e40688b78846300643d98733059a2f2a0c1c019030608c4399460b8c9e193443b887510f20cf62518b8a83070cf40c180190e0e289c14287950352067c0e9882f01a2041c47086a711910cf60c187070f2a0cf4399819f035a289c3aa886510ee2a1c4d887ca85130a241a2418390da213c1a188770306128c1ff87cb05d20bac367870710ea24a42c08a2b0f2a21e434881730c8d060e1a3834310ee213c0c188650c9e193443c860b0eea0a2c3ca460b90ea1604442884f0eaa09e419a8839100a1c143058a2b090a127c2468c0911422a9444e83ab01561a5c42d89a10001216e16c82f883071d5419a8839100a1c1c24a845b0f42183c30487cb10f21a2443a858103051e8633786cf85261e52337cb8510e90cee00c8231859e1eca00cc01906761f2c18782310d3619bc36781ed057a2ddc0718be916451b3e00c833b17ae1f2a337c33b0f9600641878b1486770cec43b4479869a0d1c18c88d88723128c489433b86760e445ee877487230cec10282d70e661e5454887a086770e4423c833b0ea911e61188c0d0e660b5c4c9877487230cec23c428785221e52118c391148a2f9400c8391057a0aec11881f7007e0a1c3aa81a30fb61e52143c391050e08c40048a4502760dc606a82aa846308c400c839105762b4443b886d109e07fc139847906e20ba43e5447995d60aaa1b8c60f09460bd44e6894110f221d43258640846300641c88a45057621dc14387070d6207c436782ab15d6034c014847902bb0af401f8a3511b20d0c0d786b1148a1a6c174866f026a1fec11883b106e20574129447986761f2a1c8c4790eea2f9c00c8877063621e418787cb0c1e256c17d885b14720e4242dc019061e1f2c19d887687231c1c00c831908f21dd446c83910e960a1c3aa8aeb106607b410c821700b20dc4327856288f30e4443b8019063621e418787cb0c1e256c383874b05f621b41438733109e118c41c88050e0a154406089bf07fe28cc3aa82ab034602e4575800108f206d424280bb14b222721c8c2870e662f7419ec2d70ee90cee1ff884e850f00645e2895b10f2256417d80eb050e11bc1bc887714c2111a143c0190e0e25643a581a901d6045402b837912d900663f2801910ca0cf416a8733067603ac143433b8fca21dc436884f05aa1ccc00c886510b6113c2098bdf067611c4410835d084a128c1c849a1819e2fda19dc84f10b6113c3f2887710da0b54399833d003221944e4805513420cec410875506ba128c5e949a185aa1ccc02a885b089e0dec55a840b0eaa0e642518bda870703244f8433d8fca0b5443c805d0fc900663f284d5067a18a42fa801913410cf643c87e513420cf43aa80cf07062a445fbcbe505550cf63f282d30eea0cf45eec1d30f290cf619e80c905550cf63f2887703120bdc169877517ba1ac45aa82fb06792a4600880e315212fa60eb86ce97cf20bc3ca4be58f421e525efc7e505a61dd25aac1ed16aa27225eec2ab01a21b3a5edc35b17a70bdc4e94bcb87061dd24d0c2d50e651e860ec81d10d9d186631482d9055a1864374c2cd0ee9186609d882f03a62bac0a7814904920d0c11281710665182e5cf88748a9724e40ad41918b02152c28940c58fc603143f487dd092a06444d087ba83231fa43ee849508b6031409d87d90fa60b6430f81838bd2182c30684250c4e0d7c3d040c58f021fa43ee849508b61b9c3ec87d3030615643f180c50e3e29fc060861901762f2a062c49508b604ec07b80c483071fa40c185810fc5060e3f387d717a615e426a8bd5114e060c20d86e90de6064460685a50ded06463798b168307033c02881d901c206440c14bd5840a2ce25e9c4d5040a1fac2fa801916712f2e519835d03cd086e02d855f0435036622785f90a06140406c498d890226321ecc02d07b20da25e3c0e508892f1618d895897870c6c58b4177869a0d140d483ec81e705dc21d80f295cb02cc1754a598c16296222ec45d15c92a1e1888be29273205c113893891bf15241c2425b860a0b8412d862e8863157446f41bf8dee07443c040dd889e104c566843101ba06fa06fc4330862037c5434b0d97122c3452b4bc183da10f25c6c52f0a6616ac2b34b6d8f26239c3ca411382261e025afc6230c1e1dfa59fc16901e52ce659c876305ae1c7a59cc2d5066116960de82ba886b06ac513801886a717e41b685450a4101f61f5807d0b490d461a8835308692cae2c6800a96531604426493783ea24da57dc0d301961b1a267c89f00ce0232093c4cf024d244617b82f30e810a1e2638afa82bb1c3c2c8400f82ba026c0ac400d864e0ba41378646800b0a1c147800d000a003c35943b796561452026c5e7076d00d602681d500690dc623a891081b309ec35580d90d420dc44e74b21817e2db2587c40d12a92bee57d84468717111c1c5837895f72ce42214ab9864a0aea557c497122524a62ba826f0b65241e20a842691f72e34155468d905a1a3247bc3e7164220b2152c287054922fe2fc8b208ff7120445f46f98b1e0382346c7fb0df222f2315c575161d0ed624f83b48a4b2d7c3c9449195721824420430184f6145a152c0590151091e0f581c283cf22d413d8517167e144a070c00500d60764594405d848e0b4c3b6805d0e9a1cac4bf878c80bb091c39580e10c560b4c426885300ba1e320dcc5610a49))) (q (ReplayFast.packedGroup 6 0xb3c3d742158e5e04ec3c8886905aa1f840e9882f0012212c25186ff00461d1c05882148dff21a43c8872f05aa1f8442584a303a604ec004882f11920ad410ac90915ea1f1c10a886a856b07d40f8828b01620adc06a834311ca00a459f824902ba2cc20f5c1eb141a212a0f5c7910892275437f87af13220a2c41788c901a203240ee884b0e8e286c0f581c103de06e44698343069a045417d865101ae28643e382a105691bfe4ea84491532222407586ff130510ae1ae842b0bda0642536c09b16991b263c88af3105d098e3fc81530d91003e007826302b129ae071890e8f2b15845bd45d3929e0932031c063011910c63258add0ba61e521b8c1cf03de15745a5401183de10c2004c00900220dc252fc895068a06a43444a4790d218245364a2394461d5251cc1a90fe524de4f387290579232e49b88cb00b60dda2e9c7f90ba5289e0fa89c30e52246a4fcc5ab0c8127c63b58691047204942a5426984d20a7a4f5c9c513bf065c1f849dd86ea2f1a4ecc5ab0c7d275602d8a1b1095272e11f82ea938b1ea41a2831711a526ce48d80550e51205e40b878a8a830cfc16088ae8a47166c29f836d0a4615024d1c34305d6049445749a183ea086a4cdc0e7011926360fc81e913d60aea49fc34704ca05a4051808c848f19bc0bb81970d2108be11782469273004411482c50e2524ce16787b488f308fc04680850685022604487cc807b00f423c4775807a1dd2081c03d0205052601e81488cdf00f43374289807a0a2230cc03d0c310cee01e833a82bb00f40ae454b807a152a21ac03d086923fe01e8938906300f44184033807a00ca0bbc03d02ed133e01e84ce854b00f4152470f807a1c3a459c03d1165211e01e884691b300f44ea48d3807a289a465c03d1195223e01e888e915f00f446c48a3807a234a44ac03d115d047601e811c908700f44514837807a210a419c03d106d20ae01e8832902f00f441547f9807a205a369c03d0da51fce01e87f88f8300f43e047a9807a1ea23c5c03d0f151e1601e87f28d2300f43484357807a0d5a1dcc03d07710eee01e83ba8ed700f43c243af807a0eba3a5c03d0ed51ca601e874a8de700f439446f1807a1bca377c03d0de11a2601e86ee8ba700f4344454d807a174a141c03d05050fce01e893287e300f42a643ed807a24fa131c03d07e108fe01e83ec811b00f404640898fce0c5450c80890c9a08fc1318344847f00f432683f3068d022643d8a1910a215e4433849508b61e5c11f808887c3030436d80bb11390f3e5948850829b00f41e783db00d604940a68691077e094c44a822707c2023208cc79f02321cfa0b0c4b902c213622a0c36d0a8a166c2a080d711fe0d52305c5af063a19121f1c4950b0227e41f1451b8a36182a0aec51b02b9261e28d8a9080332e3400c421b84360062218c4310031256e28d8b6c927b146c54b438b8a360e2a49bc93700310c86190801892532e6400c491b930e0062056c51b0159245e28d8b1491eb2dcc00c48e1955a0062423c847003122ee45d801891af268c00c46bd8d7a0062465c9df0031226e52f8018911f235c00c488792360062442c9dd003122064cd80188087010c00c48798a362b4243bc8cb003121d648b80188a6314c400c486d94d60062432c9b30031216e54580188ff31fe400c4209841200620f4c1e90031213e4e28018907323d400c41fb83f600620f9c1f30031149e293801883df07bc00c41f983f200621bac375003116b62d680188b4f169c00c41f583ea00622aec55d0031157e2af80188ab7156c00c46a78a361a9a100c51b040107fe28d81fe8b67146c2d942038a36080a299c533003114b629680188a5f14bc00c45298a520062371c51b110d16ae2d5801886f7146c1bd45b78a3616da2b2c51b0ac9158e28d856286f3146c1bc4459911e00621f1c45907c51b6e2468906808316045f9403d8dc6010401e8839059a1b6a41cc8810dc520860c584dc900b26c436646df8b0216f236dc6db11921b7a371cbb30dc51f9600a82348f9702cc4c647b385ea226a3d0c8db02211e5632086430f2a272c174479580221fec175477580b603ac36788dd144d136e22a84da8eab0c3c1744733896a10cc4bc89468e0f0a2c471429589260a52382c19f00b611bc08b46e9892a060a081ca2702062372367c46f13b105260a489388cdf0d341a3829107d9194e18786b0851318640d1881707da0a2230cc347069a0a741f6460b881a02042b085dd17062c3a302c30f11050cee40b8939044e052c12741838b022d8a00cc1830fca006432942878c1a122430f42318af228aa10ac2f51399060e19d81830e0e1ccc4368877109e08c430582150eaa0a1c43287a102ee1f2c17a8a46850f06b41a682870e0e0fb41ff87ca842b08c4399819f019e30341a686050eea085458d86a90219182e30786090f960c5443c460580320b343d94231909e21dc399886d03061c1c11888650c9e21d42c086190f960fb43058755019e30340e28605104211c449e460b8c16213a30cc73310da21dc11888650c9e21d42c0864d10f2060c19f834100321ecc4958a2b05ea12143aa8795019e18640ac423183060d04427887710da1c1c1188879062a22bc3e5860f0cdd08c600c87b30dd208c43aa88770c12213c24a8183067e1ccc52786230af20bd43ca87cb105e) (q (ReplayFast.packedGroup 6 0x32c38182c503a20cdc39c824b04a62544112822b02aa1f9409384ce81071c6416a8780807f125401f831b062a04ac39f879d16260f0a01fc93506a2020c18d803e86a300fc18d831502561cfc17a879c807f00fc1d18075082610bc24a845b0bee2bd45d782bb03da035c0ee86e316fe2b341a88999084a12bc25880b9003a0aac0eb820d0c8e0d0c2ca85b302fa147c2b483bb09ba142405583c1113900fe01f87b7074704ac39f83ff0f3a234450c86a70efa20bc4648a3d0166008c37d4083852a02e423b403f95ea2ebc0418297051600fc3c7429588b61254537408380ea0e9c1d182bb03ba07b45d785f708b60a5424a8ad7075221bc42e850114b223645228521002e28545e6856306fa0dbc35280830db62d8c21683c90ced0ea622d83a910b21ba45f68b8e8753125422d8a4507521b2c0eb808316c615e415588e50f250ea622d8b3b01061ba214ac075074e0e8c15d81dd03da2ebc2fb845b101a217c43d887111b229145c0850116761c8c2cb852101062f34553856306fa0dbc35282950ced0e9e14c8b60874714d429f853910b20aec0f68baf11b2291414b886f14ea027c10f81d70d950d9e0cd808c85bb11ac02d81ad022a0d2c07488ae80f7102c0d7802080f3073c0f686b1177e1ca44578059042d01d61d483a7074601ec03c80750e02181441a875507d620a41d483a7074601ec03c807505ba1124227845b08be1a3440a83750ab61024248839f004e0f541eb84f509fe17542ef84c907e50b7641a882907ce0f9416e872f10290b7616e88290e0e210216ec2dd06ce0fa43a3881487d320d43c8882886cf0d9c41a83eb1052178c2fa876b108a20542d5854f06ba26f42894367906a20a41f383e50a6a156c526881485bb0f9c1f2835b105a0d9c29a855b05b90d9e1f583ed06ce009c2d385ad0bba0fa4238872705aa1f64149878887d320a41f483e7073e0dd43a845ad908216ac2b885ac8b4f0fac42085d5110e169c2d6c8450d3a18242ff84c306ea11ac21f43ed906a0fac414884107aa0f5c2ea85df0b5616b442286090bfe1ebc40a846b09fe0fb427a47078e0e10223b5c55b07520e9c1d1807b00f201d42fa85f9108a1a341ba88648923156c41483a9074e0e8c03d807900ea113c22d84910d191d1e41684090ab620a41f488f7072f0dd4235839689230dd42358409072d0fae1d483a7074601ec03c80750e0220a41f5845b092219243aa449189221f643b58844892320a41f5845b08be20543a3864d09210fae3d3882d109620f41d4807500f60e8c1d3807907d61c023d3c857102a210441487070e8f17dc1d4807500f601e41d183a70bf21a341ba85fb0f4e17d4422846b0f8e1934220874690af20a41d483a7074601ec03c80750f5e1c02425c649092120b6420870710511d5641e83eb90820fac1f287548f8f0ea41d383a300f601e403a85f50bf21f1c42246058a7214042fb86048eab16043aa44918922211240ec4f9014a13d23f0c4090bbd1f1e263868c8e8f1d1c3ec47af88be1e461f383e50e5d1dc626384408c0f02341f885ad0bb9037630380dc8a4717f429140df8c0e037a12dc61504b510c618a8430854b01fc15246c98ac21b2232bc16b166d194623789dc8c17192c3054435810210d226ac4d50ca1195626a865488e71354239447589aa11d20d8c4d5036106ce26a81b28957135425544fd89aa195a208c4d50821134626a84d0804313f401044f789ee008227dc4fb004113e627c802089eb13d401044ff89fe00820d5c1ab004106be0d78020832b06540104199833200820cdc19b0041130e2618020894f129c01044ed89da00820d6c1ad004111b6236802088d711ac010447188e20082277c4ef004113a62748020881f103c01044e789ce0082279c4f30041102e20580208813102401044e589ca0082270c4e10041132626480208997132c01044c5898a0082263c4c70041138e2718020895312a40104405880a0082324c649004106860d08020834b069401044df89be0082327c64f004113ae27580208c9b193401041a7834e00823b5cae910511a7600a801300161a723aac5490b7914be1ba852e8ea322fc416474785aa1c9a397c54f14991c1e24a8aec8d930a644dd460587ce0fac28e449987ee126426e404d8b02013430f43e18ed609221d6c1930ff21a445f74263846e1daa0f5c4270bda1b6c2168a5906ba0f8433b81e10d4a2b8a0cbc29301f7192c52f402183d61dc43c882d705a60b3439787e10f5e00843488293032e039c18c88f9145100863f087910042238c0d488d30e520d1458b865115ea0aec07d81f710ad00860f587e10f2229a4431886916c22714435860904c6181415581d103b21d1c4258987162e038c3f98341021a0444022805708922074239835d075a0082302c869019e0344064875110961d1c25181c10eaa1f1c1e1c2f50c45098e3f0879116c221ac43482630ea2291c5eb82f50f8d098e49280cf0c0a1f0415f8bbf01c60f0a0f5c79103d61d44433872f11120b3c16a87af0fc2074c15586c9051620ac10c82630e0e173c08e488990ce1cbc0f582cf0f5e07b4364486783d61d444bf879084ff0a3413f808c8203234c0f8810111b91bfe0418a6e842b26cc22c41eb842a07ac3c88869105e02e442584a310c6258440e81b90306219a10ac72f042a) (ReplayFast.packedGroup 6 0x48c04646a3819a031c363469d834a02321b3c46b06cd1a3611f82e88cdf068408b4669898a27621b3c409098e01ec30583670041146e14d851a8caf158414c89e08c6f12bc2638465116d003e007878c810b0d141a38085115d189618a809c88230c7c34488af035e0d32070c729035e00f204ec345068e066c457400f90a6038400787c30c4a027440b874d0f160f3c14983450e5226c40d7409d8fba03841e7809d0c4a290c1e9c1d303ea15741478218813b189407085790cd22064169876d03a60f3c147825305aa18dc04e83d30822195a334ca430c4a03842bc800f03a60f3c14785611166092c2eb8219010e070451f4659851e255232bc72b081e272402e88548c6f1514147872b0bee176c426805d0b2a140442a89c900aa2d6a312c7ab05921f740708579059a1db40e989ad051618141a640e1801e1f0c429860f01c21892302c2530496026c0b540e190a6003c3e1860f01c2188417a874d0c0a1db40e989ad05162c6c125816b0699181600787c310a6183c31082f50e9a205c1224591819e2572136c7b30f8505ae0b5826c848b0b343d540e190a616443ee80e1048a1cac36988d3063a0a041a245ff85ae1db2122c00f0f86183c122874d05ea1882122c5910fba205c33440e1909a038442885910fba003c3e185ff05ea1d3440b87ab046e30340cf8245069917fe5cf88548b23003c2ff43b187620ef42c840e181c21eac00787c30c1e181442a8a790c4b225c3ee4605801e1f0c30282f51255181e14781d306621ea44d680090e520c5c53646058e9a205c33687dc81c30384166876c81c318dc42a8605051e003c3e1860f1362187c310874d090a228c07046058cb2131430282c90fba189430346378c6e0b3c395805d0fba06b457f4637801e1f0c4d8874d12fe08de167872a801f003c3ee82470e56003c3ee8669061e19bc1a286570d21003e31b800f0c860c54192897682e70a0c2ed400f82e61a340078bb712ed05ce0b98853046e0baa300c19b035e023211bc17311a2215418787ab0c020bec25789bf10a905ce11b8853095e21540b986090a1b17d45cd417382e612042688be3011a1434346c7dd0c6f19b442a450d8d2206bc1a442378d1a003e31e82eb09020ba411687d502e6089c0468069147a12bc31b88530d3a1f7400781d9046e1bb435180b50e9a0bdc355400f85d61204174822d0faa05cc113808d00d228f435a81350dda003c28686a307aa289235ac2eb01660aaa355c595109a07140e9876d180a0af43d58945079e078c4fc46a3801e2c441ed86ed03b2094a34ec6911432280411388d30ff20234395874d035e09ac597468d8c822edc3d5831512c51a06007878c8cef0b243d5466d85aa0172335c72b0cd30b3c3d5466588120e7a331c40f004118960d786630e9a193c27d8853090a15e41498a2b10aa28043e182f50c49198e0d384a709f5181e344864f0526181c1a446598b1e16343ea46078526193c0cd808d0b5e182c26284e713fa176c2c787d484db09b404646058c92172420786450d121bbc3ee85ff91321f0a2f1c5610fc10906263864282cf0a2c0e9882f11de086401188f2811719bc1a281af047d003e162850d001e178c49086ed03b2022c035812502ce17fc129824907ae089c120809f011917fe3798be31085059e3ea87ef145a1bcc12440e18fba0bdc179874d0f860b14286800f0bc62484376808b02ce1be459580e08bc70b140ac815f02522d1a007c12d001d177e07581ad022a015c394895886c7120426840278812156c235837506c60e5c27f839f13ca009a1b1c64f035e066c30341eb86c61a8c1f5407580ea07aa2eac0751565079e03a81e68b6701d444e430180ea0c022d6c075163d09ee03a827a861b01d418645a780ea1a022c4c075142109f603a827c8ad301d456c451f80ea22f228ac075158d142603a8588875701d41d544cd80ea1962258c0750cc5124603a8676890701d435a447780ea19a21f9c0750cd90fb603a866a87d701d435543e980ea19921f3c2bf057a0c5c1f2c1bd03fd0f26167875e87870b5c38c43a9957a104c5608a20874706bc3944351810e29da198c9eb0f51053e48988cf092e0d6c238812788160e6208ec067047d0366162811d06860c643948067049208ac2c883b107b60362001c0cf00062ce206cc13902b5000e09380cf0106000c06c85790196034c37b81d10fd21f8c2c088c70fce29443f882530496053c0338155044a120c266808c81b3049c06780cb01a61bdc38f8993074d000e06781270e3e020c06580d30dee02e43f187e906620b143dd860f08c608140da87d30dce15241a883310a921fa42dc82c50f7607440da81ef1476070c11280030bea17e42fd87eb0fbe1e7c4948bbf11b209fc5e084cf00ce027c2c883b107b62a6a001c0750c1e118c10287d30dce1b6c2148a0514660d843eb855f0a5e1f7c06c82a700061452198c2c50f761fa43078463040a1f9c3f183a3066223841d3c2cf0f3d0cc60da87d30dce0cc21d1c7e3058a1eec3078463040a06d43e986e700220cc619883518a0217dc4978429054e007c00143318a721f8a093c0cf01060b5439b81270af2033c16a80d301961c0c16288990e39049e06782d501a6032c38182c50e3a049c39b82f30c1e0cc414789db0e690cc616a80cf0661049e06782d501a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4068818d08e2016c08a80d7010a17ec3a9874d089e273c467836b06b60f343aa83990a6a157c3ab83f50b361b7a0c6c0b90e9a1d244cf8752828f20bc39e413f88e228ba06dc0f700b90316241869905f1021610184b5027e0214101830305fe0bec31482370e9a1f0c3ee800f11061354175812507e1024e0628742810b080c25a82b1159a0b3c10182b1055e0214184830b05fe17ec429849d0c1212d422a809509ae29540a3843317720fb420c86b70566100c1e2861e810b021425a8093092e036a09fc2b11599036e22a88bf13f60dfc26b4093810a214c3fb86f504060c2418584b50bf604fc5dc4085858a02143ac82e7046a1d32042c37d085e11cc16284b5010a214c3858acd0e6e035c0cf89e8810b115425a85fb028e10bc0c680850126080c18180db090a125434087c285cf0b3439d42c584060bfc3f487dd0fc612545be40df85320d0a049c20306060bfc17d84b508aa17ec5858bb90bd21fa43e7875905d604941f8888314ce1cda042c4b508aa02141628b690aaa0fec58585c10b7a024c06f42c58bf62ee443d40858c52135404288090e1221ec16280da810b114c22a84b5164e05f4101830305fe0bec04283470f75021610182ff05f60b9c3a182cd010a1cea173c455096a2c9c0be848504060bfc17d82c50fd20d244f88798858b125400740db84060c2418582ff096a11542fd8a2b09b2025426b856b0b4e0fdc06d8b950a3d04fe30484b508aa12744548b6b176a28ac26b813f0ad60fdc23d851e856b0a144694095812a1362159c599160e1a3c15984d70936169a06fc455096a17ec0a3842f031a080c184830b0bd216b406f83cb08a5080e15a82e7059e0b2425a8629055a0b142268b01128e24c42bb87cf0fd21cdc41282990ac21b2402d890b04061a9c2be42e7859a0b3c48a86090c2a1de439b8b450f9d0b1616687790c122cca15ac5fb096a26fc4294095812a135a131c64f035a0d2a049c4b50125038614c80e10c9e0d1211ac44f0c120cd424a8ba3118e202a070c64f01c1059e39d882f01721d4c3ac874d02ce0ad411a80b104c50ad641781d3001207b447580fd01ce10f211ac82f03a61b34068823484c70afc4948af5057a07743ad80e11712298a11ac28b004600a44728217049207c415a8573121208d20b3c49508b62d8c489896502ce1d3c3a487750e29059e3a98579092a118c2c085870eae0b143a481670a6a156c2fb891304c50b1624a896482cf1cf416a87430eae0a4c07b8749047a074c417800911ca2f640b3824b04a601bc1d984790469098e36a87450ab6158403a873a847b0b5c39d423b859e1cfa11cc4b10d7d04ae095873e845b07d45eb414d939604bc04640f181860d84078823a82972964450861f0bce144c11d835f0b650526148806504a50476166877a80db0b1403683b3077a19ec363822d00d607641f0406d823a27c40a5814900da203c096854b00ce272a036c2c500da056c09481250d8e00bc1df802304a6089c1e880a90119052e08e82c516ba23fc0a58129159e0eb208ec14d11fe08e41ed880f08fa08f44f1811d02ad08f60a688ff02aa14aa11cc14d11fe08f44b3823f06260bb411c852a847b0cd4173814d05da08f4131414d825a0534407426384c60cec295414d858a04a40a686c686270b14129806b16221b1a188c46913110b9e16287eb047e019c18887f906261a4429582e7025204b436383bf101d14ae1628afb02ad11a631985bb08d21fac295885510561a2c43f87d10c1e25d41558afb0196264c35881ed0cde0cfc1a08217013225ec527864f01b21e6a295c7eb10fe14ac2dd830f123611a434d8653057607c44848b77016a2e84363815d00520aaa295c7eb0eb61f445b389b10b7614ac43e864f0c0e1e6a337c72913de20ca295c60f0a5518ce23489a48b7711a439c82cf0f7114762a485810851097e3278afe80fb0db4280835d089a273c5ab851d0a7618cc1c0816504be15b42dd807c88d321fc35a882710e61c0442a86b5104e016c234844908b619bc3ad84a307fe189c3e882f70fd61e6c41781b90516271c49c83b10cf111a635a882700b6215438384690cde1d6c37486ae8cdf033c33746af8d6a209c02d86ef06b61c1c234875510fa1abc42a887306c20d7c40887110e5e02e44e387511226109c0da850310c21624440472f8d6a209c38386af0e5e21fa3aac56108120e82234c85510e61bbc1b0835f08d21d6c24b887f14b2269c3a8c8110e2202e44e38907084e06d43a3c4170b6510d636780eb08691c1e35a882710aa11c423788610e0e11a43ad8497122602e43a3887e886b10d42c2474790aa11a43ad84970e5f21cc39387018b021c02393c9b5076d1c1e35a882710e61524380c87d03721e6a377c6b5104e215437786af0e0221fa357c05b0a6a21cc29c854910fa1c1c357872703de271c5a78117086a0232393c8730a9221f429c853500b6086c10e8ba1000a03245a7470783e6240a380c47108de12544b888608ddf11a43ad887310aa1bbc37cc425085a02e44da89f68ddf2154374c4a310fd1ad635a887e8dc7117c2a7835d0a26281428c83650bda141400d80bd084a199c24784a109051ad642a845f10e60d743cd885512fe20bc3ad80b9094610b2357c5f70bf21abc0fa894910c11aae06480e3126d048e07180c7124e) (q (ReplayFast.packedGroup 6 0xce43cc4209822601d418d879b061e1dfc30a85f50e52023c17d878d0f061b7426a8799092a0aac05c8793052a293c17a857f0b0e1cf4318862f085a034c5408595028a1acc2d1820888f7044c03a831b0f36114c187877f0c2a1e3423d864f0f321e5c15580b90f2625042c082f50e7a033c069851d16c61acc0a2848500f200043ae447b822601d418c831b0f360c3c3bf86150bea1ca417d878d069a0fc405387970c6212bc27d848505561e6405c8a1d16c511661f8834c88a7044c03a830f0efe1e343cc82ab01960ffc39e407580ea10f65d582aa886724fc1a2441982d202321fbc19b07e10f863c680d701d6061a03ac78d02261e0c36e8799055602e415d879307c21cf406780d30e321acc35881f903ee1d742fb8547122e1fe43bf80010c1e12144898a3300e90f863cc82ab01721e341fb878f08260f821fbc1130f321e3409d82bb146a288c1f6c3ff0efd0f86456878c87af14d439482e317b214e446142e383ea157c17143d18c9e178a04bc09704f90f2e48d8b9705750c0e4578302878b113c3c743bf83ba29c40fa419183f2156c29741138f1a044c0c843ad88e20a5a1b4ca4908e1044e3c082d30f02020c1b4875d164a016c3368b1715321e6c3cc832508e212540898b5e86d30da43c082ab0172000c3cc873d05ee2b6a1b4c45b06d106463c0819107590eee0e2845f0f321e4c24a86ba875b0b4c3ae437f856e252423680d101921acc0fc837912d906463c387810cda020c3cd8a5b000e17e422f86dd0f260d740c8854f00f906463cc8007085e232c48d8797064a16040c8811312850da604187810892113c22f878f000e1e1c4ac894902aa0a5a07fc4b30c2603fc130809502c2169a1b1c44f08be1c643c785df0f0d0d5e1ad88e686ab150c50b433b811e1ca2189c189107d0c1e3bf878d0662192c32785cd0f36088c44182f50e790c0e32682ff8c020d2a152c7290682103415242e386321ca445789c0820f158408342df8062045a160c28f0f290ade236898285370e642048564824f023408281ab024e04541b58ad4852f0adc138808d020a0b020aac0f700ba296c4c4407383560154054811700e6055427f413788160a5a091c4910981041e02d84710cc9019616f85eb05c5001e00380eb020e11bc0328379125101960038065053625cc0f880c90245019614d800701d6111c0bc830311d6019437683b905fe134436686f1019e249a032c00701d604dc29e8064826f001c07581f1057d019600380eb088e0c0c14d803d00ca003c31d865480cb0bfc00380eb026e0194574875b121e1d041818a490eb10bfe003810708de03ac17f82c512510bfe1818497026e001c57480eb088e18dc2344107800e25b4183800705fe03ac4c1810711d62a641ac4307800e03444c142ff8536001c075811500b601544a481f103ea0bfc04643038536001c075846d129207c40fa82ed0b0a023408082ff82f20de422042ed80aa0b060d58114853725640034137800e019407588eb007a281c4c187dd08da11bc3eb87e314fe1fa2091c98308da03ac09180b707fa05c42408363121e04da032c0eb11d600f40328a07131d019607588eb00ca0bc41798799120220ba032c0eb01ee0174234890f13721f3a016cae90eb5001e00381ed06061e3a003c29b05fe1e3c0168a6b100e2724146800703a60192003c00706d101961d983d700d2174a016c78f05360bfc176803306ae00b410b896f04fe1bc4160402d8f1e0bfc176802d10ba01940fa402d853600b41ad8859051e11643ca881f0a02283c289429b860e21743c782ff053625fc4e4874f10be015401a86d701c629ac064810d0f8a26c40d5403581a200d214dc1cd05350c1e3c7806503ea0c0e17f880705da27245df896f17821b5a032c5b906060bfc2b1805b14b62f045de882e806b019401a430385fe272402a878f051a23b217fc03d0fbe036c43042fd88da1dc2162c2c50f0e0b9e064882e858b0b143de82e7104e0bb42b1821f0f0e296c13f42ed80aa2722173c03d0fae2ba440c429b96aa0a6c4e442c58f7a0b1415580d10d5a07b448642c5807a1f5c07b80551392017441342b5809e280a01ec6ab00790a5e2078562807b2cec01e41d78056200a081c1a9068501ce03984fe8203016c2388114807b040c01e82b5020105fe22b836d0a8a17dc1834103820605fc0f888d303ae045402a8211042b1ca41a141d782fe07c446980e7056e22bc1a1417f8a82085410b4103820611240eb82e708da1934327847109e60a5c1a182fb0e520c3c02a89d7042e087c0f682b70a6a043405c8029058a0bb417e817f10322144291885485fb1a8c063860914ae005a0bfc39102fe1d6c1aa875685db21744308a8d0f8905fe1c8817e852f0a5c19f854c85cf0bb417382970cde11ca173c2e702060a6406f8729061e015410b821f03da0adc2e8810d13ae00a43558c0d05661c8a176c2ed05321e52176c2e7052e272426a42e782060d0c18d84d4858b21ec43f88250a46217a159c8050dc9085602a872902020d0a0ebc1f5108e075c4d9821683af211c10a81f50fe6020448d86ab039e075c4a4831b077616d402142b18356066404642af8356102c0104237819e0d1c1a6815902e20fc211ac40909fd080e1678714831b1b3417e87a2828f02143ac82c9059a1d0c39d81ad028e) (ReplayFast.packedGroup 6 0x3bc012877d00ea00bc05c879300e616042a48727084626d446f40738f260cd401780b9004a1df42fd8797118e01cc39e82ab038a037c144834d0efe1fe4150860f109e14044ad841f0be5037e39e802f017200943be864f0c9612543cd80850f1e24143c38705010501ce19a88c70f2e081401780b9004a1df405f871900e61e6c1f681770556193c592808502661e3c07289e7016e08fc23c812f01be0ba442784d10d4e0e2c4fa810b043901ce01780bf0e320cd446380fb0f2d00be0178a41005e2354012877d0e7a01cc041c2cf0e3101ce017811300c6061c0ef879b010601cc3cb8c0d019e230c09f81450a39077e3268625013a1dfc34482f516361cf204bc5bf012e16f20c3cadb005e018c0398797030e185c10287830e7a0aac06580d30d6606d43c98525076a18842a4851d07d6252c1b086870395061e0e288c30a92252c4a04113804a01d43be407380e61e6c0898ae90f01044e039879b00c600bc041864f17e1020e0d384a50e7901ce012877d0bf601cc3c784130106044c30081ad0c161c642578a668227018c04182990c920d32041c6490b7200bc0418b63090a128c39e81a1022501ce324802f098e01cc041846d16c6121425184f903421cf2039c649098e018c012877d0532182c30082cf06961c64344846d081e01ca089c73d0f2e00943be82c9046e1e02077c2cd0eb9018e031875c80eb0b243c04063804a0b343be402f943a00bc2bf8792809b0a8c338402f8f2e013438c80250efa0b34164875d0f02231c017864f035a0d32017c0250efa0b343ae8063009a1c642fd87830dba02143c786db005e24644cc83eb0a120d6c1ae83610a16105c350850f0f0e19741b7888103ca1482031c063092a1e6c3cb804d0e3200943be85fb0f061b7436d802f1232266448983eb0a120d6c1ae83610a1e142c20b878f0d421e1c32e836f00ea148416688810eb901d6012877d03ba077c0f2875d0b5614c2031c79b0f2e192402687190af200943be82cd05921d743c088c7035a0f441a58689081e01cc0a2846d119a1e3a026c025059e1df2017c49f158500960128787041201d401785590a9e0132017c063005e00943c3820900ea07143c6811307861d7407088c30f2e1e641ae838480c703bc3cd811300c60c3c3bf86150e52023c17d85f5005e00943c3820900ea07143c687830dba00f41bf875d0f1e15643c98145082618bc31884250a32145c2b682c30bde28843cc861d04b5018e0c387190f1a00943c3811301de1e6c01781ad041201d43c186dd06a20d0c3cb82a90f261e6403185810dc5061e017820900ea044c1a887970f32061c1a182d70eba083445782b901da2c920c3c78d004a1e1c017820900ea044c0d3873d017e128c16b842b009903be01781130c9a29e2017c0250f0e1e34089802f0f360c6c15d8af50f3210cc3c9864b07c61e5a026c8c30eb900be017804d01ae082403a878d040a2c940778186809b044c484877f0c2a009415e82bf05f624543c7802f007a07d423a8379088900be0128787041201d43c683bb0eb9009608980250e3200f43ae81ff009a082403a81c50f1a00bc3cd87930aa21e6424a83b70b021e5c3258431060e23a2017c0250e3207fc02683e1057900960ff82bd0f1a00943c784130bf207fc0268113055a035c132891b0f3200fc26d879a804b082403a81ff148a1694359802f004a0a9414f8718854b11bc4c5429f85ae07fc5228209164a01d20ffc04d041201d4089831706320a7c15281db0e320b5c3ae8b2505c6073c0ff897283b7234c0ed42a582260c6c3cd830f0efe0bec152429f809a044c18d879b061e1dfc17d829f054b2a3c3c7429f82260d0418d879b061e1dfc30a85f50e520c6418b82fb041201d40ed829f14ae1e5c206836311860f5c15280590ac2270c28083d915960e6a1b1c2650e310a7e38c811305c609920edc1050d9d01361048075038a044c14f83f105f60c6c187879b0efe18540ed864f0f321e5c52b836305c612143ae804d0f25076e08983f10e52076c235807b095e044c18d879b061e1dfc30a850c83ff044c18d879b061e1dfc30a8729062e0bec52b81ff0a361e5a1f8c1db053e1c641048075148a0b5c59241db841201d415481da86c7044c17d831b062e0c3c3cd86010efe000430a875d05c6038451b41db8f1e0a7c08981db062e0c6430083630f2e193c22c436382260c6c3cd85f90f1a1e0c36e83390f31076e3c7871902260d443cb836303b61e6a1b1c78d022619343cc83471642069c39e43518c9e0d1c1fb834483b7076c3cc426585ae1d720edc78f0e321e340898b210e7a069c1a1806384f21cf430485b9041201d408987930b0214dc2d282bb0c3e246c0ed8265090a0d44031429f841201d43c681130f061b7401e84710bbe06b43c785f906c6193c32687990f2e1e6c19c834306a2049c14f82650572038c1f88117004a169435943f18f1a02e41c880cf0e79049e20984710102015c0938801022d0ce630482fb0e5218c4317808f097612f419c4363835a11c42ef8347069a0c6c18c8729014e0abc5f084fe84131e34089844908c6116c1b1407580ea0824089830f0efe1ca40d1873d0f1a0ffc3cc4209822601d418c831b0f36114c187877f0c2a17d4394808f05f61e343c186dd08f608241a683f10f2e18c43178aa30966))) (q (ReplayFast.packedGroup 6 0x920e8c1d100490986147802484930a440124227861e2f5c219890881b32144044c089044e03643f342278e6a04c443d82270f6a06b401286fd0e961e2c3e683ff0eae033c60687c1174e164407184eb1299089e00682cd0eed04c643d80d90fce21bc22d8735001a1ddc52981d306ba208c1b08495045e20243848a59004a1bf40988913154e109c42e83eb0bca105c32e82490fe904c639a845b10de00343bb8a53004a1bf40e9835d104602e420f82ab174e089c124813110b909260068777046e19442378bc704c21ed2098c13117861ccc43e42278bee17e4328885c83a705745f6891882bb125450f891882630b343da40d9801a303a044c00d05ae1dda006c0890e6a003406c81310fce08b44994131844e022609880d8806b0c9448d401788be284a006c15d0e6a00343ab887b10a2128c00b87b505921f9c1248035145621f201ac15d0e6a005c3da82c901b20b64044826e802f057439a887b001a1d5c42884a3007a001c3f3844f05ee017443e89d31392005c1ad80350049005e0ae873501b229ac19286b1002d04c601281d30dfa04c415583b1019224e400b426f804a04c606c81d30dfa0aac0648017045224e433c82ef051a04c2124c0d90af20cd401288c705ce1bf433c801682bb03dc06c800d05aa0b3c3f387b5023e0c3c155843d01aa24245e8869b005205745bb420d8cf200920ffc64d06362ebc0ff8642823f074c01240d98f9a00343ab887b07fe2142006c20d0e6a003416a87e6801b003443e885110f6182408f84d5106e2c6c06c86f302d60d8a08fc1a701b30cd41068735004a231c41781d31246032c06c8932801b083439a885105aa1f9c006809d10f6047c3e6860f04921a245278579004a074c4b34249801a083439a82d50fce231c1a1411f862a268a006c87b02fa083439a82490fce1fe40d381a3050a21445a084af001a047c3e6826f0c1e0d8e527857909e20092033c06700490926106822785aa1cd2074c0e9020108364bf802483ab089c012413d842e086402d8562823f191c31f868909f902be1248024812b0754012401d882a12cc30983a50bea18b42cf8abb02c20834553807b06c6025426c83e90ce619f400e813d015e1974562811e86c711945ac43558c222be2152c1ad0c9a0a92141c28300490d2e0d6825f84be009209ac78502690cde1668716813b193404e430b935a009204ec4110139066e012878b033606bc34883098e520d12183c3370e3d0c0e56683bf153d0b7e1b6829e85bb163c01242c388660af215fc40700490aa62ad886c854b1b4c01241d983b20092117c35f13a228ca098c131045e023212bc5c304ae16f2151c8a700490a7e2fb895e8473102411c417382e60092024c4b908ca012423b429388fa0082145c343150e234a144c2d50e6109a616a872c84cb112c405426186d62a1212dc3af077212aa120c5f70b2508e61588020846f03ac15e8af5086a015c394421d8db608e425f408b81160092106c261012a0fca104c78b0049080e2a9846106ba030403a842483ff132c18141e7852600920efc1b70395065637882ba82cf0e7c1e6839d014a0b7a0a5c09504c20fba0a3c4bd08a20ea432d83f2827f187c306814a8267125405d8287029504be204855b072d044e24181b50ccd03be1ca805e80831d4c3ac820500821cfc0b380248083080c3a6860f0b020b64527804101bf20bc01240418172032406886cd039e037c020874881bf06b4156805b0202037c03f80e90d521d3c32681470b75037e457834d042e0d0c3268984814f0d3404bc28b0049020e280803915d201f203dc487084901ce20a848f0849018e0ca869c805f2a9c2d94025804a1e1c3cc80df0f1900963c68799025e00bc012877d08de020a017c0630f1a1e64099802f08c61c6403d879b027e0dd4328843f0986077c3cc878d0266025c3bf80730f0200bc2318719035a044c3fd84ad02ee272c05384fe812f03bc039878105ea025a0efc0630f1a1e6403d879b027e0dd421f883900e61e04099802f08c61c640d6840509fe0f5446d843a80f701cc3c0878d0f3204cc031807a827f01cc3c08133005e118c38c81ad01de182409f873d05ea1dfc30c8347157e1e5a09fc0730f0204cc089409782261cf2031c0630f3204cc3c6406380e61e04326864f0f321e6c3cb813f012e157c0314097804a1df4166859b0a6a01cc012877d0dba1e4c2c08ba506160c2404b413f83be01cc3c0864f0f2e19343cd80250efa079c1b581ff0eba0b3c38c81ad00b604fc08080c901d22c94457821e83ff17ec1aa41e783be10fc03987810c9e1e5c326879b0f3218242578aaa83bf01cc3c087990c9e1934077837502261cf417a877f0a5e21b442d862b077a0bbc38980b5107101ee23584c7048201ec34440ef8f1a01cc3c0879901be00bc09987870892118c22787190f1e06b4077879b0c9a0d9c263807b0d120b741a582690c8903be03987810f1a1e64099802f08c61c640d6844f0f1e112406f8787004a1df40ef87970c9e102427f80210986195c07741df8f322e7c3c9418788e206b408b41458b72231c2b085d68267116c017412f878a00ba089c78d034e00943be802f08c61c64067813f01dd042e2de825704f903ee52c861f0b0e120a06fc45f005d01d62f6841716ea079a039c02505921df2017c0250efa) (q (ReplayFast.packedGroup 6 0xaca036c87f0aa216e42c0806d0012128c3d989b70fa2116c23180ad0e7101b643f83e900da13543e881a70c1e187c24280010b22033c1ca41318b02128c09f41278a7215242d5841082470bd447840418d1a092412540358af2092a008c3fb08ca0e1a004c74d001201043a080110e862ba416982c90eb61cec01a873e8023048c38a80410e8200443ac80090ea6160420f873f059a1cec0988133024e073c10d80db0e9104ce020874102461c54004841f0e7e0b34012873a826301043a081230e2a002420f873f059a1cec0f78025024f0024020874102461c5420f873f059a0632091c0410e82002416a82d7059e1d0c39d822d0e7d010602087590c1e00445c28752808301043ad81230e7e0b241678743054a1c52091c0410eb6048c38a82d505ae1d0c0ff873a824701043ad87590c1e004415282e712821d4a020c01115d21d0c091873f059a010439d41238012049c39d82d70e2a048c3a782b7129203240688b92824f004457480410e85048e0088ae90e8617d43ac80090e8a1b540d687f3067204861248342820716044db40ef8172108c15581c50709036e2a4896b17da2812008c0ef0e862ba43ad80db0e7603bc3a182d50e2a00243ab855d0022098415a810281df1d5c00480db0e760dc4077871507da040e01286cc81df08ec06d873b0eae0a64004855d03ea289c3a4821901c207143ac8495120a1d4a06dc7570eb2002416982d7059a1d0c38a873f0fe6020403f829d035229d43ad860901de0bec19887530c9e036c3a4891503b61d3a077c0090fe60a7408140db88b61d642a880b386ba074a056c1ad06c502ae13085e2801300243ac403f96a2049c046402d80fe049a004c0090e860b5438a802d122202ac077402d805a1254059402d80121d0c077802d0e9e00243a182d50e2a00fc48880ab81b602ac3ad403f807e14e43a9403f80121d0c574875b007e226431087411572243c0ee80d704822b342ca8b90805b00243a182d50e2a02b41bc81210e7e0bf4016412180121d0c01f87490a760b5438a82cd0cbe1cea056c0090e860b5438a842f015900fe004874305aa1c5401f845b089e117c3a78749015b02b4077c2c90e7d02b6003815512b20eb44a4403f80121d0c16a8715015a24443308579007d02b605680b380121d0c574875b05aa1c54164873f015623c43a040ad891a127c24a80090e862ba43ad82d50e2a17dc3a282d305921cec39f8007023e2ebc52d82b1011a09fc02a821703ba049c3a48353089a05fc2838165024502ae19282eb162e0ee41f68a5b026900fe32f811f055616041f680c90eae1b34130820c801302ac01f8759001218243a98539149e06b412f89570ead02ae38a823b01561d04187803f0eb200243048bd70ea60774527835117121d5a055c03f0eb2002430485f70daa1d4c29c8501054e14ec28986210c3e28cc1b0841d091a17cc28a82db177500fe3ac80ab007e1d5a055c753015a1c542bc87590afe161c05580df047902ae38a84630bee1d64004874501721b6c1d584b10d2e19fc055811f047902ae38a846301721b6c0f386090496094c110802901aa02ac05880b301de0fbc04d858506a20bac39f849502c21d0415081210d8903be36d81e70c120cd412f8343092a0a540b0899905f60be409085f105c902b62bc87590012182419a85f70e8a1b5407b87530a7214042bf858707da079c05680c90d9a06d40e8820d04961d0411288d304be125422d81d3054e0d8421540ad87da037c155873b03a21b344c384308013002438a875b086a116c3ac8495032e04c429f803f136e1d4a01fc5810ea500263ad843508b61d643a286d500121cfc01f831b15c22bd439d854708661d4c325813280130b2c39d87590eb610d415680f708b6125404b811f01be002405c8b0316c61d3c2bc824b04a60f0c35386cd042e086405880ad013203bc22241338eae160409944358c9a10d453c873e886b0b3404e873a88630b3439f442b81fe16ca20fca3906c50796234897c82ef07940bb829d047d0f9616e8ab083cb0d1c4ef817683c307940f0875e849b21e41f2824c849f29d4327841710fe0d0c18b8729061e1f444d8875b10aa125430f80670af20a1412783b3077a08ac2558afb02bd105e20b887f0c1e29943e844178c12185453287ce882300343bb43f3802a0fca206c5390a920f4c06c4407882e02f42134405823e1dca1fbc1e706890fce009800b05aa1c0a144c2890fc5000e1ff80030e850b9e1798bb0804b0b9c012428b8516009215ac2b500490b06160802480db01b401243f18cb200920a4c14900490f4e1e9802487df18140124247848e00921f6c6fd00490fae49c802484ff09fc01243e9902e00920cbc19700490f8e43a802487c31af401243d9950e00921ebcbc100490f563ff8024879b28ec01243c5899e00920dcc1b900490f0e472802487772b7c01243b9947a00921dac96f00490ebe528802487532eb401243a5969a00921cfcaff00490e5e3ed8024872b1f04012438b925a00921bfc69100490d9e452802486c71d2c0124291923a0092147c8ef00490a364648024844b0894012424384860092140c281004908ae115802480d701ac012422984520092142c89f004909361268024849f093c012406980d20092125c24b0049094e129802484df163401241cd839a) (ReplayFast.packedGroup 6 0x1b2150c31f00d90a7618e806c85370cac0364295865a01b2148c31500d909de18d806c84cf16bc036424f8b5201b2120c5ab00d908f631e806c84770c9403642398c9601b210ecabd0439059e2f685888107180c041407d8c0601f202bc05702cd08be24f822e845b00f41f340118aaa00420f5c34f03d5088e238823880f7105403d421b892e0c4a0bfc11f02fd080614c83d083ff1bcc1f741e9801a09da0f2c2d5074d0066169801883b7013c3ee41cd8fbe1b9c3f187d7103e113c03e406380c600220e4c4c500d9034616182ba812b165c2ce868e809f290c42682d50e56072406880d90cda01b40ed867704c2140400381cd0dda013c04a8217058207741a9881881a3213416a872b0392076c336806d066a16e416487ab039a1bb400780d109fa27240ac8563075107360e681ed16aa2efc13f41db8cee0cd40ed866d00da001c4038ba901c6077400782bd16ae206427e83ac83b719b403682c90f56001c4038a6b139207743e1800f0c92214c4dc860f135e2d5c00482a31031072616a872b0cda01b433b81f51392201c03f8055076a0f5c37641b38c9201b20d3c4c700d9027606f809d0172213443881a70529027604e806d109a21c430481a701be033c4588008834f00f41f6811f004a197c36582f50f9206860be83e281030204036831b14b621c44d8800906fe220a040c84d0c5200f443889b100120fb40cf8c0d019e0e541f481d10b2213543658081130e1fca0cec5f50bf217ec0368859178a1ec200ec4870039020614e81a300fe020408a88950686105c1878a4f0af20f141d983bd0955065e18782bb148a0ba40e086cb03b229740a4419585ae1dca0c6c015022a088c426417f812e02ba0bec17d07d6025c1d8820c82fb08a41ec820103850566238815882bf057c004415980ae06ac08b415581c62532013c64f004d053e04c810c824f056400441158c9e1ea41d18350820b0b343d840fd851a025c4a780ae81472bf43f440a185760af40fd8418802b19b43f1401388da132449d400b802a002c00983f315620d64083409394561fa202ec0930ec501461678716809702e40678969001100ce05c80cf1226125c00440198eda0cd459c826715d201b400c8761064a29ca00cc3351672099c019800900322ba457b804b0ede1dcc3bc84490db20bcc02883690ed10146179806d0bf2033c2a7801700fa12141ea88d680971dcc19a8b3904ce1de400c844908da2524237876d112602cc3b440338032099c19a8b390066012c236846f0eda1da4574806d092e03ac31b844680971db43b7801908920cd459c804b08e21da43b9841306ba1094251877880971dbc00c847304ce2ba4036804b0ef20ffc3b08325122d012e24b818915d201b420980330032112413383351672235c02b84dd07ea012c0a7842501720d6c1cd855b0ef21dcc3fe8726809714d43b981270a5100ce00c844904ce012c3b785f90eda2ba4036803306d62b54487404b8032099c19a8b39129211bc21c876d06f22ba4293806d141600ce3b083ff0ef1006613383351672055400c8987009600cc06780d10eda00243608ae900da0144040805d0ede03ac08a817d0562116c22184970ce901763b98019085e0dec19a8b3900661db41338155130e03443608ae900da014406780090172012c4cf814f0ed1014604681f7032900ce3b683351672099c4c1876f00661da422b866d00321dcc29c85f70db201f2019c2670cda01b400c83351672261c3b9853913060dec3b7804b022e00cc0d08831033a1de422a876d065606540e9827306b619041cc839d0ba213f2019c2ab04ce19b40368335167200644c3877313060dec025811702aa071402882b10656169431a80330535014619a81b3014a0d5c1cc404b8032099c19a8b3902aa012c028876900ba0de44c184410eda033c574800900da0bf424b863680bb1dbc00c83351672099c0aa804b00a21da40ee8b570ee50146028810503ee1b02025c2670576012c00c87730a720cd459c826712921dbc2fb82d50ed2115c02e87690ee61b6403e876c8097099c19a8b3902aa014408286c1164a2d9200cc267066a2ce40aa80190096028408281fb100e0aec360827503d20e3c29940a180960064133833516722a6436088f503f2035c07582bb0ede028405c80cf0eda0024227841315d201b446b83210c7218f455782ae8143099c19a8b3915322d22025c2d501420cd459c80d10032014408b826711ae067400489830ede06ac22a80a501461dcc3bc876d09460bdc02585350a92049c1d084110bb20d6c2bc8b4280971dcc0e9835b136e0e842ad87fc8033099c19a8b3905aa1da402580190ee6028446b819d00121de453d876c8033099c08b8383022a034436080eb0eda07e41bb8ae9003201b2025c267066a2ce416a804b11ae028602e806c8097099c19a8b3902aa020402580a101fa25344c180e306ee1b040fc8885057614cc00c8567065e171410640fd819203f447a86c082cb19a4036415d8342002209fc82b001100fe238805b007d04d61588117022201544cd4133872e2f3a03ac49502ba10940e4807480db0c4403687ea8263101c098411d834e0022036c06d023a1ee2036c4690ef601b442a411d88d20472036c87310fe01b443e81e703ca1ce41f683310c9e093c0cf834111a60aec58b829103ee)))) (q (q (ReplayFast.packedGroup 6 0x294c0678279032e0cfc0fa80450556071410582cd03ba0aec3d841f5819e0aac0d6811709d6090c0af419781f21cc406780150fc606b41a38197002a1f8c07c8731019e0aac092809d160a0dfa0cbc1ad08e21e840c34195841e13fa092c0150fc603e4398834b032e065430480150fc603e439881250f920c3c0bb823f0f620cfc1a08085109a21645278579041a0fb436580c901ca043405b809906cd04964d881f5002a1f8c07c8731033e033c15581d1024a1f2410a80810f610856166877283eb03e4398865f002a1f8c14c81950c1203e4398849d07da009436589af14560bd42bc820d0f91065e07c8731002a1f8c0cb82630686067c4d8828b0f91065e00a81e70fc5065600a87e301f21cc40c6c23902c7058c09a83f682c706a41cf41538c121224259814a81f300543f182cf0f62054c07c884d07fe1f241878b2110b20e5c3008bd1032903e64268227059e1ec40a980150fc6063415384630c9e21bc30482fb14ae065c21785f5137e0d5416b8773080a037c0fa8929043a02e414680d702c6011407c419781ee22ec5ce82810555063600a87e302a604741a180970329054e16787b1044e00543f1828105260c4c4268495031a0aac0f3823104a6054c0338214831b0a04149884d092a0b3c3d882270626063415580b9002a1f8c30482f516061f2442c83d9032e20ca149c28105560b3c3d880150fc609dc14986b103290a4e16787b1002a1f8c13b82bd016202e41408467173a1b2c24e8029109a0b5c3b98b630af2025c129428185ae1012092c0150fc60f640ec81250d96019c0948008824b272c092808c849304d41a14227852600543f1822705020a4409a87c9049226c40d1834c850300543f18345068e0a041bf8843032626c417587c8844f0a4c00a87e30c120b3c3d882270f920ae417a89ae857308240c981a306fe0c22152c1a301190a4e00a87e305360a941048292843b0aac05c884d08c62bbc10e42a5802a1f8c3008317052501be1ef806e85370d141a382810c0106be0d78b18851308ec15e427385360aea050c29b0141013e11d8b22802b0cd41448871002a1f2413983ff009d005619a801505120b243d8823b07da0ee458b86ca853b0a8c13741d5854a0752149c2cf0f6109ce32f801884df0494175425180ce02320a5c1610295084e2fc85fb000e1eda066c0cf0555031e1b7829e80d7223c47a8209042613ac063872300d603340af40c7911e031c086815f01321fca109c11116e2084a068c27701a107560ea82e88427031c3914211878207aa0e7c1cf0b61083e00280210bb611f4165823c8213069c1614055859a1eda002c3db0642001402a85c50b8e172c2e4811f0432087c139809301460ac410780cf02120a4c4ff420f81be0c82049c60104bd0156049864f00aa06ca049c20f0696024a02ac579090a0152049c26f000a0f6c2bc848500aa024c23e82c2841f001419080a30c9e0a6412f860109de177418f82710615075e08e834c82a310043f4413585420a74046405580aa076a083c5610812193c46040e1859e1eda051c1e505a21c7a049ca95059229f2002c321012600141308134800b0c842fb8107000a038405180930af21214144853904c205442ca85c5077e08620bdc1b3058505460a88a2b0585054651581b2820f001407083db08fa041a09ac55d03ea0862070c0e10641041e13783f314f9024e08f8320800b00140838321007a12140ed8007089e00f42bc8055053604d2002c107064200f42bc848509be13ac0ed811f000a01565748092800b0a6c14a808d000a015410f85c50585041e1908007085e0544002891b06f6041c162820f02f613b427484eb0a9a00f40ed891b0af201541c181d7043e1714159853b0029075e0e281d7039e2a24365417b864205440bd80d71236001c217837b020e0b141b684570bf200f44e781da841f0c840a8891b000e10bc1bd8107058a0db422b85f9095e137c128817b85da155a0a8c321000e00f424280870332039c15c889b02020b1422b821103b605440bd84df026b260405c813482a30544086820f05550846073819907b6084426f832502f5084619080e711360ae40cc83db16a2084c108832502f6138c04384e1055e17742b882e686430c841a5832780320c841ed8579090a1fa43b1841b04de1f8c53e855108fa076c4db8449089e27cc3ef432588fe27fa190c32500a20c8459c432580a22ce408a871a86430b5c08a875e863f158406f89a905190146166805085df1f8c2c080da856b02fc251896082b7019c0ad41a584760ad2096c22907d604b417740a98b2a0aca02cc1a500b2102c03380a8863b034c06586f685bf0a5416042dd84de05ca0d8c59505be09020abc2dd14f904ee09d81b081ab04ec06a406f827601ba004c1570011056e0ad8008834b0694004431b8952002218ac4a70011064e0c9800880cf019c004406b80d600220a8c15100110336066800881a7034c004415382a600220d1c1a30011067e0cf8008818f031c00440cb81960022067c0cf001104b60968008824b0494004412982520022189c62909a90c46314865485fb18a419742f38c520cca173c6290b6d0b6e31485b4859718a4269406d8c8e01b2161c63f00d90b06321806c856b190403642b38c8a01b2157c4cb00d90a9e326806c854b0c9c03642a38652) (q (ReplayFast.packedGroup 6 0xa9c09a823d081e0afc16e8ab0802f001400a80170b021524153803f00c201943d98760802f0054002858105221d84307862105ea005a039c27707910196153808a807f0a9c01f406385ae013a02cc0bf0305013e02c8005054e013c068871a80c304741a4404f809e001202cc005066e013e15381ad010100fe13c837f0b7e0abc0544017800a04741538080801704e41d88252800b00140ed82d500c2005401f81a700161cdc0518017001a06cc08f810900b61c3c04686c3081e01a424284a300c613ea00bc00b000a076c16a801500c200fc05185b9023e042402d827f011a0374031806701be094c05780d301960ec42b98703141204b418d813902b5002e00a8061000a00fc217800702a200fc0ed800b036601f4006400b885e001c23681a703b6013c006826100b2019408289b90016128c00b85e08017069c236800d00ca04144dc815d001613e4242801680cb06ac33140598812039c2f1400b801a10bc003820500161782027c07d03b500fe0ed82d5040a01940d9800d007e1cdc39082690b02113c08b88990d861c74039823b013209bc0ab827f00b100fe04180070826113c2fc854916fe02ac406813700b6013c48f803e8157001c06281368107054403ec099026d01960ed82d500ca1cdc368826900e617e42278083001a098408f840d07a601f436188b30ac210245df85dd014316541df40838bf20b542a4858111321c7411d81a505821654257830280e70b54168406583b605ec00380ab026e019400680a102c90196027880d0e1a001c22785f90826152448f805b007f00fc412835d0dc6020c4cf8073084a15ec5a2891b017a030c0a085b30f9e0bec18081b700c900fe158803f000d013e178811f009e1f3a055c13705ee128c00b8b53001a2c7405582c5024105ee0bd81508143098423884090142178a0b2c8250a9e0592005c15d08e2002a0b2c44f0362020c1f08165077505ee09b82f70946005c08f8099001a06e440d844f0dfd055e14e81d5011904de08f80cc82130a5451a40c58a920312082c1a7021204141604005800a1fa202dc1f104e50016030801502ae047c02d87e7036604dc051817b0fae102405588b3000a0abc14a82bd02d213ea0bdc1db0e3e118c15a413780b61f9c03088c7002a076c0ab811f09461e54074c7d700d3117c1ae8af080b7005403081db02ae128c2dc82ef0a9205343eb87df030e1c7c00380e900b611ac0d3811f043e085c0bd855f026e1a9c0d589d709ee01a44ff83b10495061e2a485810946118c4db40e984fe0664074417b80b6047c10f82170abe1a9c037c3ed049601bc057415783b60184001c11f00060aaa090c24107c1045e1ae854f161222d424f801a80070c74001812d0f750186030811681bb0b5404c873680c30b4c03040a1800a0eec0e484f481330bdc2518b5280c3018400a855108362ce405087df013206cc3f487e703b60316251814c8133106c59c80a101321fa2050c1a708da048204cc0150aa201840ed84a30fbe053422784131672106c04c80a108e222343eb40a18fce1f7c2fc8015018a13d427c881d08120ac40e680a0818b0abc0e481570fae102406e80c50561055e5be87de813315440ed84a30fbe05343f3844f08362ce43738327013211c426f87d700fa05ea04cc55103b6128c3ef814d0fce113c373815702f6026403e87d68133102404c822304ce05ca0bdc2410585055e15781c909c2139414189ff02e606541ee82670482093415d414d889e040a092c2f50f7502660438098824325244c189590882281c14a81f9052e0de2030c061022f00643b140dd88e208d2030c0150032154459c841b0dce05741f680cf056e045c15587df03b6112423881d10fd21f5c37b80dd00fa0e0c3f3824100c205ec03384df02bd031613382dd02ae05ca010c0c50c4d002e0d98409004213fc15781c906360014005824f02e5043e455815e80370d742a78bf30a32144c1b2801b0a0a133434281ca81bb05740ed80cf002a160417780dd0c42189c30784850f76057c0ea829d04a103762a88581019e1f5c23881170f3e228460485fb0fa61b9c0ae80c5090a123424f861b02be049c03380dd0a02078c02685970b6503763eb8471022e03740d38375087d03763cf87d708e21f4c37387df01ea037408784af09ee0fd41c983890b7a1654036852d02e209c40464117929a0fb415580e3037d031659a861f14b20d7c306860f0189041613a82a3011903e6187838b17a21802073c00509e90276073837e81330abc1114081869a0d1c150837e808315e4142402b85f62a34171401590e200ac00a84951099005600a87e301f21cc41f680990056020405c80cf019226c442686cb0f922d8c11481d10af20102040c0150fc603e439883ed024a02743b9802b0556074436580b50f92020408240b5848e0f6418988d3029a0a4409040998056116c426402b805600543f180f90e6206b404c87b1109a0ffc1b187c88133049407c8731002a1f8c04e8214805700543f180f90e6206b4092886f033a033c04e82ab032e0d341a182a705f6182404c8187021a045c2b3846d09d6295c0af8127005603d405a898d0d95026600a87e301f21cc40d6819706860d34092809d0ee6033c0828009835a1ca418780990012057c18a84eb1461065e09280f90e6200543f1809d0ee6) (ReplayFast.packedGroup 6 0x12d43b7837500a60dd40c8855b03ce2c9436082ab004600c4014839b04a617241544053948a0ff417d8a60809b1b643b2849508b6001430485f5002a140429c8a4f0afe161c0a9814b097227b414f85210b46077428f833b057500d6017804b002200142fa801500721da401a875f046e1dbc25a8a9d01ae2fec15e403988b6020201ac02f000a02143b782ad00961b643b2841103ce00441be846f006a156c3288375164a015c066852f03fa01ba01ac2ad092a116c00286090bea00542808539149e074c2bf858702960d844f68153009a14840f085b2805f004424a8015005e259405c80de805f0014008804b00e6125422d8609082217d400a802f006a1bac3f687a508ea0f4c1bc8a4f0afe161c0a584af096a10fc40d403583ce12542b080350072289c06f811f051e0dc405c8b4b00a61bec0f980b1160601b43d64039892a116c00286090bea00542808539149e15e42bf858700722b5c0a589ed053e16542d185d915020fd441040358ac2079c38d811f051e073c5ec88b300a6021c41d8702805f00bc1678724805f10441678561000a021415681e70e5a037c08f828f00462d2c01a802f03e602c40364035800a18243538035149d01ce025801108b6104400a81b900e602062a780b280e7079c24a80050c12047c1f68025019a1ab452786230af20bd410687be8097004424a8005082200543368763023e01a408f80050cda231c040830706221b9c3e980150fae012c3cf83d3081a22cc03980870af20514125857505cd012e24a845b000a17d400a8a2b009608bc2bc857f0316054c24881450ad216544484081892a019400a404b892a116c0028a2b09ba15e41fa83f08023214c002866d0ef20054463808106fa012c3f4873700222f2406f811f0af22404069825304960704033805f0519012e00a804b01bd0206463841101021fa439b88250ac2037c08f828f00462f6416787b7039e1ca421e8722810306e44124011802a153c47e801080db1c3c1c6816d02f20d0a031c79f13061f7a02dca4b0dc607140664059856e25240fc8a06809f193c14c81d6808f1b9c3e980b9140e2a9c0894033819e1caa017c71706e21c0a00dc0d7153a2dba003cbd1005d001602382d7008e001c0198005002a006c02c8411030e119c19a86f5009d016611c81e701160d1414889b10ec1006e00280070066011c00a801b002e10442c08bf90eda037c06580d30dda0204167812a808f001c00a8033000a020c24e804700b21c8436881230e3a016c39a806d0e5501662a8849d07da063406c858117f201643e18291077202d43764047806600140418015000e018c00b84110b02026c24e809500b2011a04ac58117f1011e02387c303aa234a031c2390116018a041c0050066001c00a80830aa202542c080990aa2026e5fc872a8133033c066819f038a252c08780670486092204ac00700360362046c35d00e9020e0028033000e005400d8017082216045fc807b8e5604dc3b6405985ea2d4a027c185093a1d9c02c804e803708e400d406d893a154422d813080b70a4411c83f6808f1db43e18291071500ce02382d7008e001c002873710a60b343db8277057a2c5c5b7803311f5011e0038005002a1de404b80df023e02e4429807b0e6e020c04582391792209416787b704ee01e4023843d0716016c15e88c50e4605a41ad8053078604ec49e80a500d9022e08f809706160d34148813503fe026c04f817f0ae603f2041c77900f61cdc00380df12020384040c2770d6101ee002800701be214c22d80b9023e025c00a880d0e1a04dc1f68025092e1c8c0da807b047225a443d8017104a01f4462836106be059c213407d8abe2dea03dc0a7061606a409a401b83ce006a036c0f300d9018e0b18716808f09dc48d402f83260a92010c76d007a1eaa00dc345069a068c09a4019892e02fc203802e8023116c1ae807b1612124c00d400d88b615241ae83fb00f600441c0804706e60b1c35085d504ad001e01082d50032018c39b8005002a076c08f80cd000e00340dc89ab1049001e0ed800500c61cdc00c8021023e033424b818908b6084c00a880d0e1a16e42a484fd043622e426e8825095e0b243db80071342122c25b809505be0efc13f813c80c7008400c8005002a018c00681db023e098403e808101461c944598561052a073c10f82bd00a62e1a040c1b90bc20b141e9407d823e125403440638042001400c80150b021524031807383b609ac5fa4063826e127417b8b5280431fa400a800500320084031404f8b020a1c2a48467166a0edc52c801f03d6013c1fc818b0302042c2e14021800a005400c81db092a0084006807308ba0bd43dd811f03ca08ec14482eb02de01a445987d680e7000c0ed4021892a119c00a80590b0215243e9802080c71c7c0ed87e9092a018c0068065823e06e4074406388b612542a48102809f0a1c26e8a5904222cd200cc01901ee2ce200cc4370032076c002805d0fd21c7c1ff87bb04760ee458b83ed0ded005e00a854903d1001600b8005054e0a6a00bc005026a0a9c0d78016807f019c0ad87cb02bd005e027801705ae1de200bc04f000a0a9c03180170822079c01f80650566099c17f406580e60012030c46b0edd00fe00280170822079c153803f0692072415782a70c02139c133817305ba0f9201fc1c9055e))) (q (q (ReplayFast.packedGroup 6 0x1f4c37385f508b62e142a88a2b0afe161c036808d0296101c3eb84b5008e1f7c23782cd00c5002e0028609000200545c280228013000424a80050c1200545c286230012002c17a80d9066205dc166879c80170ae40014009800a17d400a80010c1212543118a2b0b0e15fc2bc831303ce0024132800b05ea00e400b830f0515005e3e282370f7d002e000800508b617d4304849502c2005456b8b8501ee19b40cf834305f61ca41e3808f00ce03ec26682530d061adc0e2818f120a2b22004c001000a182424a85f508b600542a8862303ce2b5c51585870afe15e45c2800305ea03c420382cd007209940e986e10f3a0fb410687a50f5a142c0a581530b661bec5ff86508007000400280150c122e1433682cd0231000600b800103b6047400182d7059a1cac00787ab00660fb406681d10dda2c5c00483828007000400b807b0002076c3b68097002e04741a6864f10a60f3c00282cf0f56000c5f5800a800700040ed80f9002e013c06f80cb01a600f43764001802e00143368003040a000400f841b019a033c0e881d90dee038c58b8807130e02dc0b881fb02520bf200fc00117aa000a000c003002e0474166812b003e0004187834304de0dfa00fc0150006005c166812b0336193c06c82d7003e16042a88005019a071452580cf07da182408e802700261fcc2428159029a00b2013c005002a2e2410385368003000c00b82cd0256066c32780d9002a0b5c00f8581000a182408e88ab0001007e39b80cf019a23ec071822d00d5004e067815f00ce1fca001c017000a19b4009876300061fa2009c017023a004c12f84108027004c00b811d002a15242c0801f026e033c06687650db22c9402d876908e2044407180e501ea1dbc09384850299007e2dc80050026182400b811d002a009c00f871701be047c07c80cb01a6002c3818079090a01a4392401f802e047400280130c12009c00a85810a9216e42fa866d08c628ac4a08485091a127c06d801f01de0be421482d9156e1074210800b0ed200a41a182790b7e166c1a1837f072e0af409988bb01da049c06986c080531b6400a85810a92001447e85f51456121400b811d05f61ca44df8355011e102c01f814700c213da005c09701be047c1c580cb0e520c64033800b02b5009e2dc800502560b3c028809701be047c1a180cb01a60bec381803d16ca0bcc03f8025051a086402f8a570abd0096002801503ba2e240f7401f802a23f400286930d2a1a1c258850315520d942cc856f003e077a009c017023a005400987370ef2025c02780df023e0d0c06c80b912020b3c3db802b16ca04b439481ed104a019c1e6804117e5005e0128017005e003c3278853079e0b5c166872b0f5602b41364025802e214c3b6802f001e193c42880270e5606b4012807107161bb417d8028807b047c0d04029800a182400a894114ae0bd41f187c2804f005c429802f001e193c1e7876d059e1eac07c826c802f009c00b802f0052036408a80308053015c013801715cd009e01e804d005e005c013871700ae010a013c03d06fa01342518005005e005423180bf145615e42c0857f0b0e104456b8b210db6079c327840904021dbc24885db004e1a94014403d802e0134251802f000a005451585790b021044327803d0e2e1da405f804a809b00bc00b8737059e016402688250057001400a877900561eda026c0170e6e005405f846306ba01342164059882204543db404d802a005c39b82cf017e118c01780050e1a20343bc87b7012e047c08a80f901b21f3c30a86e30af2092c1e5899d04420bec2f882e502860b82025c46312c1010e2088351012609d4083402b81f21f3c01583ca807b047c04b830b03fe0d3200bc02f0696036402b8016805b001400a87a5103603ac15b8b0d11ea160a00bc02f002a00142fa834b01b2005c01e8043104a06b416687b7046e217c227802d0e520af404e83428087117c1ae80db00da15ec37c835d091e1284386880d00862a0c4ce81c70e8d010e05c80bd05560714180403d800a00bc1a580d9002a0cf4009c34b035a001401e877901be025c08f838b167a2d940098825020201f40ba817d05e5004e3bc811f035a0e2c06f8b3d16ca0bec04b880d0e1a00f4002834b01b2005c00a805b0af2083412587cf05e607041158a8d00260b6c021403d807a1de2017c0050cda076c0258065040a106c3f48059005e1f7c1f6839101720aac0e889870ded00be00a81db000a19b4025806508361fa425182b71292281c0de80690fae013401789cc80b3076c002866d0096019420d87e90946005402c87df0826113c1f68391084a02e41ae82ab0fae074423881550ded019602581db000a19b400a876300de10443f484a300c901be0ed8015000a19b419e87e880db030c0484057800a0cf400a404d92b2252419183ac8097001433687e903b6001418385f50cda0054251804b0ec6047c051818700d2103420888c70fae28ac20485610af2176405082188097076c2518005017e118c33686e70fa617d400a8551030e244c51580d90fbe15fc2c380c1040602ec483842d0fae09ec24885b306b61a944ca812e806b17d418285a3112100c616b869e805f0bdc09240298b2a031a011c0050022182420885f5002a116c24a804b005e1d9436c803500721da4028875f009a293c2bf85870296) (ReplayFast.packedGroup 5 0x15e410686ed01920a2c07280b7068208fc0a783668013000c0ed800f00021cac0048005000e214c189849d03ce0b5c3b680df145627342bc82f507861f0c06a830f15c90026001866a800f000c0ed80030fee002400185ff0016002407b8001000a0ae418982b9000e025c00180df023e034c06586ed03da073c4c98017075e070c11285cf00ce0a12003c30f000e0e2a005c12b059e0026001872b0012067c1b182b9000a002c2fe83350006000437a88530f860c4c0f3834305f61ca40478067102620642328035154622444df85a70b42126454040098006002403d400b80160ab40018001000a005437a872b10a6008415c819f083e18243e185f50aa20c4c0f3834305f60c5c3948a8f00ce212440980eb103223d41d281c5137e0f1c448803307da004c086825b090a011402980fb18020dac024400b800601ec12280038006001433687e90006203400080030016004416b800d002a0004001800b0022154400c870d000a17d422d87370036242415e87cf05f6185408d801d0c5e18c442f84af046e111c412836b06ba1b8c1c0856d0b15006600080030016004400c8ae6803b00140008a9d12f22a3a00cc00b000621ec0f3800d002a00040088551033e0d0c39480671026209406780cd02be07142428aa0801b002c000800300aa0042005c005000619b440687e90046007c00580050bea0054000845b003200dc01d80770db22dfc54e8b2d10ee0034375401980460ab400580050bea0054000845b0a9219b400e8025092e061405f8a93118a08cc4cb888b0be20d840b08027160e18bc186825d04aa096455285bf003214440dd4027800a17d400a800108b615245518ab7003a007c336827d154a147a012c023003e16e40018001000a0c4c09f87788047002c00180e0803f0b5c005c0030e6e000c002866d0fd2002c00280010b72000c189801b041206a42c2400b80061cdc00180050cda1fa400585b90002001400183130ef2025c06f811f06160d3459e81a902d600940e1400b80060152004c2cd0255000e005820500122ce4004800b05ae00040028609092a17d422d800b002a1544311800305ea007c0f38ad71456161c2bf8579170a1b4438e808d041a052c25a872d00460c3c1a18a35148a04ec38181d90291008e018800a8007002c16b8001000a17d400a800b08b6182424a816115ae154451585870afe2e1433686d101fe023403a80fb0922052c28586830d7212d44f6872d0006008c047872910660aec4a981fa8047100c56940038006002a00fc001000a182400a8b850111005e394883303ee0aea004c00b040a000424a80050c1219b400a800900ba)) (q (ReplayFast.packedGroup 1 0x143d5800303b6214c00087c306c60f644694001800e26c400040058012000c0ed83ed001e001400080851092001c4298313093a079c4d88a2b0f86) (ReplayFast.packedGroup 0 0x30012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292555 : (runProg 6 (evenMask 217) (s2292555,get4 s2292555 0) p2292555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h90 h94 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292555 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4091 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,Z968,Z2031,(R u57 Z3012 57)⟩,⟨(R u71 Z321 71),Z1210,(R u101 Z2317 101),Z3469⟩,⟨Z577,Z1562,(R u57 Z2490 57),(R Z3927 u114 114)⟩,⟨Z765,(R Z1839 u164 164),Z2764,(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4109,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,Z2128,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z366 71),(R u57 Z1248 57),Z2347,Z3633⟩,⟨(R Z621 u5 5),Z1590,(R Z2618 u179 179),Z3946⟩,⟨Z797,Z1870,Z2817,Z4036⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4128 u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1112,(R Z2218 u105 105),(R (R Z3259 u123 123) u125 125)⟩,⟨Z455,(R (R Z1392 u92 92) u123 123),Z2406,Z3756⟩,⟨Z659,Z1642,Z2653,Z3964⟩,⟨(R u65 Z849 65),(R u37 Z1906 37),(R (R Z2884 u64 64) u184 184),Z4055⟩⟩,⟨⟨⟨Z190,Z4146,Z190,Z190⟩,(R u7 Z1149 7),Z2238,Z3323⟩,⟨Z514,(R Z1469 u157 157),Z2463,Z3905⟩,⟨(R u7 Z713 7),Z1732,Z2692,Z3983⟩,⟨Z921,Z1957,(R u57 Z2919 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4095,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u28 Z981 28),Z2054,(R u57 Z3106 57)⟩,⟨(R u71 Z331 71),Z1217,Z2332,Z3495⟩,⟨Z587,Z1571,(R u57 Z2503 57),Z3931⟩,⟨Z774,Z1851,(R Z2776 u22 22),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4114 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1054,(R (R Z2141 u58 58) u170 170),Z3211⟩,⟨Z386,(R u122 (R u90 Z1334 90) 122),Z2370,Z3651⟩,⟨Z631,Z1595,(R (R Z2641 u113 113) u123 123),Z3950⟩,⟨Z801,(R u37 Z1880 37),Z2834,Z4040⟩⟩,⟨⟨⟨Z160,(R Z4132 u106 106),Z160,Z160⟩,(R Z1123 u94 94),Z2223,Z3298⟩,⟨(R u90 Z469 90),(R u60 (R u28 Z1401 28) 60),Z2415,Z3824⟩,⟨Z679,(R Z1656 u94 94),(R u60 Z2658 60),Z3968⟩,⟨Z880,(R u37 Z1911 37),Z2888,(R Z4059 u114 114)⟩⟩,⟨⟨⟨Z289,(R Z4151 u126 126),Z289,Z289⟩,(R u71 Z1165 71),(R u60 Z2243 60),Z3328⟩,⟨Z526,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2472,Z3910⟩,⟨(R u71 Z736 71),(R (R Z1763 u106 106) u114 114),Z2700,Z3987⟩,⟨Z943,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57),(R Z4077 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,Z2059,(R u57 Z3116 57)⟩,⟨(R u7 Z341 7),Z1222,Z2339,Z3545⟩,⟨(R Z595 u92 92),Z1581,Z2560,Z3937⟩,⟨Z785,Z1861,(R (R Z2800 u114 114) u126 126),(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1072 u69 69),(R Z2191 u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u65 Z415 65),(R u28 Z1347 28),Z2383,Z3666⟩,⟨Z641,Z1604,(R Z2645 u123 123),(R Z3954 u114 114)⟩,⟨Z806,(R u101 Z1891 101),Z2853,(R Z4044 u114 114)⟩⟩,⟨⟨⟨Z182,(R Z4136 u106 106),Z182,Z182⟩,(R Z1127 u94 94),Z2227,(R (R Z3311 u124 124) u126 126)⟩,⟨(R u90 Z480 90),(R u28 Z1411 28),Z2432,Z3895⟩,⟨Z685,(R u37 (R u1 Z1672 1) 37),(R u60 Z2662 60),Z3973⟩,⟨(R u90 Z895 90),(R u101 Z1934 101),Z2902,Z4064⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4156 u114 114) u126 126),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1172 71),Z2267,Z3386⟩,⟨Z538,Z1503,Z2477,Z3919⟩,⟨(R u71 Z745 71),Z1788,(R u101 Z2729 101),Z3992⟩,⟨Z948,(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57),Z4082⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4105 u106 106),Z35,Z35⟩,(R Z1018 u92 92),(R u57 Z2076 57),Z3167⟩,⟨(R u71 Z361 71),Z1226,Z2343,Z3604⟩,⟨Z599,Z1585,(R (R Z2567 u58 58) u178 178),(R Z3941 u22 22)⟩,⟨Z791,Z1866,Z2808,(R (R Z4015 u22 22) u126 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4122,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,Z2201,Z3246⟩,⟨Z440,(R (R Z1388 u89 89) u92 92),Z2392,Z3690⟩,⟨(R Z651 u69 69),Z1609,(R u60 Z2649 60),Z3959⟩,⟨(R u1 Z823 1),(R u101 Z1898 101),Z2859,Z4049⟩⟩,⟨⟨⟨Z186,(R Z4141 u114 114),Z186,Z186⟩,(R u7 Z1143 7),Z2234,Z3318⟩,⟨Z497,Z1447,(R (R Z2458 u64 64) u176 176),Z3899⟩,⟨(R Z701 u94 94),(R u101 (R u65 Z1698 65) 101),(R u60 Z2667 60),(R Z3978 u126 126)⟩,⟨(R u90 Z907 90),(R u101 Z1938 101),Z2908,Z4068⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4161,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1182,(R u37 Z2278 37),Z3417⟩,⟨(R Z568 u140 140),(R (R Z1521 u22 22) u26 26),Z2484,Z3923⟩,⟨(R u71 Z751 71),Z1814,Z2753,(R Z3997 u126 126)⟩,⟨Z958,Z2025,(R u60 (R u57 Z3002 57) 60),(R Z4086 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4092 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,Z2034,(R u57 Z3013 57)⟩,⟨(R u71 Z322 71),Z1212,(R (R Z2325 u105 105) u125 125),Z3475⟩,⟨Z579,Z1566,(R u57 Z2493 57),(R Z3928 u114 114)⟩,⟨Z768,(R Z1842 u164 164),Z2765,(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4110,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1046 u5 5) u22 22),Z2135,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z368 71),(R u57 Z1251 57),Z2348,Z3635⟩,⟨Z626,Z1591,(R Z2619 u179 179),Z3947⟩,⟨Z798,(R u37 Z1873 37),Z2824,Z4037⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4129 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1114,(R (R Z2219 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨Z458,(R (R Z1393 u89 89) u123 123),Z2409,Z3810⟩,⟨Z662,(R (R Z1653 u92 92) u94 94),Z2654,Z3965⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1907 37),(R (R Z2885 u64 64) u184 184),(R Z4056 u106 106)⟩⟩,⟨⟨⟨Z284,(R Z4147 u114 114),Z284,Z284⟩,(R u71 Z1158 71),(R u60 Z2239 60),Z3324⟩,⟨Z522,(R Z1471 u157 157),Z2464,Z3906⟩,⟨(R u7 Z714 7),Z1734,(R (R Z2694 u114 114) u124 124),Z3984⟩,⟨Z926,Z1958,(R u57 Z2920 57),(R Z4073 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z993 u148 148),Z2055,(R u57 Z3110 57)⟩,⟨(R u71 Z332 71),Z1219,Z2333,Z3501⟩,⟨Z590,Z1572,Z2547,Z3932⟩,⟨Z776,Z1852,(R Z2777 u22 22),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4115 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1056,(R (R Z2142 u58 58) u170 170),Z3231⟩,⟨Z387,(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94),(R (R Z2376 u106 106) u126 126),Z3661⟩,⟨Z632,Z1597,(R (R Z2642 u113 113) u123 123),(R Z3951 u106 106)⟩,⟨Z802,(R u37 (R Z1888 u5 5) 37),Z2837,(R Z4041 u106 106)⟩⟩,⟨⟨⟨Z178,(R Z4133 u106 106),Z178,Z178⟩,(R Z1124 u94 94),Z2224,Z3299⟩,⟨(R u90 Z472 90),(R u28 Z1402 28),Z2418,Z3854⟩,⟨Z680,(R Z1657 u92 92),Z2659,Z3970⟩,⟨(R (R Z885 u22 22) u26 26),(R u37 Z1913 37),Z2889,Z4060⟩⟩,⟨⟨⟨Z290,Z4152,Z290,Z290⟩,(R u71 Z1167 71),Z2254,Z3382⟩,⟨Z529,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2473,Z3915⟩,⟨(R u71 Z739 71),Z1765,(R u37 Z2703 37),Z3989⟩,⟨Z944,(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1006,(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨(R u7 Z342 7),Z1223,Z2340,Z3601⟩,⟨(R Z596 u92 92),Z1582,(R (R Z2562 u58 58) u178 178),Z3938⟩,⟨Z787,Z1863,(R (R Z2804 u114 114) u126 126),(R (R Z4011 u22 22) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1073 u69 69),(R Z2193 u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z418 65),Z1352,Z2385,Z3668⟩,⟨Z644,Z1605,(R (R Z2646 u113 113) u123 123),Z3955⟩,⟨Z808,(R u101 Z1892 101),Z2855,Z4045⟩⟩,⟨⟨⟨Z183,(R (R Z4138 u106 106) u126 126),Z183,Z183⟩,(R Z1128 u94 94),Z2228,(R (R Z3312 u124 124) u126 126)⟩,⟨(R u90 Z483 90),(R u60 (R u28 Z1412 28) 60),Z2434,Z3896⟩,⟨Z689,(R u37 (R u1 Z1677 1) 37),Z2663,(R Z3974 u114 114)⟩,⟨(R u90 Z901 90),(R u101 Z1935 101),Z2903,Z4065⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4157 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1174 71),(R (R Z2270 u106 106) u124 124),Z3388⟩,⟨Z541,Z1504,Z2478,Z3920⟩,⟨(R u71 Z746 71),Z1791,(R u101 Z2736 101),(R Z3993 u114 114)⟩,⟨Z950,(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4106,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1020 u92 92),(R u57 Z2080 57),Z3168⟩,⟨(R u71 Z362 71),Z1227,Z2344,Z3610⟩,⟨Z609,Z1586,Z2594,Z3943⟩,⟨Z794,Z1867,Z2811,(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4123,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1106,Z2203,Z3247⟩,⟨Z444,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2394,Z3696⟩,⟨Z652,(R u28 Z1611 28),Z2650,Z3960⟩,⟨(R Z833 u145 145),(R u101 Z1899 101),Z2862,Z4050⟩⟩,⟨⟨⟨Z187,Z4142,Z187,Z187⟩,(R u7 Z1145 7),(R u60 Z2235 60),Z3319⟩,⟨Z503,Z1448,(R (R Z2460 u64 64) u176 176),Z3900⟩,⟨(R Z702 u94 94),Z1712,Z2679,Z3979⟩,⟨(R Z913 u114 114),(R u101 Z1939 101),Z2909,Z4069⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4163 u126 126),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1201,(R Z2299 u173 173),Z3424⟩,⟨Z573,Z1553,Z2485,Z3924⟩,⟨Z754,Z1817,Z2754,Z3998⟩,⟨Z961,Z2028,(R u60 (R u57 Z3003 57) 60),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4093,(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,Z2048,(R u57 Z3014 57)⟩,⟨(R u71 Z327 71),Z1213,Z2329,Z3488⟩,⟨Z581,Z1568,(R u57 Z2497 57),Z3929⟩,⟨Z771,(R Z1843 u164 164),Z2767,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4112 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1050,(R (R Z2138 u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u71 Z369 71),(R u57 Z1253 57),Z2349,Z3644⟩,⟨Z628,Z1592,(R Z2620 u179 179),Z3948⟩,⟨Z799,(R u37 Z1875 37),Z2830,Z4038⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,Z1115,(R (R Z2220 u105 105) u123 123),(R Z3262 u123 123)⟩,⟨(R Z461 u26 26),(R u28 Z1399 28),Z2411,Z3816⟩,⟨Z664,(R (R Z1654 u92 92) u94 94),(R u60 Z2655 60),Z3966⟩,⟨Z864,(R u37 Z1908 37),Z2886,Z4057⟩⟩,⟨⟨⟨Z285,Z4148,Z285,Z285⟩,(R u71 Z1161 71),(R u60 Z2240 60),Z3325⟩,⟨Z523,(R Z1473 u157 157),Z2465,Z3908⟩,⟨(R u7 Z723 7),Z1735,(R (R Z2695 u114 114) u124 124),Z3985⟩,⟨Z932,(R u37 (R u7 Z1962 7) 37),(R u57 Z2921 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4099 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z997,Z2056,(R u57 Z3111 57)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1220,Z2335,Z3506⟩,⟨(R Z593 u92 92),Z1574,Z2551,(R Z3935 u126 126)⟩,⟨Z778,Z1853,Z2783,(R (R Z4008 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1058,(R (R Z2143 u58 58) u170 170),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z389 1),Z1341,(R (R Z2380 u106 106) u126 126),Z3663⟩,⟨Z635,Z1598,(R Z2643 u113 113),Z3952⟩,⟨Z803,(R u101 Z1889 101),Z2839,Z4042⟩⟩,⟨⟨⟨Z179,(R (R Z4134 u106 106) u114 114),Z179,Z179⟩,Z1125,Z2225,Z3300⟩,⟨Z477,(R u60 (R u28 Z1403 28) 60),Z2421,Z3866⟩,⟨Z682,(R (R Z1658 u92 92) u94 94),Z2660,(R Z3971 u106 106)⟩,⟨Z891,(R u101 Z1932 101),Z2894,Z4061⟩⟩,⟨⟨⟨Z293,(R Z4153 u114 114),Z293,Z293⟩,(R u71 Z1169 71),Z2256,Z3384⟩,⟨Z531,(R (R Z1497 u94 94) u125 125),Z2474,Z3916⟩,⟨(R u71 Z740 71),Z1773,(R u37 Z2712 37),(R Z3990 u106 106)⟩,⟨Z945,(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4103,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1008,(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨(R u7 Z343 7),Z1224,Z2341,Z3602⟩,⟨(R Z597 u92 92),Z1583,(R (R Z2563 u58 58) u178 178),Z3939⟩,⟨Z788,Z1864,Z2806,(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z87,(R Z4120 u114 114),Z87,Z87⟩,(R Z1075 u69 69),(R Z2194 u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R Z1367 u155 155),Z2388,Z3670⟩,⟨(R Z647 u69 69),Z1606,Z2647,Z3956⟩,⟨Z811,(R u101 Z1895 101),Z2856,Z4046⟩⟩,⟨⟨⟨Z184,(R Z4139 u106 106),Z184,Z184⟩,(R u7 Z1137 7),(R u60 Z2229 60),(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z488 u106 106),(R u60 (R u28 Z1413 28) 60),Z2435,Z3897⟩,⟨Z696,(R u37 (R u1 Z1678 1) 37),(R u60 Z2664 60),Z3975⟩,⟨Z902,(R u101 Z1936 101),Z2906,Z4066⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4158,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1175 71),(R (R Z2275 u106 106) u124 124),Z3390⟩,⟨Z545,Z1510,Z2482,(R Z3921 u106 106)⟩,⟨(R u71 Z748 71),Z1799,(R u101 Z2742 101),Z3994⟩,⟨Z952,Z2011,(R u60 (R u57 Z3000 57) 60),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4107,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1021 u92 92),Z2122,Z3178⟩,⟨(R u71 Z364 71),Z1228,Z2345,Z3613⟩,⟨Z611,Z1588,(R Z2615 u179 179),Z3944⟩,⟨Z795,Z1868,Z2813,Z4034⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4124,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1108,Z2214,Z3257⟩,⟨Z447,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2401,Z3752⟩,⟨Z653,(R (R Z1630 u64 64) u160 160),Z2651,(R Z3961 u22 22)⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),(R (R Z2880 u64 64) u184 184),Z4052⟩⟩,⟨⟨⟨Z188,Z4143,Z188,Z188⟩,(R u7 Z1146 7),Z2236,Z3321⟩,⟨Z509,Z1449,(R (R Z2461 u64 64) u176 176),(R Z3901 u22 22)⟩,⟨(R Z703 u94 94),Z1726,Z2680,(R Z3980 u22 22)⟩,⟨Z917,(R u101 Z1940 101),Z2910,(R Z4070 u106 106)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4164,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1203 u22 22),(R u101 Z2304 101),Z3443⟩,⟨Z574,Z1557,Z2486,Z3925⟩,⟨Z758,Z1818,Z2755,(R Z4000 u22 22)⟩,⟨Z964,Z2029,(R u57 Z3010 57),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4094,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z975 28),Z2053,(R u57 Z3015 57)⟩,⟨(R u71 Z330 71),Z1215,Z2330,Z3491⟩,⟨Z583,Z1569,(R u57 Z2499 57),Z3930⟩,⟨Z773,(R Z1844 u164 164),Z2770,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4113,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,(R (R Z2140 u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z370 71),(R u57 Z1254 57),Z2359,Z3645⟩,⟨Z629,Z1594,Z2639,Z3949⟩,⟨Z800,(R u37 Z1879 37),Z2833,Z4039⟩⟩,⟨⟨⟨Z159,Z4131,Z159,Z159⟩,Z1121,(R (R Z2222 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z467,(R u28 Z1400 28),Z2414,Z3823⟩,⟨Z668,(R (R Z1655 u92 92) u94 94),(R u60 Z2656 60),Z3967⟩,⟨Z868,(R u37 Z1910 37),Z2887,Z4058⟩⟩,⟨⟨⟨Z287,Z4149,Z287,Z287⟩,(R u71 Z1163 71),(R u60 Z2242 60),Z3327⟩,⟨Z525,Z1487,Z2470,Z3909⟩,⟨(R u71 Z733 71),(R (R Z1759 u106 106) u114 114),(R (R Z2699 u114 114) u124 124),Z3986⟩,⟨Z938,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4100 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,Z2057,(R u57 Z3112 57)⟩,⟨Z334,Z1221,Z2336,Z3525⟩,⟨Z594,Z1580,Z2553,(R Z3936 u126 126)⟩,⟨Z779,Z1854,Z2795,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4117,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1060,Z2170,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u1 Z392 1),(R u28 Z1342 28),Z2382,Z3665⟩,⟨Z637,Z1603,(R (R Z2644 u113 113) u123 123),Z3953⟩,⟨Z804,(R u101 Z1890 101),Z2841,Z4043⟩⟩,⟨⟨⟨Z181,(R Z4135 u106 106),Z181,Z181⟩,(R Z1126 u94 94),(R u60 Z2226 60),Z3310⟩,⟨(R u90 Z478 90),(R u60 (R u28 Z1404 28) 60),Z2424,Z3868⟩,⟨Z683,(R u37 (R u1 Z1666 1) 37),(R u60 Z2661 60),Z3972⟩,⟨(R u90 Z892 90),(R u101 Z1933 101),Z2896,(R Z4063 u126 126)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4154 u114 114),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),Z2258,Z3385⟩,⟨Z535,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2476,Z3918⟩,⟨(R u71 Z742 71),Z1787,(R Z2722 u181 181),Z3991⟩,⟨Z947,(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4104,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1017 u92 92),(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨(R u7 Z344 7),Z1225,Z2342,Z3603⟩,⟨(R Z598 u92 92),Z1584,(R (R Z2565 u58 58) u178 178),Z3940⟩,⟨Z790,Z1865,Z2807,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4121 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1103,(R Z2195 u171 171),Z3245⟩,⟨(R (R Z436 u89 89) u105 105),Z1384,Z2389,Z3689⟩,⟨(R Z649 u69 69),(R u28 Z1607 28),Z2648,(R Z3958 u126 126)⟩,⟨(R u1 Z817 1),(R u101 Z1896 101),Z2858,(R Z4048 u126 126)⟩⟩,⟨⟨⟨Z185,Z4140,Z185,Z185⟩,(R u7 Z1139 7),(R u60 Z2231 60),(R (R Z3316 u124 124) u126 126)⟩,⟨Z493,(R u60 (R u28 Z1414 28) 60),(R (R Z2456 u64 64) u176 176),Z3898⟩,⟨(R Z699 u94 94),(R u101 (R u65 Z1692 65) 101),(R u60 Z2665 60),Z3976⟩,⟨(R u90 Z904 90),(R u101 Z1937 101),Z2907,Z4067⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z4160 u126 126),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1177,Z2276,Z3413⟩,⟨Z546,Z1516,Z2483,(R Z3922 u106 106)⟩,⟨(R u71 Z749 71),Z1813,(R (R Z2748 u113 113) u125 125),Z3995⟩,⟨Z954,Z2022,(R u60 (R u57 Z3001 57) 60),(R Z4085 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4108 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1022 u92 92),Z2126,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z365 71),Z1231,Z2346,Z3632⟩,⟨(R Z620 u5 5),Z1589,(R Z2616 u179 179),Z3945⟩,⟨Z796,Z1869,Z2815,Z4035⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4125,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1109,(R (R Z2217 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨Z453,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2404,Z3754⟩,⟨Z655,Z1641,(R u60 Z2652 60),Z3963⟩,⟨(R u65 Z843 65),(R u101 (R Z1904 u69 69) 101),(R (R Z2881 u64 64) u184 184),Z4053⟩⟩,⟨⟨⟨Z189,(R Z4145 u126 126),Z189,Z189⟩,(R u7 Z1148 7),(R u60 Z2237 60),Z3322⟩,⟨Z512,(R Z1468 u157 157),Z2462,(R Z3902 u22 22)⟩,⟨(R Z704 u94 94),Z1729,Z2683,Z3982⟩,⟨Z919,(R u101 Z1941 101),Z2911,Z4071⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4167 u126 126),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1209,(R u101 Z2311 101),Z3446⟩,⟨Z576,Z1560,Z2487,Z3926⟩,⟨Z762,Z1819,Z2758,(R Z4001 u22 22)⟩,⟨Z966,Z2030,(R u57 Z3011 57),Z4090⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292555 ok2292555)
