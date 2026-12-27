import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1278087) (lf 155653) (lf 155653)) (lf 35737416605713) (lf 9150562459341049888920) (lf 25233924200)) (node (node (lf 3288473609) (lf 1695900) (lf 3288473609) (lf 3288473609)) (lf 1564735) (lf 123710025212113) (lf 3252619)) (node (node (lf 12819095703) (lf 12482895930) (lf 12819095703) (lf 12819095703)) (lf 8412670172895966150788) (lf 136905372803303) (lf 3506487)) (node (node (lf 57727112241161) (lf 15302516836) (lf 57727112241161) (lf 57727112241161)) (lf 1827023) (lf 1957999) (lf 3408225))) (node (node (node (lf 2483134469) (lf 1695879) (lf 2483134469) (lf 2483134469)) (lf 132503030800529) (lf 68725987057749) (lf 8255135803)) (node (node (lf 10537345171) (lf 109962437656616) (lf 10537345171) (lf 10537345171)) (lf 69823216672799) (lf 59930162274341) (lf 3244303)) (node (node (lf 123708011454623) (lf 116561118134336) (lf 123708011454623) (lf 123708011454623)) (lf 12101424440460528091144) (lf 1925227) (lf 3547567)) (node (node (lf 32438613270563) (lf 136353669906516) (lf 32438613270563) (lf 32438613270563)) (lf 123709085524113) (lf 132507192058031) (lf 3506535))) (node (node (node (lf 40134925950981) (lf 16912539772) (lf 40134925950981) (lf 40134925950981)) (lf 1396146124410372118) (lf 139103322218653) (lf 1720444884831944766)) (node (node (lf 30238650343447) (lf 109962706092076) (lf 30238650343447) (lf 30238650343447)) (lf 1441187619047604256) (lf 61029808136231) (lf 3195163)) (node (node (lf 11409866915) (lf 15033172035) (lf 11409866915) (lf 11409866915)) (lf 12175328519692063703106) (lf 59930565189677) (lf 3244363)) (node (node (lf 11068532859376786292748) (lf 126459138850916) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 186923151433796) (lf 132507192107241) (lf 3539313))) (node (node (node (lf 1207006482650996740) (lf 123155503644696) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1532061) (lf 105785658223678075989245982) (lf 141304224751809)) (node (node (lf 972865490711134344) (lf 109963377180726) (lf 972865490711134344) (lf 972865490711134344)) (lf 1613893) (lf 66527500754985) (lf 3408169)) (node (node (lf 56628540137507) (lf 116561655005256) (lf 56628540137507) (lf 56628540137507)) (lf 7315628109) (lf 132507057873069) (lf 3408215)) (node (lf 11879702695) (lf 123709622509721) (lf 811091) (lf 3391869)))) (node (node (node (node (lf 9518817198302440767492) (lf 11543830572) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446953) (lf 8255152219) (lf 17249018089)) (node (node (lf 5436219409) (lf 15302099044) (lf 5436219409) (lf 5436219409)) (lf 69823350956091) (lf 9445746397716005126304) (lf 3416479)) (node (node (lf 53328528793625) (lf 123157785346106) (lf 53328528793625) (lf 53328528793625)) (lf 98531217785703672605851654) (lf 136904835915945) (lf 3440955)) (node (node (lf 10920940892388331929636) (lf 16107823216) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 62127843418185) (lf 69826572574823) (lf 3195235))) (node (node (node (lf 1613957) (lf 14362402902) (lf 1613957) (lf 1613957)) (lf 3959873587) (lf 12839492374438441861196) (lf 208915598884972)) (node (node (lf 1286297) (lf 123156577386536) (lf 1286297) (lf 1286297)) (lf 96114251522628260181950494) (lf 13134568224772871192612) (lf 3490065)) (node (node (lf 123708011454621) (lf 126456722931776) (lf 123708011454621) (lf 123708011454621)) (lf 119310502109321) (lf 7449960547) (lf 3211591)) (node (node (lf 10994736874783114616866) (lf 125358687682646) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6107603027) (lf 62129856946281) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 11584834533905444192282) (lf 9298167940976408625308) (lf 1153061708313116862)) (node (node (lf 47832447049751) (lf 117659287601196) (lf 47832447049751) (lf 47832447049751)) (lf 1441187619047604256) (lf 13208364209916567142438) (lf 3211553)) (node (node (lf 24741763391493) (lf 15435874371) (lf 24741763391493) (lf 24741763391493)) (lf 1925325) (lf 62129722662957) (lf 3178833)) (node (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (lf 1761367) (lf 141303419347177) (lf 3539315))) (node (node (node (lf 647199) (lf 136349643374616) (lf 647199) (lf 647199)) (lf 16980074653) (lf 140202833862815) (lf 141303956250849)) (node (node (lf 1302559) (lf 117659958689846) (lf 1302559) (lf 1302559)) (lf 46734143692805) (lf 62129454227497) (lf 3195179)) (node (node (lf 88859811120685952352403462) (lf 126457259802696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14832771277) (lf 139104396091621) (lf 3539287)) (node (lf 16040452263) (lf 123709622493385) (lf 2089209) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 12483354682) (lf 1597573) (lf 1597573)) (lf 91882494649641645491191824) (lf 6376087579) (lf 8523849851)) (node (node (lf 14026940553) (lf 16912711804) (lf 14026940553) (lf 14026940553)) (lf 69823350956079) (lf 7181475939) (lf 3547567)) (node (node (lf 53330676293657) (lf 136351925076026) (lf 53330676293657) (lf 53330676293657)) (lf 8486430125394151096454) (lf 136904835899593) (lf 3309887)) (node (node (lf 97318121824393) (lf 16913129596) (lf 97318121824393) (lf 97318121824393)) (lf 53331750363153) (lf 69826438324271) (lf 3424613))) (node (node (node (lf 581639) (lf 15301927012) (lf 581639) (lf 581639)) (lf 3959840787) (lf 139103322218715) (lf 17249050861)) (node (node (lf 1286277) (lf 136350717116456) (lf 1286277) (lf 1286277)) (lf 140200686117047) (lf 15571132612) (lf 3277079)) (node (node (lf 123708011454609) (lf 139650862661696) (lf 123708011454609) (lf 123708011454609)) (lf 8560262138234951729288) (lf 109412288176133265261609002) (lf 3375433)) (node (node (lf 1053944579064430763) (lf 138552827412566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6107586579) (lf 62129856716849) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 105563317338136) (lf 92918464454789) (lf 92918464454789)) (lf 11585104749883086422042) (lf 53332690034719) (lf 141304358969585)) (node (node (lf 1253401) (lf 131952938975276) (lf 1253401) (lf 1253401)) (lf 17248559281) (lf 62129454243941) (lf 3178789)) (node (node (lf 10773348923200854310916) (lf 16643981379) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1925315) (lf 68726792429613) (lf 3293523)) (node (node (lf 7449485359) (lf 139653412798566) (lf 7449485359) (lf 7449485359)) (lf 1540278906820018198) (lf 9445818464107210014896) (lf 3424633))) (node (node (node (lf 1433745) (lf 11544002604) (lf 1433745) (lf 1433745)) (lf 12953428125) (lf 53332690051153) (lf 9482770506747171700928)) (node (node (lf 6375612447) (lf 131953610063926) (lf 6375612447) (lf 6375612447)) (lf 97926090784102505085681668) (lf 66528037642313) (lf 3522861)) (node (node (lf 127005875314855) (lf 139651399532616) (lf 127005875314855) (lf 127005875314855)) (lf 15906611405) (lf 139104396091565) (lf 3277149)) (node (lf 35737416622125) (lf 119311307448473) (lf 2089191) (lf 3408255)))) (node (node (node (node (lf 1597603) (lf 1597575) (lf 1597603) (lf 1597603)) (lf 132503030833321) (lf 53332555817045) (lf 8523833451)) (node (node (lf 3422740499) (lf 102265856147496) (lf 3422740499) (lf 3422740499)) (lf 69823216705591) (lf 106993846205060452603936802) (lf 3178765)) (node (node (lf 10625756967207516225552) (lf 13087801408) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 40136939708425) (lf 136905372803241) (lf 3440961)) (node (node (lf 127554691580040) (lf 123159530176596) (lf 127554691580040) (lf 127554691580040)) (lf 101553901283135817486237712) (lf 110621361574202983892762670) (lf 3359079))) (node (node (node (lf 1630343) (lf 16107233392) (lf 1630343) (lf 1630343)) (lf 30239992635415) (lf 139103322218709) (lf 69827243663423)) (node (node (lf 1237015) (lf 102266124582956) (lf 1237015) (lf 1237015)) (lf 105015911309471) (lf 61029942616103) (lf 3424537)) (node (node (lf 6644080675) (lf 14227767363) (lf 6644080675) (lf 6644080675)) (lf 745549) (lf 62129722712165) (lf 3490121)) (node (node (lf 59926403964965) (lf 131956428636256) (lf 59926403964965) (lf 59926403964965)) (lf 1531274456545771588) (lf 13577312605488510992432) (lf 3408241))) (node (node (node (lf 110512261243017) (lf 10201194520) (lf 110512261243017) (lf 110512261243017)) (lf 1581243) (lf 69825364451415) (lf 141304358904001)) (node (node (lf 1261025489527685128) (lf 102266795671606) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 680003) (lf 66528037642343) (lf 3227943)) (node (node (lf 56627600613411) (lf 17046683715) (lf 56627600613411) (lf 56627600613411)) (lf 6241787981) (lf 110016382146554406048989228) (lf 3473749)) (node (node (lf 4228243495) (lf 138555109113976) (lf 4228243495) (lf 4228243495)) (lf 119311441764553) (lf 9445818463007429755056) (lf 3539321))) (node (node (node (lf 927837191354318982) (lf 1278019) (lf 927837191354318982) (lf 927837191354318982)) (lf 2072749) (lf 1585320401457348640) (lf 3162371)) (node (node (lf 6375596055) (lf 105565599039546) (lf 6375596055) (lf 6375596055)) (lf 125908377215173) (lf 132506789404901) (lf 3359031)) (node (node (lf 26940786663461) (lf 14362992726) (lf 26940786663461) (lf 26940786663461)) (lf 778319) (lf 130307497500845) (lf 3277151)) (node (lf 62126769446959) (lf 136904298930329) (lf 1892535) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 11274616839) (lf 286725) (lf 286725)) (lf 62126769446957) (lf 1794139) (lf 3080313)) (node (node (lf 5435957257) (lf 14228357204) (lf 5435957257) (lf 5435957257)) (lf 35738356244535) (lf 9445746397716005191888) (lf 3285391)) (node (node (lf 14966579351) (lf 13893058618) (lf 14966579351) (lf 14966579351)) (lf 1630279) (lf 132506789404873) (lf 3522871)) (node (node (lf 26940786647049) (lf 15435874383) (lf 26940786647049) (lf 26940786647049)) (lf 1958095) (lf 62129856929895) (lf 3440993))) (node (node (node (lf 4630814725) (lf 14227767303) (lf 4630814725) (lf 4630814725)) (lf 132504104607889) (lf 68725987057741) (lf 2072701)) (node (node (lf 1253523) (lf 13892911144) (lf 1253523) (lf 1253523)) (lf 96111964126363120197550110) (lf 13134568226422340206660) (lf 3260687)) (node (node (lf 106113677893785) (lf 117660629778496) (lf 106113677893785) (lf 106113677893785)) (lf 12101532526851584983048) (lf 7449976939) (lf 3178821)) (node (node (lf 58827831877675) (lf 138552693194836) (lf 58827831877675) (lf 58827831877675)) (lf 132506252353681) (lf 140203907735727) (lf 3539303))) (node (node (node (lf 22541666230281) (lf 17046683655) (lf 22541666230281) (lf 22541666230281)) (lf 1396149973036613654) (lf 139103053717709) (lf 1720444884026638398)) (node (node (lf 47830836387863) (lf 11543371820) (lf 47830836387863) (lf 47830836387863)) (lf 175926223028272) (lf 13208364209916567371846) (lf 3277083)) (node (node (lf 24741763391523) (lf 15033983072) (lf 24741763391523) (lf 24741763391523)) (lf 1695949) (lf 68726792478765) (lf 3260747)) (node (node (lf 11068532859376786243596) (lf 131956697071716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14564368581) (lf 141303419363565) (lf 3359091))) (node (node (node (lf 253969) (lf 125354526933016) (lf 253969) (lf 253969)) (lf 2072763) (lf 123710025195735) (lf 141304224686305)) (node (node (lf 1270064574955216914) (lf 12214460470) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 46734412161093) (lf 57731273269289) (lf 3424553)) (node (node (lf 56628540203047) (lf 117661166649416) (lf 56628540203047) (lf 56628540203047)) (lf 6241755149) (lf 139104127639781) (lf 3424599)) (node (lf 12819243183) (lf 136903762043081) (lf 811059) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 12214255623) (lf 1106053) (lf 1106053)) (lf 62125695639569) (lf 6241869851) (lf 17249018073)) (node (node (lf 82209907429036952849055752) (lf 15436316774) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35738356211759) (lf 9445746397715736690848) (lf 3449251)) (node (node (lf 53330676293663) (lf 125356808634426) (lf 53330676293663) (lf 53330676293663)) (lf 98531217821735768159698950) (lf 136905372803301) (lf 3522875)) (node (node (lf 10920940888539839889416) (lf 16643981391) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 62128917192781) (lf 62129856897071) (lf 3228003))) (node (node (node (lf 73735) (lf 15033171975) (lf 73735) (lf 73735)) (lf 3691405347) (lf 12839492372788973043788) (lf 208915598884956)) (node (node (lf 14295474329) (lf 125355600674856) (lf 14295474329) (lf 14295474329)) (lf 140200686117051) (lf 13134568226422339960868) (lf 3391763)) (node (node (lf 106113677861009) (lf 131954281152576) (lf 106113677861009) (lf 106113677861009)) (lf 8560262142083443769540) (lf 8255299691) (lf 3227975)) (node (node (lf 10994736881380318601250) (lf 126458199326806) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 5704933395) (lf 62129856946257) (lf 3309933))) (node (node (node (lf 79790579942186610048679940) (lf 94568200896536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11585104751532957909034) (lf 1826911) (lf 141304359002353)) (node (node (lf 84023517438318590189256710) (lf 123156845821996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 175926222913568) (lf 13208364209366475784230) (lf 3277089)) (node (node (lf 55528357437477) (lf 15436636262) (lf 55528357437477) (lf 55528357437477)) (lf 1794255) (lf 68727060930637) (lf 3211601)) (node (node (lf 3288719403) (lf 131956831289446) (lf 3288719403) (lf 3288719403)) (lf 52232641372183) (lf 141303419347121) (lf 3252619))) (node (node (node (lf 647215) (lf 138548666662936) (lf 647215) (lf 647215)) (lf 1581229) (lf 9371954918370892693662) (lf 141303956250817)) (node (node (lf 2214846491) (lf 123157516910646) (lf 2214846491) (lf 2214846491)) (lf 55530236715013) (lf 66527500738633) (lf 3260715)) (node (node (lf 100616656707747) (lf 131954818023496) (lf 100616656707747) (lf 100616656707747)) (lf 15906513101) (lf 132507057823949) (lf 3178845)) (node (lf 16040583343) (lf 136904298930389) (lf 2040039) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 12885426183) (lf 1204359) (lf 1204359)) (lf 132503030849705) (lf 14967087323) (lf 8389615723)) (node (node (lf 11879587985) (lf 17046929534) (lf 11879587985) (lf 11879587985)) (lf 69823350956063) (lf 6778806307) (lf 3178761)) (node (node (lf 53330676293649) (lf 138550948364346) (lf 53330676293649) (lf 53330676293649)) (lf 8486466157489704943750) (lf 136904835899561) (lf 3350935)) (node (node (lf 128104447402121) (lf 17046683727) (lf 128104447402121) (lf 128104447402121)) (lf 62127843385361) (lf 69826438291503) (lf 3457381))) (node (node (node (lf 1122439) (lf 15435874311) (lf 1122439) (lf 1122439)) (lf 1499191) (lf 123709890977949) (lf 140754468831452)) (node (node (lf 1745053) (lf 138549740404776) (lf 1745053) (lf 1745053)) (lf 140200686117039) (lf 15839568068) (lf 3326231)) (node (node (lf 1335331) (lf 13422362691) (lf 1335331) (lf 1335331)) (lf 8560262142083443769480) (lf 16040960235) (lf 3408201)) (node (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (lf 102157552558725185994768402) (lf 62129722695729) (lf 3309935))) (node (node (node (lf 92919001325701) (lf 10201096216) (lf 92919001325701) (lf 92919001325701)) (lf 94905178124557991190806554) (lf 69825498701911) (lf 141304358969569)) (node (node (lf 18143619768329) (lf 136350985551916) (lf 18143619768329) (lf 18143619768329)) (lf 1153027620231053472) (lf 66527500755045) (lf 3195173)) (node (node (lf 1368103) (lf 16644595832) (lf 1368103) (lf 1368103)) (lf 1925339) (lf 59930162339885) (lf 3375445)) (node (node (lf 3154468903) (lf 136355548954736) (lf 3154468903) (lf 3154468903)) (lf 1540282755446259734) (lf 8892402629997261095088) (lf 3449251))) (node (node (node (lf 1695889) (lf 12215091254) (lf 1695889) (lf 1695889)) (lf 16980123821) (lf 53332690051105) (lf 9482770506747171569856)) (node (node (lf 2080595991) (lf 136351656640566) (lf 2080595991) (lf 2080595991)) (lf 97926681079912863791333380) (lf 66528037642281) (lf 3178801)) (node (node (lf 127005875298467) (lf 14227767375) (lf 127005875298467) (lf 127005875298467)) (lf 1695823) (lf 132507057627309) (lf 3342685)) (node (lf 62125695688749) (lf 136903762026649) (lf 2089175) (lf 3441023)))) (node (node (node (node (lf 873787397950718084) (lf 13422362631) (lf 873787397950718084) (lf 873787397950718084)) (lf 132504104607917) (lf 68725987057755) (lf 8523833435)) (node (node (lf 5570224147) (lf 105564391079976) (lf 5570224147) (lf 5570224147)) (lf 69823216705583) (lf 1876069) (lf 3195149)) (node (node (lf 123705863954589) (lf 109964048269376) (lf 123705863954589) (lf 123705863954589)) (lf 44535120453641) (lf 132506789159081) (lf 3473729)) (node (node (lf 1044931881915957384) (lf 125358553464916) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 101553901350691461298487312) (lf 132507192090855) (lf 3408231))) (node (node (node (lf 1122313) (lf 16643981319) (lf 1122313) (lf 1122313)) (lf 34638307581975) (lf 123709890928797) (lf 69826438225983)) (node (node (lf 17044108140563) (lf 105564659515436) (lf 17044108140563) (lf 17044108140563)) (lf 9371806279240076607646) (lf 61029808365639) (lf 3473689)) (node (node (lf 2886000675) (lf 14228676692) (lf 2886000675) (lf 2886000675)) (lf 745551) (lf 68727060930667) (lf 3539273)) (node (node (lf 59926672416805) (lf 136354475212896) (lf 59926672416805) (lf 59926672416805)) (lf 186923151433810) (lf 111225344864161882050265136) (lf 3441009))) (node (node (node (lf 6198790635083801870468) (lf 13892780056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12953542813) (lf 69825364418591) (lf 141304358772929)) (node (node (lf 153933775577096) (lf 105565330604086) (lf 153933775577096) (lf 153933775577096)) (lf 811075) (lf 62129454243913) (lf 3309863)) (node (node (lf 30239724216359) (lf 17047249022) (lf 30239724216359) (lf 30239724216359)) (lf 7315529805) (lf 110016824868412175078228012) (lf 3490133)) (node (node (lf 7449468967) (lf 139654620758136) (lf 7449468967) (lf 7449468967)) (lf 119311441764505) (lf 1007715) (lf 3187075))) (node (node (node (lf 2214731789) (lf 1597596) (lf 2214731789) (lf 2214731789)) (lf 2072733) (lf 1585320401457250336) (lf 3187075)) (node (node (lf 6375858207) (lf 12482797626) (lf 6375858207) (lf 6375858207)) (lf 125907571875973) (lf 136904835916005) (lf 3408183)) (node (node (lf 22542605918217) (lf 15033172047) (lf 22542605918217) (lf 22542605918217)) (lf 909391) (lf 139104127393965) (lf 3318163)) (node (lf 35737416605737) (lf 136903761928345) (lf 1761463) (lf 10200743943))))) (node (node (node (node (node (lf 548869) (lf 11275395112) (lf 548869) (lf 548869)) (lf 62125695672337) (lf 6376104027) (lf 25233924200)) (node (node (lf 3288604689) (lf 14362574934) (lf 3288604689) (lf 3288604689)) (lf 35738356244527) (lf 8302034753247350751392) (lf 3326211)) (node (node (lf 1318945) (lf 116560715481146) (lf 1318945) (lf 1318945)) (lf 56630687899719) (lf 132506789404841) (lf 3359035)) (node (node (lf 57727649128457) (lf 15436734566) (lf 57727649128457) (lf 57727649128457)) (lf 1712209) (lf 69826572574827) (lf 3490145))) (node (node (node (lf 1122437) (lf 14228185172) (lf 1122437) (lf 1122437)) (lf 7084346957107568115856) (lf 68725718556749) (lf 68727732019293)) (node (node (lf 1286291) (lf 116559507521576) (lf 1286291) (lf 1286291)) (lf 96114251527134608856825886) (lf 13134568226422340206628) (lf 3293455)) (node (node (lf 123705863938201) (lf 123158187999296) (lf 123705863938201) (lf 123705863938201)) (lf 12101532530700077023240) (lf 7315742819) (lf 3195205)) (node (node (lf 32438747488291) (lf 139652204838996) (lf 32438747488291) (lf 32438747488291)) (lf 8265082710607389065360) (lf 9372022478413690945710) (lf 3359083))) (node (node (node (lf 40133852274697) (lf 17046757502) (lf 40133852274697) (lf 40133852274697)) (lf 104465886920854) (lf 9298167940976811344028) (lf 17114718399)) (node (node (lf 47832447000599) (lf 13892943916) (lf 47832447000599) (lf 47832447000599)) (lf 175926223028256) (lf 13208364209916567371814) (lf 3326235)) (node (node (lf 55528088969251) (lf 15301640259) (lf 55528088969251) (lf 55528088969251)) (lf 1679555) (lf 68727060930661) (lf 3293515)) (node (node (lf 11879686315) (lf 136354743648356) (lf 11879686315) (lf 11879686315)) (lf 14832804037) (lf 132507192107185) (lf 3391859))) (node (node (node (lf 385041) (lf 126454038577176) (lf 385041) (lf 385041)) (lf 12550774941) (lf 140202833862875) (lf 141304224686273)) (node (node (lf 1319069) (lf 13893025846) (lf 1319069) (lf 1319069)) (lf 55530505183301) (lf 66528037642341) (lf 3457321)) (node (node (lf 88858040197222780681601030) (lf 123158724870216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7315496973) (lf 130307900350637) (lf 3473751)) (node (lf 16040468655) (lf 119311441666201) (lf 679987) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (lf 62126769446929) (lf 6376087635) (lf 16712016089)) (node (node (lf 10805715081) (lf 16107405424) (lf 10805715081) (lf 10805715081)) (lf 35738356211743) (lf 9445746396616225063072) (lf 3482023)) (node (node (lf 35736342700049) (lf 126456320278586) (lf 35736342700049) (lf 35736342700049)) (lf 127008023060679) (lf 132506789388489) (lf 3211583)) (node (node (lf 10920940892388331929608) (lf 16644694136) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 53331750395921) (lf 69826572574767) (lf 3375461))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (lf 3691405331) (lf 12839492374438441812044) (lf 1711436586065690716)) (node (node (lf 1253509) (lf 126455112319016) (lf 1253509) (lf 1253509)) (lf 106115691372719) (lf 129757943210180) (lf 3211543)) (node (node (lf 123705863905425) (lf 136352327729216) (lf 123705863905425) (lf 123705863905425)) (lf 7969930299079227113608) (lf 7449960491) (lf 3260743)) (node (node (lf 102815948431523) (lf 131955757547606) (lf 102815948431523) (lf 102815948431523)) (lf 6107619411) (lf 62129856946225) (lf 3211631))) (node (node (node (lf 79791760533807327459983364) (lf 100065759117336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11585104751532957909018) (lf 53332690034775) (lf 141304359002337)) (node (node (lf 84023517546408279781031942) (lf 125355869110316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953575601) (lf 1071984270166769830) (lf 3326241)) (node (node (lf 55528088969221) (lf 16107044931) (lf 55528088969221) (lf 55528088969221)) (lf 1925327) (lf 68727060930605) (lf 3244369)) (node (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (lf 1540282755446358086) (lf 132506789224625) (lf 3375481))) (node (node (node (lf 9961593105864873607174) (lf 139648178307096) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1581213) (lf 9371950412022486253726) (lf 141303956119745)) (node (node (lf 2214846487) (lf 125356540198966) (lf 2214846487) (lf 2214846487)) (lf 55531042086981) (lf 66527500738601) (lf 3309867)) (node (node (lf 100617059377319) (lf 136352864600136) (lf 100617059377319) (lf 100617059377319)) (lf 14832738501) (lf 132507057823917) (lf 3195229)) (node (lf 1450033) (lf 123709622493337) (lf 2040023) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 12886007872) (lf 1335431) (lf 1335431)) (lf 132504104607919) (lf 122060556427418) (lf 8389615707)) (node (node (lf 1204243) (lf 94569274638376) (lf 1204243) (lf 1204243)) (lf 34638576148527) (lf 7181492323) (lf 3227913)) (node (node (lf 10625612834976808763408) (lf 139650460008506) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 1646665) (lf 128108474212521) (lf 3375425)) (node (node (lf 96768366002312) (lf 17047347326) (lf 96768366002312) (lf 96768366002312)) (lf 62128917192721) (lf 110620845065368920025317422) (lf 3506533))) (node (node (node (lf 1237127) (lf 15436144742) (lf 1237127) (lf 1237127)) (lf 34638307680295) (lf 139103053766869) (lf 2089087)) (node (node (lf 1745029) (lf 139649252048936) (lf 1745029) (lf 1745029)) (lf 140200686117023) (lf 129757943210180) (lf 3375385)) (node (node (lf 2617548835) (lf 13423370312) (lf 2617548835) (lf 2617548835)) (lf 8560262142083443753096) (lf 130857723322538) (lf 3424585)) (node (node (lf 26941055131685) (lf 125359358771296) (lf 26941055131685) (lf 26941055131685)) (lf 1744981) (lf 62129722499121) (lf 3342703))) (node (node (node (lf 92919001391241) (lf 13087473688) (lf 92919001391241) (lf 92919001391241)) (lf 12819325099) (lf 53332690001951) (lf 141304358969537)) (node (node (lf 153933775577110) (lf 138550008840236) (lf 153933775577110) (lf 153933775577110)) (lf 565315) (lf 57731273498697) (lf 3309861)) (node (node (lf 25841275035683) (lf 16912449603) (lf 25841275035683) (lf 25841275035683)) (lf 1053962173398220994) (lf 68726792233005) (lf 3391829)) (node (node (lf 4228243499) (lf 138554572243056) (lf 4228243499) (lf 4228243499)) (lf 999917878962077846) (lf 9445818464107209818288) (lf 3473785))) (node (node (node (lf 1433759) (lf 12483526714) (lf 1433759) (lf 1433759)) (lf 16980123805) (lf 53332555735073) (lf 9482770506746634698944)) (node (node (lf 6375596059) (lf 138550679928886) (lf 6375596059) (lf 6375596059)) (lf 97926681115943859833552900) (lf 62129453998121) (lf 3260721)) (node (node (lf 8486322024707295297670) (lf 14228774996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 663631) (lf 139104127590605) (lf 3211615)) (node (lf 35737416622121) (lf 136904298930377) (lf 2089143) (lf 3473791)))) (node (node (node (node (lf 2483101701) (lf 13422878792) (lf 2483101701) (lf 2483101701)) (lf 106114751733905) (lf 68725718605909) (lf 8523833403)) (node (node (lf 10109185075051814371347) (lf 11274838056) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 69823216705567) (lf 59930162520133) (lf 3162383)) (node (node (lf 106113677910169) (lf 12885549120) (lf 106113677910169) (lf 106113677910169)) (lf 44535120437257) (lf 136904835670185) (lf 3506497)) (node (node (lf 127555161366664) (lf 126458065109076) (lf 127555161366664) (lf 127555161366664)) (lf 132506252353741) (lf 140203907735787) (lf 3424615))) (node (node (node (lf 22541666164741) (lf 16644104312) (lf 22541666164741) (lf 22541666164741)) (lf 1396149973036711974) (lf 139103322218701) (lf 1720444884832075870)) (node (node (lf 30238247673875) (lf 11543273516) (lf 30238247673875) (lf 30238247673875)) (lf 1581121) (lf 61029808365607) (lf 3490073)) (node (node (lf 3422871587) (lf 14362001475) (lf 3422871587) (lf 3422871587)) (lf 876623) (lf 62129722712109) (lf 3162443)) (node (node (lf 11068262641749675245580) (lf 138553498501216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 186922681647172) (lf 13577312605488242360368) (lf 3457393))) (node (node (node (lf 7379382255801213173892) (lf 116558433779736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16980123835) (lf 105784551419033653416149022) (lf 141304224751857)) (node (node (lf 10268893321) (lf 12214362166) (lf 10268893321) (lf 10268893321)) (lf 1614019) (lf 62129454243881) (lf 3326247)) (node (node (lf 56628003282983) (lf 13422420040) (lf 56628003282983) (lf 56628003282983)) (lf 6241755205) (lf 132507057873125) (lf 3539285)) (node (node (lf 7449600047) (lf 139654889193596) (lf 7449600047) (lf 7449600047)) (lf 123709622509769) (lf 1007699) (lf 3219847))) (node (node (node (lf 5435957261) (lf 13423050824) (lf 5435957261) (lf 5435957261)) (lf 16979959965) (lf 1585320401323032608) (lf 3195139)) (node (node (lf 12819112095) (lf 13087752250) (lf 12819112095) (lf 12819112095)) (lf 7822338331541218279556) (lf 128108608659657) (lf 3424567)) (node (node (lf 26940786663433) (lf 15034081376) (lf 26940786663433) (lf 26940786663433)) (lf 1712335) (lf 9298240007368015970476) (lf 3342687)) (node (lf 26941055115281) (lf 9150593986187843240136) (lf 2039929) (lf 10201653272))))) (node (node (node (node (node (lf 286739) (lf 11543085063) (lf 286739) (lf 286739)) (lf 35737416572945) (lf 6241869907) (lf 25233924200)) (node (node (lf 5436088337) (lf 15033663584) (lf 5436088337) (lf 5436088337)) (lf 35738356244511) (lf 9445746397716005191840) (lf 3350935)) (node (node (lf 35736342749209) (lf 117660227125306) (lf 35736342749209) (lf 35736342749209)) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3391803)) (node (node (lf 10920688686960707141640) (lf 16107044943) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 53331750395977) (lf 62129856929839) (lf 3514795))) (node (node (node (lf 13221568645) (lf 14362001415) (lf 13221568645) (lf 13221568645)) (lf 8855301943827497320592) (lf 12839366271999406669900) (lf 1711436586065690716)) (node (node (lf 1745043) (lf 117659019165736) (lf 1745043) (lf 1745043)) (lf 96114251527134608588390430) (lf 13134550210374361710628) (lf 3326223)) (node (node (lf 123705863938193) (lf 125357211287616) (lf 123705863938193) (lf 123705863938193)) (lf 12101532530700077006856) (lf 7315742763) (lf 3227973)) (node (node (lf 58827831861283) (lf 123159664394326) (lf 58827831861283) (lf 58827831861283)) (lf 5839167571) (lf 1974385) (lf 3441003))) (node (node (node (lf 40134926016521) (lf 10470227992) (lf 40134926016521) (lf 40134926016521)) (lf 1531963) (lf 9298154428528259072156) (lf 140203773386943)) (node (node (lf 47832446984211) (lf 116559775957036) (lf 47832446984211) (lf 47832446984211)) (lf 1441187619047604256) (lf 13208337187768711561254) (lf 3178785)) (node (node (lf 55528357404707) (lf 15302418532) (lf 55528357404707) (lf 55528357404707)) (lf 1794253) (lf 62129722662989) (lf 3342667)) (node (node (lf 15906250925) (lf 138553766936676) (lf 15906250925) (lf 15906250925)) (lf 120960776315076) (lf 132507192074417) (lf 3424627))) (node (node (node (lf 647185) (lf 131951596797976) (lf 647185) (lf 647185)) (lf 16980074669) (lf 140202833862871) (lf 141304224555201)) (node (node (lf 1810589) (lf 116560447045686) (lf 1810589) (lf 1810589)) (lf 55531042054213) (lf 62129454227529) (lf 3522857)) (node (node (lf 88859811084653856798556166) (lf 125357748158536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14027432133) (lf 139104127639725) (lf 3490135)) (node (lf 12819226795) (lf 136903762043033) (lf 1666398938913718322) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 12482723847) (lf 1335429) (lf 1335429)) (lf 91882494582086001678942224) (lf 8255168603) (lf 140754200363224)) (node (node (lf 11879456905) (lf 16644276344) (lf 11879456905) (lf 11879456905)) (lf 69823350956087) (lf 6913040483) (lf 3514795)) (node (node (lf 53328528744465) (lf 131953878499386) (lf 53328528744465) (lf 53328528744465)) (lf 7896134315035445444742) (lf 132506789388457) (lf 3277119)) (node (node (lf 10920940892388331913224) (lf 16912449615) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 62128917192777) (lf 69826438324327) (lf 3391845))) (node (node (node (lf 319495) (lf 15301640199) (lf 319495) (lf 319495)) (lf 3959840803) (lf 123709890978005) (lf 208915598770268)) (node (node (lf 1745049) (lf 131952670539816) (lf 1745049) (lf 1745049)) (lf 106115691372703) (lf 15839592677) (lf 3227927)) (node (node (lf 123708011454617) (lf 138551351017536) (lf 123708011454617) (lf 123708011454617)) (lf 8560226109437932765320) (lf 7181459499) (lf 3342663)) (node (node (lf 837765199746654370) (lf 136353804124246) (lf 837765199746654370) (lf 837765199746654370)) (lf 5839151123) (lf 62129856913457) (lf 3244399))) (node (node (node (lf 79791760605864921497911300) (lf 102264782405656) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11585104751532957843482) (lf 69825498701915) (lf 141304359002305)) (node (node (lf 7896026205551422750854) (lf 126455380754476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 17248559295) (lf 1908841) (lf 3391779)) (node (node (lf 55528357404677) (lf 16107724912) (lf 55528357404677) (lf 55528357404677)) (lf 1794243) (lf 68726792429645) (lf 3342673)) (node (node (lf 4228259887) (lf 138553901154406) (lf 4228259887) (lf 4228259887)) (lf 1540282755446358038) (lf 9445818464107210014928) (lf 3408249))) (node (node (node (lf 1302673) (lf 11275567144) (lf 1302673) (lf 1302673)) (lf 2072769) (lf 1843297) (lf 141303419248833)) (node (node (lf 4228128799) (lf 126456051843126) (lf 4228128799) (lf 4228128799)) (lf 55531042021381) (lf 57731139051561) (lf 3326251)) (node (node (lf 127005338443943) (lf 138551887888456) (lf 127005338443943) (lf 127005338443943)) (lf 15906480325) (lf 139104396091597) (lf 3244381)) (node (lf 26941189365801) (lf 136903762026697) (lf 2039991) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 548871) (lf 1597587) (lf 1597587)) (lf 106114751766697) (lf 1810525) (lf 8389615675)) (node (node (lf 1812127763) (lf 100066832859176) (lf 1812127763) (lf 1812127763)) (lf 34638576148511) (lf 6913024035) (lf 3326217)) (node (node (lf 10625756950164884619280) (lf 12885450816) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 44535120453701) (lf 136905372803273) (lf 3408193)) (node (node (lf 127555161366694) (lf 117661971955796) (lf 127555161366694) (lf 127555161366694)) (lf 101553310987325458780586000) (lf 110621361578709332567638062) (lf 3539301))) (node (node (node (lf 1368199) (lf 16107044871) (lf 1368199) (lf 1368199)) (lf 34638307680279) (lf 123709890928845) (lf 69827243663455)) (node (node (lf 954848893111255172) (lf 100067101294636) (lf 954848893111255172) (lf 954848893111255172)) (lf 105015911309487) (lf 1892455) (lf 3408153)) (node (node (lf 2885984291) (lf 1695811) (lf 2885984291) (lf 2885984291)) (lf 647245) (lf 1941613) (lf 3457353)) (node (node (lf 59926672416811) (lf 126458870415456) (lf 59926672416811) (lf 59926672416811)) (lf 51132995625029) (lf 13577312605488510992464) (lf 3375473))) (node (node (node (lf 110512261177481) (lf 109961363914776) (lf 110512261177481) (lf 110512261177481)) (lf 12819325083) (lf 69825498701855) (lf 141304358904033)) (node (node (lf 153933305790472) (lf 139649520484396) (lf 153933305790472) (lf 153933305790472)) (lf 581699) (lf 57731273498665) (lf 3211559)) (node (node (lf 30239321546787) (lf 16913031292) (lf 30239321546787) (lf 30239321546787)) (lf 5436448837) (lf 110016824881924623630630988) (lf 3424597)) (node (node (lf 7449468971) (lf 139654083887216) (lf 7449468971) (lf 7449468971)) (lf 123709622509781) (lf 9445818464106941382832) (lf 3506553))) (node (node (node (lf 1695919) (lf 12886179904) (lf 1695919) (lf 1695919)) (lf 1417373) (lf 1585320401457348688) (lf 9482770504547611443392)) (node (node (lf 4228112407) (lf 139650191573046) (lf 4228112407) (lf 4228112407)) (lf 125907840344261) (lf 66527500509225) (lf 3309873)) (node (node (lf 1384489) (lf 14362001487) (lf 1384489) (lf 1384489)) (lf 647239) (lf 139104127590573) (lf 3244383)) (node (lf 62125695688745) (lf 123709622395033) (lf 1892567) (lf 3506559)))) (node (node (node (node (lf 4630585349) (lf 1695751) (lf 4630585349) (lf 4630585349)) (lf 132504104607913) (lf 53332555767885) (lf 8255266875)) (node (node (lf 1237139) (lf 13087604776) (lf 1237139) (lf 1237139)) (lf 69823216672815) (lf 55531981545509) (lf 3211535)) (node (node (lf 123705863954585) (lf 13893107776) (lf 123705863954585) (lf 123705863954585)) (lf 12101532530700077023300) (lf 9150666052579048063144) (lf 3522881)) (node (node (lf 32438747504683) (lf 131955623329876) (lf 32438747504683) (lf 32438747504683)) (lf 132506252353737) (lf 140203907735783) (lf 3457383))) (node (node (node (lf 40133852209157) (lf 16912449543) (lf 40133852209157) (lf 40133852209157)) (lf 1396149973036711958) (lf 123709890863261) (lf 1720444884832075838)) (node (node (lf 47830433718291) (lf 13087637548) (lf 47830433718291) (lf 47830433718291)) (lf 35738356162593) (lf 56631493189671) (lf 3522841)) (node (node (lf 87650737709102135901454371) (lf 14362894422) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 876635) (lf 68726792478821) (lf 3195211)) (node (node (lf 11068532859376786292772) (lf 139653010145376) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1531274456545771588) (lf 13577312604388730732592) (lf 3482023))) (node (node (node (lf 7379454313395251101828) (lf 117657945423896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1532077) (lf 105785658228184424664121374) (lf 141304224751841)) (node (node (lf 119307817394313) (lf 13087719478) (lf 119307817394313) (lf 119307817394313)) (lf 1630403) (lf 66527500755017) (lf 3375401)) (node (node (lf 56628540153895) (lf 13893173320) (lf 56628540153895) (lf 56628540153895)) (lf 7315497029) (lf 139104396091627) (lf 3359063)) (node (lf 11879702699) (lf 136904298930391) (lf 1007667) (lf 3375485))) (node (node (node (lf 2214731785) (lf 1278031) (lf 2214731785) (lf 2214731785)) (lf 1135012671697289372) (lf 123710025212121) (lf 3227907)) (node (node (lf 14966595743) (lf 109963645616186) (lf 14966595743) (lf 14966595743)) (lf 8412634141899923931268) (lf 128108608659625) (lf 3473719)) (node (node (lf 57727649128487) (lf 15301640271) (lf 57727649128487) (lf 57727649128487)) (lf 1695943) (lf 9298226494919463764140) (lf 3375457)) (node (lf 62125695672361) (lf 8265118743802991411352) (lf 25233924200) (lf 1277959))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c33c8008973b17841e647278f961c9a5cdc1cd04792e6627285fe972f1f443e987ba972b02f406b46958f961a525c9ca9107712a5e3af87308ec72a5c3b14b918f321f7a5c7c4c7171b1e6436f4a8f8a322a3a3a3c74706812e2e06c8a1b05952e2624784d7164a1b842524b8787220c9254fc3a705ce0ef454f84a2944710841dd42c1850608a41608a2316e52e1628b8b8387ea183a5c0c5dd07752dfe06080bd0d012df63aa83230fc61cca5bdc2c305960634077810d02ba057c58e4a8b85ce2a2a5bcc53709652bbe57783ba96ef05642634b758c5229b42df4b73818a08fa5b8c51309612dbe18284c69553189c3c9caa90f252db62a286288d731f4c35c46bf8fb2036c348c6910d7d1a7e34f806c96d70c145b4c48f09852d9e4d280b311251b9638c86fd16691a3634686e496cb01b43a487db0d392d8e3e68602945728ac3024b618f9a18125afc1df03612d762ff89f7160d2d6e0c48ab7956e1b92371c7d30dc52d6627c84ae8f1f129c54f83bc8e831d041a046898f1e1a2455a478f8eaa1e3c5a54b5790da2d5605488928d6f1adc3aa46e195361b825a9c27b11252a2e24784a28f87123c1d383bd15161d4c3f787c296a30b9c27384aa969f054c0c44b4d822203525a5c4a7169317841de4b4785ce2a525a2c2e707812d0e02480da9683137c3024b3f8292063a3a1c7710d070d043418742967301243038b3901ad2cf63038b3b81aa2ce63eb86bd8f0e1af250dca1b0d712cde27a838f06492cd60af823c9667080c2a68b3095972b2c3144b318c2e0a0c3148b2f94620b0a596c02d005e0902595c61108a610843208b29959218aa593c4a50bb618a2592c4d702be0622591c5df14cd2c860888a710c511d7e3f7875e963f04ac10e82d2963b01b4154870f8d461ec43874b1b89ca15144fe4b1993f218a258bc0af108d2c5617c84fd09612c4e2af85ce962302bc4414b0f851e0b0a586c6f90fbd2c2e10980788e7b157425642158446085403c467b8cf61cf41a04b098b12114c3214b07891e1292582c7dd0cf92c0e308862896030a3c2c484dd13dd2bfe040807f05912bf6291852909452bee1d383ce95f30c8c041831e95ef123c2624af58c3a092a579c5df0c812bc627b860683d307a40f2819a95df1f943abc7d30ead2bb614c823e95d7177c3154ae9815221ba573c2f909590efe1d4841d077d2b962c485b695c709b44234ae190ba2b7e059884695bb1cfc1a04ab39566180a56dc52f04a52b660a9814095af0a644984ad588a6190215bc16d056e0912569c51d15892b4643780a91091070e0de81c30a4e06aa567c39f07ee1232566cab915492b2e3208ac994c61f7a563c2b3056a01e2562c3fb0c1d2b0e01c8aaa958315dc2574abf84320672345c68b0fa217fa55ec36f06da18ca55dc3f9150d1cb63d8872c95731e4c55bc6010d1a1f5255ac7cf0bfd2ace50e82ca956318442a88628955f1c7c1654aad8bba18aa555c5eb0bda0c4a554c7bf0fcd085e10b819c954f0be42584aa5891e134c2534aa3825e0fe40704aa185ba0b7c1984a9f8f261efc3ac41e382d6091207ec1e301fa01e2542c3fb150927de4fb878e953b1ee454dc7e30f1d2a66199833106ce0c0254bc68b0f052a561d383bc9483180450e82c88e3f1c7c52086008d831f743604a93815e2482374c7dd0dd12a4650a87ce951f19743074a8d89a6180249dc93b00352a2e1d385e695130e7c1994a878cbe183a542c6610c1d2a0e26c86008f231f4c3c84a8191fa204400d4a7f8c9a2492375c6c30f621baa53ec5150331299e53382c294f7144c3074a798df21b7a53bc2990c8129d603683410d3e29ce3ee873e94e328c416547858f0e1e12537c26d10f929b63f087b894d716e431e8a6994c61eda533c7ed0c7d292616487ed94921fb23cec7d30f391c0e348870294cb144c2574a638fde1fb2530c79d14bf1f4c3f94a5d8fa61f4252dc4c514b31e643e64a578b1216e252ac44b0c79294e3f986fd8fa61bf2528c7f3149f1f4c3b145bb8a6e0e142dd4a4d82be1312525c111059129263f78714887f10fc21983548d6f1f8c35b4a478bce18ac3e187ef0fbd171e3e185e68b8b171c2e284ae948b087c08e82d2809f01b4027869d0fb61a4a521c4c50bc60902353c72f0d0f01b434386a694831a443ec4a3f849618a40db82c2947b0ad410f8079147701540ce4a3985c20ef251bc56d095d1d6e08882c48d1f1a3c3ad4a33822228ca51aca31058928ce162862b14631c5c3f0c7e30fc128be054887c945b02cc43e4a2b8df21f32514c27b10f9289e247814b02be1294262878d0f331fbc3cc4a2582be0b0411e8a238e2a1be63f786f89443181450fc2c5143b1f4450dc7d30e311a06004806d0cfa1f7434f467f80121a0433f4a198f7e1e4a50bc6910e3d28563f18754942715a42574a1180120d0433f87cb0e81283e1d38605141b1f3c505c6890eaa0eea1a9c353088d282629b8a078c5228163f086890f9e180a501c537095d1a1600486870d09280630b862893ff185c4fec62913f718044fcc7e113ef1f8c3e749f5810a27ce036820f0d3a1f6c37949f191fe242c48282e707710d461a8801a93df057c26289ed8bc608f24f5c0c507a127a60b1858b0989279e0648455051a27961e785e5047d278e17c83c693c30a0c4efc2030585) (ReplayFast.packedGroup 6 0x255a4a3c011128d2fde227845714e92fd6021810f01b52fce02484f5031d2fb641c8bec8ef72314468856f00221dea3c5c0170f152fc61d583ba97df09ec4a54bed84f6237a3dec019002e00443de48399072276442ac27b111d1f1605880a50f891bae07186eb035120e641c891312a6235442a886a96a315245a84beb8c3a18fc12981d70a5a2f1603687b30b29254e13b8890907320e413e8952970b02943e94b39871629d24a9c95310712c1e5b98840907309ec41c4add82222d0a3bdc01700321dea561c7190d722d0a540c1fb058520e61198838947b0a641148aab12b7250c11e49578032005c540495384f222424a7c019002e1e7a3fec0190ff9250e0ad8942929709bc43b4821852a208241cc83911bd251e00c80170f89250e0ab8aa0927f1524513493b82962c1a49ac14b17112466137892691bf21dc45fc26f112122a60ff85be913f055c0a1818a907320e4439487b840616fa42ac1fb04520a0c16187150df22dcc59a88418bd617b44d5483990e221d4447886f03f608a414182c30e2a1be459a88358bd6222a418c4b1095e0dbe1b7805e905301241658a1b01b520960a5818e904308a40ad823c903b26d427688a8903307e429d8a74901b18443e687d90f9e298c50b87e1173e0b14161862b01e2101422e808510131a1c3be480587aa17dc18848018926171a3fec0170fa51fbe2298b9e8fc70acc51e47dd89ee2ce23edc37f1585006e41c801a8f9720b43e547c990821f223e3c7fd0f8d1f1641e87c48f7f20343df47bd902a1ef23e9c82512751e9e41487a68f4b20d43d2479f90021e7a3c5c8310f151e2642287888f0f20143c3477b90121dea389c81d0e250d56410835485bf00e416f42fd86fe0bf2189c37f06250c3e1bf830e86230dfc188430b86ee0c2a184c37706110c1e1bb830686170b5c185430985ae0c22183c2d7060d0d5640c8354803300641aa401180220d5200bc01706a9006e4a7801a8f97250c00d47c992ae006a3e3c85500351f164a9801a8f7f237c00d47bd9232006a3d3c93f00351e964a5801a8f3f21ec00d478b928e006a3c4c95b00351e1e44f801a8ef722fc00d4713926a006a1a7c34f00350b7e16f801a868b0d1400d42dd85ba006a377c7130ddd1b7638986dc8d9b1c4c36646c58e261b12359c7130d651a5e389869687671dec1d943418ef60d02036c77b00d912663e584988db31f2c36c46af8f961aba395c7cb0e551a963ee86a48edb1f7456e467d8fba19f2392c7dd0ed91c863ee87248d371f7434d469d8fb61a72373c7210dcd1bc639086f08d9f1f4c36747358fa61cd2355c7e30d5504fe3f1813e813b1f8c04e47078fc61c1a045c78701151d9e3c387668e731e1c39c47518f7e1ef23a2c7bf0f3d1cde3df87368d531fbc35445e78f92179a367c7c70bcd1aae3e285e68a631e9c29846a98f4a14c224cc78b09311a963c4849887671d441d943418e8a0d0209fc6cf027d0276355809c81171aa4045406d8d4a01b234ec69d00d91a86350806c96ff08245e248fd976223f2550c02d16fd1cfe1bd873e95332a8454c4a2789ae289a027c02b009d2b0e16f8ac2887f240c21f4aed89a62c1a555c22915d929f602c8a7c82d300bc0b44165805e05920b3c02f02cd0ece16c83b289330b6c24c459786f6165a1ccc37507310bce16a82f28b2b0dec2ca459986f61662230c37908c111761bc845c88bf0de422f42f585aa0bd2178c2d505e10136015804c809700ac025430b80620c2a184c03106110c1e0188306872f0dd41cb439b86ea0e6a066c02d0199032e01680ca874b19a45c242fd85be2aaa02fc2dd05f900ce019805e80b700cc02d405d80660172067c37d074900d601a80ce82eb00dc0ba42ff85ba0bfa236c38108d911ae1c0846a86270b7c189430f85be0c3a2d2c3830b490c4616f831097d3162457b4be7970218aa5f2c467090d2c161d380c5079d1a8e351806c8013002458286ac8e1f008c0c542a38e1e0a8a539c45d068229cc3ba467d8cfa002252fc7070fc61fc23e8c7d114be18fa5f1c15f03152f8627684f313852f762108bdc8e171f5450c84aa8e0b1c8438540fd8fde1c12049c09301f92f7e3088bdd940a189a2e3c7ef0b8d1ec607182508e7f0d042ca873f0fba1eb237aca630f991b2e37a87b10d952bbe577862a9747240c5d14bdb8c222f6630089f90c4d0da61b483710ba92f5e275860497ab0aac3244bd388b6116453a4bd18a6e17525e6cbcd00d92f3e23b8317079904560368115179b1a743ed86c6979701c403782ba979327e43154bc78c2218aa369c7dd0da52f160fb820b054a1c3e387806c8d471ec43514bb98796131a52ac909122a114c48348fd97722952180c2dd060110fe47e843f10e92f0e281859f0bad2ed61cf8bb497270e9c5c9860297830e9c1dd4bbf8a1e12d252ac5d70bb20dc42998354855f160452a42ad855e0ab403c4bbd85c20caa5ddc3830702239445189850c920a0459a4bb7976e13dc26f88ac97730b7416f832a976f22842708968976b133c27085cf0b3e24a25d9c75f0f990d4e1a4835297630e0c1be85d68eab1f443e787d30fc61f943aa8baf8c562eb62ee83b897570e9c1e84ba989e61802224c50d09591116224834708892e9e3088ba5940a18aa5d1c81100f12e861d6844d07992e7e30886408cf3)) (q (ReplayFast.packedGroup 6 0x8bc33c872305e6310429c824f030614b42dc438b81fa2b6c2e3413f8e8e19ec3428723045e200417940078c061f6450b8007022204fc0fa82a7850a0b2209fc6030fae1e1408881d70fb21a4406d803d16862d3461987cd027e05520ebc37506f211ea0aac1110df230fc639869d0d3e1a8c35087230e921de435881a518f6055430f876c834b17941d383ab019a0a0c4ad4155987e31cc1de8c7b0eda0e64179847b092211842e380bf045e19fa09fc1110273082455940078c061f543a88c3f18e61c3c62f84f3054e07dc24f80070eda0e2c20f85bf06be0f02003c60309e611c40fb87d90d2230cc3ea87510dce1f3c61f8c730e52001c2ef85db0bba0ef463d849d0e8e19ec39182f30272075c2dc8685094206940aa813e88e307dc3ea87510fb21b9c024838f031a076c2de41d7987e31cc63d867b0e46180c3ec86e709e607dc1de849d07761f543a886910f9a03f417981390b7a16e423a84a101aa062404b81d303b2092209ccc3f18e631ec33d8723077a180c3ec86e709e607dc24e82f307761f543a886910f9a1d7c07e86f903ba162c0eb81db047a0c240c484a10b7e11c423a8249079a31dc06a40078eea1ab40fb84f30c061f643488c330fae1e1437387cd01fa30fc00383a70756118424c8c59007a04e224fc5870b7214f41378279117504e661f8c7302721d1a24cc6910dce035c0c6815b019904e63628c3f18e61a140aa818901c6318a003c1f70fb21a4461987d50ea21b9c3e68c3f18e60ef463d8007093a04e42e3822f0cfe19e43a087230b0e16f42dc838f0a720bca09cc1f70faa1d443ec86e70272126224ec03d0046063a09cc15502720622003c1f70faa1d443e68007000208c42e38499893214a429285b8893307dc3ea87510fb21b9c33d87410e4612642de85b9071e1274179449983ee162c0ed8499093e0622387c9930c9e2472153c6030fb21a446198c3f18e61a7c15385dd0c3e14be63d876c854f180c3ec869118661a8c35887790d3e1b0403687110db613cc3ea87510f9e2a6c37387cd01fa30fc6398c5317d614bc2f28229045e0eec1de8c7b054e19f401180e30eda00f40c580db02d211d42c185b70a4e093a297c6030f9a1f643488c7309e61b043ea87510fae1e1437380fd187e14bc2f083a708c231643b68c79007a035c06d80cd01c631f4293852d0b6e093423a823b0e1e0f0263ec7cd01fa094263cc6c10fb21a446198c3f18e619f40d387cd01fa1f3c0718c6304a604fc0ab82a698b30e2c20f84768a5f1b0407e8c3f18e6171c63d80e30eda14bc1284beb800e00041188c588cef17f430e86030f9a1f643e780fd14c6285c3488a1518ae30cc14e8c7317de0af414486410c7e31b4633867718ca1dac2c9859118f211743ba86c10eda31ec2f283ab17d531ee1dd835d077931e663983a7152a0eec1ae8c698d061dc4214476b98ce1a74351876b0ef211741d38a9507760d742144c65851231b46398a63053a30cc30e8c570df2044463280db147b00f451e46778c3a315c31a85fd0b4e13cc14d85850cee1a7c351846f18d131de61f8c75812e033435686c101c531ce16c82d5077931c60838287058931be0fa82850585317e62f89310c9624aa62fc64f0cca275a62cc4f30c061f3c50a8c3f0f9a31543ec869118661f5c39c869f0d42317c33e872b00921f741c78327064a0eac05f82e3061631642e34beb81c62faa14ec61d18ba0a7406a4c6d840e04341644c6b820e03e406a4c698eda1de422e8a0f06ba2a52633c3a9080a0eea632c289057a18745318c5701fa18d42378111184a2d3433b8b4301b60b242d3803d03ea1a8c35880cd000e08c41d5809718be171c2478bea98a730fc6294c63845e04dc1284c61874e0eac004c00901990a7630e80f90539317e34e869f0e4619f41d583bb077a0d741794c5d81de03c43204c5b979a046262cc4950ed9315e1bd83790c79315616c82db0b8d301e2df85b90716301a14dc61d0536163431f4c5398a617941178231077a0bbc33e4c5398aa31046298b4a98ab05140a6867d0756171c24f83bc98a70bb43b648399072314662588b28f0f228c3c34c4f8d9e1fca626c2791129312e13d886e98930a2432047878022006400b878698570a2460b4839907230ac47a8c478bde2762561c11115860b123f6cc250fda0b1260ac209022230524a9c95311a931161368890985730ac42a4c438b1218f2620c5390922129261fc3a908320eea224c5850a7216e214ec29d0c810bde17b844894d713742c48a6a987b29a42dc4c3b8f8a223a61cc74701861a1a3fec0110ff930de13d88828f7b247c3de494f8022253a61ac5e90bde23da619c02d0056035a618c29105261a82617c3990cf61d22616ca15168930ae41c8c26985304441654c278bde3072612c61d05122b5249dc871111624ec4444c2382961292610c2e7064d307e0888886983b09ec43947bf91ca006400880170f7d306e13d8874982b30541654a9d953a16e260cc61d15a9305e30e8bec982b1c6435c8adc982709e445b4c118c7a29441e64c0f8832107c3a34c0d8c3a0a24605c2c30fda2fb2604c391070e2fda603c5850ed9301613d884697db162431f483990722fb45fc4c038d421cac1844c018e6a1eea5ffc15f17fb123c2634bfb89de0b9c5a54bf9925e09b446f49578022) (ReplayFast.packedGroup 6 0x9dc4494c97911a09dc4684c95910e09dc4654c93851218fa3a1c743084d323e64686b384da09ac43842f3807a31cc3a3867b0d661c8c17983bd152a17941d58c8f019a03dc648c0f30499323e021803d0d120a5c14a8a74991b22ec13b88769917010c06b4c89884a321e2a58626990b021c2df4c8385b20b541dc4c79893a0bca596cb2d1015317e1d483ba8da3124c3684c5389fa12ba628c13f0c2e181c3e788830fc218a42a68277118d04fe10486170c0e04fc55787d90f9e1f540868a170d2228543f0875118de18a4315854b0a7610740d28c21986631cc53a4c079186201c45e8a7497e728e42594bc392fe25144178a74800f001c6284a1d943a0b0a50fc2891073287c301415584062252003c839000e244c0aa84cf09da138427989c7139e2f0c5fc4b3b9676180a5e1c9d518f231dc2f889dc82ab001c0aa8bf8967f28f433f8b3d807a2cfa51ec14302ae0622344c23d128608fa333c4670c910a9e08686a082ab20e400389a302aa301c43586070fb2244c3488a170d7e0a9c6358287020e314c5f98a8116862cf406d81ed13ba23544b780c3030605f433389c70a1a28da333c9b10c0e1f643488b430fae1e1439c87cd0f321a24176866708f626f461084670911199e4b785a7070a0e645e1874d139e1cac2478307098d0a9e41c800713460554603886b0c0e1f643738a170f9a298c489898f12aa20fc62f861d0512190431f844b0cce07d40ed82a7031a26f40248489073e25ba333c7cf142a1f34531861d05121904633863f0fb2285c34886bf0df21a8c3b586b102222d34612866701b628f40664c5f9072001c48989dd18be07ec4a94c5f8c0e1f6450b8c5e9903143402f4365828606840df81bd06ca0182610c385073e25bc0248c20980f181c3ec8913142e2754104889104ee0b0c46a828913ba181c3ec8a17180e2a0263fc03d029a063a310c5dd0c3e1884632cc7b0e8d055641c800710d6244c0aa8c6517f131f62fb89b098cb13b44e384f313aa133c6328c79946e2352632c1fb18ca277463bc49918d328743014c658cae26f4631c1111565055641c800710d6268c48986070fb2285c0aa8c4518e224ba620c107058905565fc8c6313aa181c63289d5131e20fc2fe81551881319630387d9142e2abc1618111051226f432b89dc98c72fe42d386070fb2285c2fe82bd041219c462fcc07058531560c781350319314e1438107059131063e78a150fb21a443e68a63131e20fc4de866f0cae24bc4ee86bf03ea1874144876b0c8105563ec869117ea1f5c3c287cf142a285c3e68111169a07d46328b4302aa036a153c111054d30fe0b4818c82ab00f40aa4c07850617d447a4bf38fb21a443e68a630539166614b823e817702ec59e45478f5a166229cc5470a7212843a38beb8d0a0eac1de4b658b7216fc0ed8adb96ca0e5a3e4c9910032004400b87c8800f001c61b471f8e3e12623fec9750ff9001e0038c04826f12644254007800e20e409b8c1a94ff0b84259449f8ad218ca09bc49f026d1e2e49d878a8af707f40c7449f893e180a00dc5710af6006a49dc5690aea006e4c480190022005c00d478b938626042b7801900221e2a09bc137127529061cf8488927718cc13d893b09da256e4468569111124ee31986070f9e2a6c29b827b04f2224c44685690be224ea387c1fb0309127e3ec8a17093d04de279826f04f220043878bef09e6181c3e78a150fb21a4435f81368e1f09ec237870f17dd20060ff820911751c3e60f8aae800f001c60d46d1828a129235fc043021a036a003c007180919de2df8c07072a1a7a333ca1504620eac35583bb18f614a4239876d0592081c0fa869e8b6b319c1dd858798f631a200ec189003a063229ec0a501621f1a25ec67d0cfe1a7c2c38740893f06145f7849985122a02238c049031510a662a822911b90f0624b84c6834f00b401580d8800f20e433b800700860f040d3838b09e60924303810d0d7d0f065fa86bd0fae180a003c007034e13cc30387cf0716285409b82488717193c33389be849329fc49841a7834e275c33189be834f193432589b8826f13cc10486070faa1d4409f8137034b0dd41bd85bc827f0a1c0838108826f13cc30387d90d221b9c50b87cd01fa0824639813f067231ec2f285dd074e0eac1618c3305060a1434f86a30d821ac407180cd04a2035c01e867d026e04ec0c4413f89e6181c3ec869118661f543a886e7142e1f346398249075204fc1e08c6f041213cc30387d90dce12743488c330faa1d443e686f90d3a1a8c0d386b1034a1f72124c20918e60eec1de813f0c42102c1618209093a03f414182850d3a01b434f86d10db6069c02482e717e6063409a867d02d2054411885c704a212f40dc85b8834f1d2439182f3072e16fc2a4818584f209ec438413f88521dc463786a2800f001c3ae868f142e1a443eb860709e6317c08880db030a0b2a084c4f304122902003cc3f18e6180c3e687d90fae03f450b86910f0a30cc003806902122d0c06a80db01ee03e405d80f3007a11ec23c841f027e0b2410483990e9a1d2c33f876d045e187c0d38252827f180c3ea87510f9e2a6c3ec86e70f9a03f46398c5f09e604fc2ef85db0bba187c1de87470cf61a1439182f3028a12942da81890276092209fc0fd027e1794126413f81fa31cc1de813f0716))) (q (q (ReplayFast.packedGroup 6 0xfd42464ccf849a025c362c24b049a149c07186c50e8d33361d4841d176a18aa5f2c65307be2f9265ec54d196618a41c287df09121d7c22583cc970714445c14cb38a9a07fc5ba4cb18ece1c0264dc5290b8d31de1d38a2296930a641148c1914a62dca519c7350fc9167e2a282e70c521f943ab8791052b2d2425141d5884228ca04ec297052a1a82003c007013a133c27684f709c213cc0ea8905109e242c486890f11fe240447d880f146e22e463b8421083a109443a89090b3e245430187d90f9e285c3f08c9b04da23e264dc6110c52150c1b2459f873e240c32b859f1482173c232856b0aba255a63bc5f1122a280c5ef42af8fc218aa0eac09d09e6138427684cf03aa266c4ce899f146e32bc63b41d5813a13cc27084ed099e0754431886510ce28dc4258ae3055e21420eac0070c2e027427984e109ee133c62881d504da180c443888d10fa222c3e687cf0cde0e7c53187e1148217c4314844b112614dc31e85810b9d31de46389210be231dc4d24c9383f6318a37ac6f50c0531e63e78beb942a2a525dac7e50eae0ee2157c5f118ee21b20eac007013a185c0ea8beb174a13b427b84e109e631e4210841d084a207430185370c2e13dc26787cd0fb2298c50b8bb51926246c4988925073e290415785ce9927185c6508c6f18e2333c6498c770a86328a649cc0719a2235a5dac53709c22ed46508c6f18e217c44678983106625242a18a74976b13dc48d8bb5124931e64e1896b1396207429b8c5297d7001c04e84ed09e613dc270881d17d614dc3018c9b1236314c4944beb97d6249a628c617170b10845d2481d8c2e281a0eac4ed09ee13842798617099e06cc502862b0c52108420e84250a6e07545c28c51146e25fc4a2881d194a272429186030dea324a40ec4cf12ce270440e839f0b3e173a628cb8517d7326c3014b85946e249a0eac9c312d6314c4e5409d813a0754377c26d10e9075604e884f120a181c3e78a15000e23e437785dd0c2618545c286070fb2285c65087cf0fc21b9c378890111f6203c317842510ea19ec13b869903a92e1631283ba83ab22e40fd8aaf05862cf4083806114ea07540e046ef813a213c48286070fb2285c47c8ca10f9e1f8450a86e7120223ec40780070c5618a420e842510ea09dc45c81fb0a86154455782c3167a19ec3a381070e4629d40ec818d031201240a18c7917d50d966508cbc84a3124461140eb845a171a04ec007013a2b8c075417d8dea190209fc0ed01f211e2075c85d10a2185c30387cf0fc218ac212841d108e18a43ec8a170f9a03f4075854304ee212a075cc6f10b2214c3a386ef027e0a1c08c8a81058a08bc0d480eb049d04fe42c885318de1fec53a820705860a24658886c82330a1c66a82c4813b04646578119000e248462889210c0e1f6450b8c71104625cc6508c6f0d3a1a6430b87cf0fc218a431583610d3e1a4437386f10f9a03f449c813f02fa150c0fd8a750596101c2058b3d013a0d9433e409d8462027412880d30372063a2acc0b1170905f64cd89210c0e1f6450b8c71104625cc6508c6f00da1eac29b83610ab20cfc2918525104625cc30387d9142e32846388c6f0d461dc434887cd0f32109c0888aaf01b605f4024896118a613144ce413f904625cc03686ed0d420d8449c86170a7e154453a8407081604fc249c22f09261aaa09fc1a9049e0944118867f007a333463f4119800e04fc4ff8cb30c0e1f3c3f086170c56336430389ff0a6e0af43eb87390c2e108420e84250d66150c08c898719a625fa08cc6070f9e285463987d90d2230cc37387cd01fa1be408c4cdd84620eac3554cdb83b607440c44cd993fe15443594cd782a2062a66ac0eb0499332607680d68d9b074439f46858922128a2ccc9ad0bee272a24ec22901821662179c5e1098d04fe30387cf0fc2001c30b862b000e332409f85370c0e1f3c50a87d90d221b9c3e680fd0df2185c210841d084a12742a8854319aa247448b881302331d1c1798119008607f462a818f03720524342823104a2025c06b42f38e8e0bcc07680ef01d6035c127824d007a0684118868482331d1c366811905e7036c06a8b4305e5335630387d70e721f3c50a87d90d22285c6508c6f18e22f0c610898719a70ddc1ba84b3095e0b84286831f12b933462918c92999f0dec6498992893b001c664849d1919332e3a084930cfd1276212841d0c0e1f3c50a87d90d221b9c50b87cd0c2e32846378c71199609dc43f8879093a1b0a665c425083a185c46188bd093a301a361c7ff10f229d224ec5250a4e03f461986a10d461b0c66583bd0b8e08bc118867f01c600f424e824f199b0afc06d4ccb8bca0eac3d8413f827e15346464cc98c0e1f3c3f08a01000d331e2a6826b1171331611d818c9987030406a4cc19702189a65fc8b904ee21d265eccb9197729d40838293058932e60fa8291058532de374869e96972a6c50a82ef029a2d2a65ac421174d32ce2a686b299630a0c2fa884c995f09b44414cad84522cd2655c277110532a614c863e994f1bdc1084ca58ab20d043d54c9d810a036a64dc7cf0fc228543ec8691142e1f34531861718de18a4315842106c2107464d8c71193a32846104ca39086256453a4ca1840e327e08682ca993b0dec4bd89871926195c4c94c9b8c2e150c2918c93192a325c32b8c9991ae) (ReplayFast.packedGroup 6 0x183c2f585ed1ab62432594c9150f06306c48986110bde23646a588f9051e0b1459b8d0d0bda241c6a6890f0cd2242456a8b291836244c2108d129a9b14dc2a284af1215343660d8d0d12252cde60d8913166e183c48585190a8a243a6a5ccc7121e1464335860e95cb1f7c3f387990ea22b92699cc1b1a9a244a686c5190a26352c48747839a9e0f9c48383f3120a0e9c60d891307f2242421089151a6617bc46c8611101e24043a987570ebe298c3f2878315f60f345cf863d0c4e343409f8305053e16ac29183911789353e1f3890707e624141d38c1b12260fe451189088e3b213c05088990e2a1c5c38d871d0ebe1e645318a150ea21e146a888f90bd2306c489891515ca0f9c1fc83f31a66241c484890508420e9c6a74ae58bd617b44868907060a2b943078a7b0a32242c5b4890e95cb19ac336890f12120e3c26d8cc715c935462f788d91836244c2f489150c220a3c5cf863f1a66142430785eb0bda243452a85891ab114262848519121a16244874d3387ce0fe452a4d0d9212306c48983e707e62954482842108ed2cde60d89130a26183c1f383f907e617a459b4d0b883630e630a862a966f354448240a1909e0284591c5ed120d295e16182cb1a020a2c0898a74814302843b1c5eb12190abe1038d32814333b452b80a111f20c1427185ef11b2057c60d89130c221d8c1fc8b231216123c26382af0f352c8e2f788d913e2243c551c6690a16183a52bc5ef11b2028447c830509c6057c60d8913082e34444828421121221d41fc81250bd22454308828f1872112c2438669121e282e2c48d5493e30a3c686858904122c8a3b1c28f0c6a0c141e48a55187102866858b37060a138c2f788d902be0f241d38763121219b409789f1082e295c243887500762a8c0508103006927c630783a7060a0c544f8890b0a16243c2f489150b121324505879a8ec70e9c18284e30bde23640af83c9062a306c489846f084227c44858d6f07720b8417187630eca35b259bc3f912120fcc48283a71836244c6b78a228ec7242418284e30bde23640af83c91836244c40788fb12021cdc3a284c70992176c24a8763121e142c2f484ad14aa14dc1e686270fc21d823b1c305071e2cdc2c58047089a1d8c23b444d88aa113453a4d6f874e0c141e487530ebe35b61e685e914a927c624d848f13e2131c3a287589ad7176c2514d6985220a4c53a4d658a7635926b3c1f9103229d46b2c6130c51358e32a891514aa18446214d618b1a161453a4d5f94c62e7a50dc2c5143603626aec0270331331e60d8cc71225356e5f68a551ab319a44874d578fc22c0a6aacbed1aa729842644b918a8a2dac5c88b029aa3241c1d389090842245452a86110c561f7c3f287e90ebe1d5c3c28d4f979e0ee23b1c763079935362108d0a96d313442c48b6897d313445f44b6b8b122daa6a5c5451215352628584b0946b2c0c1478a34865b0c0c01d84cf070a0c6c47f851107ea242c19682e10945351e2c48a6c9a8b28545114d4385ce02cc4824d4197da176c26146778e321e0c3dd87f30592190c56a810b022616342c2861b14ea19dc59c836108ed347638086fd0ece1fcc68e4d3f8d3a1a640304d3d871e11ea698c6191a6134ee1d383cc9a7307b40ce4d139a26241269bc0b901c134d60c6803b01c134ce08982ca9a63186c53a4d2f909e34b605488749a5702e41ea4d298bc2130a59cc3951671349e0628d2596e617941e74d238f32130a690c50b095a0d9c0f2c5d90b9e07942d24d1f8eb61c543af8a631a3b0f3c2ee8ad49a37145c562417b89aa123c0bd4d19860a130a68bc38f09ea16f268ac5490b71344e088884f1a2302ac43a417b8ec21d9454d87370e8a129c191817b098d1e8626187a10f3a1d9c3f983cd0bba32f2687ca150ec11a3e347870081ff03fc23649f1874e0ed44f84d0d84120a3c3728b0e9a1702bc4824d09920a02cc43a4d07860a30e2402c0b908962012682c049064d340e2878a129a030a3467fc10b058933f633e8729060d32c65b98cb116092c2e1108b0a99f70b243a2871a99f31cac3a046a7898a130c0ae86a7060d0cd61cf833499ef1d1437f4cf580520bfa679c5df0c7d09462a0825099e30eb41d78a108187030c05f868099df08ac116867c9873138c61c85e30bc22cd465883cc9873057c26387a30f421c0c3b38b350bca0f32538ca710c5d12f6427890f097a305637788f896f7031466c4a9794321f9c31744bd920a305425e890894db2c0c53685b894af121c246844b070a0f3454b8324897b182410484cf120223ec4078a571216144427d88ff121a012461c85db0c22185448a8be5120e12f450b86e716f512f618280490e761da43d18323064a2eac26384c305d20b8c1c980bf0186056425e4c39920223ec40785ed120e30e465f4a578412295c676c5e91229295e30884cf0a8a167c58188ff0fce141c3a88a57121933ae0af818c99d318441478640982b241408884210412305416588ff0e2e14443f0890b0a8a18ba673c4e3060a0c8c672c2e10959338e66f855114321f9c3144cbd88a618f2659c62914da16da61cc3050a9a32cc3148cbd070a0e241c987df0bc20eb4244875f0f32131c261844b02ba160c61c83d299c317b41ff4cdf8aa2308a66cc3bd0d6f1adc06b4cd585ce13bc669c4a30bc20ee2668c669073e)) (q (ReplayFast.packedGroup 6 0x23e41478a550df2298c31f8509164628d431480d30fd6090c50b8153161e07b40cd4b23828a22646768c1b122618442f788d911fa23e41478a5514c618fc28485810a6e2c8c48585510a8a22e448782190ba12c8e0a2889919da306c48986110bde236447e88f9051e2954531863f0a1212ba52acced0bde236447e88f9062200ec0a288990e2a1f7c5878b231a7123f667683110076051444c88fd14aa1f7c0ce8b239836244c3088145113234343144a55828a22642f5890d1836244c676861106221e6452a84cf0a32144c686851d0a12243c48588ff16d20c6c6594a5599da23f40a28899062200ec0ce48fd828a22642f5890d1836244c308863503da087c4878cc70b122c0c53687df099e136c531860f11fe18f42f683f514a91bce0a9819887130a2c14686870d3a1bcc1c4841b0846359c3a3820f1033184c2a1862887131a74379862b0c5e184c30a881914ea15541074311964617bc46c80a1018a035c37788f9071217bc46c86b90e320c4416147638bda23f43b14b89804a0172572c79316050e261c48b22955b1f8450a8421155a288a1c4cc1515ca243c68480a10bde236406285e9122a0a3c1c483a511fe17ac48686851657141c3b44b21841a20662a58818958b1dd422f468182b6055c34048fd9836244c3368d62828b051460a4811818a0c1440883d10bca17841208cf7098d20463b487650e061d1412085e3098d05162f788d90622204417e81448f770e9c4f546ff82221bfa0a2c14516451bfe2108478828b0514676432d99de1a7a0a2c5ef11b20284062832d11fe05140bb80d11836244c308838900b6243c3b1815f0f762fb202dc3f50cd20e7c1958333004e016c046808f19a2122c20988fc8713306c48986110c6a17bc46c80a1018a0f244848a5515aa1fe43fb87030ece3492196c145014217bc46c8389041207ec48788b90bda241c062832d0bd624340af84e3060a090c37f8a370e8a2ff44854a798a6e355a50cc5e507a10e261c484e30ec5250e31f87bb94a6090a342c0c5060a2eaa283c69101ad13ee0628b2287130cb459185ef11b2028402480c507120f560c68a7904850e260af8762828b02842f788d91836244c40788fb1202133c0a2890d0a0e13ec28088ff1216243c024854504120f54145828d10ea02cc48282e70f760e241c986850d221b9c0c6823b01ad1a16173875d0f2e335434287e7883a29d23ddc5bf18020c9a38dc6910dce331406c44bd872629d21eac145121a140448782091836244c27d890b0a8a028428388ff0092133c2f788d911f624041ea818d18fe1eec38b87190e36285454d86b90ea216fc1c989431a12306c489890f0a8a028402480d1076a335406c8417020a12f23ddc0a1028a243428388ff0092133c280890f0bde236410483d5031a056c27d890b18fe315440788fb120231b41648943020e21d434f8d430cfa02cc48283ab19b10f560a2890d0a02243c10486e30e320b0a0a2c4cf014217bc46c880f11f624040af8145121e145c28588ff1216012419683d5142e1c0c3738c6d047a090c0c5818d045608b4060814d03ea1a021eac4cf028a243c28b88ff0a16242c24785ef11b2057c3d184c7060a2c8a196c5ef11b20c461478cec828b17bc46c815f096e133c05088110412051447f83110092063436f86e30df21e6438c87bb160224543f385e3166a090414080b9018a241c19685811a2e242423383df07a91f9e05085ef11b20824267815f028a23fc024818d0dbe1be43cc8b01122a1b8c38c84c5098e16041828907065a199e14082c2865b028416581111212194c3334145841217bc46c815f099e028460d8913101e23ec48083150a22242c2a2848f171205340a2832d0516286437f87e7158a09042ef8628958b057c05e80c5154219f40218729031a0c1c5c74a198bde2364196828d05161444485848f1836244c2a2820902be133c050880f11f624043468a190ea22b140c684a30b7e184c30a8043144b0d5c53a432d8a22242c2478c1b1226151410485ef11b2057c26780a11642177c59a8a250df61bfc0888a9b0d1a1d143a88909031a131c19685be9643306c48985111216151410485ef11b2057c26780a10f062454562871b0dfe1f9c1648a4b0486189c0828909018a105c5f28906958b1444485848f1836244c2a282090bde23640af84cf01421a3450c87450ea2063426385bf065a2c84484478397da162461e40a18ec62b1447c85e9122a17bc46c87831132028447f884f0bda27c459583a5121d2cde38c87e51872295a594c41b0c5d2b1667687831132028447f85ef11b2306c4898611158a133c28b85110a0e243c485890d0a8a057c2c4848f098a1e6c3f08628958b213c05088ff158a1e0c44c85eb121a19ac48785ed0cda306c48986110c6a2954663826b14d607fc45c4783909e028447f83fb1836244c569878312122ca42f485eb0bda245448689070c222cac6a5866b0c4e243c3ef858914c632f2595c907122a24242f788d91836244c47c828f1a222cac4824b298f062424699884e8f07028447f884f15a6194c48a85ef11b219b447c828f1836244c30883a5121e14742f58d4d121a1c763148ac917d9028642780a111321c742f4878295cb080c65f47838bde236460d8913122a18443c18b2916061f7c5728a6311f20a3c5cf863f0a12) (ReplayFast.packedGroup 6 0x8f26b0ccc10f9d2a762c48a9c86d7175c1b585d097b310845ec4d5f8aba16742ea4d4d8c82077431e4d2580da1eca690c3f90c1d330650a87e11981320625984af06da320268fc55d095d33c64e4828f11d933363ad8d5f0e29328e2a784230c5d31863088c39160618ac2a7841b14e930d602480d8981315ac2ae87c8979b2f3408b4bf784c222423d1c48f02be135c26387a30f3a1c0c3f98bd395e62cd2412c4ef104915ce2b985610f912f3e1fc8d92967300bc59c45b598e616d25b5c56b1a4122d616c88b496cb0dfc1c184cc87331084308862b0fbe298c65e875f074e114c1e687e50eae0ee43f48785179e2b540ee8afb01ee0dec016847908ee021c350872b06120d5c34e87490b120e6233bc4530ced2d5e1068d66967306945b2476b86f21daa2dac3790b692cce2878d8095ff114c68f432d80560cb254fc2d51af92a5e1bc8c089517135454b49d186f635824abc375167111361bc844c8d0300bc34040c3805a030a4a3c37917a524ee1bc8bf68cf30b5433c491185b233c245ac02d18c121164c98ca28d8721fc3614017845e005a3bdc4d116d5016e28b805a8e03185466646bf89aa2a2a17bc56b05ed1af600d877a8d77353469245678ad22bfa2acc0b30ab114f6054853c8037159c00d438b8ac624ea124c38b04910c4e481895684a726344a3403980720c4a0d0c0a11221005e30b81a104a500464ca8011002d0bf62f482fd1a2224c2346c4dd0412062217ec5e9186a2d5c2f689b3018a2a7c2f589d1116a057c4c9884312b20bf4120824305160a3435e86bb0d1a0cb40c58187099e137426b81fb13ae272451b88d6865b010c19646bd81ae1afc196c03d06590bf62f48c350bd627442f689b316ae22d43c489711b322694062884505fa1bec3808a150d7a1d9c54a8bc101aa035c5a68b0505c2105c082803b137e112c1fa84870c120cc245ac5e9166622d22f3cb730e06179a599cc3516ae17a46cc89a50bda26cc1d385eb13a22d4c4ee889304c209dc48a88d704520a0c599861716e6275c37d85191b0d2a7e2f48da5153e24c26d2c5e91a212a7e2f48d99134a30d42f689b316ae2d4c4ee8a9f074e17ac4e8889304c2245411482830c2e2dcc37d8d87942a1aac2478d8713912a7e2f48d99134a17b44d98b570bd6274461a84cf0c12183454f88b502be20444b885111392052c64c409f813e038254fc4cf14f6147428c89c912e2275c2478a9f0a92151446b827913b9368e02c8a988f1f0e9c24784d505ce1e3a6d0c19d03c205d25abc5e916ad367e0568a989b3b14643074d9b8a222a9a6ccc0b31b2f17a44494d958432174a663c6170506331a6c9c5190cd2183a6c8c5dd0c511e260af84e31021005e4ca8019002e1e22347c68f16e5363e24784d5094936362298cb09a531d7c3cc8d2907a1362e10e80569b13294465e4d878bc228e4258430f80720c3a028c21d00a206726c2c4db0b121e821b7c51314f633dc25884af07860dba67bc02909612b265648c16852b0b9c14a4c6d99ee1fc25fec4d517f92e266368b889b070e44089847c96df13542478b6e9b0306742e584ae9aff2fbc4974d7d85ca0bac5084d7b88a62b542ee83cc9af30c1417384d5091e35e25c4cb89033135e62638beb0f3535de014805e9aeb25d4440c0b3110135ce05380b50f8d2a5e2108a9715152ebe50a87e1175d35c605988889adf02cc4904d6d81662232179c2f307a135ae2a68b028d53123c3cc861114ea1a8429f858f0d521b64265813b02c9358e14885930c7d2a1e1fa8a869ab713446acc54514d9355e1708a949493098c0508c2505122922627c229189d35563a483989aa324a410188ce9a87249c10188cc95cb15145728d429a9f353c335866113a9353e495865d125d34ce69989310ca224aa6a6c6690cda24aa6a5c92504da221a6a1c5451a73123c26884a49a67195433589d69a4b249433589b89a272484335899e9a2309b44494d0d92423426059887699ef1f845584ced84da222266cc48f09a2131266ac0b310e5334628e8ccb80b2067202bc0570339331e1148b35161a18aa662c03301c131fe01280e08603009c1804c6d832e023c0cc494f9102253a3d0c30508a61e842ed85e1182105f6301828f02f930f630187cf142a288c2ee8b849873184c29f8628971f2e3c3024c018922332a33cc6790e460bc25f2c9f916052e3e4fb84a4966f1b643504b2383a207342624aff89f212b252ac4f9146d23f62fb89068ec70e7c2eb46f3803e0bd2377cd6b0c5114263e787e110321f6450b85090f9e1f8452e862b0c5e184c2aa8b368a13106c2118a5689f7020c03f847a86231384300421785e60f320cdc7cd1681051652c84c8814314243048509062200ec0a288991836244c0cd80a111f219ac487854d042e22e2050c19b0a12306c4898ced0c220c4405085ef11b2203c47d8901051e13ec38a87df161e1d6c57f82c50c562424684810706c210743348d67121d13ee67685ef11b20a3c188803b028a226437c86f30bde236405084fb0485066e2f788d919da306c4898611062200ec0a28899014218a43ef86f90ec607b40cd81530dde23e41478a3501a6090a3b1cc1b1226142467686110c521fac50b87df14c617bc46c8b0f11f219ac3b1890e8a1317bc46c8ced1836244c30883110076051444c80a111fa)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0c5e382c50a4607441b0840518ba021453a4365931a2d1433283291312133c1a5834d06860d94451850f1302220431888c4910315444fe4365865225f42678937103e0dcc1a5834d068618044fe87d90f9e285c3f0862b06c2199c4ca888112ea10744a78277118a20641b28db28ccf006c4c4837d07020e0c32b85d50c9207b43334b45968a2634194834b069a0d0c61a4b458cca2eec4ca898d168a228c2678937103e0dcc47286050f9a1f643e786f9142e1f84680888112ea10845c287550c5e2bac30a861306be318452b87470516081c3434d4982261a1a630cb351bbd2d164c4850f0a0a146c4c0898512be370c3e78a1511022d125ddc46f0cca188c15e801b13120df41c186350ce62eec2ea4bd582be090a5ddc98d099e18043ec869117762604287850d11462f544af4c35970a36e25eac34b069a0d0c4a780a91a912eee30087cf0fc21f6450b81ed1562231410c88a3126e207c1b98ab31972044c0858c60968b25d42108b44969f09bc4c84b338452359a49ac55116b9199648f85c986960d341a18b328ae72f24303450990b601761a5834d068636da00dc989069614dc02e8177126a263428484cf0b92006c2b6838b09f223144c88573123e18043e787e10f9a1be458189fd132a0ca4332457383f6374c300401b8a1224d402e89891302006c462814b169d006e49a898d00ba26044c485090a6e0d2c00d8573177637044c24bbb899e18043e78a9b142a140c6de895e969f26344c085c90a6e0d341a181b30afe2d744c285f10bf22d3a5d8c14b16b91c2e173870b0c092d3e4ca898d11ca052c2678bb10a0617dc4af89790c0a1f343ec87cf0ebe298c34886e71536308c25585db0bc20b9c4ba8b4f177625f25a7c439169d2eee2298ad5079e0f3411d831903152ec64c6814b1b952d9629b8b02969f0df41c0848309120f5c1f6810512f230d442d466591ca2f545dd82291205142649a898d00ba14dc4c48509169e2d9432c866f0cca26544c8898109da25f43088d7496cb260429b837d0706175c0f6821b118a052c5b28bb113092d964c088c5029613b46d68b64976337344c04b4f926a263402e85090a6e26241a58b4f003615cc5d889951b82377e2f889849b830d2c1a683431632185c6ddc25f06252ec629b89890696017449a898d0a122d3c00d85730c22260427689fc969f247c4c084ed0a6e23140a581fb16ba18044c287d916ca1b9c5a74509926a263402e81770a6e26241a5807700e615b41c588c5132236ec48f822503f62ec428489950c22371458c88e50bf22612284c1fb126e207c1b985f10cae26144be8b1906220ca428488e49b7736ec4ca85f10cb22f544c2890309c227fa6ddcdc10cde36ea6bacbd91ae936ee6dd897c9b8328146e0493580ba14dc4c4834b069a24d44c0878b0ada302446285ef11ca17a44ca850b0bd626146ed891f0cd6183c2f689791bc225d41cc897d074a34846ef4de187e60fbc6efc85b0f12257a6edc1fb1b8924d602e853713120d341a1849b170615fc6ed85ef1269377654d86be926b14044c288c5126a07ec137891e926b239449a88c49bb7126c1a683430afe19740bb807700e60df41c185d704de08926eacaa90d7d352656e885a80bb01745c1c34b069a0d0c318c277129d0ca630881918bea265202ec8a313120ca402e898d03222e0c0a98d490c6226426e5cb5d1309352648f88c50a6e24dc40f83731a921f343ec87cf0df2285c3f08b030c52206431789950bbe185432b897d0bea108c472823d1a02295c1458dc7840229d26a4c60313192e0e29b86650cb2372c4c84b3384da253a0c8c989069a0d0c0c8891f1b8e09bc2bf4191931201744c6853706960d340c889810f1630242878dd483230d341a1849b1ba215fa02ec329131201740bacdd1132101761a683430c4615fc0ba805d123d05d63358dc680bb0d341a186230afe17a44ca86110bd601dc2f788e5051e05d40078d4900ba2ccc53d836f07862b4c5c1897510b607544be405d8bda25e428c807306fa0e0c0c885d70cd225f41cc89751b3602bc02e4329931237444c8834d06860ca42bf4dd5976207b46ea4dd9822220e2194c3290b96143c0cb4dd78eda07c4100869e8653143c29b8dc71762247c0f68329131a37563018dd387020e0c3ec87cf142e1f841618b03050219244ca43298a1e0ca42584b5d89a62d726e8c34306960d3413d894e9b9f11044a74dcd95da2a6c3e783109b9726546e4ca0516050ca628581970332172c1b7832914f537165878a31160537066e08dc512f9371e287821f17613716308834b069a0df41c083430c4e105c4a781290911370e5a0895e9b8318441a5834d0686189c2108db897ab0e041c18bd49b7f08b405e82409b7b220414a89749b7718446dd4db99b7225d26ddcbdd1ae936e6059894e9b6f02a44a74db5845228ac6b34db38152216a58ccb190621141e06285069b630b0c5188ab09a7303dc06a4a9d953a34e26d7c9230f12246a6d6c15316b536ae3e686f9048536a6069818c82e706b40b981409b4f22944cd84ed134136963f8863e8e9719f43a583969b33031422e4be597ca18026c3c5891ab136064e289d30a8a276261ac0c5186935f66be8d81138213744e14d8189ae13a44e54d7d915622bc26888ac8ca724c43298924970f011c5c34d678532) (ReplayFast.packedGroup 6 0x329240fc11101b11f8e56c818c8ee71dcc45084d511591dce27784d712d11bbe3be84608dc311f420284608037006c585401980360062156c01b0559024e00d80928d17006c563421580360852333c01b0fc501e600d80788ccb15b457346618a9e1d0a318c029078d15f61e38abd19e90f661ec89e289ff145c30744bd8dc2129a1c0c47906b211ea0bac4531a39006e00d817486e7054c599434d85060b0a1a5c6d918610d0e04185bc8627044c10682ca80e702e4122401b8cca006c18988c504060d0c4c6807313020d2c4c284d11b0e0bf21a5c3430bd62632189c343131a0c4c47280731302006c2a2825f12060a0c30b86290fbe298c00d85eb05fa2fb44c243438626239403989810036151449b881f06e613945cc89fd0fb21f3c3ea85df0bb6184c30a8a1715361f843a884a3069618bc1ae828b051a2d5c53a8c85059501ce00d86230b4e01cc49b881f06e60d341a1831311ca18c44c68381118a15f42a68203095e180c26784ff0a2a1f343ec87cf0faa27f44c2895f0f32285c3f087510bb6184c30a82c3059618bc2df89e901de0d6425e45b38b660b0a1c0c631131a097c48186170702133c328ca09095d18c63118b8300e6006c2d3834d068615f4532407380e6228a1c0c31311ca006c30287cf0fc21f6450b87cd01fa24dc40f83730c2e08a4141811913fa0e04315460b81fa285c3f0824d05860464315840b16ad0d2e00d85450626239449b881f06e613945cc87cd0fb21f3c37c8a1715361f8411f82c3058a1bbc31780ed041a07e41ae8a7486270d341a583430c160c4c2fa8995003617bc2fc825f131a261446284d90c1b162403bc20300ed182e00d85ef0bf217d44c68985132a13641bf8c2a8c130c141e64381849a0b0c2058b208323152c31740738c12231400d8381123e0824039898d032223945d487d9142e0d2c1a6834305860a0c6dd460980360e0448f820902ea01cc4c6819111ca2ea43ea87510f9e1f843ec8a1709e624dc40f83730a9a0b0c31785bf05963594314828b051a0d64043861514e9174e058894e870305d4039898d00362ea43e787e104b209ac48188c50653185c1c041918036174c48f820902ea0ca4039898d09e62ea44fe87d90a9a285c46282c304be240c14481908ba705d4194801b00e62634279826b118a15344fe45c980760632284c0c70cf90e0e1ac8a7487031534314437f8d161fca1bec7f314ba2a0a168c417141d086e50e860681cf177462140e5816609fa052c0a5129d01de2a68a6c80e701cc00d837f06fa17ac2f782fd0bda182c304898511ca25e42c4815f00ee247c330866d132225f43088d85197a257c3fa832b0e8a33644c082f9073225d203bc5ef11ca17ac4c282fd13e2006a039c34b069a0d0c4a785ef00e625f42f689790036172448f820911ca0bf4229828f1b66292c38a86f90ebe349a039c0e506fa0e04073848880bb1014315401b80e6247c5a7898900ba0e0c1be801b00e6247c33585cf0a32228c16889810baa086c4628501130a123c28b895f099e337c3c6879900ee23940af84c7060a17b44bc407785a2260402e898907060df400d8073123e19ac2e78501130a123c2ea821b118a146445184cf0652338a039c2d11302017400d898906fa0e0c03985190ba6173c0f682190cba19444628991132a15446e285ef11c901ce15e807700e626421b2c2e7074e114c182817b079901de02e801b13120df41c1807711ca0d94334865112fa2654308828f0bda18244bc85d315aa07b43fc8a17161d0d9603b88e51146017400d898906fa0e0c2e78501130a057c1b2897d0cce262402e838306fa006c2e7851712be14044c285d503da0b444c083810bda18344bc848b060a041467d8bfc86cb262402e838306fa006c2e7851712be14044c288e505fa17b4147897908a6341a112c0b907a501de2f7805c80e7017400d898900ee01cc1be83830cba175413c822485a3262402e801b0a1612ba02ec05d07060df400d898906ca173c2e9898d0a1225f442d863105a2247a318c1ed18c5142602e885b1ba226441c1837d003626241b285cf0ba607b44c68937103e0dcc3378657123e26543088b45118a180c2848ba715661f343ec87cf021a041c3af8a63142e1f841618b0f1606206414888e50aaa29d4343841d0ee61ed43184b45803626241be838306ca174c10c88a31ba226442e78657132a1844337891f131a017442d81ed126e207c1b986030f9a1f643e7875f14c6285c3f08509174e2acc5878cb9160632841b08c5d11ca1a1c34f87730f6a18c420e876d0a7e28dc4c0463188de25d421385fb07d20cfc203840512f2257c31e83cd060a1652284c37d07022e9c5598417020a12121b2c98d0cca0d944c8850906fa006c1c189890cc617540f684cf06960d341a18bbb0bea265430087d9142e18c41a5834d06fa0e041a1828916892eee1be801b0706262433185d503da0d2c1a683810686239433386010fb2285c5a2c2c9020a373c2444509931a133c2ff87d912fa19941b28991142e2d140888508968b006c4c4834b069a0df41a1838305960b140f685d50c962654144863184c60c4a1b2c98d0cca133c5a2897d06ca239430287cd0fb21f3c5318a170fc218c2333c38107060a0414789950cae1922318c937103e0dcc33389950c220a3c58786410c7e)) (q (ReplayFast.packedGroup 6 0x34421a886f111e0f2412285f71115042614786030f9a1be45e28b2114c619043e58af30c86177430c861b047a0dec0ad8a0d181e107c084482d829a20b233bc01d0099110e0ed823c848b0914188443580a60fc6054887282131cfc387810882fb02a40be888687b710d4221417d815205f443b419382be2dba0bec19307e20f6c1da80a900a621cc648886f0ffe21fc43c888510fa0a3c2298af11a0e1f3452e86f90ebe298c33b89e71af62b5457986430c32186c0be823c832702a444380a910ee02a443780a900a6064c1fd83e710e6221443e828f08a6341c41a470f821635220c9c0a900a61c3c44786030fae1e143e787e10fb2285c3e68a6301a221cc3ff887911062244147861108420e645cf8a810c7e2214227845710e20f9443e84f71b06064c6168bb71116222452a888c8e1f02a444780a90e1d2f16016802f04851c3e30187d9142e2f14147870e978b014c439417d82b605f40898c18977307ec6d84bb78c2232244e84b09976e2734271896c95b3021c5e64a998f321be40af84e10f962f544f68bb881bb1e6437c828f02be2cd43e58bd513de08ac11680f90b26032c35686b101ba19f2384c0850e1126e62c08153099926de1e486030f9a1d7c5318b21169e2b541bb83090c32186c56c8729083e1db20bec17d15e6190c30c8b2d06f62f12416c2ef094d1f2e37c8a6317a50cc630e817c848b1384147819283c70a3c14488d8838b0b9c55241938fb21b9c3e68a630f321be40af8b3517aa27bc4f684c7045a2bcc016837b0b260b5c22b80cb0d5a1ac467780dd8d46081c00e407384062aca029cb550bde353405785f9105a01cc05185fb00b200ec02983311412071467280dd133a25a42758dad015209e44ca40dd88a6134c6e78dd280a717ec02c80531062378c0c980a901ba091414087cb137626dc4dc81e3150624243e68a63182d1f2e4428ddf11150cc64dd89b7133225944d389b509a60c1417385ff06460bee39b87d4838b37444e04073815e17e40394195942a2d1a039ccd9105a028c66785fb007202b401b84cf0a36145403987cb137226d44dd89b702d616240ca8141150607b40e287d511961d4468a4073807202b401b851b099e339450480730bfe0bec4ce407388a6028c2ff87cd0ebe298c17d899f0fa62c24073816b050201ca17dc7cd14c630940548da5132900de0518331153229f40cc82fb006e0b72667c82d19fe17ec6678ce51b66377e6f08a2e999f17ec6678de31bca27344e0899d12d213ac6ef4de59ba2379426984d512d937966f28dd388a625b42ff87cd0152374a6f2c453060a08943a98b471b9e26826f1c50f015a20c26f0c4531b0a373c4e94ddf85ce31e663c85fe9ba327144d48dd112cd039e07383ce9b9f137c1828dce9ba721f461a84df0449374626f8dd094b329642ff4dd1860a114c6e7c5ff044a1f325c6cb8d099120b62f7882c9a3b21bc445887119c7123c671485b9a3a220a112c75f044a216a6e6c9ab1b8626b26e5c88b111a361443e4dc384123032416c82d1b8302a42fc888a9b7b081c0898ab2905b33fc6a680af105936ee24784d719bd2b1e17c850d065520b64168ac7134227641cc8db98bf626ba563c0a9158d20b64168a09015209e443784e10c021f6450b8875093221c2416c2630bf633e4054899511091c26044847a8d9f1b3c38442b98f5a165a15bc2c5058602140f88bcc83c70adc416805300aa1f2c03c82b903c536de33e86d702c9216e531885a9b6702a44454dad9356233c4e085ff0f9a1f3c53187e1184a2ac44868263139d3696131887490b71d7c3cc83cd0bba1784320885b098d361e57d8d759766180a66ccb5519b23536054887699b3336467fc0a9110d33662fc8cd907e633ec6a68cff1acf02a44ca4d4d87f617f40548263034233fc61287f70ece347661a8b4e99ff02a41f3888499f702a44414cd999b233e60548b1099b333645048cb519eb02a44484ce58152221266cc0a9111e02a430187cd14c6333c1e4826314d9333e05485fb11091c3e38782c2996f12542c786ab1b4905ee173817a9923223c1f98882990b0b0c1628207179931d616b82d9127a114c1e64c6180fe2f3261ac88b185f0c1443e4c1986ee1f5c3c287d9142e0b241c08c1903ea0c1439f4c1985920e0423d8207185d19de10484f30ced300e2b48bbb8a1a12ba5dac1fb05952b1e5638882973318fc321861108a626c25c9ccb703512e0e1498cfe969f114c69d4b4586ee300a590ca630ebe0b5c6bd893c961700b40188bab104d2b663eb87850f9a298c3af845315aa35ec5c984770c32186c184835719f12b1e65a889094db2214612887494cb042c23c4a1d8ad22d62504c0a9111d26fe05989a0932b0e64448499188a630645288afa8f271e4c255498d9a9a1cfc31e49899922333a095c12b023a01e24c2c3e70c1d260614581f9058506660b5819892fb0a042c0844b0c9125e629b8ce48d9b148c3664975976a2f1a3b1c51b0ec524de0798c748887110c49b495f86ba0c7a3d3c5d3014a00643d34937814a174c00c87ca923f13dc276896689fb110c2ba863287b30be427e856715ce26b41c5843507b1240e29b8b588e27006438948e589ee13cc4b546559332110444146538caa194a462c0f701b119563368655137d228e05c885b82a60a0412245278a4e) (ReplayFast.packedGroup 6 0x258c4d8851d157537de2898cf71bed1f0e30e82290f85377655885510fca1e4435f47b99a2a15246ee87b89bef144c4184d158406345231bc5db0f3218dc1124df5884a251a6f9c5eb1b651e4e558855102961e4a1bec37d17d937c613188fe8b6b137c2ff87cd0f3233946e783050b6a176c31bc637098516d626f85ff0f9a298c3e78a15019a11bc31f858f074e16d2544c51b15111aa64448879110a0b9c35f830508b2116c2a78af90d5137be26f84e3116137b62a789469bd718a43f2879114ba1afc2ff89c49bcf02a44444dd385ae0b6c2614d95874e18225dfc0a911192d7e12f80a08a7b17ec0668bbf10ae146c1cf8d9510c6211c13082770a7a05ac2578197028215745af4d958c22134c2ff87cd0f9e298c3f0863f0c522ac42c085371b2a212a5dfc85f0c22214c3fd8dcf09be0c142ff87cd0f9e1f5c53187e10e7218fc6b1862b0c52163c2128537128e2be417082e7177e218a6c6c41d0c55356e2c48d5a9a8f15346a34a9d8296152454e4a6d851e0fc219ac48f09ae308a012c02500520cd24ddc25f04c221c2066c0cd1ba6033415e863500a621845368d8d11962504415897b110e09844848de711d617bc4dd8ba70c06109420e87d90f9e285c3f082c318e237a60f88bd29bcf033431a82bd00a62184536888704c22424308894112f608a46f387150e2e1be407e87e115561274126862b0c5202f420584250d89379e0668635057a014c4308a6d110e098448482290c223634465882b12f60b0c63881f104021a1c3be8de50df61fc45b98b9f08ba103420e8aee9bcb184438387e115ea06dc3144de183a227ca6e9c7f71379371e086869e9b1b09dc4434c7b8e2a1be407e8989155529b61448909143f098444340cd819a374c5368de11b8e31ec50f4a6d819a374c15e863500a6377c53685ef11ea36346f1c5ed1361378606682bd0c6a014c6efcc0510d5374e0668635057a014c6ef828f0512374c4278913143f09ec50f4dd384c6374a5a6c6030fb21a445a64ddf8512028463dc26317ed2c0645b8a3184ca21ca066ca310c220332518ca310c460af431a805318f528c63088a31019b03340ea4a318c6a0af402983990bda217a3c0c2890dff2fdc48940cd88421844088878108fa03340448a30819b1bfc22984210222075c149828f0c2218ac3f587e50d221d5c0d38bf101991e062108b010f0128c63158a311851250e0e681d1128536362298d8d160a29465288af29baf09844234dcb9b96234a6e9c8f5122617ec4d882611329374613288909b9709944474dc79bb227626d6cd49113132d644788d304ca068263dc86b196a21a23b3c5df0bba295c11e8c7b0ece190a5c0c6410b0f177430c861b0b0e2e026c2c10d0ed529b613d826301420a2408882c50e2a298c2f68a6c943f04444478a1f10e9359e13288d09a9321bc13288948d1333bc3444d418102036a190c321064e137c18540cd98621abc0668b4c9a6f07ec4124bbd977a0ee266cc6030fb2285c66c4d2b8a461cfa66cc279058607ec4254ccf85123246131884e985b07642624c258d2e1d3a5e9c8191b8d2d3e27d80d894cb1c9c17843ab87520eac0714a578bba18642da4a499a02375c52b49b79a0220646e38a5680a7014c5aa4681808e1a024c8c201156521ee2a88a3490b716243cc8a631a811fde13d888680a7014c67f47e989d62bf23b3c1db1a6111ce6e58884821320e4447405380a60ed458880ab00a733ec084876700a624bc1cc83fd8bda248a029c7670212034402983fd0bda359c4d8405380a623d41cc85ed11d10ff62108bc70fd21e1422b87e50eae0a3c3ef8a630fd6285c37c8bc507fa11cc2f28a228ecf04240298d4d14120fc414780d10c061f343ec87cf0fae1be45318a17142a1e145e28cf5144610842f289b6827f02a44384109986e2fbc5e9828f021204fc3b38a8f0bd61fdc13d8885111a222c1318185040636140508a4910fa264408280591a6d1fde2f6813e8ecf0f9c1fd827b04c6221453687f70ece17ac42d43e589ce15241c7887a827f30dc5f783e517a609ec447810904f209ec14788390662041405c80e100b204fa4dbc28f07fa115c239c23d184a08fa22bc45714c90ff608982c9011211f21f2cc3717de09e45e983e507fa0c545048ce50c061f34531875f0df20a3c22989b7169e190c57984c104790f965e983e5141204fe14780d1015204fc198c6030f9a1be45558da4827f098c41c8875027e11cc198413f851e180c3e68a630df22f143eb87850f9e285409f8c2d184a08f42f283ba985b1f5c3c287d9142e044c6c182c904022302612cc19077617740be863f0d62076c3514c1986f60de43214bd380a630725dbc209164315146e24109821233fa54cc28f09c20c443e687d915321b9c06e49578fee1fd43b38745042f138c1828216900b2014320438d92ae165439f87b5071a1a1a084c0af1a9a0424574417d874e0eac0654109821202a40be8af788a610d62f6888482fb02a44418435051e04240be8af7112210845cf87f116031f845e34af78bda221441a828f15ee341c446887d0cba13fa529c61d1666294c3204af7851e162432187f90fea1c0c3a28b008d7b157c35e4a0d82be13842648a43060634aa122c15f15ed04266a680a9110621bc4478435048a22142298108883f18746d242458152))) (q (q (ReplayFast.packedGroup 6 0x18fa293c5270142167c61382bd181a36646a1459f8fea2dac05082890c3a03745b687df0fd61be45318a170c7e0b0c2d781ed0b3e2c9428e85eb032e17bc0a98b3311dd1fd6050861d0b1230ac26887f10fea1f843a88d1516da254a293c2bd04be28a44e388cd1a8615346e285269453097c15e8a290bd617bc4e78d51164223ba592c5eb12d128a612f8261112213442c4807710e112a606e80cd095202846d08b251452309e2f589c094532c946f982890c3a0334237886b0ff621646718a28964b187406e80cd076a30ac3f887e117162c9451481e187ea07825c5cde710c52c9661587f10fc218745148a2f0c3a30ac3f887e114522a6c35f854519e928a65b6886a89530ed412f84a907ea07842f5886b10ce218c4258b2510c912a612f84a9015217ac51489d512d6270c4e58ddd11a128a64458a2912de259c4608b258406356a514c891111237744384835939e371447747b989b61ee2254c86b10ae218c4258ddd0bd6219206ec0dd1896033425483a5106a0372254c0dd095212f441ac5eb04f6098c050888d1b86222a254c0dd095228a2389c0a50ba61c4a254c0dd184e2c9417384ef04f60614254883496f717bc4394b2584f62222293c5ef11d912f62858a128953123c0fd814b097a2c9206ec0cd0a4e03746f184a910d622cc02d896f0bde23d43c48b6b8bd6273a254c0dd1166033429385ed136212a42f785eb074a271c47a89cf12de057c6bc497986922daa450c10d13e51d763ae87eb152a25e458140dd8a4e033406e8ae900b62ba4424889d100622842f788970bda229c4a485eb115928c6062828f0c2236c4558894304021f7c35086f90db22dcc121822b02cd252614786110d0a1da43b08a4f142e1f843f982c3058a2c0c5e38b9f0c7e358c04285231be903762f580dc89271cec3fc832307962e7a0bdc1db0e7d037606e80d1019a149c0bd805b8fb6016a0bdc0dd0a4e05ec2f784928f47221413288c88927142c2f68c3516f6124c419894912d223bc0628a37119e07ec5408dc517161c542aa85430df21d7c12189e502b6251a1eac0c5009207ec5408dc507aa2e2c38a85550a86056c37c875f128e2792249c7a30926142c02487891462285c5408c3f84ee22da5bdc28f0522078c47788e311ba238443984e30092099451888b701871b9c0fd8b3d018528c639d87eb16ca339a061ca170d221b9c6508c550186035a0bdc0dd0bde17b40bd495d9bf60e0a3d1c8730ffe21fc43c84ca82f705ec4e0896713521dce3c488ec82f71dcc0bd473191160994467417b82f625a4249c95d11c224cc40d84ca82f730d41d3804905ce05ec5bd88ee82f70b9c3c98049074e18443c4830511c6237445b817b064628c45d587310e761ccc0508a63142e2d2c2498d630f4530d64d5897711d2209c49e84ca94db23846ee8b008707012438a87310fbe32846388cb9064e2f1c61c83828f473284061468984ee221206ec5eb0a4e037406685ed007229b42f786890952016c066846f10ca1fec42c885710be057c27183051a0e2ffc38a86f90f3227b426340dd8bd6149c06683a50a4e17bc53680cd0cd217b461f83f90c1e133c67280a910e62224066846f11161ffc43f8879186a03743d14c3f819a11bc43287fb10a62164426886310ae217c26b80dd060a1e8e16182c519721e8c1038aa381e22f32344c84d09530fe455142a7820e0a9a0facc55187d053614786110c5228d46e287df0fca041c08681f50df2298c3c886870d3e1a2431f87b505de05342ca8529095137ee11486110df203f45318821049a18fc5cf84110e7d37e62d682c29bef092c6f8c13b02cd368e4668d9984ee2222293c5eb0a4d338e30887df0fd6298c50b863f173e0b0c162858d01e208345e64cc787e22132536c28f0bde29b44264adb80920632534c77d08b91f2e3088c89051e2c3c4c082c50c56359410681070fcd132e0af828f0c2203342378a6919720b1465081070d0e1cbc3be8a730f961f7c581862b084a29d429185250c7e1fe43fa87030e8a2f544f784cb018a138c18347cb8df21f2c6cc8bd494e710741d48aee94d3184438a87170df2298c3e587e117aa18fc31580c50182163c212841d14e51a3626e82090d1a063c0ae804300922b6a0d2cc5714d206925c6c031005600bc5c6818c8a4f17bc29388b313aa273c5afc9f111e9149e2f786110a4e225c45788ad051e2fb43f887e11ad6313a293c5ef16be261c4a689cb11e20a3c0af888d19c6126c13080a11666331c11486fb0df2109420e87070fc21c5454086110496149c5814ce3939618446718c969b432efc4334bff99720b140788c8481bb0a3c38a87190df21e643e586e317aa2ffc1e580dc96bf08245af88ef1b3e233c2a68dc49b3f09dc4454b5f93e213742c4807716be22da5c5c10d008a2e2a6aec2611119338e6be8ce313852a7626e8a9c86970d2c0b24c0b8412302a5afcdc316bd30ee28780d1062a30ec5c4416d8a36006c02b816d032d015e28d801b00ae01e261dc16b18753346130888e989f225413b886e94fb282443447c384c61f0c05043a180722a22113cda11ab9078628e80590fb6367a0e3cbcf07f2144c6fb8cd1095e1f6c02c8a7d03c20ccc0e383a1044d305e1fc80ad076a00e455d83a71b4623844b789671be2123c30e8c4f182d368e28e8da29577) (ReplayFast.packedGroup 6 0x1f643738a170f9a1d7c10489cf131e20fc65082cb18621b640fa804901a62d145d58c7c88931284002c0770142184400288af129a274c6d08603111a1f343ec87cf14c6285c3f08ca1174e32e45818425083a1124695863e889325344c38837051235a448785431acd06963e687d914c6285c5ff8640800b18440508005034a200c44e88b10c061f343ec87cf14c6285c50a87e11ad632246a488990512190463385e6834b0014308820908922ea427987d90f9e069450b8691142a1f841618293052218446448bc71aca328420e8c2088930824050888f01ba0b0c38b87e11ad605a613b88d281bb223c144826103410016568861100ee033410480dd032a2ea427987d90f9e069450b86e70fc20b0c24d846f05260a441478611191235ac10482cb178e359420e802b031a063c62a81690dae1b4c3b6800502a100ae0158c60832b028443480a11411037606e8be10c2227f42a28b8a81bb0284066846f138a3604274898b107608243088d5916062dd42c687eb142e112416140778142033423780dd032a01dc459883f12aa263c4ec89d509ba082418885890f9a1f643ea8799142e1d442de85b906b614e42ed86190c3613143b6815d09a20b2a29cc3110f9e28543ec8a170f9a298c1be8c431ac60a4c650876a80ef126c050861100ee22bc41b8987129a274c18887cd111a298c58c85390a86148c468863f04ca0a24487453986221f3c3f087d9142e184458c8ca1178e0d8420e8d691502329203bc6110142162429c88b109b20df403b82891b5914e62c48611014213741048b8d00ee06946e18cb517520df43e687d90f9e1f5414882930f32285c3f087511ba632242dc853b0a3f32843f38bc6832b0654250ccf510d506566d085890142065445884d900ee180444a87cd04be298c6158898832b162430880a1019a11bc26e8209171a01dc0d281950c021f343ec87d514c6285c3a88bed1ac616f4224c29315b20b2a0cac8d304be370c0d040dd81ba065425b8d7d0142033423788b3107e25544c789d9138e275410486010b121f343ec87cf0faa1e6453186e7142a2d2c3a88be9089216f42dc815d02b20d6c250861b0e821db429c867f09a202ec34644a186b60df462182930d1a128429c83a9080a0ee20cac4b71afa02843088195115e20dc4c3894d13a6270c30087cd0fb21f3c5318a170fc2358c28f4627884a153c313451f8c222c645d38ca11872153c20e8cba832b12dc6be861101421a244e288ab13fa302c5d381390a76152c1488293083a04345e140dd81ba06544598b5f13a9065625b8d7d0142065434488af106e261c4a689d3153223c20cac9c5115620bc4a2897f153223b206ec4b71afa028428f80cd01ba22cc4ec89c713aa21ac10486010b121f343e787d50f3228543a885bd070a06542fd89b0832b2da418183a70ef625bc1fb8a39065503766d086110142065406e46898b123564104834a832b02a457482091ab6222206ec8691636218a050c0cd01ba06540f080dd032a03340e380a08bcf0b1431f8107021a2742050c0a10bde0af42f589cf1396367c4678d510a9a20d2050c0dd032a033405081e18cd20e941b740a181ba065406680a1038f197c3dc836e814317b406680dd032a17bc0e381e10bce03740ca85130d12275447880c5111a12bc130853701422c0c347cb0d15551a2606e81950a261a2425882e10ed22fb42ef868f15291da65f587f08d131a2447a45e78bde0a3c0f1826110e5071e2f783b5057a179c1478513076a0af40e3886b10ce1a263088bed095e29e43f845e7838e21322cfc513171112a626d83051022282c30888f483c326c441389ad12ee24f44748611051e2fb43fc87f1142e1f843e5419581ba03341da819503c217ac4e085e713862f3c2f788630bda23b44d48039018a167c25489668bcf07840ca82bd04f2098c6a18c0d0141167e28c865f0bcd07860ca81e10bd609ec44541e1832a167c0f045e787ea0e7c544832b157a0c022cfc5ef091e167c1d382630142078c30e8c1d0452179a2cfc27b086912a634287690e06098c55580a083c303340ca80dd0bda07845e78c0483c3033406e81950f7217bc31183b50952167c0f0828f0d111ee628e8a868d1312dc42b8c1712d5078642681e111c1167e2f782e70f8623c42c487b9182512a6311885f135a162413c8abb0f7223220cac0cd01ba12a45e7819510c6251441789c70bd617bc2f683a5138223b44d4894912cd065606680dd0952167c5e7886b1bc617ac2f783a5139e23d44b78685032a1d822cfc4a90d1217bc2cf417b851e184445087150e2e1be453187e1175e090c31f8c39084a05ea450c28f0c222c3c16289431141167e2cf80dd02ee17ac4208983106623bc44587f504ee233a3fac5511462041c51a4689895217bc2f6848f0b3e184406e8519019a2f3c1d287f514521a2443e8963074e179c114826101411a2626a8ddd0d1229b6408815317111a2634488c8945323844398ddd187d1fd61478a6d03c5167e06e80cd179e17ac1d2886510ae37744258277108d13460838dc6869713442c485450c222c0c5728d5b19661f7c10681f906ea1e645318be90c7e00bc09a828f0695149e36c8164895312a429389d51386325c55887df0df21d7c531859f0bd6272a2cfc6110bda17bc4d688f1018a0a3c1218bab0982)) (q (ReplayFast.packedGroup 6 0x23844b1828f018a2f5437d86f90dfa1f8438a87f30c5230e46508cb91bda2e7a517c19513be1e2466a4a298166221a504c4531999277e059888493a310141d683cc8d13099448244e7832a274427380a10a3203444b0899b0bd617bc2f6899d11ce265c26a8a6c89cf02844b0899b133e139c05089a3133e17ac344899c93a306544dcc0a112c222942f788e70bd626743c485ed132d25fe06286f911fa26e41214947920a240e13288828f73198c24f43a187ee01642fd85f907411e7631d84c28a77354c31f43938b1218443cc879d0f6e1fcc2dc85bd188614ec2a58393128d15f632f84390f7215f2340c1fb040e2e4a306c0410d01149e2938740832b1834057819519f618323c0c5ef0f0120ce1b086c48c1b0654570453d89ba18320b9c6e519ea1b9403b81730152222c30187cf0fc2240c58141738dca1844066846f02e620cc4bf882f0a7a242a419c4ed0c0217e43ec8a170f9a298c486828918de20ca0b9cde709da18043e787e1156236cc05480a3015a21c40b9879e8dcb17e4432453d8512069430140378a7a00dc67a463789be134c4b34037832a14f437280cd00ee00dc30187cf0fc218dc0548b0310de14dc354c50f095d18de0ca80cd096e180c3e68a631ac6315c3eb87390f9e2a6c3af8ae90bf600e45858025145e137c054875f110a1aa46ca4037896e184445985fb007226c430187cd004a25bc26f83050c6d00961fb851b004a00da372c31109c21b944e887cf142a02a444889fd0a6e17ec4428d5709651b9637289d18c2233d2372c3110f9a298c27080cd08de315c37289d1105e242c14481a493a31f345318c570f32123c3e181a5051234b2372cde709c205dc25b82610dca22423e1c031005e131a372c25f04c2347229ec19500ee21ac37288490a7a1dae1448dd7109d1b961888611108e21643fd80cd08de06941448261109d1b3e31f86410b2a0cfc296852908ba2bd41d386ce8a7308a437c80fd14c62ccc57a863f03b614b44e885950dba1ed20fcc2290dca12620fac1f50f861dac0fc82c98512306a0fcc1f90c061f3c50a87d90d2230cc63981f90c061f6450b82c90f9a298c60c87cf142a1a44066846f03ea188c2c3853891fb1be45318cf316e51f0e0fa80a110a91dee67b883083eb169c0fa41f983f21c6452e860303290a6e47e890c83f328243e180a10b4e07d43bd80cd08de0a6c4ef827d05860b1446188b9100e22dc10681f9045218745e68a2914a50a6e43f888f0ffe180c43a87cd0c3a298c14d4a09814229f463485a703ea1dec4ef8a3093eb03b462e85df047d2746114861d1bee2cca3e1c7c313ea1c6452e80a10c062822419cc19106627444864a5798321ffc4e8887494a7306445c880713a127d63b587c30b4e1dec0fa80a114121bd4161820304f227d24e8c61d13a128c6134826710e11dae2d3876a9453297c08c49f5917230ac2fc88ce8f87033423785a70ef6028443487c30c06213c30e88590ff61f343ec8a63142e0a6e14d89d18c82261e16282c3010a2a8a3e1c5a70f8607d201bc059006d260e0ff8a9c9287186465b470b89d61c2a2c3c6110b0d0e361bd838c806f02bc01b48a189b62e421bac37515b1227614c8a5290230b6c600400782ee001a122c4d7048920360188b448ccb13e433247e782ee2c221edc43907b51f462b48c088f9719b469047c384d2211a3c0c5f913991dee1448d2f0ed7098c0fa476989e60632398c5b90b7a0d6c1cb45398c8231ac29c41f5814200144ec807713aa263c4aa883f0f0207d439888f48ecf33bc11f47318c061f6450b82c90d2203342378731020e330a398c6030f9e28543e68a630df21d9c29c41f5800a07d42c6c5f9139d07d600289d50f0202844ec86030f9e28543e68a63019a11bc2c4876906f901de2508005814201dc4e9894d130e20dc002817703ea161630184498c221f34531863f0f9e1f843ec8a17019a11bc22482c303a22032224cbc7083a109430886030f9a1f645318a17173e18fc16182c508b607445e989f483eb01dc1448d5d121d01de308807703ea112430187cd0fb21f3c5318a170d2228543f08c57173e18fc64485850b1a0b242d9cc6b18ce3082164c10d041a0b22224c1f50d1a02844698277111d07d614484490c061f3c3f08d6b197e01dc0fa84488b532acc0868d6883eb184430187cf0fc232246b587cd14c6315c1498291174e107412f86030f9e1f846b28807117a301c5ab810d156501de30880a100ee29f42d487310c5207d42d947318fbe1fac5318a170c7e16bc16145a98c2218042d487d08d1b080c5978d6a8b5318043ec8a171bf227f203bc289051e0a4414984490c061f343af8cc700ee17ec58540778c061f3c3f08d6b174e107465f87cf0fc235943088c890f9a298c62b8077041a2d5c36180a910a501de3e787e11ad618443e68a6318ae01dc2fc873088930a240508cd1034107d638a871914c6297431f85a90c0101de066846f0b12136430087d90faa285c3a882cb15b216f2002c0a1019a11bc03b8005116627644ea84f30c021f343e78a63142a11240fa868d0b1a18fc3b4ca570c851a36459883f12aa263c05089d903ea13cc30087d9142e0824164810d020e033423784f30c021f3c50a87cd14c6179e3b58b808a7318fc320858d0ed507d61478293052202844ec84f30c02) (ReplayFast.packedGroup 6 0x2a0438a897f099e0f52061c41b02f502c60d6814d016225b411280c3134108960ca89d918760012058c0c30161067e5818bc710320d843a140b1835a276405881a1032a22c44b6898b107625444d0888f044a0f240b486110512075424c87150e2e1c6407e8a630fc21ae45818bc710320d8420e876d0eea2d0c08384d108ba067c579824a844b06b40ca88b112da26840fa89d3009205344d7822511a615b41d388b112da29544e687e7060a12cc1708b7d077908960d6819513b2184405881a1051222c44b6898b1076254424c87150e2e1c6453187e10d722e7c5818bc7103211641b0876d168613446b187808163030c058417b8aaa150c3a340b1816206b4458814d13b225b44d0819503ea274c1238611131620ec4a88cb515021c5438b871914c61f8435c8b03178e206429b8361083a1db45a184d11ac62d644e640b18162030e0d684a8816306b44b68195048e22c465a81fb02f604346dc81ad13420e9c4c5896d107606544ec888f029a0a44024861112a202c45778831083a10942678d6901861fac40c417b905222c20a6c1ad029a0334273414d835a27142378225034205340bd84e684ff0a2430886fb0dfa1c1c3f087f3049a30e45818bc7173e1044330417b82ee06b44ec82890c2225b44c5883b12a206540fa82e70e020c2c479817b04fe041c08683831b8a2c3c2a7853f0e2a29d45318d630a710e0e0fa82890c220e6c29c87df1562189c61c89f30d0607343bc845d113909fe11482890c2228d4162854f18f505ee173870103ea03144a4827f0fea31c40bd430b86160f240d689d912da0654173870103ea274c0bb8289131620ec1c18c71058a0b0c08681ed073627340b88505032d0e6e0fa8611091e13546ee89f31ac6298459143838c22262c4a881950e2a1c5c38c8a630fc21ae45cf862718721a0c3bc8c6b08b90c2e0d689d912da065417381770512262c41d89af04fe31c416282c3021a1e040fa861109aa377418289f30b26073429d427f97d61c5a0a6c1ad12da276411281a1116206544a8883b1316271413f88f309ce2edc277828905ce132c0a687010a9e14fc4ae427f846606b427381ad044a068414489c513b206544b6804909de11bc308898b107625441738701070603f4531827f09260f242938107021a18445cf863f08ba1ddc3bc872b0d460c2c2c8839b0d05149e1628a1b0e2e24dc3f08b4b049a189c61c8099045e2842249c195035a25b44ec898b09de0b9c41d89510e020e0c53183b500920a2430880d1135e10041d38b9f0c7e25d4225845b082e10942498105090a0e14193873b0e66285c54d87e119722bf428f449385120b1450d8a17092509fe1738701009213bc3088deb1ac62e7c2a7853f0eda1dd426882c51436285c24980f908b908960d6896d04fe0894479817708de27644e28dcb051e0654308898b10762ac443d868d1b621f7c083810d03e2298c447806d0d462e7c31f87b30ef2149c3fa8595067e1172293cddd137d089613f81ad138a08942fd823302ee06b44ec861112da262c4a889af04be234c2a88ab10fbe1f943cc8a630f222e7c31f84590f02123c26a8d6316de363c2c784a3028e0b942934225835a27644b68db90bf2273426a848f060a097c4698ab10fbe1e643ce822484ff06b445881ad12da271413f84e7934212a6059888e87370b942a78323146618a21b9c69d0e920e6a13fc4ef13b20b9c3c98dca835b06b40508a2f134506b6273819504fe12a40d6871d034217bc2f6828901a228a43ad8ccd0e2a114c37c88e906e6167a38ec2bd0bde144c31a8a1f02220dbc33a84af0b96067401d80db0d721c64544875a895309fc27384a9035913d606284f48953144c2f781e10bd602cc2578537111a222c3088873051e1c720d6c27f09ce06540d681a10bde297c2f5828909521e9447789cb0452082458787150df22c1a3d2cdc30f4912a628585ed146e02cc25447a591e225ac3c485ed1b9906b613f84e7032a17bc0d6453d816621c20d6c1ad0bd6142c2f68a37016612a443744f58df21d7c50c44a98952233c45b88c10f122322254c61103f621cc1478b0f0e2a298c5cf863f11160a3c0fd8b0f0e2a298c60c86f9178a1c6437187170fc22cd45ea858f1bb608b457580c506c210144b1893d0e82138c59f41ad8bd618440d688af115a225c2c4828f0c7e1fe450b8b0f040635220d6cd6d041212a429e8969119e23bc02484f5161e02d405387190f4a1b8c0d687e28a7b27c458044a98412153429e883484ff12a4273819501a218d415e89b90a2602844cc836f0b3e044433a8153100a068414482c50e2a1c6437c86b91666239c0b5855904fe29e406d49b9895206544dc80a112c2266456188a493730a3c05085ef11cd12a627381951462068414489b90bde078406880a112c2267c2cf81530bd617b44ce84a9132d240e48188c694630284402c26111051a3e53186f90c3a201455544e78d1e139c517c0b311211a3e3478d7109cd286650c8b728d1f17b42f78a2f09ce28c4536868e950f0a3c0628afe8d1f06544ef8c1f0222269c4758261192a03140d0868f1561277e54489df14122a1a544c28f19a92a1e475887b192929e601d8abe94db0d2c1f58a5f1b2635b252fc0b310dd28be51784e7146317ac059888a945f065430884e70bde17b451789331036))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216442987fb000a05040aa846f02e618040cac4d30dc905ce308800503ea0694224416b8026002c3e3414182820a240b580a91b4905ae6678140806f00dc6e041418282055631a82bd00a6033442e4141851e05040aa8863133623b403b83a1115605a6002803702e505560b58611000a0654147828902aa2414473816913fa1544481416989a617e44ce4155851e0fc4147828902d205520cac85d051e213401b86e482830a3c0a0899b11da00dc2fc89c082eb33ec42e416b851e268c47a80370b1905061478cc702820a240b5816d920624120b5c28f0512055601b89bb0bf224320a0c28f000a05540b488e1028223d20b4c005051e00dc30187cf0fc22ac42c64155934625840a0c6110aa213ac4fe40dd920e098444240a19a461f32002c0a110aa001200bc5231949001605084a90142268400b800503ea274c286816b002e02844ec89a101ba05044798611131625440aa81a1045205a4458816d0e2a1c5c37c80fd0fc22aac1268bc71606102c212898882db02840a088f302aa0684114819501ba07d44e98b0f1bca1bec5b9822c82d302844ec89a1002e050406e8177070605a20a0c0a1000a07d44e9850d028205ae51b88d282830554050888f000a07d44e9850d107a06cc0ba88b102da347c03a87c5036205ac0a0417581ba028400281f513a614341cd8a8082d32a0405089af142e00140fa89d30a1a1d720aac0a119a1037605080dc802f02844d080cd014226844e289d902ea0f240d6801711e6223c0b4819503ea1844050898b1076254443d8ab11b6207c4083810d09a21f7c3f587e50d0e298c50b87570f6a18fc129833f083a0ea42ca848f148e071c6774017835a00141e480a1134207d44e989c50bf22734247888f02aa22c428d82610342005c4698219032e05ac3e240178c2202844c5883b12a206545588db103e21f7c3f587e501fa298c50b8757173e0b1412984d1083a0ea42088a47002e08c433e81c785de0efa0aac48f08de0284308898b1076254400283151772135c6e581a102aa1c5438b879915361f8466e882d0c4e2f1c61c841d0e821cac33f830716ed055626b848f032a328465c82c318e2071c3ef8c3902a9071e0028315014220ec4c586870e5e0c1c3be861101fa1e6453186a7098e2e7c2c7815908ba1a04208824e835b028414785fb11e505d605089d9014226bc1d3819508de07d4308898b10762544447826104ee06844698289156236c40f887df0fd61f9410080fd14c6285c3488757173e0b14638845909a21a1c360877d0f6a05d4071823117e21b3c4a184250b6505d61d3824f034631920aac6110142262c41d8951032a189c28f40b1818a114c058414d8702355423d40a18bda0282072c5891a2902860ca815504c609ec0d080a1029a10d2050c19501ca055413d8c1f04c6068413c85ef014200140ba89a7133223ac46583ef05822a3c1018d6c82eb17bc0aa80e5032a098c13c827b0342078c443814d10de232447481f9108105560728195035a17b400281c71b36071c2f783b5032a03940aa811113be05d20aac19501ca269c4a0897b136a23ac062815504be09844658c1f10f5071e2f680e5032a02844cb8999029a20140d041ad937a17bc47a8a871bc505d631a8cf1141226a20aac1a1045209fc55540e582ea001407285eb038e02cc1318279074a0684446888b1b86055460640e582ea00146cd8005074a039464b80e5035a06844a983d502ee17ac05988890696222a1eac61d0512313c10482c30e2e1f845b68da281cb06b415e81b301c906b600283a504c226ec4448891111a15441018dc516f505d60028a3103420e940ba82790142231c2f5899f040630344ce4175946206841448005074a02844d18883133e09dc34688c6829b0a241ea40b182ea2dcc5288d26800b001442a85ed000a06b40a681c701620dbc32e80b30bd611cc44340b1832a00140d6814d038e02c42f785eb04f2098c0d084e712c6132c4b244e78fee139c5a48c1c89cf18744bb893d104e26a447489ab119208a426a875b0e2a1c6437c80fd14c61cd45998aab15ea358c320863f02c202f40d1844f09822a5c54f831e89972d2447041c7838e0fac2be414d829a00120d6c5ed0359124e52f88a4835b00140ca814d035a28b21eac1110fd906b60a680b30bde21bc2f58187910a21cc3c4888a829b028461b40b1800a0a2413181a0800b06b40a681870162234c27389d9000a08962878a36816306b405888f3029a08941e4818709ce2764002822d8a1e0654147898b1076254468f822d04a60e6e38b87e10617280c58142538c22075416282c3020e04340f886a30d0e1de40bd845d159508b6201870104a60b842b584b484572c0c5e38361080a1b320c3c14d035a02c447988b1030e234c273819513b2262c41d89510996001452a89cc830f06b44b681951162012405888f3051e2764308898b107625440fd8a810e2a1c5c38c8a630fc21b8c5cf863f061608ac1168aeb0d1a2c0c40c8361080a1d0459f867f1bde052439f815b030d0c2e0d680b111e60a3c37c8225166a0c2a1c1c8f313b20654458898b10762544265830b8bee2732112c1ad016223cc0a6896d135e0c3c11284e7032a27644a8828f107600144a4850f139a25fc5ac87df16c908960ca89d912a223cc41d88b10f1227344478169051e) (ReplayFast.packedGroup 6 0x7d40c88089050631444754089832207d40d6880f120223ec46c890905160a34301811108421f5c3c2847d0f9e1f843ec8a171852065431587550112184c512419183ea17cc30187cd0fb21f3c3af8a170fc22c2c0c88617050a0a1c14181950c5610a44718873084a30fc129c8191bd2327c53a419183ea17cc30187cd0ebe2c2c0d68281120223ec46c890705160a341298191121d094e43a8b050896195c32485f10b461674486843f0d0a23fc520811b024e2e8a0c8c7d90f9e285c3f081951aca064453a8b57193d08b62a68a0683eb07d4066820f85fa276a0fac1ad03420a0c06682fd0bea23ca0d6c1ad04c221fa0dfcd751a7506b64dd81f5035a0444066820f0c061f343e7875f0fc2065440c822d00c3109410d4021838206fc0108060845b08b4130824f912608c62fa8872845b03341468b05018a117c5d5877505ae1db2107c0cd041d06b60d681f5819a07d210dc5550c5d07d613081b1912617a444741ad835a073c55941ad956626ec12380cd040207d40d687eb0d22069c69c8b1c835b091c0ca8819036218bc2aa81ac836320640ca8247084a06b60d881ac841f091c13080dd03f317cc44941ad85522c740d6870c83eb0a3430187cd0fb21f3c3af8691142a1f840d38195103207d43aa8c830c5e0d7c6f441f584021a1c3be80cd0842109422f88451bd22c142f9893c838f065461c8a75084a153c31741b181ee2cea0c8c4250321065630a8d8c82d3224c0aac5f3110903360e380050c061f6450b8195058a041c161808503621f3453181690f9e2854066846f107e244c30e863f03a205520e3c0050c061f6450b81c7032b06c400286030f9a298c0b481950512203c47d8913174e107421281f50526001430187cf0fc220646f485a883eb06c41448cbe836305a400286030fb2285c0d882c503ea20fc08382c3010a1f3453187cf142a03342378dd111aa07c40aa41f5800a180c3ec8a170362071e1628107058602143e68a6302d206543e787e1142a1a443088ba7160618fc20e842503a2148c61041b182d22fdc4dd80050c061f345318169032a0a4414987cf0fc228543ec8691142e2e9c40c841d084a06c40868c2083632064165820104c21b0a0cacc570c22263a0b4c0050c061f643488c33000a180c3ec8a1704c60b2416180cd0f9a298c1628085020e11bc0c281f10c461f3c50a8155983231cc2f34077820a2d0a00bc077002e00140aa846f02d2180c3e687d914c6285c65c819510e2099c52b828910e90656237826904fa22e41448a5282d301dc00b800502d2180c3ec8a17093236920b4c27b002d01de00b800503ea00940aa846f0c0606c46268169032a18740e380770a1e2b0445c41c791a2099c48741b1800a180c3e78a150fb2285c3e68a63002e07d4012815508de05a41618c1903e206c44a68837130e161c32041b18fb2285c16181f10f9a298c012815508de01dc52b84410f7105a61448169034b2234134890e82d301dc681889880ef15a413480378d5221ba00bc025006e005c45981c711aa20fc4aa898f000a01dc52a89cf153205a447a4017836207e40d28611000a180c5d387cd041e005a0d2c1f9034a05ca0fcc1b1006e0554237886f112a07e4144826511310696147816907e1005e212841d0c2207d4012849b02aa11bc3e687cf034a298c3f088170c7e005c581420f94c6315a01bc00503ea05dc01b81c7041e263c41f88d50c061f343ec8a63142e0b0c162808504be244c30e863f18ba3782107c1c7006e05dc0aa846f03f3184400281f5032a180a0e3c1b1006e00140aa86030fb2285c161820103e2001430187d9142e0b143e78a150f9a298c41f8955131e11bc5e6858718b906c601b8611000a06c437a8c56836305542378611000a180c5d387cd0fb21f3c20e842514c6285c3f082c3058a206410081f118ba045c5e686c9035b205c3b64037851e05cc1f8828f006d05ce0028173035a06c466c8848836305cc01281f51a06219a0d6cccf02e7216442987fb000a0554237886b0ed605cc30141958f9a1f645318a17038d0506054885c804b00940ba413789ca080c10d4025971604dc0a08025032a00140aa846f0362180c0fa87cd0fb21be45318a17178a306416182c5010a06b44fa85df17362f320d8c137028200140aa846f0c061f3437c8a63178a30643e687d90df2298c50b82c513ea0ada0d6c0850c7e31740e881b0826f050401283f1026d065609b815507e2001427686010f9a298c37c846f0fb2285c5e28c1919720b144fa8c84826f04dc602886b000a1fec429885903ea161209bc00509da18043ec8a17032a098c13c8137109d065600284ed0c0221643fd815508de21ac30881a4804b06546f38195035a00140a081550c0607e41078623000a02a443785fb0bf2222c01c85b5004a21f2107c7cf153628543ec8a170f9a298c0fa80a9045a21f416181fb041d08b6054827910e2052c5fd420f873e0fdc33182c3058a07b40828acf091610c422586430b021af42ea41f9832a07d45df4195835a05040aa886303ea219c331800504c609e4427884b0c3a065430087cd0fb21f3c5318a17153618fc16184990b0207b442485f910ca07143b1885683c7146c2eb41c58d7e06ec0e241c78c7e0b0c16281d1010a31740d8c20f0d96045a0d6c1ad046600da0d6c86310d6)) (q (ReplayFast.packedGroup 6 0x1fba277c551155102ae055899e89cf09bc05784e6815702ac44644e7857a344c4cf8ad3043e14645e784e706d6175c51d80ce89cf2b4c28c8bcf133226142c085e9132e268c4d28b990fe21f844d2851912c217ac4ce87a109aa0c2c4cd40cb848208f407b80ca89af003c64044cb8406181c5cb85be86ab0d5400c85d3014a0b741e340e78ebe298c07344ad84160632254c2990d1d127630e8ca887fb15e42b287bc87f703141d387cd0ebe0f4458287d90d221be41208b7302be056c07d8c8b10190ea62718ada80b70ff4495805b1236145c307805b12360fbc49083e312460fd449283fb10a217bc46d80c50752114c2f4893087530e9c57d8761142a288c6bf405b9a12016c1d485e900a50ea602d83a9124e0c541fe892b0a16338430743a98bde17b4491849d1a190786062875f09ea34a44be83d280b735340f0892100b6249c2f689230bde12720f0c92b07d60ea202dc92b0bda248c2f788db1a9a078402d449d9a9a214446d8b470ea61d7c34285eb12510ff61fe887688bb114c1d38b051a8a1d82224c26110ed0ff66b78d4f07fa1aec1cc8d3280b7226c428805b0bd6246c3c489288753364c1d4443f942a1f845f34411851208ae30887cd0fb21f3c5318a170fc22e7c31f82c3160616b411543f188a60f4a1eacadf02e705cc42e43bf8b7216fc2c58374877720641d6c62f08461d021d5c4d3159909566a6885083cf09540f381ae844f0bf42f585ef0bda24a446d8923018a089a1d4c89b10a217ac2f785ed00b624a46d788da874b0f3c1e680c91019094e0ff8252844f1e6437c858909ba057c5214027804e089a1d0c551164d0e6e1418cac871730e440c88cc8713185c30087cd0fb2182c3e741b78c2e1f343ec87cf01fa285c3f0824b02320b0c0db86288397185c30089fd0f9a1f6407e8a170496046416181b7839606dc4f943838a1e06721b1cbc915050b6618284df098d06c607788c4834f0d8c0e040d986f634942cb405d83aa28bc0ea8cd5017a017431a85f30c061f3c3f087d9142e069c06c8807117a230c46581b10eb5036630187d90d22285c0d388071186232446580c5022203620d3c6030fb2285c0eb87cf0fc21f343af80f50712069c1c141d7851a31020d3c6030fae1e143ec86910f9a1d7c08881d7034e0b2416b82d913d624f21c1c9411056269c0628382871304344c8405d80ba28bc0ea438387060ddc1bc83d280bb07542f9805d0a790e06114828316e5036606c8ab3058a0204145828d13e5017605e8381020e043466a8a0508de18d4059805c87071a8c3438779070618ac314817b075a10141e743838bba185422f83ce80bb180c3e687d90ebe285c02e80f5851607c4161405d8ffe206402e83390aaa364407a438199aa02f450280b3132220e4145828d103211bc31a83810aaa180c3e6875f00bb221436180c50c2a0eb402e83ce870318a42ef85dd0c2a180c3e6875f0fb21c0c59680f5910a21fc06286a301ea0f3a1afc5f511cd0c4e2b585d883ab17d404488e71346231c189890504520a0c0ea8b73069717cc4cb431381122012164c1111566180c10087d90f9e285c3f083890eb50b0606289b08443031444240bd8bd202f4447420f86b21d0a0d8cc2906260e2205ec1b10179075630b86fb0df21c1c3f08715147d06c631a82fc819b02cc4cf40bd937e022606680bd058202f4066889304ee235c0ea80cd017a25644c988430112180c0d887d90f9e041c1af41d5819a02f410741d386122eaa0d8c089107105a61c5878b0abe270a05ec0cd017a09ec0d885f5019a02f413d887302d209ec30187cd0df202245b981a384c608a443a40f58ef2117a071cb2b160902f606682fd0bea02f206ec2210a1e067404885d6817b02f441f898f12aa22444ec88f504c2038c48940bd81ea022406e887310f21ffc43f8603021202f43ec87cf020e21d450b87e1069626ea06ec3830112033413b80dd0792180c3e687d90f9e1d7c50b87e116160b141618195020e04340e988dd11c60b2445b40dd8be6209c4bb893d11d2038c06e40f5811203344c58951111e23cc13082770342234c30b822903aa0e6c1d38cb116e61bec3838a15049609340d1841101ea0e021cdc5f3135d0e0e0448dd88703117c297877483a70f243af8b0b0df2031427a8b0504860ddc22f81cd101102f630b80890452180c3e687d90f9e1be407e8429142e1f845e2823f047a1274126824b01c60b0c0ca8629017a074c09d833d0701038e11480890c061f343ec87cf0df203f450b8a15047e08f424e82c5058602f40e6810d09a21a1c3608621049a038c1d5840b07750e060db86ea86bf285c3f0834b85860b2603081951bd107d63018a91178102260fa80cd01120b065a989dc852b13ac30289f7052909fe55e85750959099e2b7894e83eb07d42fa826684d303146c3426584c60992133c27b04c621cc132c28310e907d60fa82650bea022447a80c5051a0a2c41f826708de180c3ec87cf1b0e1a4450a8d8501a9099e04488f5018a2d344de426584ca02246234265811223d404482830dfd07d60fa85f304f62212129c4e9029606220fac0890be626c20d6cb471a1e36520c8c551140d02260d680cd03ea022448a8285050e180c06689150c2e25644c988430fb21f3c50b87e1032a18ac449842504a609dc46b40898bea) (ReplayFast.packedGroup 6 0x26da15bc067056d1d5e0338d308eab019c408470f80ce1c3a151c0670545045603381148e93019c5e6432d80ce0cb23a3c067153d1d0e0338c0e8e83019c5ab473b80ce34fa39ac06713111cce03389108d8b019c362409d80ce027238ec06718b51c660338c308e03019c53a46fb80ce3292366c0670e851a8e0338c208683019c1a0467b80ce19ea341c0670d051a86033876c8d3f019c3a3468780ce1a1a34ec0670d451916033869e80db019c03645a580ce1a721bdc0670e810de603386a0867b019c5bf42cf80ce2a82027c067009d089e1ce848c80a71ef405280190ba6014a10ec22700b503760548277011b212c04488ba80a30cec1a8821d055601440ce803b011a024413784af059e09b425888310a6e0b841e283c3091a191406e833d111a0dde1c783270e721f5c541433d92d623fc4b786170b490cee1a8821d099e137c26c8d8b033a25ac04886590c8a175a19bc5f500d709b44394069884210fc2ff406786f6262c1bb83790e0225cc37d8067123a1c6438086cc80cf0cf4033806b00d20cdc19d826d0d851c662f989928e0f11a43244705861a0f741954703878211a410a46fb837e25da1bdc5ed12ee1c044b983a70df6263c1bc837b06ee0bf43088c108e0302cc43f46ff873a10dc24146fd873e176237dc33d00ce01ac0348337067609ec361437f86fe18f2375c079042a16842eb46e587ee04bc24646e38c22220202ec17700b91a3607789f48c17138c305402f805e36da33ac6590d1919ce3358d1a8cab10e432a446f88de19d2245c46f0ce50ffe23783fe819f11bc067446b88de11aa222c46f08890f0624583c0890b12141e0448989120f02243c4870781120e24183c0891b12341e0412d825a0f02098c1310781046e08d83c0823f047c1e0412182420f02231c463078110ce21983c0886310c41e0442f885e0f02097c12f07810f5e1eb83c087c30f841e043dd87ba0f021fbc3f707810e8e1d183c0873f0e7c1e0448189020f02234c4690781119623283c088cf119c1e0439d873a0f0221bc437078110f621e83c08caf195c1e0443b88760f02092c1250781049e09383c0888311041e0447f88fe0f02337c66f078119a633483c087db0fb41e0443988720f021fcc3f90781198e33183c08c9b19341e0466d8cda0f0232dc65b07810f7e1ef83c087d70fac1e0412982520f0232fc65f07810fa61f483c08d9f166c58946cd802e25ca365c4f700920c9417dc2fb0c090fd61fa83c08d9318245d98b40875b30e41d646bd8c7611e235dc603174e1f643e7841b0846285c3f08b831bd101de3ec84170d2201dc00346b989c2057c6da46a78a36332a347c61109a62202345cb3f031a010c35046678bb62e3a2dac6030f9e1f843e680fd0df21844114829915562c0c0ca806113110f6e0ee859687830f6c1e044a98c2213742a681ff0f050f6e51489990112352a1e0ccff10c10d5626985f085e71d7c3cc82f28017002c25440578016015a095c00b0255006e005801a85bb002c16e42ad80160ab2049c00b01250d46005868a842b002c10a434f8016199a03cc00b00f10d1618383c0801300b4004405380160af42ac87c70c6a014c1a2834f06a216d423783ed07b60d52346c5a3056619222cfc5590f8d12de25b859e804f12dc0134187896e061a2bac97f0ae911ce25b84728d0328742ba43d987b215d2332c6650ae9198652a857483cb12dc0f2465d96b215d22b3c5670ae9188625b89788bf3314c2ba45f7962a15d20b7c16f0ae90c3618685748b4316842ba459b8b3615d20b8c1710ae917c62f885748bd717dc2ba45058a0a15d22d9c5f90ae9140e2818574899b13342ba4039896e00e227cc4f90ae9140628085748b5317ac2ba4559811215620f0c55d0b9d05ae0f0819a802b087c28785d88027107462f400b8016004c00a879f015205aa040cb5b0102062a0b5c0150016004c0b585b30fa602242d488148c1701245f145e7821e2d3a2eacb5d0046128a2acc5590f3d16a613685a88b6b1f4c00bc089002d16ce05985a9802a002c009879e8b4b13644fe459f83d616922c8c07f0649151e5948d65160618bc211876d0a8d163630a8a728b170fcc30745878c9618ca2c2c50d15cd15f630e8a768af3105c29b8bde8acb13b42b28ab48aeb15d4136888a8aeb24a42ba888a8497185c14182290f9a1f643e786f901fa285c12587e1047e093408c89fd0c56025c205883284970a0c1148a170e061c141a682c5047a092c08c81cd010a05fc59b8df08aeb02cc054899d01122192107c6010faa1d443e787e10a9a35944fe862f0b7e185423a820e83b315742b585d2818718ac0618628831f1b9c50b82c30312063c07781d9005515963f08a9b02960e820f0c4df060a078229dc9f90c5d14e62108d610c0510fe21f87ce89cf24bc0598c3d1241115627b815f060a085c16c8ba1099211542f18497092a27b412081dd018e139a1fec3fd096514be02d892c8a4f206403081950e8113be0a181491421139e5c38a750d3e0e1c33e80410649064e2778dba8157139c055866b015e229468d89610326266c2f5850b0bde26743e582fd0bda239c4cc899702be114c25789570ad21fbc4d14193914a19ac2f5899d1a3625842f685ef0326265a28fcc7f1989064e47381930f362a6c135826f118e36ec4d1451798da))) (q (q (ReplayFast.packedGroup 6 0xa3c1158b0f021218fc2c9868d010a1d22108c6190a521aaa0dec4e710ed000e0018299051e060e60a82590891059e0c182110292227c33e413b885611e2031c5e5046e0f3a025c3991afd000e5b180b108a60f2437c875f14c62f1463a89e515aa190c57980c9018e177430d86190b0208f430183cd02a6076c3eb830309821ce43c284cd071a133c23b80630b4a01b41d287570d261b6c1ae83270c1a012c001816680c7114c5318ad50c061f5c3c2861b0df22f141e4875f18ea190c30c89e501922bcc11e81db0bba0f34260838d08ee11ec0a985810606133426787d50ea21ce43ec86f1018e1fbc031850909f601ec193835d0e7e1a0c33d837b0b7e1dc43d4842b05ce0ba42ad867f026a04ec0de407d80f601f423d406380c6114c1e486070f9a1f5c3ea875f14c61e143a88c7515aa190c28485dd0c3618641e6838d061211dc394872b0d421ebc1b085bf0b291a26337812f05a514262298708875b081c67540d781aa0eb406b44f9873a017a1a2c0c501820de4167872b068912b602184ac824b04941fb848c8873145455343678aa218ba1afcb6711262d54436808904da24c21a5c305091e0b9c3e687cf0fae1d7c3cc8a9b0e7236545d58b6f09861afc57c831f01f2076c57e85ab01b10cb650a8a9b19a50ae635082b8845b10e4319420f8d12231a0f2c9a10f461bf20eac5890f3234a442d88a30991028626f8b41060a028205ec1d5134a32ac02980bd110609ec4d18611133e231c11689a2824f049c03c41d5910609ec65580a910ba32bc0ea892083af083c55740bd995e16bc490405380a6269405e835e82e718ac20b8006817b014c4d2834b00af015c0ba405d83f613840af8311155e1f343ec87cf0df21e6450b86e70fc22a0407a818d003a28f440c828d00fe036432285091485015e657892100a6269405e80c5195e248402989a502e632ac0a08233118e24e4311805d0c0622943e687d903f613840af86f9142e1b9c0c6824101ea075c19640518a1e087c16982b300a20ad402b4191882e1222029ccaf09f206445dd8921000a05cc65588c712c2137c0f288a506ce241413189a30c2218043e787e100a618aa1b3c00509be1c7a029c053110507960b9819109f218d428784b51a3e07941b38d7689f306444908569134613e400246fd8be2269227cc5371b9105ce0c8817309f216a44d044f98be2180c3e787e1134a18440c884f9140618a20c8ccab118e1bf40a08623032224843d289a519f6075442e47a593421c1e4cd8a05156106460a086fd134232ac12c89050c2e266c0c888c6859b085416687068e43053c17584a68dfb17f465785051241147628e86c987ea183a2d7c9a10a0b001417e436d8c2e2c6a10cc36d088d05c60b885050432065a268c5a300f10c8649082890b5d0a9e13c89a282f70f742414121824204c403c4141986e268a029c005057a1e8c0fd88230c022f9437187d90fae14dc2a685551336285c3738739133e2a045da8cb9052605ec20d8405080e014c0a08ca1167a134415383730e421cac17a8bbb12c20124364832082f7150c2aa8823127205ec38786cc8b5f184449088230fbe1fac3f28a63142e297431f82c50586180462e808503a21e8c2d787608df7296412246cf873e0cca208c3a30781092e0af80490c160ea444f814903de07f416741cb8452180414187cd0fb2092c37c8a17166a0d34162808503950c2e28d86fc84ff0d8429186fa82db18441be40538f46248402980d1004a05b418581738d02268a0b6c0d1004a0a244828263134618444fe85370cb9014e3d1892102e609fc4cd86010f9e1f840298289120a05b44638ab104c6268a0b6c05312420a244a3405392421e8c13f899b0c0224e402989a3177210440b6405392421e8c13f899b0c021f64373805312c2012469b8279118d014e33189210f4618043ec8a17073e140c36787a5086210f402947a58c6615c454088c6861724e4115860084ff13e413f896115e21f3c3f086810616268a13fc4f9073e1e944d1866304fe1ed23d2c315104624e430087cf0fc22f1c33088c703f617ac3dc89968f4713842fe81771b4e13dc4b084f3133e0bdc26787a5073e1ed44d187a306151ee630187cd0f9e08ac559875f0fc20a4414984d1021a2c0c392880d06c2274421347b58cc6127c36784310ff91e962fe81771b4e13dc4b084f3133e1e9460189a28f4b13842fe81771b4e248441189390cc2231c30186110fb21f3c1158a170fc20a4414982af0d0e030a3d1c7eb142e24840bb84e10bfa369c33088c703f62c3c2d988e68f3b078424683c108261e9a3cdc7a3120d1e4e1fb8931025e19bc1cf850303c224c4337839f07821234209801185ee0042375c66f02620484375478b885e278a396c72d0ef107862cd81e08f130bc4393837a8f07057422643ad80fe1c72033c06707591aee03386ba8d17019c34545b580ce16d2061c0670185063e033818e8a8f019c2a3424b80ce092a107c067041d115603384548777019c1dd452780ce149a0e5c067039506de03381b689df019c277438980ce0e22164c067059105ee033817a8f03019c50841c780ce071a0cfc067033d0dce03383728edb019c6b4460d80ce1832268c06709a10a9e03382a68ed7019c4c3402b80ce00aa3b1c0671bd11d8603389f28ebb019c524475b80ce) (ReplayFast.packedGroup 6 0x26409a869f0276042c0898378827704ec23e41358bfe1f3c3f087d90d2206d204dc5ff0fae1e143e787e10fb21a4409a83b30d42026c0dac819103e1f12093c4eb0bfe1f5c3c2848f0f9a1e643e183b105aa0b9c172802f00ce130c18b807d0fb21b9c18c8d37098a0bac3e787e11536297409385c7026a1a842a0853115da06d440c8c630f8901f6392807d0d42184c30c842b08fa11dc085870f0ddd04d6206840708ed049e09e8cef02c901f6207840908ed019e1d882eb05ca0b5424784eb0bfe1f343cc87c30fae1e143e78a9b0fb21b9c3788a1707ca019c0a5825103f6062441284c102b2011c18e812708f6042c04580d90e761ba424c81c280cf0f9427585ff0f9e1f841d882d505ca019c173807d026a04443e24135876213ac2ff87d9142e0f9416284eb0bfe1f5c3c282c7067e123c3e687990f860e2c36c813501b218ec31c828f08f211ec20383170b8e2ff409e8386826b13ac2ff87d70f0a1f343cc848f08a204d423c847b0812101c18b85c7027a2ff21c5c7af0e32165a163cd83072204ee202847a826b03ec146847b062e0e1a045c10b0226191203ec3e509d617fc3e787e107620b54172806705ce123c3e687990f861f5c3c287d9142e04d42a083e509d617fc3ec8a170fae1e1424787cd0f321f0c1d882d505ce0b943e787e100ce04d4296858f005e0bac54d86f115da051c03e869b0e4a10ac6c180210116042c09d84788117360c3cc87c305aa19f42c786f90d0e0de43be86d908c211e423b82bf062e0e1c6778767013619da03ec5ff0f9a1e643e187d70f0a1b5c3ba82c708c2191403e820102260e4427d808a858f17fc3eb87850fb2285c3e68799021634041c3831708f604ee07d8a20826b1a8434182c70f5a1dc410085970856115c38040678366126c2a88ab116520e2c15c402f87620b9416a848f09d617fc3e687990f861f3c3f08a9b0fb2285c3af830516de130c5d081db005e36ec2a8875b15da019c0a386d9070d00be27585ff0f9a1e645b7848f060a130c0ed875f17420ec417282e705aa1f0c3eb87850f9e2a6c53183e5026a094401741358d421a0c34f87ad0ee21c3c2cb842b0d7a35ea017c4eb0bfe1f343cc8b6f091e0c1426181db0ebe2e841d882eb05ca0b9c16a87c30fae1e143e78a9b08320804017813515da1504341869f089a1dc4387813a805f17fc3e68799060a130c0ed875f17421f0c3ec8a170df200bc4f3875d0c8a19f467783af0ced00be18284c303b61f0c1c3802f0db60ebc036876d87a203e4304441989d617fc3e6879916de123c18284c303b61d7c5d083b105d60b9417382d50f861f5c3c287cf15361f643788a170df20f9416385410a5a2bb40e08147083200bc1d7867701320f4220cc9e71566044c39d42c78d421a0c34f87ad0ee21c3c2cb842b058e360c3b643b1891e13ac2ff87cd0f321f0c3e78a9b142a129c251814f028e06ec2a885410aa61e2c3d281110f721a8433e83b10f8a10641dc47c59bbe2c44059827b13451ee6089810b0bfe1f343cc87c30fb2285c32287b585861ea60ee8c2c8f4b123c27585ff0f9e2a6c25184a703762aba3c5c5510a6e13ac2ff87d70e721f3c54d87d9142e0f9424782d705aa25344aa84a7063e06ec3c5841708ea161c13182c706be0a2447d478b89d617fc3e78a15190621e40598938824f123c3e18bfd0986076c49d859701b21eb422886a08237046c09344f9873e13e2367c6cf11e51c5e30a841b17491ab61f4878a8cef14ac64d44438516110a205c7990df227a40b1828b13d90e26146823e849b19dc3b440f385e2007c06d4097850608a438a86f9047e1c5c3f080fd0c2e0934314862b01e6025c20583610d89072e30b82830452072c4fe854b0711174602c87a489fb022401244d18c9a13f20bcc6ad041605e432280cb019209021a7c659069e087c58f8a4509a217423acc4e10ea72964323c4e1149911c627b8470825319bc094843b0705110632684410c6514f61eb83c6870f130c26381db02c90bce15f8b42827f0e7c1f485f700722b1a046c08d04da21c2046c13f01a2023429e88c68083138c182815f074e0ee43a987590ebe1e6417987371742131c063831f0646125c24a838700821e0209fc13f10950e4e2c48611060a13245058281053e0b4c0f68392882319bc2d181210e7e0d4432384108f4b14540ce473f8cde0484169473595920ca238fc5d70bb214cc25b46cf8d9e1bf6136888e8a13146c28446cf925a00142fa89da8d1b0614448460d800a2d522adc6a11589142602c83f70d9d0f965418b9707c913d600b899689cf22144ca88928973076c2cb447388e6224a200c4d9080111262fa835e880316241be85ff0bb6296a1e6c05907ee0382096c9dd04ea224a08fc12d023e01e21d2c4b90bd50e362448487073e10021c1c3e9073e123215bc2b7112208dc42380c50c061f3437c887907060a3c27a88fd048613041154383846e211c06286030f9a1be45558182866307f438e42b7846e211c0628330846f000c0688237070621dc30187cd0fb203f450b828f0ffe098c0c28875056e18741148118870709bc11b42e9843e0e0a11bc8910c061f3c3f087cd14c603f437c861101a221e40018bc716060d8411b8183053208a4555857d08b21cd211bc6030fb2285c3e68a630df218443ff88790bfa)) (q (ReplayFast.packedGroup 6 0xc94379831e8007057c0bb84cf030211e42fe84ed02fe00445f0891f089a2724001839f00ae249c37580e3082e07d46d38129056d038e001866f073e17f425483830912218c0718da680af11e40bf84ed002211344e481770bfa015c05982b680af13f46d3401188f205fc279801102be133c09288e5154e267c27684f702ae056c2f883a702a6275c30886030f9a1f3c3af8a630fc208445d583030612133439485810c7e08d42e386a50a4a18a2008c47902be17f40f08057002217dc0f2401180ae07840af8153099e17c423c812502fe064411c860312621f343af830f04762eac6c38303099a166c14d8010861f180c3ec8a1715021984046429b8806057c23c84f706121cac3bb815b051a20346de845e847311e40bf83a709e613b427b84cf02be055c0ad815300061844301839f0f9a1f3c3af8a6304222eac6c38303089613342c085a10c7e0a3c11a83fb10a20fdc08f419188f205fc1d3812502be13cc27684cf02ae056c0a986030f9a1f3c3af8a63032208445d58303099a170c257419188f205fc30187cf0fc21f6450b85fd02be133c2f881250c46015c2458959126228dc0468a8100c220640ca828d0476156c6c3405783c2057c2f88479024a05fc02b866f0c06000c3e78a150fc2064463b89a4832317c414d858480af0af40f0815f099e17c4092817f08f20c3c2fb839f0dd60e9402b8479024a05fc27984ed02be055c0ad83a70c061f343e7875f14c628541088afb089606445e042118c2208ec11c863f0d5608442ca86a50f590e960af81e10be205fc23c81810f26180c43685070fb10c3e00186030f9e1f84257829b8a6e280412c891483c3057c0a984cf0be204940bf83c908f213dc18784cd12e216040f0891b0dea127412c88fe83c31844147863f0ff2285c540840e824b057c23c84f7024a13fc472412588f213cc267812513aa2a9c4cf8da1011209bc495412582be05fc23c85fd0be204940f0829b13ba000c33785f703ca022449741e1824a057c26785f102fe11e42fe818103c2277400185f7073e268c044892f0dd60e9420b8498874b268c06883c9071a038e22580e283c3133c509412582be133c2f8817f08f20e94509886b13ba000c1cf81e105ee1f24448843302490e96250829b82be17c40bf84790cc6000c5a9417f88f213cc0af829b0b3205fc2f5868113610a6e276850282ff11e40af84f709e617c4206817f0b320a6c1d289631b8a13d429b85848537057c23c84f309ee16642f8840d0c220a6c26783d91246217c4b180af05ee265c298859114062f722c8c66f07ee0e7c3ce4531824622121ecc15f0bd50a6e0af829b07b2145e2f5892287b3057c23c829b02fe0f642f886030fb2285c20683a5051e0d34540879a87b313b41ec85038bd626a21ecc4f709e617f42f583d889ff1a044b743d99246258c4d8808907b2079214dc153099e057c23c84ff123e13b44d4830d099a16042f8840d0c061f34531849d053513fe23c82bd099e057c279859904de13fc51b808d0be210342f5893d136216d414dc259053513fe0af847909e613dc2cc85eb12c6265c4d8858509d714dc262c81d030511e60af85a908f1130614c851689530e7c37244a78c2215443164499818a1adc5e04479889a276c00284578dfa24b2071c0c501c511460448a7c85bf00642e980a505bd11360af85f08833022443143a58c220a3c0bf83a514cd103e51b808c881b17ac4d943e590be02244cb40e78bfa17b417e8005124502c6058829f054203142298589160a039c52786b50efe1fcc62c85e70eae32f21d9c51110f90ec62eb836b0123033c048819c871715342dc434b8cb60e7c381431d825e196c169431981e203b44f24087810e164218bc2c505960a343b142fb873e195c241411f823e0f0210dc6030e2e1f643e78a170fc203d43ad842304350bae2118c8685ab057c37c8799149a290c24b82ce823b12543c1410380de0474081851e858f2604205871484a31cac1bc41c38b1213740af854d03fe12a42dc829f05421edc3e086f90dce36fc34541b5944e02320cdc66b09fd059628686630c6610c421e8d1f0f7904f61cf84ab15da0b8428187048277222409d888f024e224409e866d0bda221428e887d0b52228417e413d8276049c4488889111e365c30b8b6d0fbe298c09e829916f504f63f784348277049c44886171636222209ac2990e69049e15e8bee80fb123c2758127157201f2093c48f09d6049c55c84a6824f049c3cc819a824f0c14275812705f62be2093cb6f060a13ac24784c303b6051c01786050f9e049c54d85490945049e182848f09d61f343e787d70ebe1e6454d87390f86130c251831f0fd2154c399876d06e5042e24787cd0f321f0c1da80170695026e05788e680fb13ac3904067891e13ac3e183790db21a1c3be87010a822bb40a3816516de13142c78460805f13ac2ff87d9142e00bc0f8848f0f9a1e643da402f87620b9417382d5091e13ac2ff87cd0f321f0c3eb87850f9e1f8454d87d90dce285c03384c3098a0c5c18c8d37005e1b5c045847d027601f421587710d061504576814702ca022c5598d010402191203ec551164e1d6c0a38164805f13ac2ff83b10f9a1e64247806709860c6418b84c5005e0bac17282e705aa1f0c3eb878500fa049c36d86d90dba026c2e3813d0cfa) (ReplayFast.packedGroup 6 0x1cc2045c01f00a608240ff808d011624bc13e887681170384029402d811a26c41398922803f014c00f802d02be13845d487cd0f321f543a884c903ca034400087d90dce022c070c1ff0d65022e02e85b90b7a152c18d8397184a093202ec20b068500b6270815f00a62ea43ec86e7031a07fc046826b003f13840af81e501a2014c0238ba90fb21b9c3ea87510f9a1e642648021148603dc01680310c8e125c2ed8dd30f9e28540e880011246249c0a280c70796246c1bf801f031606341058801067a027433f802300b9007e48d8ba90faa1d443ec86e7003e16e42de801d0a96020c3a5401f97521f3c50a820b10020cf404e867f003e017654a892105f21ab41fe402d80620a2c10485bd031a020c18d802d0499014e270808b023e0384029804703a22514417892703960a3c02e890a80a707945df80e1023e022c00081e5029a0fdc029414d89c2057c0a2881b1266246c0e5804711fe0a3c02ec05d1375014e070811f007200041cf850d027e0cac170814d00a6248432b8047051e26920a6c4e118f10386000811f09c2057c0a281e501c20fdc53740e1829a0794000808b02a2188c01c816503ca0004097815f09c205dc30287590f9a178c37c8241166a02e414080e10a3e023c3444165825e19bc1cf850d095204fc1e0832b082602a410c4151977e07920a6c14d000219bc0f2812f09c2057c045811f028a054432382450bb6259c1fb84a9082e27ec0b28bc7139105961cf866f069610445e8862c82a3138452c411f811626b408f81d11351047e00084e116c21be43cc89ef023e19bc32b8923051e26ca08fc4e102be07940008b610df21e644f78a4301ee209c49e80d1023e248c30081cb05161f644838a170dce26ec015c4e103f62ed4015818c823f13840f2800116c21be43cc89ef050204bc1698259120e1ae44d985c50599022e04589d5023e07444e3411f8002047c497866f03ca26c401c815f09c20544057805282a319bc1d381450c0a25bc3e783f7073e12a42868a15082e2ef208fc9b1007200040f2815f09c205440a282350eb225bc24783f7073e271c286811f0b920cca0a8c0010cae011c14789dc8117022c137892b09c218143e686f9073606920a6c1d11385022e04584e10df6000433181e502be13840a68569045a02f400b815104de248c0a2891a82a300042b4826f02c9053606880af004a2462045c08b136600040af84e1028a25c40e882391391022e045814d0ae202342b48537000207940af84e1028a289c4b3816907ee10c423282fa829b07440a8814c828b0c140a28b4082a30004331849f082e08b427080bd074e18143e78a1514fe0ee20a6c4e10c0a1f3437c826f04c6249c1cd890a8117000404584411109032e331859d0a6a098c13c84d7035e079c0ef86490902357a045c5370ad215c40da89a8809b02bc05e40478042138452c89ee805b1a541bc402189c228aa000c15f09c208d418887cd0fae1be43af87990e721e145218dd30c8e13244f7802d01ee125c115828b0002115406383cb0042082410382bf0b4a0532010c01d031a19fc27d837880030c443e686f909c21e644f7822b05160a0c1478647092a125c2ed85e302be290c07b802d099209146e987d50ea21f5c3c287cf0fc21f643788a17046a0794068800104220082000c28b051e057c00082bf0116062400e86d302a100060af80470d3a01b434387790d621b54397825101960c1c000831b19ad011e02383ac804307ec00e818d0476008408980478106011c128872d060d008634e806d0b4a1de437687ab0d261a640d5804d0636008419c846108ee0d840d340218aae0082128c6e108f508ee68b85bd060e0e543978697049908ae18887cd0f32191c2ed81e50456188c5c281bd04da2c42115cbef17f1084658c87170c560abc1b0870083eb04ac16941e589c2181c3e6879902be138437c8a4303ca374c12f8211046a13243ec86911b7e00b40608647092e27bc0fa81cf04560c1c3058049047609441bb802305a9097e0af84e1018a29645158a428423138430081e50422057c27087cd0fb21be43cc8dbf1486374c32384c913de125c11dc4e102be1b9c01681f5039e0304348823b060e1ca4397867d0d0e00f464e423b839e030401686e70d221384125825105e608ea128c085168508ee0368ca68423057c2708ba90f9a1f6410886f90f321a443738a43095a08ec01680c100920ea406d81f70e3908ee270815f095a1be43cc8dbf1ba6191c2648a43092e00c40fa8307018207dc12842398cc615a4286839f0b9e17142ec423589c22ada115c72f17ea1a1a108c20902be1f343ec879908161b9c6e984ad003a0b520fac3a9003a33f20f2c4e115c621440f2886b0c0e1f3437c839b1921079657188510ff6214c0af84e10396180442787cd0fb21f3c37c8799142e1b9c3f0864713de176c146828b04be18ac04681fb176a06345708421005507861cb86870e9d074627086fa836f1524454419184061394557418187aa214204bc2290506025c162834d010a06dc301417f8cae119c324415b8fc228541768bad0c4d030e002860302ae1f3c3f087d9142e184435d80c30e1e0b2a0abc7cd14c618446b18291045504a6331849e824b052c1d5411d89920474261411f83da07ec2ec856d0119038e2df81d10b6d015e1cf811e8023)))) (q (q (q (ReplayFast.packedGroup 6 0xd4c22384b706d100361fc860f02061a240978101013608cc28f800d0bda00d2006c00d0066027a04dc5a7013619a41fc8d1b023e3674307850102061a2414080ab02fa0ab447688e1112e03342f6814d11d105f604d83f90cd2346c08f812f1b3a183c0818689020217a41d183c1091a104c2f6846c820301bc080851e820704bc10a85cd02060f0208fc5e90b4e047a04dc5a90bd2026c0bc866b0ce617bc47b88ed11c2225c6ce83f307ce32bc4748453035905e62fe85e90b4e016c002835e813717a42d3809b0cd6047e08f805a8137346c17e85ef0bda23b447088e906ca026a0b0c16102b2225a0b8c86b0112268a0b4c4e31a31059e42b808912c105962858519115505464d4877310c505360a5878e82930f8c0cd41458e3e0b4a070c01901c1050e26984e50182008a096c8db11ce0224426411f8bfa183208ac45d1109043e06e899a81c302942e9859e816b21f40c38846814f029c0578d72814f02d4053855881bb106449340cd8d660332069c3f50335033664680c78bfa1412046c2a7011903060b8808c813b0894046408b8cca0232042c1b31001020e0d9857e81031584046406d8aee023202ec1b9140206aa011c0231b41010e021857a807b057c27086050f9a1be46df87d90dce1a443cc875f00020134036818b0102336c01e834517aa0904677805c80db057c6df8149028619f4394806d13da090c26380c5060d01b60a1815f1b7e052433e81dd00ba090406082cf03fa1a2a02ec1dd0e1a1ca404485e30452131c1838b050c7603ec152404d82be0124305824b0752227c0a48bd503fa07bc33f81b106f100c60248471031a06ec3144023933e22340448022805714ec3004021911a0084011c26d1255008605488670112033200fc76b01f6156a00ec58909b20dfa009c4e10c0e004c00e801f04de00840548c511121008667c801c803f00c400ec15f0f9a08a437c8b35166600746888022803b13840af87cd002608a437c8b35052e08cc596882107361f643738001003a214400f8021005609bc435402b845208cc3e686f9165a2ccc41087d70f0a185c56f885d08422f6423e85230b56020c06c402189c2057c3ec86e70f9a1be41cd8821045208cc5968b35052e007400f88510f3200ac009828104822ccc3eb8785000216040c68021013a1a1c357804d10ba05f433b80d90e8616c423e404d803a2b7a010c20b10ce1964324844b0e11007e08a807f010a063200ec4e102be1f343cc802b002608a437c8b35052e0a041198b2d04822ccc410839b0fae1e143e787e10fb21b9c07e8247000216046df804d0c92112c00e810f01a601b4322818d03161bdc0b385a703fe007c04685f304fa014a00ec15f00560a5c37382290042007432280d90d820cfc30f852d0f610136009815f04521f3437c8241018a13843cc802b166a0a5c1198b2d166620841cd87d70f0a1f3c3f087d90dce00042f984e11246196432789ad1362160c25686170c8a1a7417586a10ef22ca42d585ad1b520942015c2d705b6131a010c0430e121c6a00fc00102be1384082810f01a601b4322818d03161bdc00f894d02cd007e2c185b10b5a11dc20b80070166224459484230d8500760af84ad08f634f42d8801d0689004e11487cd0df22cd4140815f04822ccc1cd80010b02004c015802110a2008c062801e804304b4010864908ce014c13a82c110d500ae009815f0f9a1be4599839b1afe04b43e686f90736004c6bf82290f9a1be459a8281000216041cd815f1666004c010864908ce090405c802b08961f64373875f09c204bc13789b11b2a25bc18e83f703da34d2015c04d0043092432d892e80271f3437c815f0736004c010802b1a9a196c02640218f9a1be40af8b33000213841af82330c2e1f34214815f04521be41208b35052e0a045968b3310420e6c3e787e10fb21b9c2c08021011636fc062801f00ba023440c868b03fa0362045cae310a100862c08329011a008402e885080430ca404680c500ba007e2f98922802708cc30b87cd085208a437c8b35052e0a040af8241166620841cd87cf0fc21f643af80010b02007c0108c8906520234009805d008f037443b40138002160c50a86e702be138443684ad00262112010c7e10c2e0a041148047011a00840118271112500862c0805d004224aa02ec65b0c92119c13880538442211a023c0611032065415c401f8f9e1f843e682290df22cd414080010b02007c018865b01521924135831d08d2023410a8329111900c63e686f907363532010c5810cae05fc324892308960e9c69d84bb0d55007e3e686f902be00aa000c15f03ca0084018801f000200ae5998b54803f13842f187528003007c2258031008e00840af84e1048203dc30287cd0f32298c32385db0c7a245400082591261000627086050f9a298c22587990c8e176c31e87d9142e00040188235008e0794068815f051600ac64c402d84ee023200fc02103ca000400f83e109c200b2018c02103ca000400f83e109c2119c016ca591419008e1418ad6803f1384300801f00a608d4270815f00ba06340ff8209005a02340fb818b0042079406887cd0f9e1e6450a8dd30c8e132452185e3092e00c406381790cfa008c54a826b1525017611a805300020794068815f09c2022c18887cd0faa1e643a884c900ba16f418d824d184a) (ReplayFast.packedGroup 6 0x166007888f0c061f3c50a87d9142e1f3431289bb10ea1074212853719ba01642f2822f00be0ef417082ef0966222202fc41d084a14dc43c87ff0f0214fc5f9888880b303f4014887710f204642e386c5074e0a0c44280518bf621ca014c2bd030600a40938891001e20744474029824e224435985511112153444685430aaa0af40c182590a6e0144308800f111e21e43ff802900b202540518847006e163430883b509c2180c27780690ae61f343ec87cf082e298c34886e7142a001c14e8043024207243514029801e223c1da80ad0052211c25a84cf0a1e14342ff857310de01dc43e4059824e224435985511112153444682bd030614dc007888f00a20ed405b879f096612bc26b84cf0a1e1434034886f10fa017c337812f09f21ae4113848910e60f842258dcf11090146093889111260144210806b108e0af4007888f0306185c1b18573111a137c26984e110fa2224437805905d101ae4498337001e223c4498051024e224421086030f9e01ac43786b3198214dc2a68551111a1aa4444406b801e223c43c87ff007a1aca028c00f111e014444684d9024e224415e86b30a9a27fc0c140518cb6049c448800f111e01bc1558351056221d409888730c2e1acc009822910de0cec028888900d617fa037c231057a060c007888f002621bc10f831d0e7e211c33a844b08ce09a4442406b8f9e1f8454d87cd09a6123c2a884a30b8e0edc316404d80922e54026400f801e22442fe85e9112600144a5400f8b5202d42f4800d111a003c43784dd01622224066854d03fe21e43ff8893018e162443b85b90bda1edc442809b108e01c4037851100d630bc0ea40b5801a2234066854d001e21bc0ff85e91126184457b8a6a81630034446800f10de03342d4898305f902ae19481828137003c43785ef10e6057c2fe800510ee003444684dd10f21ffc1fc866d025e183c1c983b280e319b4007886f0bda17bc30783f50169003e03882bd001e0034446813b0305024643a802784c62242007c00d111a21e43ff851300e217a4449800f0136024444188910bde17b42d48873110a11cc54280b1108d003e289866d0a3a16a42f78a7b07d62dc4418800f004d024604d80911105026e2f4800d0bda16a46cd8472812317a44498399086901c62fe850510ed01be0e180cc80ab180c4474033873a0c4a006c00d0066169c01ac0c715c6016a019c5a7018e016c0198caf016601542d380c700b619ac2f6803500de16a426a82fd062a003444287a10b020244038886f0a320ec2038c31500e102462d380c700b617b42d48035062a003410f886f00e317bc05a40338b5200cc03782fd00aa184401a8421019a15446ea406f8b5217bc17e803300aa00d430883150b4e031c02d866b001a01bc0b2860f0bda0ffc0598315110a21cc4378305018a087c1d883f10b023622037c5ed006a00340a88055006a0c5400685a7018e016c335850b0c1e0ffc05980b480ab00d42d380c700b619ac0068055195e17b41f585a90bde183c285806f02a20592037c5a7018e016c02a8caf0bd219ac01a83150bda0fac307850b00de10dc2178417099e36742f785a905fa00cc066848f0c2215440c984a7112e1e1c40188a70fbe1f942908305018a1d7c3cc879117fa0f4c1e884a302c211641d7874680df0f1c31882ff068e0e7437f80ff0919015601980350b4e031c02d866b00de183c1ef8071019a15442f785a90d7e1e34035875f0d0a0152038c5a7018e016c335806f0b5217bc30783df006a0c54006807104da02d2038c035062a169c063805b0cd633b41b7807080df169c063805b0a1633b401a82e70a02146426780330b4e031c02d80cd0bda154435f87950e7201bc038c26d10dd01be0248323060a01561368884806b0bf42d380c700b601540cd83ef195e00d40a48033001a17bc0378847022a01aa037c5a7018e09b402d40558b4e031c537805a808302fc0e940358b4e031c069805a8067169c063805b006a3112006c5e90bfa169c04d800d0a1617a433586730b1632bc2d485ef0c1e12f41fc82fd0c4212bc2ae803300aa0854074806f116623d46f1896f107e25543e484e302be114c18284031b2a1d9439b8745170e13242c9858f0d0e1c043a182e3008101be006850b0cd6183c1fc858b05fa17b4657839919c90156006850b0cd6162c33985e90b521884257855d05fa183c1fc84bd0bde17b46578055019e01c403781f508d60aec12d8257088a10543e883990f4d01562f4800d0a1619ac2d4860f07f2162c2f684bd195e051409184e68067087c04881450bae04ac06f81e8801b17a42fe85a7001a14641af800500b619ac3398d9d043e00cc2d483f903ea04ac10f819d028a01540678349096e0daa019c00d0cd636741fc821f0ce6146401982d301be07a41d84033801a19ac6ce83f9043e19cc28c81eb076100362fe85a7001a19cc019409f81920e22006c5e90bfa169c006866b0137183402d400d813617a42fe85a7001a05e401a809f0342040c080896f1bc622cc4ee829901560d942d44101819a17b408085a8820727244e3829901560e642f689a88203169c2a882fd053213040558a8b12c5027e12c8178806b09bc0bc400d8bfa169c00680338a0a016a006c3f9013608cc2f4812f0c1e14040818689015e00341d18bcb0782123412d825d0826)) (q (ReplayFast.packedGroup 6 0x292c021855301e61c9c38c405380a600fc005888910ee009c44180550f9a1f3c37c87e106ce22442f9888504c617d443a80af10e60e044234053882e014c02c806b082e00fc007888f0016222401b848f09a6009c44188790ffe01543e687cf0f322a6c3f08335094a128c2ea814705c20d74034853d0d9a109c18a88850ede30bc05086d90cfe0e1c29583af01d501ae01f800f111e002c4448037091e134c43b802710f200bc02a87cf15361f8425284a3029e01a61ae82f10f121c9c3b788190855016601f800b1112152402c888c80ab003c02a4053801e223c5b185f300a5016601f800b111214dc2a885871121014e2038409006e002c444848f001e223c2e3875f080a0ce420b803f09a6009c3ff88850c12014c20d88910bfe0f3c3e780991536016429b85490b0e223202cc4a50946053c0a3867880a7102419c8403082e00fc007888f0016222401b848f09a621dc013887900a622342a4860316ba018c3e7814f085a2a6c3b78a650945014e01f8037001e223c005888909a6195c02988811121014e319855f04cd00fe007888f0016222401b84d310ee009c43c87ff0c061f343e78a630fc200fc0c28891137630e443a8a010396185c2a788730c561b342028c4900d500fe346802711062c5c43c80530016222443b800f111e180c3e787e1187200fc31285450fb21a4450b87cd0f3200dc24784d30ffe04446ec8c2901aa1ea407b82111a821d8201fc00f111e00dc005888909a600fc4fe4053801e223c5d2803f8c2e0162005c00f111e00fc005806d112214dc034400b807e0164005800f111e21dc03788730c061f3437c8229050608fc0138883015e17cc029400b801e223c03788730c061f3401f80271106224c15b8885096626ec17c83c3001621d2037c03f10ee009c441800f111e00dc2fa8893015e12cc2578603108e0b8417c83c50786133c3e687d90fae21f453186910e7226ec43a8c2b0512223404e861d0c82112c437804915ba2d0c1938105070a1212022cb030c2218fc5cf840504fd00fe0488873001e223c43b86030fb21a443e6806f006e009c44188790ffe02bc053807f108e04cc4378111059210e406d80d5112221f468184df007e0114446840b059d0246007888f10ee180c3ec869100de00dc0138883015e029c423811101b600ec03f886f0872066428785f50bf611ca03fc00f111e01bc0138883015e211c649887680df21dc0378891001e223c01b802710f2180c3e687cf14c61f84031888d00be2f1c0cf807f080a33a4439405f912617cc02f406389b2018a02fc00f111e1f3c3f088190fae1ce43e6875f004e220c43c8885027e21f461784df012218ac31785dd0c2a155403b805f07a102464e886cd06b2257a03fc7cf0fc21f343af806f1122009c01b88791ad62f1c0cf888d080a101c2fd8077804e220c442813f0c1221f2037c877006e009c007888f0caa04a4446806f1126180c3e68a6318563692037c00f111e00dc01386550252223426c8877110601dc268864d0ac6253c13186ad10ea21f42f988850bea21cc163816b00dd01de326822c80e3009c58840699376207443a40638406075a01bc5b3006d01664dd88748053096443a4027804e00a401bc873001e223c2f885eb11260adc44240298b66009e0148877006e2244007888f076a1ffc00b889300b2180c3e687d90ebe285c0348d01004e169c325807110de00046de858100ee0a0414585f30c920364442844b0a5614a41d380630b8d01de007888f0c061f3437c839b10ea1f6450b82c303f626ea038c071005221dc01b889104ca0162038c02910ee003c44780590c061f6450b87cd0df200dc4488839058601c40d1823c80e300a443b8089108e07b4034811302ee009c2d3800f111e016430187d9142e34043e78a9b0ffe054c0b18761032e1a9c287887d038a2222013c02910ee003c44780590c061f6450b80371122223401389e10309009e43a8037004d01a60148877001e223c02c803711220224034888d09b20b1c6d2806f801e223c30187d9142e1f3437c87ff050608a41a6823f02120834076874880d301a429b800f111e00a443b86030f9e2a6c1da8017112600dc4488089108e169c2af856f12b6253c35f843108ca21f41fb82fa80d300dc4488069005221dc1da801711261934007888f00b2180c3ec8a170112211c0c2863304c610c421e8875129e278444680cb0be62224442803906aa042c284887c80d300dc0148877001e223c02c86030f9a1be4437839b012101660148877076a005c1274037806e003c4478539006e003c447802910ee022442388790ffe0164442803900de21cc30182370f9a1f643e786f90ebe1b9c3f080690c5e18a40ca84250bbe184c04f86a10ab62bec05c807110de14241e6888d020a1d0455940718f5a00040af8b3508860f6c3228209027201fc3b4406f805221dc1da801700d717d44494069805221dc1da8017001e223c01b887910fa30bc26f85ff0f9a1f3c3af87e11b2a2eac3178629032a03e421286130ab501660148877076a005c0fc4037806e003c447843f0c0500de0148877076a005c4498537001e223c43c8425083a01642a685510a86223444486a10f5a17d443986030fb2285c07a8597000200da02fc0f90ab50166007888f0c061f3c50a80590bc2123c4448a3916f1) (ReplayFast.packedGroup 6 0x24e4031802c80ff000c0174045808a2172003c0070b5d014600182fc800f025c04680230bfa001c001835f00fe02f4028865680ff0234011800300fe0d7a04bc003089102364cd8007004e13944d182031272075a003c175000e03344d04007800e023203fc64b0179001e4cd8007004626ec1b68904800f002c10780bd00060d7c32b8dd9133602f4001835f0cae044449c8823050e0a0c14288e7000e1f643e78a170d221f846148c391a16328c6a08700800f17f44cd8a8d0c0e03046d34003800e05040028707000a050403f849b0c22188c2fe86351272208c15e80bd091619c42d38097114a180c00187d90f9e1f5c0ab89fd142e1b9c3f087390a6e32843158361000e07ec5408b3d05261c641b9872705ea2eec6828960800f05040028903000d025e15e81410c4600142fe8635017a19c42878005028218443284045815a02f425788310b961742012c35706b612aa003c9050512187415e83210c56105c01280d1008a266c04b84ed000e04145104097804a0af42fe80bd0c6a188c33885a7120a0a2449c8823114a025c47381430c0228843ec8157021a041c50b87610585011631185fd057a02f4482861d064218ac31a86710b4e0a2449c8044804b17f415e80bd120a1874190862b0c6a188c33885a7051224e4012804589361bd402240a18cae0d7a04fc46706bd027615e800b013a02a406e409d8166266a048c02d001501de43184e910cd000e03b800308ae02442d4409b83420256130800a812301dc26e8003010b00442974077802a01dc27984e10006133c00880851255022e2fe8623009d0216207835f004e24bc0058261122e248447c85b50b66236a03ec433001501de276800300db0044493400386be001427085b306be001427984e109ee01b400188e111e2202c46e807700fa17e404582f70aba02543df4077800a13cc47884f711c2138415e88f50ace0be403b407f801e0f52001c35f051e0214002800301220f54057807c80db02141af800509da0af403688ed19e2000c03f80918c0603146d5408586be001427984ed09c213dc267808512c626b441389a9127a02444d884f505f22b9c045873d0ad61e9c04ac0c30d5902461af800509da02144d484f3135a13dc6018962810b0d7c00284e10bd501fe05783d480fb001415e8077802e1e8a038c171125d01be231817a80db249c27e899a80d7134c27088aa80d312442a084a480cf226c04488a480bf046c005405982ce246a02ac3e51245014e0fd8085125501464d088e71346208c49c821a809f06f4496403f800a24b201bc89b0112124a017c5f106bd00a621d800a804f09ec00540158166002a008c26d0015003e054800b801600a40088889001e223c00580150d66154440e4015917e002a008c00b057a237c00a8011001e223c01386030f9e1f843e68a630ebe002c15e88790d66060c40c861706522804315888d0aaa017c3668405080e15f40288076802b002c007888f0c061f3c3f082bd0d66060c50083290a6e1974446401180221acc0054011804e220c00a85370a9a22342c2800f111e00542a6888d0a6e009c441887d0022224c5d380af108e003c44786030fae1ce43ec8691095e12cc267850f05c221bc0248b4308ea0c9a008c01102a90056007888f0c061f3c3f0800b140200a2008c00f111e180c3e787e110321c5c24d87d50ea21f5c39c87cd0f32009c43c802f10fa005458186290c5e0eec44985db08461c9c1a087b3006e22341c784f101c616dc0088c2f0a8d00de2d385f105b212e40504015805e21f4007888f0c061f3c3f088190e2e1f3453188790a6e15342aa888d06f60d0439387b3006e21cc00a861108a6373c4c64015911a21f424d800f111e180c3eb87390f9a1e643af800b004e21e43ff8893056219642f884df185e00441c28391002a21bc01f85810b2e19240ed844b042d00fe08e8b9d02d100de007888f0c061f5c39c87cd0f321d7c37c800b10f21ffc15b88930cb217c40b58455108e21bc287834e805f009c44182f9001e223c00582bd09d612ca005c00b1112014c449803f00aa1f3c3f08ab11122013c3e68a63005e107c320402f806e014c44980690b2600bc02c810510ee002c444803f001e223c02a87cf0fc22ac444884d30faa1d44072888d0cc6009c32a8883070621f454d87cd0f3221e422580f1090e12241eb83ed070a221442382b700fa0c1422c810d05ca1b2c0334069805e01640828877001622240298893007e003c44780550f9e1f845588891006e134c3ea875101ca223433180270caa220c1c1887d009e1f34531848f0c860284225888507ae121a027c877001622240298893007e01543e787e11562013c448405990ee002c4448053112600fc007888f00aa1f3c3f08ab1112200dc2698a21009f0a246d2402f90ee003c4478053112601543e78a9b0fb21b9c3488a17007e002c4448037091e134c01387ff005e01c4423811100b201a42ea806b03e208045c1804f01b501ae007888f10ee00dc005888900e2211c08884d3155d01a643b8071108e0444007888f007e002c4448037005e01543e78a9b0fb21a44013855300d203cc55281bb156501a60058889007e15042a9887700a6224c02a87cf0fc22ac444887cd14c621e4391867b0c36113c6248da480b30444017848f09a6052c61181fb024a))) (q (q (ReplayFast.packedGroup 6 0x162401c8c890b6e0a7c150820503c1005e2d48016805f07bc19840178b66005a00fcb030a6e007a016c0671091005e01b8027005e005400b801100b9005e00a802d0022005a016c091005a004400a800f0052245c2da8182805b00540164037802a268400884511259005e00b88da80330064010400785ee001a019c033000d00d601a800680571dec00340258aba001a011c50d000d007e25780068033143c003400d8a2a001e0038090800b001402b4007804600342d38007003e018a003c007000a004402b400d80420044025800d000e00fc00c8037004600ac04480511235006602580690b6600dc044801900b60f74491800700560ed4012806700d2146c006803f01a204b40358603018a116c3e687d90ebe1a4405a80950ae9016e00380230c4600ac2a8803700b601dc03a405b801a00fc068841700b501de00c802b000e00dc1da8089004a019c034851b00be084c0b7819680eb006401b8069073e121422585b300d702241da8007001a00fc068812d04d2145a034c0070056003401f868f0045018e00386e300550066008804b000e008c308802b0aa22f7400c40238022001c0118d7e806f0044003800f0301006600380050109001e0088027012200640158007006e003c03485510a72012a003c0630042003c003406380c60bf43674063802a015c0488203005615240098089001e21ac598809a806f00dc00c405d801e01c201bc03b009d007e01584e500410066008801500d6004c0448037005602440078ddf00ea01440b3801f013e0f742fd80891bbe15443fd884d00ba0084050839f00320f0424181ed020a105c538405d8aa20224272813703220a2c14683750995007e035800f0056004c048807507ca11240448ddf00a215443fd8853109a180c3e687d90f9e1be43af8a170de21f8403180f50a4e30e40ca831706821cac00f807f0dda06fc3b181c7061201ec49a81c1028e017203ac08900db0bf44344019873e0064185406b804e00ac646892f0aa2131402b405197ae1f3c50a85510529011e0238012806f003c028803710910146035800f0056024402885651bbe0224025406b9afe00ac02880910aa22ec40174051801e015c013805100d300540b84051801e0144003c0070095014600780570122012c015808900ee014202bc03b125901460a581fb00a21e5c3f583a080a3285c0c782ca808702b424440198032120a01cc4d90b122a0c5cb838a805702740364023802a008a00cc0190af201e2014c3d500070224001401980d2025c03e8083073e02841b88537082e009c00c802b13621e9c4d480810022248c31787e50f2200a405988a7066a00ba014c0a100ea02b4028802907c900ae00c8083073e028405285d70056088c10a8057015a02ba015c02b005e01e4270808e805700bc041839f0142175c03c83710a6e105c01c802b07ee00a4021402b804e0e7c050806b016602b4057809307820fa4087807109a600aa035c06b005622ca052c011099e023e03c84170052283c009401981060e7c05083710aba14340ec82df003202942eb82dd06560cbc23f83f7011e02bc02b804c810700bc041855d06e201f438980270f9201e429b841709be00aa041c0830052266c0538079082e025c50789a8814f029c03c408380f2020c053c637005d020e03c80290106025c4b182d112c1020e01480a100f218143e7808305ce02f2041c537082e0cb405e4079802200a400689a1001e001a02dc1810112016a034c3710a66009c03480830b8201f42e98019014a0b7425840698a660dc400786b300a5001e00685a7000e0224496405b97be24ba02bc0a9014e01e2029c07d009b03843de404386560c041994041811200540014025807624b448b881309da052c30287cd0f9e1d7c54d8b4b00d200944958027125e337c2a88bdf1b76018c385841d12361a843aa813d0e5201044914025829613b430287d90dce010c3ea87510f9e2d2c54d87cd14c615245a881ff04a6015c33386d1004a0e5c59c874d18ba02ec33f404b802a004a01dc03b1a1901260248cc9168500ee2d482fd007617b4025892280770134066805b05fa00ec44d85ef0a3a236c32f892f026a060a01dc05b09ba0334006805305fa162402683f504aa17bc46d815f127e249c28887db043a1b7c3db818d007612bc2dd8332809b0bf448d8255019a016c2f788db009a249c2a486bf0f1a1d7c34280e6809b02dc006836f009a2fbc058404d819a016c32f892f0a9a013458140b791360334006805300b6009c48d84db1a8e24ba05ac303061a1eec491404d8fbe298c02d804d0ca618445f68c4301f609543f586910bda17bc49188db018a025614f8094809b013428886c8809b095406687eb0dce1a443ef86f900b6245c409891b06de136c44d804d0bde236a059c01b03c502c631a846e815f19241af40ad88d20d7a054c2b506bd029e159835e8147168c1af40978be60d7a04acc3301ad017602e81a8811b00341c6407f81de0c62031c42502b5015e27481b680a30fdc02b40458c2218fa01ac50f1a3d00b66578012804713f40014017802e000a009c0031241002e232835e800f00d443440038282025c47380511342000c03f8095120a004c4528283000e24e441181cb1bb2002c26780448007000c1af80bd0cae19344d1800b801601444d0807f0046) (ReplayFast.packedGroup 4 0x180c3e78015155a004a004c011002e00ec496800909b2009c49786010f9e1f840558c8e8013005c0088005007624b400a801310a2323c40989170012226c01e844911b5002600880171256001400d80150026214401d892d003200d4003805916821f343af8449012e236c3428054800f0044004800700a50026008800501420e7c00485d90066175c012804d0146002c037805f0119002605080088037004401d8bef009d0026109801b00be010a002c0110302010400880090042007c0c080150026015c0088017000a13642ff87d50ea21f3c3f087cd14c61d7c40985890c2200fc01c801d008a0ca41bf804b040a116c1518685006d007e00880150052011a004c011002e005401489170026001402d802d102606040288d7f06221f3c3f0805d007a1f5c39c87d90dce1a443e684e10c22007c02c803102ba05645a180490fba00bc38e8b3d010e22d418284bf0b8e0264004401f802e004400a8029000a016c0168d7f06221f3c3f08023003d0176008804680b7004400286030f9e1f8400885a700320054014801f1afd0146008801500a2015e013807080a3004400a80290116001200ec0170a9a184401c837d003a2f6c0f9820501f610143438a688097005c0e681cf080100fe00b84d90c2215345ec4037802e153426c861102da)) (q (ReplayFast.packedGroup 2 0x212404887d9142e2ed40828019150203bc009806110a6065440c83410f661c4433d86c700161fec002800d022e0f6c032800105510066123861702e5001e048800b0012005400187fb001a219c00c80070055003600b86030faa1d443ec8a1709b2080c2a68073058603bc1df4007801a00d4003400b8022) (ReplayFast.packedGroup 1 0x1e00140048001002a000c0364001802a00240018ddf0022005c00a80090c061f3c3f08003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  intro h14 h28 h44 h58 h59 h64 h74 h90 h94 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u90 (R u74 Z1320 74) 90) 94)
  have u92 := (R u94 (R u90 (R u74 Z1326 74) 90) 94)
  have u82 := (R u94 (R u90 (R u74 Z1331 74) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3898 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1196,Z2273,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z3970 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1553,Z2463,Z3322⟩,⟨⟨(R u71 Z748 71),Z4054,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1763,Z2678,Z3578⟩,⟨⟨Z980,Z4121,Z980,Z980⟩,(R u101 (R u71 Z1999 71) 101),Z2806,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3920,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1227,Z2341,(R u57 Z3124 57)⟩,⟨⟨(R u74 Z467 74),Z3987,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1572,Z2560,Z3385⟩,⟨⟨Z794,Z4070,Z794,Z794⟩,(R Z1840 u44 44),Z2700,Z3620⟩,⟨⟨Z1028,Z4137,Z1028,Z1028⟩,Z2055,Z2839,Z3791⟩⟩,⟨⟨⟨Z157,Z3936,Z157,Z157⟩,(R (R Z1365 u28 28) u59 59),Z2371,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z499,Z4005,Z499,Z499⟩,(R (R Z1627 u28 28) u30 30),Z2613,Z3443⟩,⟨⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z4089,(R (R (R Z859 u82 82) u89 89) u113 113),(R (R (R Z859 u82 82) u89 89) u113 113)⟩,(R u37 (R Z1888 u5 5) 37),Z2760,Z3665⟩,⟨⟨(R Z1100 u30 30),Z4153,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R (R (R Z2143 u10 10) u44 44) u58 58),Z2886,Z3832⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3953,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u94 (R u90 Z1532 90) 94),Z2408,Z3303⟩,⟨⟨(R Z597 u92 92),Z4038,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1712,Z2656,Z3509⟩,⟨⟨Z932,Z4105,Z932,Z932⟩,(R u37 Z1913 37),Z2783,Z3718⟩,⟨(R u71 Z1161 71),Z2256,(R u57 Z2926 57),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1200,(R u37 Z2284 37),(R u123 Z3083 123)⟩,⟨⟨(R u7 Z344 7),(R Z3974 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1557,Z2485,Z3331⟩,⟨⟨Z765,Z4058,Z765,Z765⟩,Z1788,Z2682,Z3593⟩,⟨⟨(R Z992 u28 28),Z4125,(R Z992 u28 28),(R Z992 u28 28)⟩,Z2023,Z2811,Z3767⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3924,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u57 Z1248 57),(R Z2353 u14 14),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z3992,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1579,(R Z2566 u58 58),Z3397⟩,⟨⟨Z800,Z4074,Z800,Z800⟩,Z1859,(R u37 Z2712 37),Z3644⟩,⟨⟨(R Z1046 u5 5),Z4141,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u57 Z2070 57),Z2860,Z3810⟩⟩,⟨⟨⟨Z161,Z3940,Z161,Z161⟩,(R Z1468 u30 30),Z2381,(R Z3261 u125 125)⟩,⟨⟨Z512,Z4009,Z512,Z512⟩,(R (R Z1631 u28 28) u64 64),(R Z2619 u59 59),Z3470⟩,⟨⟨Z876,Z4093,Z876,Z876⟩,(R u101 Z1892 101),Z2766,Z3689⟩,⟨⟨Z1129,Z4157,Z1129,Z1129⟩,Z2170,Z2896,Z3841⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3957,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u94 Z1536 94),Z2418,Z3307⟩,⟨⟨Z705,Z4042,Z705,Z705⟩,Z1727,Z2660,Z3519⟩,⟨⟨Z943,Z4109,Z943,Z943⟩,(R u101 Z1933 101),Z2790,Z3724⟩,⟨(R u71 Z1174 71),Z2260,(R u123 (R u121 Z3026 121) 123),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1206,(R u37 Z2291 37),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z367 71),(R Z3978 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1562,(R u57 Z2493 57),Z3339⟩,⟨⟨Z777,Z4062,Z777,Z777⟩,Z1814,Z2687,Z3611⟩,⟨⟨Z1002,Z4129,Z1002,Z1002⟩,Z2029,Z2821,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3928,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1254 57),Z2358,(R u94 Z3199 94)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3996,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1586,(R (R (R Z2591 u82 82) u113 113) u122 122),Z3427⟩,⟨⟨Z804,Z4078,Z804,Z804⟩,Z1868,Z2722,Z3652⟩,⟨⟨(R Z1073 u69 69),Z4145,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u57 Z2083 57),Z2869,Z3823⟩⟩,⟨⟨⟨Z179,Z3945,Z179,Z179⟩,(R Z1472 u30 30),Z2386,Z3295⟩,⟨⟨Z546,Z4013,Z546,Z546⟩,(R u94 Z1647 94),Z2648,Z3488⟩,⟨⟨(R Z889 u26 26),Z4097,(R Z889 u26 26),(R Z889 u26 26)⟩,(R u101 Z1899 101),Z2771,Z3704⟩,⟨⟨(R u7 Z1139 7),Z4161,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2194 u44 44) u59 59),Z2907,Z3860⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3961 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1540 94),Z2437,Z3312⟩,⟨⟨(R u7 Z714 7),Z4046,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1734,Z2664,Z3534⟩,⟨⟨Z952,Z4113,Z952,Z952⟩,(R u101 Z1939 101),Z2794,Z3746⟩,⟨Z1184,Z2264,(R u123 (R u121 Z3036 121) 123),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3914,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1221,Z2330,(R u57 Z3116 57)⟩,⟨⟨(R u1 Z401 1),Z3983,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1566,Z2511,Z3372⟩,⟨⟨(R Z782 u14 14),Z4066,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1822,Z2691,Z3616⟩,⟨⟨(R (R Z1020 u82 82) u92 92),Z4133,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,Z2034,Z2832,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3932,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1355,Z2367,Z3226⟩,⟨⟨Z493,Z4001,Z493,Z493⟩,Z1591,Z2601,Z3434⟩,⟨⟨(R u1 Z821 1),Z4085,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u37 Z1875 37),Z2754,Z3658⟩,⟨⟨Z1083,Z4149,Z1083,Z1083⟩,(R (R Z2138 u44 44) u58 58),(R Z2881 u64 64),Z3827⟩⟩,⟨⟨⟨Z187,Z3949,Z187,Z187⟩,(R u94 (R u90 Z1527 90) 94),Z2394,Z3299⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4034,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u37 (R u1 Z1677 1) 37),Z2652,Z3501⟩,⟨⟨Z921,Z4101,Z921,Z921⟩,(R u37 Z1907 37),Z2776,Z3712⟩,⟨⟨(R u7 Z1146 7),Z4165,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2251,Z2911,Z3864⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3966 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 (R u90 Z1544 90) 94),(R (R Z2458 u44 44) u64 64),Z3317⟩,⟨⟨(R u7 Z723 7),Z4050,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1752,Z2674,Z3572⟩,⟨⟨Z971,Z4117,Z971,Z971⟩,(R u37 (R u7 Z1973 7) 37),Z2798,Z3754⟩,⟨Z1191,Z2268,(R u123 (R u121 Z3040 121) 123),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3899,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1197,Z2276,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z3971 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1554,Z2482,Z3324⟩,⟨⟨(R u71 Z749 71),Z4055,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1765,Z2679,Z3579⟩,⟨⟨Z982,Z4122,Z982,Z982⟩,(R u101 (R u71 Z2000 71) 101),Z2807,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3921,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1228,Z2343,Z3158⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3989,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1574,(R Z2562 u58 58),Z3386⟩,⟨⟨Z796,Z4071,Z796,Z796⟩,(R Z1842 u44 44),(R u37 Z2703 37),Z3632⟩,⟨⟨Z1032,Z4138,Z1032,Z1032⟩,Z2057,Z2841,Z3792⟩⟩,⟨⟨⟨Z158,Z3937,Z158,Z158⟩,(R (R Z1366 u28 28) u59 59),Z2372,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z500,Z4006,Z500,Z500⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2615 u59 59),Z3446⟩,⟨⟨Z865,Z4090,Z865,Z865⟩,(R u101 Z1889 101),Z2762,Z3666⟩,⟨⟨(R Z1102 u30 30),Z4154,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u74 Z2158 74),Z2887,Z3833⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3954,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u94 (R u90 Z1533 90) 94),Z2409,Z3304⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4039,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1723,Z2657,Z3510⟩,⟨⟨Z935,Z4106,Z935,Z935⟩,(R u37 Z1914 37),Z2784,Z3719⟩,⟨(R u71 Z1163 71),Z2257,(R u57 Z2927 57),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3905,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1201,(R u37 Z2285 37),(R u123 Z3084 123)⟩,⟨⟨Z360,(R Z3975 u14 14),Z360,Z360⟩,Z1558,Z2486,Z3333⟩,⟨⟨Z768,Z4059,Z768,Z768⟩,Z1791,Z2684,Z3596⟩,⟨⟨(R Z994 u28 28),Z4126,(R Z994 u28 28),(R Z994 u28 28)⟩,Z2025,Z2813,Z3769⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3925,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1250 57),(R Z2354 u14 14),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u74 Z479 74),Z3993,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1583,(R Z2567 u58 58),Z3403⟩,⟨⟨Z801,Z4075,Z801,Z801⟩,Z1865,(R u37 Z2714 37),Z3645⟩,⟨⟨(R Z1049 u5 5),Z4142,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u57 Z2074 57),Z2862,Z3816⟩⟩,⟨⟨⟨Z162,Z3941,Z162,Z162⟩,(R Z1469 u30 30),Z2382,Z3292⟩,⟨⟨Z515,Z4010,Z515,Z515⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2620 u59 59),Z3472⟩,⟨⟨Z877,Z4094,Z877,Z877⟩,(R u101 Z1895 101),Z2767,Z3690⟩,⟨⟨(R u7 Z1132 7),Z4158,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2188,Z2900,Z3854⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3958,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u94 (R u90 Z1537 90) 94),Z2433,Z3308⟩,⟨⟨(R u7 Z707 7),Z4043,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1728,Z2661,Z3522⟩,⟨⟨Z945,Z4110,Z945,Z945⟩,(R u101 Z1934 101),Z2791,Z3742⟩,⟨(R u71 Z1175 71),Z2261,(R u123 (R u121 Z3027 121) 123),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1215,(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z368 71),(R Z3979 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1563,(R u57 Z2497 57),Z3351⟩,⟨⟨Z778,Z4063,Z778,Z778⟩,Z1817,Z2688,Z3613⟩,⟨⟨Z1006,Z4130,Z1006,Z1006⟩,Z2030,Z2824,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3929,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1341,Z2359,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3997,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1588,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3430⟩,⟨⟨Z811,Z4079,Z811,Z811⟩,Z1869,(R u101 Z2729 101),Z3653⟩,⟨⟨Z1076,Z4146,Z1076,Z1076⟩,Z2086,Z2872,Z3824⟩⟩,⟨⟨⟨Z181,Z3946,Z181,Z181⟩,Z1473,Z2388,Z3296⟩,⟨⟨Z551,Z4014,Z551,Z551⟩,(R Z1657 u92 92),Z2649,Z3489⟩,⟨⟨Z917,Z4098,Z917,Z917⟩,(R u101 Z1901 101),Z2772,Z3707⟩,⟨⟨(R u7 Z1141 7),Z4162,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2195 u44 44) u59 59),Z2908,Z3861⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z3963 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 Z1541 94),Z2439,Z3313⟩,⟨⟨(R u7 Z716 7),Z4047,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1735,Z2665,Z3545⟩,⟨⟨Z958,Z4114,Z958,Z958⟩,Z1958,Z2795,Z3749⟩,⟨Z1186,Z2265,(R u123 (R u121 Z3037 121) 123),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3915,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1223,Z2332,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z402 1),Z3984,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1568,Z2541,Z3373⟩,⟨⟨Z788,Z4067,Z788,Z788⟩,Z1825,Z2692,Z3617⟩,⟨⟨(R Z1021 u92 92),Z4134,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2035,Z2833,Z3786⟩⟩,⟨⟨⟨Z141,Z3933,Z141,Z141⟩,Z1358,Z2368,Z3231⟩,⟨⟨Z494,Z4002,Z494,Z494⟩,Z1605,Z2606,Z3436⟩,⟨⟨(R u1 Z823 1),Z4086,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1879 37),Z2755,Z3660⟩,⟨⟨Z1089,Z4150,Z1089,Z1089⟩,(R (R (R Z2140 u10 10) u44 44) u58 58),Z2882,Z3828⟩⟩,⟨⟨⟨Z188,Z3950,Z188,Z188⟩,(R u94 Z1529 94),Z2401,Z3300⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4035,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R u37 (R u1 Z1678 1) 37),Z2653,Z3505⟩,⟨⟨Z922,Z4102,Z922,Z922⟩,(R u37 Z1908 37),Z2778,Z3713⟩,⟨⟨(R u7 Z1148 7),Z4166,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2253,(R u57 Z2923 57),Z3866⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z3967 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u94 (R u90 Z1545 90) 94),(R (R Z2460 u44 44) u64 64),Z3318⟩,⟨⟨(R u7 Z725 7),Z4051,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1754,Z2675,Z3574⟩,⟨⟨Z973,Z4118,Z973,Z973⟩,(R u37 (R u7 Z1974 7) 37),Z2799,Z3756⟩,⟨Z1193,Z2269,(R u123 (R u121 Z3041 121) 123),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3900,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1198,(R u37 Z2278 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u7 Z342 7),(R Z3972 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1555,Z2483,Z3327⟩,⟨⟨Z758,Z4056,Z758,Z758⟩,Z1773,Z2680,Z3589⟩,⟨⟨Z989,Z4123,Z989,Z989⟩,Z2011,Z2808,Z3762⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3922,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1229,Z2346,Z3166⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3990,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1577,(R Z2563 u58 58),Z3388⟩,⟨⟨Z797,Z4072,Z797,Z797⟩,(R Z1843 u44 44),(R u37 Z2706 37),Z3633⟩,⟨⟨Z1034,Z4139,Z1034,Z1034⟩,Z2059,Z2858,Z3801⟩⟩,⟨⟨⟨Z159,Z3938,Z159,Z159⟩,(R (R Z1388 u89 89) u92 92),Z2378,(R u123 Z3255 123)⟩,⟨⟨Z503,Z4007,Z503,Z503⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2616 u59 59),Z3449⟩,⟨⟨Z868,Z4091,Z868,Z868⟩,(R u101 Z1890 101),Z2764,Z3668⟩,⟨⟨(R u94 Z1104 94),Z4155,(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R u74 Z2161 74),Z2889,Z3835⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3955,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u94 Z1534 94),Z2411,Z3305⟩,⟨⟨(R u94 (R u74 Z690 74) 94),Z4040,(R u94 (R u74 Z690 74) 94),(R u94 (R u74 Z690 74) 94)⟩,Z1724,Z2658,Z3512⟩,⟨⟨Z938,Z4107,Z938,Z938⟩,(R u37 Z1915 37),Z2786,Z3721⟩,⟨(R u71 Z1165 71),Z2258,(R u57 Z2928 57),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3906,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1202,(R u37 Z2287 37),(R u123 Z3086 123)⟩,⟨⟨(R u71 Z365 71),(R Z3976 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1559,Z2487,Z3335⟩,⟨⟨Z775,Z4060,Z775,Z775⟩,Z1799,Z2685,Z3608⟩,⟨⟨(R Z995 u28 28),Z4127,(R Z995 u28 28),(R Z995 u28 28)⟩,Z2026,Z2815,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3926,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1251 57),(R Z2355 u14 14),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z3994,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1584,(R (R Z2588 u113 113) u122 122),Z3424⟩,⟨⟨Z802,Z4076,Z802,Z802⟩,Z1866,(R u37 Z2716 37),Z3647⟩,⟨⟨Z1054,Z4143,Z1054,Z1054⟩,(R u57 Z2076 57),Z2863,Z3820⟩⟩,⟨⟨⟨Z163,Z3943,Z163,Z163⟩,(R Z1470 u30 30),Z2383,Z3293⟩,⟨⟨Z519,Z4011,Z519,Z519⟩,(R u94 Z1634 94),(R Z2643 u113 113),Z3475⟩,⟨⟨Z880,Z4095,Z880,Z880⟩,(R u101 Z1896 101),Z2768,Z3691⟩,⟨⟨(R u7 Z1135 7),Z4159,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2191 u44 44) u59 59),Z2904,Z3858⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3959,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u94 (R u90 Z1538 90) 94),Z2434,Z3309⟩,⟨⟨(R u7 Z710 7),Z4044,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1729,Z2662,Z3524⟩,⟨⟨Z948,Z4111,Z948,Z948⟩,(R u101 Z1936 101),Z2792,Z3743⟩,⟨Z1182,Z2262,(R u123 (R u121 Z3028 121) 123),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1217,(R (R Z2325 u105 105) u125 125),(R u57 Z3111 57)⟩,⟨⟨Z387,Z3980,Z387,Z387⟩,Z1564,(R u57 Z2499 57),Z3353⟩,⟨⟨(R Z779 u14 14),Z4064,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1818,Z2689,Z3614⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z4131,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,Z2031,Z2829,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3930,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1352,Z2361,Z3211⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3998,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1589,(R (R Z2593 u82 82) u122 122),Z3432⟩,⟨⟨(R u1 Z814 1),Z4080,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1870,(R (R Z2748 u113 113) u125 125),Z3654⟩,⟨⟨Z1077,Z4147,Z1077,Z1077⟩,Z2117,Z2875,Z3825⟩⟩,⟨⟨⟨Z184,Z3947,Z184,Z184⟩,(R u94 Z1475 94),Z2389,Z3297⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4015,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R u37 (R u1 Z1666 1) 37),Z2650,Z3495⟩,⟨⟨Z918,Z4099,Z918,Z918⟩,(R u101 (R Z1904 u69 69) 101),Z2773,Z3708⟩,⟨⟨(R u7 Z1143 7),Z4163,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2218 u105 105),Z2909,Z3862⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3964 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 Z1542 94),Z2450,Z3314⟩,⟨⟨(R u7 Z720 7),Z4048,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1737,Z2666,Z3548⟩,⟨⟨Z969,Z4115,Z969,Z969⟩,(R u37 (R u7 Z1962 7) 37),Z2796,Z3752⟩,⟨Z1187,Z2266,(R u123 (R u121 Z3038 121) 123),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3916,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1225,Z2335,(R u57 Z3118 57)⟩,⟨⟨(R Z410 u10 10),Z3985,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1569,Z2547,Z3382⟩,⟨⟨Z790,Z4068,Z790,Z790⟩,Z1831,Z2693,Z3618⟩,⟨⟨(R (R Z1022 u82 82) u92 92),Z4135,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,Z2051,Z2834,Z3787⟩⟩,⟨⟨⟨Z155,Z3934,Z155,Z155⟩,(R (R Z1363 u28 28) u59 59),Z2369,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z496,Z4003,Z496,Z496⟩,Z1606,Z2607,Z3437⟩,⟨⟨(R u1 Z825 1),Z4087,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u37 Z1880 37),Z2757,Z3661⟩,⟨⟨(R Z1097 u30 30),Z4151,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R (R (R Z2141 u10 10) u44 44) u58 58),(R Z2884 u64 64),Z3829⟩⟩,⟨⟨⟨Z189,Z3951,Z189,Z189⟩,(R u94 Z1530 94),Z2404,Z3301⟩,⟨⟨(R u74 Z574 74),Z4036,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u101 (R u65 Z1692 65) 101),Z2654,Z3506⟩,⟨⟨Z924,Z4103,Z924,Z924⟩,(R u37 Z1910 37),Z2780,Z3715⟩,⟨⟨(R u7 Z1149 7),Z4167,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2254,(R u57 Z2924 57),Z3868⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z3968 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u94 Z1546 94),(R (R Z2461 u44 44) u64 64),Z3319⟩,⟨⟨(R u71 Z739 71),Z4052,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1760,Z2676,Z3575⟩,⟨⟨Z976,Z4119,Z976,Z976⟩,(R u101 (R u71 Z1988 71) 101),Z2803,Z3757⟩,⟨Z1194,Z2270,Z3052,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3901,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1199,(R u37 Z2281 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z3973 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1556,Z2484,Z3328⟩,⟨⟨Z764,Z4057,Z764,Z764⟩,Z1787,Z2681,Z3591⟩,⟨⟨(R Z991 u28 28),Z4124,(R Z991 u28 28),(R Z991 u28 28)⟩,Z2022,Z2810,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1232,(R Z2351 u14 14),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3991,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1578,(R Z2565 u58 58),Z3390⟩,⟨⟨Z799,Z4073,Z799,Z799⟩,(R Z1844 u44 44),(R u37 Z2710 37),Z3635⟩,⟨⟨Z1041,Z4140,Z1041,Z1041⟩,(R u57 Z2067 57),Z2859,Z3805⟩⟩,⟨⟨⟨Z160,(R Z3939 u14 14),Z160,Z160⟩,Z1447,Z2380,Z3257⟩,⟨⟨Z509,Z4008,Z509,Z509⟩,(R (R Z1630 u30 30) u64 64),(R Z2618 u59 59),Z3469⟩,⟨⟨Z871,Z4092,Z871,Z871⟩,(R u101 Z1891 101),Z2765,Z3670⟩,⟨⟨(R u94 Z1117 94),Z4156,(R u94 Z1117 94),(R u94 Z1117 94)⟩,(R (R Z2164 u105 105) u122 122),Z2892,Z3837⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3956,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u94 Z1535 94),Z2414,Z3306⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z4041,(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,Z1726,Z2659,Z3515⟩,⟨⟨Z940,Z4108,Z940,Z940⟩,(R u101 Z1932 101),Z2788,Z3722⟩,⟨(R u71 Z1169 71),Z2259,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3907,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1205,(R u37 Z2290 37),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u71 Z366 71),(R Z3977 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1560,(R u57 Z2490 57),Z3337⟩,⟨⟨Z776,Z4061,Z776,Z776⟩,Z1813,Z2686,Z3610⟩,⟨⟨(R Z996 u28 28),Z4128,(R Z996 u28 28),(R Z996 u28 28)⟩,Z2028,Z2817,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1253 57),Z2356,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3995,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1585,(R (R (R Z2589 u82 82) u113 113) u122 122),Z3425⟩,⟨⟨Z803,Z4077,Z803,Z803⟩,Z1867,(R u37 Z2719 37),Z3651⟩,⟨⟨(R Z1070 u69 69),Z4144,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u57 Z2080 57),Z2866,Z3821⟩⟩,⟨⟨⟨Z164,Z3944,Z164,Z164⟩,(R Z1471 u30 30),Z2385,Z3294⟩,⟨⟨Z545,Z4012,Z545,Z545⟩,(R u94 Z1636 94),Z2647,Z3479⟩,⟨⟨Z883,Z4096,Z883,Z883⟩,(R u101 Z1898 101),Z2770,Z3696⟩,⟨⟨(R u7 Z1137 7),Z4160,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2193 u44 44) u59 59),Z2906,Z3859⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3960 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 (R u90 Z1539 90) 94),Z2435,Z3310⟩,⟨⟨(R u7 Z713 7),Z4045,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1732,Z2663,Z3525⟩,⟨⟨Z950,Z4112,Z950,Z950⟩,(R u101 Z1937 101),Z2793,Z3745⟩,⟨Z1183,Z2263,(R u123 (R u121 Z3029 121) 123),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1219,Z2329,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z398 1),Z3982,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1565,(R u57 Z2503 57),Z3359⟩,⟨⟨(R Z780 u14 14),Z4065,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1819,Z2690,Z3615⟩,⟨⟨(R (R Z1018 u82 82) u92 92),Z4132,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,Z2033,Z2830,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3931,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1353,Z2366,Z3225⟩,⟨⟨(R u74 Z488 74),Z4000,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1590,Z2594,Z3433⟩,⟨⟨(R u1 Z817 1),Z4082,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 Z1873 37),Z2753,Z3656⟩,⟨⟨Z1080,Z4148,Z1080,Z1080⟩,Z2122,(R Z2880 u64 64),Z3826⟩⟩,⟨⟨⟨Z186,Z3948,Z186,Z186⟩,(R u94 Z1476 94),Z2392,Z3298⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4016,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,(R u37 (R u1 Z1672 1) 37),Z2651,Z3500⟩,⟨⟨Z919,Z4100,Z919,Z919⟩,(R u37 Z1906 37),Z2774,Z3710⟩,⟨⟨(R u7 Z1145 7),Z4164,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2250,Z2910,Z3863⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z3965 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 (R u90 Z1543 90) 94),(R (R Z2456 u44 44) u64 64),Z3315⟩,⟨⟨(R u7 Z722 7),Z4049,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1750,Z2667,Z3550⟩,⟨⟨Z970,Z4116,Z970,Z970⟩,(R u37 (R u7 Z1971 7) 37),Z2797,Z3753⟩,⟨Z1189,Z2267,(R u123 (R u121 Z3039 121) 123),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3918,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1226,Z2340,(R u57 Z3123 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3986,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1571,Z2551,Z3384⟩,⟨⟨Z791,Z4069,Z791,Z791⟩,(R Z1839 u44 44),Z2695,Z3619⟩,⟨⟨Z1025,Z4136,Z1025,Z1025⟩,Z2054,Z2837,Z3789⟩⟩,⟨⟨⟨Z156,Z3935,Z156,Z156⟩,(R (R Z1364 u28 28) u59 59),Z2370,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z497,Z4004,Z497,Z497⟩,Z1614,Z2610,Z3439⟩,⟨⟨Z833,Z4088,Z833,Z833⟩,(R u37 Z1885 37),Z2758,Z3663⟩,⟨⟨(R Z1098 u30 30),Z4152,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R (R Z2142 u10 10) u58 58),(R Z2885 u64 64),Z3830⟩⟩,⟨⟨⟨Z190,Z3952,Z190,Z190⟩,(R u94 (R u90 Z1531 90) 94),Z2406,Z3302⟩,⟨⟨Z590,Z4037,Z590,Z590⟩,(R u101 (R u65 Z1698 65) 101),Z2655,Z3508⟩,⟨⟨Z926,Z4104,Z926,Z926⟩,(R u37 Z1911 37),Z2781,Z3716⟩,⟨(R u71 Z1158 71),Z2255,(R u57 Z2925 57),Z3873⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z3969 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 Z1550 94),Z2462,Z3321⟩,⟨⟨(R u71 Z740 71),Z4053,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1761,Z2677,Z3577⟩,⟨⟨Z977,Z4120,Z977,Z977⟩,(R u101 (R u71 Z1997 71) 101),Z2804,Z3758⟩,⟨Z1195,Z2271,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3897 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
