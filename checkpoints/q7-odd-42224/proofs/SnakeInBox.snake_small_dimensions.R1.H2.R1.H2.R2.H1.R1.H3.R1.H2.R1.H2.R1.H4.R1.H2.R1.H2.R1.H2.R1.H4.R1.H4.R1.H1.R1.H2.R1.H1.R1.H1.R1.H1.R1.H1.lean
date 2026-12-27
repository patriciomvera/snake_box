import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2446896 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3490073) (lf 141839281831940) (lf 141839281831940)) (lf 55528894341157) (lf 12819325103) (lf 108203214782563847118798918)) (node (node (lf 14026940557) (lf 3244369) (lf 14026940557) (lf 14026940557)) (lf 58827026571307) (lf 62128917192781) (lf 130307497500845)) (node (node (lf 819742003801809042) (lf 3539325) (lf 819742003801809042) (lf 819742003801809042)) (lf 11879702701) (lf 15101272279) (lf 1859795)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (lf 105015642841255) (lf 12913288357932669026334) (lf 139105000063164))) (node (node (node (lf 10000375941) (lf 3506473) (lf 10000375941) (lf 10000375941)) (lf 125905692565637) (lf 12819341489) (lf 57731273498665)) (node (node (lf 15944596496403) (lf 3277151) (lf 15944596496403) (lf 15944596496403)) (lf 26941055131685) (lf 14698586323) (lf 140203773485287)) (node (node (lf 88520954912905) (lf 125354526933016) (lf 88520954912905) (lf 88520954912905)) (lf 3691421747) (lf 14967070875) (lf 7986667575)) (node (node (lf 14966579351) (lf 1867876) (lf 14966579351) (lf 14966579351)) (lf 7010609527555859234970) (lf 53332555735073) (lf 140204578693311))) (node (node (node (lf 92368641532036) (lf 3506485) (lf 92368641532036) (lf 92368641532036)) (lf 10847144912193109418018) (lf 116561924366468) (lf 16846282987)) (node (node (lf 99516071190675) (lf 3457383) (lf 99516071190675) (lf 99516071190675)) (lf 8707709976289488437388) (lf 102762974726248130400518164) (lf 132507192107217)) (node (node (lf 102814874558611) (lf 138548935098396) (lf 102814874558611) (lf 102814874558611)) (lf 12550824099) (lf 68725718556701) (lf 1900760)) (node (node (lf 10805813393) (lf 125359358771296) (lf 10805813393) (lf 10805813393)) (lf 12685107381) (lf 6913040483) (lf 3285391))) (node (node (node (lf 1302673) (lf 3178821) (lf 1302673) (lf 1302673)) (lf 89464347826474012186542088) (lf 6241755205) (lf 68726792429613)) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (lf 12819226795) (lf 119311441748119) (lf 974931)) (node (node (lf 88521223397517) (lf 102266124582956) (lf 88521223397517) (lf 88521223397517)) (lf 103366241173652) (lf 9298167940976811344076) (lf 17114816731)) (node (lf 15235080355) (lf 103915996946589) (lf 107598678058756990325784612) (lf 3195149)))) (node (node (node (node (lf 10872832132) (lf 3490077) (lf 10872832132) (lf 10872832132)) (lf 99517145063587) (lf 12819292319) (lf 128108608643271)) (node (node (lf 11879587985) (lf 3391829) (lf 11879587985) (lf 11879587985)) (lf 10994520702001000833058) (lf 1513271052884082704) (lf 1957999)) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (lf 16174686383) (lf 14564368537) (lf 8389566565)) (node (node (lf 4228112407) (lf 126456051843126) (lf 4228112407) (lf 4228112407)) (lf 1107989974220161174) (lf 140202699612375) (lf 2089087))) (node (node (node (lf 13221666949) (lf 3309867) (lf 13221666949) (lf 13221666949)) (lf 8412490009117514285188) (lf 104466222547104) (lf 16175145191)) (node (node (lf 46731190509587) (lf 3440993) (lf 46731190509587) (lf 46731190509587)) (lf 59927477723173) (lf 981902380739747986) (lf 1144046262788374702)) (node (node (lf 972861642219094152) (lf 139648178307096) (lf 972861642219094152) (lf 972861642219094152)) (lf 3959873587) (lf 53332555816989) (lf 2023607)) (node (node (lf 53328528793629) (lf 2080894) (lf 53328528793629) (lf 53328528793629)) (lf 9224218816401005428890) (lf 106390194929469984315408416) (lf 1148555360443547838))) (node (node (node (lf 24740957888517) (lf 3424567) (lf 24740957888517) (lf 24740957888517)) (lf 127005338443943) (lf 21878325319) (lf 68727060930667)) (node (node (lf 117110136283283) (lf 3441003) (lf 117110136283283) (lf 117110136283283)) (lf 7449485359) (lf 121510330671253) (lf 1085498367919587536)) (node (node (lf 981886983952621714) (lf 102265856147496) (lf 981886983952621714) (lf 981886983952621714)) (lf 33538930286629) (lf 139103322218715) (lf 8389615707)) (node (node (lf 15100813457) (lf 139653010145376) (lf 15100813457) (lf 15100813457)) (lf 103916399665325) (lf 6913024035) (lf 3416479))) (node (node (node (lf 1187857) (lf 3211591) (lf 1187857) (lf 1187857)) (lf 92919941079177) (lf 100344827939109294114897932) (lf 132507057873069)) (node (node (lf 30238650343447) (lf 3473779) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 9076798002144061571270) (lf 1007667)) (node (node (lf 121506572230797) (lf 131952938975276) (lf 121506572230797) (lf 121506572230797)) (lf 1499191) (lf 9298154428528259072156) (lf 9372081034554964132026)) (node (lf 29139809902627) (lf 1564735) (lf 128108474425509) (lf 3244303)))) (node (node (node (node (lf 1409392645) (lf 3359011) (lf 1409392645) (lf 1409392645)) (lf 99517413531813) (lf 105015911309487) (lf 135805324288167)) (node (node (lf 1543675923) (lf 3539285) (lf 1543675923) (lf 1543675923)) (lf 102815948431523) (lf 131955422757008) (lf 62129856897071)) (node (node (lf 84628054252196339615170568) (lf 85772107743256) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16174686381) (lf 6376104027) (lf 7852564533)) (node (node (lf 10805829787) (lf 1523770) (lf 10805829787) (lf 10805829787)) (lf 31339772813337) (lf 1144036915530088606) (lf 69826438225983))) (node (node (node (lf 22541666164741) (lf 3522861) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 55531042086981) (lf 16175145129)) (node (node (lf 29138736029701) (lf 3391845) (lf 29138736029701) (lf 29138736029701)) (lf 97318390292621) (lf 51133264076869) (lf 62129856946225)) (node (node (lf 32437673631771) (lf 100066027552796) (lf 32437673631771) (lf 32437673631771)) (lf 3959840787) (lf 53332555767885) (lf 16577781975)) (node (node (lf 53328528744465) (lf 138552693194836) (lf 53328528744465) (lf 53328528744465)) (lf 68723570860085) (lf 123709890961569) (lf 70927023841377))) (node (node (node (lf 9887797121270329483268) (lf 3359035) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875364007) (lf 1794253) (lf 68726792478765)) (node (node (lf 99516071190661) (lf 3285391) (lf 99516071190661) (lf 99516071190661)) (lf 7449468967) (lf 990909030104334484) (lf 1085497268139327664)) (node (node (lf 51129505521691) (lf 123156577386536) (lf 51129505521691) (lf 51129505521691)) (lf 93089501971846011145191444) (lf 139103322218709) (lf 8523833403)) (node (node (lf 2886000675) (lf 139653278580836) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 15772475619) (lf 3490053))) (node (node (node (lf 2214731785) (lf 3162443) (lf 2214731785) (lf 2214731785)) (lf 128104447385737) (lf 14027432077) (lf 139104396091621)) (node (node (lf 47832446984211) (lf 3187075) (lf 47832446984211) (lf 47832446984211)) (lf 62125695688749) (lf 9076798002144061472918) (lf 111830139851395718072385586)) (node (node (lf 8117288054694580748428) (lf 116560312827956) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 34638307581975) (lf 69825498701915) (lf 114852675792889672658288700)) (node (lf 55528894275619) (lf 69823216705583) (lf 1062977070778040516) (lf 3358995)))) (node (node (node (node (lf 9463472261) (lf 3375401) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 140200551866527) (lf 9076870068535266164902)) (node (node (lf 14161191059) (lf 3539287) (lf 14161191059) (lf 14161191059)) (lf 1053937981860438178) (lf 5704933395) (lf 13503584176538450182190)) (node (node (lf 119307280507029) (lf 102264782405656) (lf 119307280507029) (lf 119307280507029)) (lf 132503030800529) (lf 14832853203) (lf 8523800663)) (node (node (lf 10671579287) (lf 138550948364346) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665770) (lf 53332690051105) (lf 115457138711704186097745982))) (node (node (node (lf 92918464454789) (lf 3375413) (lf 92918464454789) (lf 92918464454789)) (lf 56628540137507) (lf 1459221259950268420) (lf 7181459499)) (node (node (lf 46731190509573) (lf 3539301) (lf 46731190509573) (lf 46731190509573)) (lf 8707709976289488486564) (lf 102762089264516544363790356) (lf 111225898279995991999184944)) (node (node (lf 50029859659795) (lf 117658213859356) (lf 50029859659795) (lf 50029859659795)) (lf 12148170899) (lf 53332555702301) (lf 16510681304)) (node (node (lf 10805829785) (lf 126458199326806) (lf 10805829785) (lf 10805829785)) (lf 33538661785629) (lf 1013431976714698912) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 3277119) (lf 112711552966797) (lf 112711552966797)) (lf 1384489) (lf 1679437) (lf 68727060930637)) (node (node (lf 117108525670533) (lf 3441009) (lf 117108525670533) (lf 117108525670533)) (lf 11879702695) (lf 103367511432038939215151126) (lf 958547)) (node (node (lf 51131384602653) (lf 138549740404776) (lf 51131384602653) (lf 51131384602653)) (lf 93091568025196665124454420) (lf 139103053717709) (lf 16980599019)) (node (node (lf 11476967587) (lf 139654083887216) (lf 11476967587) (lf 11476967587)) (lf 16980091061) (lf 57731139018789) (lf 3178761))) (node (node (node (lf 5436219409) (lf 3293515) (lf 5436219409) (lf 5436219409)) (lf 1044931881915957384) (lf 15906611405) (lf 139104396091565)) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (lf 62125695672337) (lf 48934106603545) (lf 2023603)) (node (node (lf 8117414157133615890572) (lf 138550545711156) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 93696104730989123407855638) (lf 69825498701855) (lf 139105067180253)) (node (lf 29139809902597) (lf 11732412989545260630046) (lf 1062977070777794724) (lf 3277079))))) (node (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (lf 55528357404677) (lf 12819325087) (lf 108203214782563847118798886)) (node (node (lf 10805715081) (lf 3260753) (lf 10805715081) (lf 10805715081)) (lf 32438613270563) (lf 53331750395921) (lf 139104127393965)) (node (node (lf 963857191877664914) (lf 3359103) (lf 963857191877664914) (lf 963857191877664914)) (lf 132503030849709) (lf 14564384921) (lf 1859763)) (node (node (lf 2080595991) (lf 117659958689846) (lf 2080595991) (lf 2080595991)) (lf 105015642742935) (lf 140202833862875) (lf 139104999932092))) (node (node (node (lf 11074117765) (lf 3522857) (lf 11074117765) (lf 11074117765)) (lf 125906229436549) (lf 104466222547104) (lf 62129454243881)) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (lf 59926672416811) (lf 14295916691) (lf 140203773452463)) (node (node (lf 119307817394313) (lf 126454038577176) (lf 119307817394313) (lf 119307817394313)) (lf 3959857203) (lf 1810525) (lf 2089207)) (node (node (lf 14966841503) (lf 1884262) (lf 14966841503) (lf 14966841503)) (lf 9224227824150620029098) (lf 106390194929471084095537232) (lf 140203773386943))) (node (node (node (lf 92369178402948) (lf 3522869) (lf 92369178402948) (lf 92369178402948)) (lf 100616656707747) (lf 125358017388676) (lf 16040943787)) (node (node (lf 117108257235091) (lf 3506535) (lf 117108257235091) (lf 117108257235091)) (lf 1433647) (lf 121510599237829) (lf 132507192107185)) (node (node (lf 120409073885339) (lf 139648446742556) (lf 120409073885339) (lf 120409073885339)) (lf 12550824083) (lf 68725718491165) (lf 2056315)) (node (node (lf 15100813469) (lf 126458870415456) (lf 15100813469) (lf 15100813469)) (lf 12685107373) (lf 7181475939) (lf 3293443))) (node (node (node (lf 1433745) (lf 3195205) (lf 1433745) (lf 1433745)) (lf 89464347826477860678582280) (lf 7315497029) (lf 59930162339885)) (node (node (lf 17044108140563) (lf 3359091) (lf 17044108140563) (lf 17044108140563)) (lf 16040452267) (lf 122610110881991) (lf 974899)) (node (node (lf 121506840682651) (lf 1409068) (lf 121506840682651) (lf 121506840682651)) (lf 99517749035156) (lf 8265136760400524181660) (lf 17114816699)) (node (lf 8338730055520019054755) (lf 139100905971885) (lf 107598678076771388835266596) (lf 3244301)))) (node (node (node (node (lf 872488965) (lf 3522845) (lf 872488965) (lf 872488965)) (lf 99517413499043) (lf 17114325175) (lf 128108608643239)) (node (node (lf 14027071633) (lf 3424597) (lf 14027071633) (lf 14027071633)) (lf 10994736874783114616866) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 48929945329673) (lf 3473791) (lf 48929945329673) (lf 48929945329673)) (lf 11879686313) (lf 15101272217) (lf 8389566549)) (node (node (lf 6375596055) (lf 131953610063926) (lf 6375596055) (lf 6375596055)) (lf 1107986125593821334) (lf 140202699579551) (lf 70927023726655))) (node (node (node (lf 13221798021) (lf 3326251) (lf 13221798021) (lf 13221798021)) (lf 8412526040113757855876) (lf 12752126112) (lf 15638257833)) (node (node (lf 46732801122323) (lf 3490145) (lf 46732801122323) (lf 46732801122323)) (lf 90673421238059478307651620) (lf 1744981) (lf 1144045712696983726)) (node (node (lf 972865490711134344) (lf 92369446043676) (lf 972865490711134344) (lf 972865490711134344)) (lf 3691405347) (lf 68725718605909) (lf 17114783975)) (node (node (lf 18143888220177) (lf 117661971955796) (lf 18143888220177) (lf 18143888220177)) (lf 1548349) (lf 123710025212121) (lf 1148555359906676926))) (node (node (node (lf 42333143932933) (lf 3473719) (lf 42333143932933) (lf 42333143932933)) (lf 127005875314855) (lf 1753287) (lf 62129722712109)) (node (node (lf 86321931657349) (lf 3162479) (lf 86321931657349) (lf 86321931657349)) (lf 3154468903) (lf 990910679573217476) (lf 1085498367919587504)) (node (node (lf 1286173) (lf 1376296) (lf 1286173) (lf 1286173)) (lf 33538930286613) (lf 139103053766869) (lf 8389615675)) (node (node (lf 8264866511433774596240) (lf 126459138850916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665309) (lf 15504023779) (lf 3424517))) (node (node (node (lf 1140957193) (lf 3227975) (lf 1140957193) (lf 1140957193)) (lf 128104447402149) (lf 14027432133) (lf 139104127639781)) (node (node (lf 47830836387863) (lf 3539315) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651750) (lf 8191327264458147414166) (lf 811091)) (node (node (lf 121506840682645) (lf 139649520484396) (lf 121506840682645) (lf 121506840682645)) (lf 34638441930791) (lf 9298167940976408625308) (lf 2072701)) (node (lf 55528088969251) (lf 34638576148527) (lf 130307766132933) (lf 3260687)))) (node (node (node (node (lf 4630618117) (lf 3391779) (lf 4630618117) (lf 4630618117)) (lf 95119098552453) (lf 105015911309471) (lf 9076870068535266394310)) (node (node (lf 82814444134824463330082835) (lf 3359063) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 129204227498147) (lf 1728595) (lf 69826572574767)) (node (node (lf 84628054252200188107210760) (lf 92369177608216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 132503030833297) (lf 6376087579) (lf 7852433461)) (node (node (lf 10805829783) (lf 116560715481146) (lf 10805829783) (lf 10805829783)) (lf 31339772715033) (lf 1843297) (lf 115457138711704186634747998))) (node (node (node (lf 22541666230281) (lf 3359023) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 55530505150469) (lf 1080992019110461608)) (node (node (lf 46730922074117) (lf 3424613) (lf 46730922074117) (lf 46730922074117)) (lf 130303739125925) (lf 48933972254741) (lf 62129856716849)) (node (node (lf 32437539397651) (lf 102265050841116) (lf 32437539397651) (lf 32437539397651)) (lf 12282405043) (lf 68725987057749) (lf 16577781943)) (node (node (lf 10625473221738958618640) (lf 139652204838996) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064438813) (lf 123709622460577) (lf 70927023743073))) (node (node (node (lf 95117487743109) (lf 3391803) (lf 95117487743109) (lf 95117487743109)) (lf 819750800968704162) (lf 1925325) (lf 68727060930661)) (node (node (lf 117108257235077) (lf 3342703) (lf 117108257235077) (lf 117108257235077)) (lf 7449600047) (lf 990910679573102740) (lf 974965)) (node (node (lf 15944730714125) (lf 125355600674856) (lf 15944730714125) (lf 15944730714125)) (lf 93091568025198314593337380) (lf 123709890928797) (lf 8255266875)) (node (node (lf 6644129827) (lf 138553901154406) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 15504007331) (lf 3514795))) (node (node (node (lf 3288473609) (lf 3195211) (lf 3288473609) (lf 3288473609)) (lf 792726454291169416) (lf 14832738501) (lf 132507057823949)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (lf 62125695688745) (lf 9076798001593970114710) (lf 2056439)) (node (node (lf 8117414157133615939732) (lf 117659824472116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 65425170161703) (lf 53332690034719) (lf 114852675792889672121417788)) (node (lf 29140078370853) (lf 69823216705567) (lf 1062977070778040484) (lf 3490067)))) (node (node (node (node (lf 10000343173) (lf 3408169) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 140200551833775) (lf 9076870067985174806694)) (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (lf 1053944579064430763) (lf 6107619411) (lf 140203907735787)) (node (node (lf 88520954929289) (lf 1245208) (lf 88520954929289) (lf 88520954929289)) (lf 16174686353) (lf 16846135515) (lf 8523800631)) (node (node (lf 12819095707) (lf 1736788) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665754) (lf 53332690018385) (lf 115457138711701987074490430))) (node (node (node (lf 92919001325701) (lf 3391797) (lf 92919001325701) (lf 92919001325701)) (lf 56628540203047) (lf 125908377247941) (lf 109412288176133265261609002)) (node (node (lf 46732801187861) (lf 3359079) (lf 46732801187861) (lf 46732801187861)) (lf 8707655931444491223180) (lf 102762974726248130400632852) (lf 111225898279995991730552880)) (node (node (lf 10404368998033204142098) (lf 125354795368476) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550856883) (lf 68725987057693) (lf 2015464)) (node (node (lf 15100813471) (lf 131955757547606) (lf 15100813471) (lf 15100813471)) (lf 68723570810925) (lf 1013431976446263456) (lf 3195139))) (node (node (node (lf 918820095555379332) (lf 3326271) (lf 918820095555379332) (lf 918820095555379332)) (lf 57727649128487) (lf 5436448837) (lf 68727060930605)) (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (lf 12819243183) (lf 103367511405016791359471638) (lf 958515)) (node (node (lf 85837127663781805736280084) (lf 139649252048936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 93091568025198314593222676) (lf 121510330736797) (lf 16980599003)) (node (lf 12013838499) (lf 12684992669) (lf 107598678076773038304280644) (lf 3211529))) (node (node (node (lf 9731940489) (lf 3342667) (lf 9731940489) (lf 9731940489)) (lf 1044931881915941000) (lf 14832738445) (lf 132507057627309)) (node (node (lf 118209782161559) (lf 3441021) (lf 118209782161559) (lf 118209782161559)) (lf 62125695639569) (lf 53332287348761) (lf 2056419)) (node (node (lf 1302559) (lf 139650057355316) (lf 1302559) (lf 1302559)) (lf 93696104703966975552176150) (lf 69825364451415) (lf 139105067180221)) (node (lf 55528894308389) (lf 11732696719070832476190) (lf 1892455) (lf 3375385))))) (node (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 17114325179) (lf 108203214755541699262988326)) (node (node (lf 11879456905) (lf 3342673) (lf 11879456905) (lf 11879456905)) (lf 58826892337187) (lf 62128917192721) (lf 8855504637150434525356)) (node (node (lf 963870386017198226) (lf 3383707) (lf 963870386017198226) (lf 963870386017198226)) (lf 11879702697) (lf 15101272277) (lf 1728691)) (node (node (lf 4228112411) (lf 123157516910646) (lf 4228112411) (lf 4228112411)) (lf 855784546461073558) (lf 140202833862871) (lf 1139548160517701820))) (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (lf 6641602578041397330052) (lf 12752224432) (lf 62129454227497)) (node (node (lf 46730922074131) (lf 3375457) (lf 46730922074131) (lf 46730922074131)) (lf 59926403964965) (lf 14698602707) (lf 1144046262788374758)) (node (node (lf 720660063086346376) (lf 131951596797976) (lf 720660063086346376) (lf 720660063086346376)) (lf 3557187619) (lf 53332555817045) (lf 2023655)) (node (node (lf 1318945) (lf 1966192) (lf 1318945) (lf 1318945)) (lf 9224227824150620029082) (lf 106390194929471084095537184) (lf 1148555360443678942))) (node (node (node (lf 1155085) (lf 3359031) (lf 1155085) (lf 1155085)) (lf 127004935774371) (lf 1630279) (lf 1941613)) (node (node (lf 99516339626131) (lf 3539303) (lf 99516339626131) (lf 99516339626131)) (lf 3288719399) (lf 121510599237781) (lf 132507192074417)) (node (node (lf 120409073868947) (lf 98967321215016) (lf 120409073868947) (lf 120409073868947)) (lf 1482805) (lf 105180088500219139439820828) (lf 8523849851)) (node (node (lf 10805780625) (lf 131956428636256) (lf 10805780625) (lf 10805780625)) (lf 12685107357) (lf 6778806307) (lf 3326211))) (node (node (node (lf 1433759) (lf 3227973) (lf 1433759) (lf 1433759)) (lf 89464347826477860678565896) (lf 5167947789) (lf 68726792233005)) (node (node (lf 30238247673875) (lf 3391859) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 122610110881943) (lf 1007715)) (node (node (lf 86322065875085) (lf 116559775957036) (lf 86322065875085) (lf 86322065875085)) (lf 846776247694688404) (lf 9298167940976811344028) (lf 16846250171)) (node (lf 1351717) (lf 139100905906333) (lf 107598678076773038304034852) (lf 3162383)))) (node (node (node (node (lf 2483101701) (lf 3440927) (lf 2483101701) (lf 2483101701)) (lf 125905692565667) (lf 17114325167) (lf 131407277777095)) (node (node (lf 14027202705) (lf 3473749) (lf 14027202705) (lf 14027202705)) (lf 10994736881380318601250) (lf 132506252353681) (lf 69826572574827)) (node (node (lf 48930482233353) (lf 3506559) (lf 48930482233353) (lf 48930482233353)) (lf 97318390276241) (lf 1008925627905638552) (lf 8389566517)) (node (node (lf 6375858207) (lf 138550679928886) (lf 6375858207) (lf 6375858207)) (lf 1107989974220062870) (lf 1008928926708973726) (lf 69827243663423))) (node (node (node (lf 7231862348606289805445) (lf 3440941) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 12617908384) (lf 16175145189)) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (lf 90673421238059478307602444) (lf 51132995625029) (lf 1974385)) (node (node (lf 972865490711117960) (lf 94568469331996) (lf 972865490711117960) (lf 972865490711117960)) (lf 3691405331) (lf 51133398294557) (lf 17114783959)) (node (node (lf 53328528777241) (lf 125358553464916) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504365) (lf 123710025212065) (lf 1148553160883421374))) (node (node (node (lf 42334217805837) (lf 3506487) (lf 42334217805837) (lf 42334217805837)) (lf 127005338427555) (lf 1884359) (lf 68726792478821)) (node (node (lf 99516339658901) (lf 3211631) (lf 99516339658901) (lf 99516339658901)) (lf 7449468971) (lf 990910679573217428) (lf 1085498367919390896)) (node (node (lf 18143888236565) (lf 116559507521576) (lf 18143888236565) (lf 18143888236565)) (lf 31339638464533) (lf 121510733455517) (lf 8523833451)) (node (node (lf 1335331) (lf 131956697071716) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 15772459235) (lf 3449251))) (node (node (node (lf 3288473613) (lf 3260743) (lf 3288473613) (lf 3288473613)) (lf 97318121824393) (lf 14832771277) (lf 130307900350637)) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 9076798002144061571222) (lf 811059)) (node (node (lf 121506840682637) (lf 100067638165556) (lf 121506840682637) (lf 121506840682637)) (lf 34638441930775) (lf 1826911) (lf 114852675792889672658419804)) (node (lf 29140078338083) (lf 34638576148511) (lf 130307766132901) (lf 3293455)))) (node (node (node (node (lf 2483200005) (lf 3211559) (lf 2483200005) (lf 2483200005)) (lf 125905692598437) (lf 140200551866551) (lf 8781695141208057757862)) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (lf 129205167038635) (lf 5839167571) (lf 69826438324327)) (node (node (lf 84628054252200188107194376) (lf 94568200896536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11879653521) (lf 104576584825608357357961242) (lf 2023543)) (node (node (lf 12819112095) (lf 117660227125306) (lf 12819112095) (lf 12819112095)) (lf 31339638497305) (lf 53332690051161) (lf 115457138711704186634747966))) (node (node (node (lf 1188963496839159812) (lf 3178801) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 56628003282983) (lf 55531042021381) (lf 7449960547)) (node (node (lf 46732801155093) (lf 3457381) (lf 46732801155093) (lf 46732801155093)) (lf 97318390243469) (lf 51132995510293) (lf 62129722499121)) (node (node (lf 50029725442067) (lf 1277980) (lf 50029725442067) (lf 50029725442067)) (lf 12550840499) (lf 53332555767837) (lf 16577650871)) (node (node (lf 10625756950164884652048) (lf 123159664394326) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570860077) (lf 1013431976714764496) (lf 70926889525345))) (node (node (node (lf 95118293082253) (lf 3440955) (lf 95118293082253) (lf 95118293082253)) (lf 1035923583082487970) (lf 1925339) (lf 62129722662989)) (node (node (lf 117110136316053) (lf 3375473) (lf 117110136316053) (lf 117110136316053)) (lf 91277957943850287122169894) (lf 1761367) (lf 1007733)) (node (node (lf 51129237069845) (lf 126455112319016) (lf 51129237069845) (lf 51129237069845)) (lf 93091568025198314593337364) (lf 139103322218701) (lf 8255135803)) (node (node (lf 87650737709102135901454371) (lf 139653412798566) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685058221) (lf 15772442787) (lf 3547567))) (node (node (node (lf 5435957257) (lf 3244363) (lf 5435957257) (lf 5435957257)) (lf 1044931881915957412) (lf 15906480325) (lf 132507057823917)) (node (node (lf 10256777044239291965458) (lf 3375485) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 26941055115281) (lf 1777753) (lf 2023651)) (node (node (lf 8117414157133615939724) (lf 125356405981236) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 93694038668630720082395158) (lf 69825498701911) (lf 114852565098911132447113276)) (node (lf 24741763391493) (lf 69823216672815) (lf 1044961022799544484) (lf 3522835)))) (node (node (node (node (lf 11074084997) (lf 3424553) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 140200551833759) (lf 1908841)) (node (node (lf 7748434236364146507923) (lf 3277149) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1053944579064422562) (lf 5839151123) (lf 140203907735783)) (node (node (lf 119307817394327) (lf 116558433779736) (lf 119307817394327) (lf 119307817394327)) (lf 8855234388183685070992) (lf 14832853147) (lf 7986798679)) (node (node (lf 14966579355) (lf 1753174) (lf 14966579355) (lf 14966579355)) (lf 94905178115550791936065562) (lf 53332689952801) (lf 115457101795695841518534718))) (node (node (node (lf 92919001391241) (lf 3424565) (lf 92919001391241) (lf 92919001391241)) (lf 10846928735012546469922) (lf 125908377182341) (lf 16040960235)) (node (node (lf 46732801122309) (lf 3408231) (lf 46732801122309) (lf 46732801122309)) (lf 8707709976289488486540) (lf 102762974708232082422267924) (lf 111225898279994892218925104)) (node (node (lf 10404369013426501148690) (lf 126454307012636) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12282388643) (lf 68725718556749) (lf 2015448)) (node (node (lf 88521223381137) (lf 138552827412566) (lf 88521223381137) (lf 88521223381137)) (lf 68723570810909) (lf 1013430876934635680) (lf 3227907))) (node (node (node (lf 918828891648401540) (lf 3350935) (lf 918828891648401540) (lf 918828891648401540)) (lf 89464347826477860678582308) (lf 7315529805) (lf 62129722466349)) (node (node (lf 117110136283269) (lf 3482023) (lf 117110136283269) (lf 117110136283269)) (lf 16040468655) (lf 103367511432038939215052822) (lf 1007735)) (node (node (lf 85837127663781805736230924) (lf 98967589650476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103915996881045) (lf 139103053717661) (lf 16980598971)) (node (lf 15235063971) (lf 16980091053) (lf 107598678076773038304280612) (lf 3227913))) (node (node (node (lf 10805715085) (lf 3539277) (lf 10805715085) (lf 10805715085)) (lf 1400875) (lf 15906480269) (lf 139104127590605)) (node (node (lf 118209782145171) (lf 3473789) (lf 118209782145171) (lf 118209782145171)) (lf 11215841098488869093392) (lf 53332287332377) (lf 2056403)) (node (node (lf 2214846487) (lf 102266795671606) (lf 2214846487) (lf 2214846487)) (lf 93696104730989123407757334) (lf 69825364418591) (lf 139104127525053)) (node (lf 55528088969221) (lf 11732696719070564040734) (lf 61029808365639) (lf 3408153))))) (node (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 12819292335) (lf 108203214782563847118569510)) (node (node (lf 14026940553) (lf 3375445) (lf 14026940553) (lf 14026940553)) (lf 58827831877675) (lf 1513262256791060496) (lf 9298240007368015970476)) (node (node (lf 963870386419851410) (lf 3408255) (lf 963870386419851410) (lf 963870386419851410)) (lf 132503030849705) (lf 123709622493337) (lf 1126035161941164210)) (node (node (lf 6375596059) (lf 125356540198966) (lf 6375596059) (lf 6375596059)) (lf 1107989974220161190) (lf 140202833862815) (lf 139104060407996))) (node (node (node (lf 11074183301) (lf 3244331) (lf 11074183301) (lf 11074183301)) (lf 8412526040113757855906) (lf 12752224416) (lf 15638257893)) (node (node (lf 29139004465171) (lf 3408225) (lf 29139004465171) (lf 29139004465171)) (lf 33538393350181) (lf 14430134419) (lf 1080995317913796782)) (node (node (lf 972865490711134356) (lf 138548666662936) (lf 972865490711134356) (lf 972865490711134356)) (lf 3557187603) (lf 68725987057755) (lf 2023639)) (node (node (lf 18144022470681) (lf 2064508) (lf 18144022470681) (lf 18144022470681)) (lf 9224227824150619963546) (lf 106390194929471083827036192) (lf 1148555360443678910))) (node (node (node (lf 24740957921293) (lf 3408183) (lf 24740957921293) (lf 24740957921293)) (lf 100617059377319) (lf 21878194247) (lf 62129722712165)) (node (node (lf 117108525670547) (lf 3359083) (lf 117108525670547) (lf 117108525670547)) (lf 4228259887) (lf 119311307415701) (lf 132506789224625)) (node (node (lf 981871590655615122) (lf 100066832859176) (lf 981871590655615122) (lf 981871590655615122)) (lf 29140480991253) (lf 123709890978005) (lf 8389615723)) (node (node (lf 15100813465) (lf 138553498501216) (lf 15100813465) (lf 15100813465)) (lf 16980091067) (lf 7181492323) (lf 3350935))) (node (node (node (lf 11678236816) (lf 3342661) (lf 11678236816) (lf 11678236816)) (lf 97318121824421) (lf 7315628109) (lf 139104396091627)) (node (node (lf 47830433718291) (lf 3424627) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 119311441649815) (lf 1007699)) (node (node (lf 121506572230805) (lf 126455380754476) (lf 121506572230805) (lf 121506572230805)) (lf 103366241058964) (lf 9298167940976811278492) (lf 16846119099)) (node (lf 24741763391523) (lf 9298010295745849426076) (lf 128108474425541) (lf 3211535)))) (node (node (node (node (lf 4630585349) (lf 3178785) (lf 4630585349) (lf 4630585349)) (lf 125906229436579) (lf 17114325151) (lf 131407277777063)) (node (node (lf 7674638256168252833928) (lf 3490133) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082665643) (lf 123159329734800) (lf 69826572574823)) (node (node (lf 84628054252200188107210772) (lf 3539327) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11879686289) (lf 1794139) (lf 7852564565)) (node (node (lf 86441664369572614550798358) (lf 139650191573046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 31339772813353) (lf 1144037465621479582) (lf 69827243532351))) (node (node (node (lf 13745036271621) (lf 3457325) (lf 13745036271621) (lf 13745036271621)) (lf 30239321546787) (lf 1613893) (lf 15638241449)) (node (node (lf 46731190542357) (lf 3375461) (lf 46731190542357) (lf 46731190542357)) (lf 97318390292645) (lf 51132995624981) (lf 62129856946257)) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 68725718605853) (lf 17114783927)) (node (node (lf 53328528777233) (lf 131955623329876) (lf 53328528777233) (lf 53328528777233)) (lf 33539064504349) (lf 123710025179297) (lf 70927023841393))) (node (node (node (lf 9887797112474236461060) (lf 3522871) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875298467) (lf 181426532859980) (lf 59930565189677)) (node (node (lf 117108525703317) (lf 3244399) (lf 117108525703317) (lf 117108525703317)) (lf 4228243495) (lf 972894631594852500) (lf 1085498367650955440)) (node (node (lf 18143888236557) (lf 117659019165736) (lf 18143888236557) (lf 18143888236557)) (lf 33538661720085) (lf 139103053766813) (lf 8523833435)) (node (node (lf 2617548835) (lf 138553766936676) (lf 2617548835) (lf 2617548835)) (lf 103916399599773) (lf 15369789603) (lf 3482023))) (node (node (node (lf 5435957261) (lf 3342663) (lf 5435957261) (lf 5435957261)) (lf 128104984289447) (lf 15906513101) (lf 139104127639725)) (node (node (lf 30238650327059) (lf 3449251) (lf 30238650327059) (lf 30238650327059)) (lf 26941189365801) (lf 9076770979996205891734) (lf 679987)) (node (node (lf 6936696433977169445004) (lf 1474612) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 34638307680279) (lf 53332690034775) (lf 114852675792889672658419772)) (node (lf 55528357404707) (lf 69823216705591) (lf 128108474179749) (lf 3326223)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3227943) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517145063557) (lf 140200551866543) (lf 9076843046387410583718)) (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (lf 129205167022243) (lf 6107603027) (lf 13503521126143666995246)) (node (node (lf 88520954929301) (lf 100065759117336) (lf 88520954929301) (lf 88520954929301)) (lf 16174686377) (lf 14967087323) (lf 8523800679)) (node (node (lf 14966595743) (lf 131953878499386) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 53332690051153) (lf 115457138711704186634616894))) (node (node (node (lf 1188972292932182020) (lf 3211569) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 56628540153895) (lf 1459212463857246212) (lf 7449960491)) (node (node (lf 29139004465157) (lf 3506533) (lf 29139004465157) (lf 29139004465157)) (lf 6936768500368374268044) (lf 102762974726248130400632900) (lf 111225898279995991999184976)) (node (node (lf 50031738724379) (lf 116558702215196) (lf 50031738724379) (lf 50031738724379)) (lf 12148170915) (lf 68725987057741) (lf 16577798361)) (node (node (lf 10805829789) (lf 125358687682646) (lf 10805829789) (lf 10805829789)) (lf 68723570860061) (lf 1013431976714764448) (lf 3162371))) (node (node (node (lf 95118293049477) (lf 3522875) (lf 95118293049477) (lf 95118293049477)) (lf 1035927981531652258) (lf 15705260236) (lf 62129722662957)) (node (node (lf 99516339626117) (lf 3408241) (lf 99516339626117) (lf 99516339626117)) (lf 11879702699) (lf 103367511432038939215151174) (lf 958563)) (node (node (lf 33537319477269) (lf 131952670539816) (lf 33537319477269) (lf 33537319477269)) (lf 93091568007182266614972436) (lf 139103322218653) (lf 17114833147)) (node (node (lf 11208532131) (lf 138554572243056) (lf 11208532131) (lf 11208532131)) (lf 12685058205) (lf 1876069) (lf 3383707))) (node (node (node (lf 5436088337) (lf 3260747) (lf 5436088337) (lf 5436088337)) (lf 1044928033423917192) (lf 13758931085) (lf 139104396091597)) (node (node (lf 100615582834835) (lf 3391869) (lf 100615582834835) (lf 100615582834835)) (lf 62125695672361) (lf 53332287348821) (lf 2023635)) (node (node (lf 8117414155484147122316) (lf 126455917625396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 93696104730989123407855654) (lf 53332690001951) (lf 114852675792886373586534460)) (node (lf 55528357437477) (lf 69823216672799) (lf 1062975421309026468) (lf 3211543)))) (node (node (node (node (lf 13221568645) (lf 3457321) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 9371806279240076607646) (lf 62129454243941)) (node (node (lf 1220629) (lf 3211615) (lf 1220629) (lf 1220629)) (lf 1417261) (lf 14430150867) (lf 140203907735727)) (node (node (lf 119307280507017) (lf 117657945423896) (lf 119307280507017) (lf 119307280507017)) (lf 1466419) (lf 16846151899) (lf 7986798647)) (node (node (lf 12819095703) (lf 1835104) (lf 12819095703) (lf 12819095703)) (lf 105015911276715) (lf 53332555800657) (lf 140204578824415))) (node (node (node (lf 83572548509828) (lf 3473717) (lf 83572548509828) (lf 83572548509828)) (lf 10847144907794660253730) (lf 125358554316997) (lf 15906726059)) (node (node (lf 86321931657363) (lf 3424615) (lf 86321931657363) (lf 86321931657363)) (lf 8707709974640019669132) (lf 102762974726246480931749908) (lf 132507192107241)) (node (node (lf 102815008792731) (lf 131951865233436) (lf 102815008792731) (lf 102815008792731)) (lf 12282388627) (lf 51132995575837) (lf 16510681304)) (node (node (lf 10805813401) (lf 139652339056726) (lf 10805813401) (lf 10805813401)) (lf 68723570745373) (lf 1859683) (lf 3252619))) (node (node (node (lf 148437157003280) (lf 3547567) (lf 148437157003280) (lf 148437157003280)) (lf 89464347790445215167578120) (lf 5436448781) (lf 68726792429645)) (node (node (lf 7822122132367603810436) (lf 3506545) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11745452199) (lf 122610110882003) (lf 974947)) (node (node (lf 88521223397525) (lf 100067101294636) (lf 88521223397525) (lf 88521223397525)) (lf 103366241173668) (lf 139103053652125) (lf 17114816747)) (node (lf 11476983971) (lf 16980091037) (lf 107598382910851810972958756) (lf 3178765))) (node (node (node (lf 11879456909) (lf 3178833) (lf 11879456909) (lf 11879456909)) (lf 32438747504683) (lf 1712209) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 3506557) (lf 118209782210711) (lf 118209782210711)) (lf 97318524526761) (lf 14564384981) (lf 2056371)) (node (node (lf 4228128799) (lf 1490998) (lf 4228128799) (lf 4228128799)) (lf 93696104730988573316399126) (lf 12913153249393756520478) (lf 139105000063196)) (node (lf 29140078338053) (lf 12819325111) (lf 56631493189671) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p2446896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2411b80d1123614340d6839309e6038447b837a94df29a40a9899b0e1e268438589a70de61be439387830f020d841af866b14ca27d4060850c94d3054c4cd870f13421c2c4d38a690f021cf437c87410bda0d7a534c6f30e79211633e85f708e61e1a3ebca1510310d760ce814682a70d742b3899d02a6246c36cca0101aa1be41b045678e4e13fc39e415382120d740a984d50896159c4bf80ed0fae036c06e893500120cdc1af8a7114ca252c4d083930e12269c36c873d0e821bcc39287830f0218cc33389f88db3027c36c86d309ea1414262899f0f0606b43ab810f135229a43fd47d786ba054c1b3836113c229940ed86f90dfe1c0c38289a100121cec39e8709005614144d384d10f0227e42ae863d0cce18cc30d825300c6019417281cb084d159e1998729152a0d7c1b081d714dd0d762b380d512360d7439187250e4e1ca44d489a3133a25fc07687d7133e14143a0861d0db61b4c1ec83d50782269c4b189910e120fbc4d0862f0c5a252c4d283930cb62a1434787af06f21ae442289db920a23523ebc0ed0db21b54369857509f6136444a87cd12120f641e089a713221f5c3e4c3ef0f2d0d760a9856701ba002406d893501aa246c1ae873b0e7a13d428284ff098e267c4ce81ad0f920f644d348f7821e211448287fa8f9318741d586d50e121f5c29d89a11526173c317862d134617dc4a589a50c8a2a143b988f70f92229c46b89db0b5214e42d286b9090a15dc54bc6910d161a1e02f844f0fce23cc439456782a60f641ea83d7134e1c244d08a6506c61be43818705066e1cec39e80090c5a141421e85f709a211e434384550acd2a561c3838b033e040a548c7810f0619bc4fc48498aba1e0a3b4c7570f01054e25180c9067229f41b183ab152a258c1ec83c107ae269c49a8709134208644a587690a0a14244cf891b035a054a3b4ca910e81054e49a8991134e079425187d702a60fa43b487230e5226a41f7897e8ed3269c3eb89350a76164c38489a10daa1cec39e861d0bde17a431684f509a21c1c4d2851b0cb60bdc2b3877308a623dc3b487c9114e235c2d286b90ada1a243d647d78e1226843da87b1134a26a431689fc82a714ec38489a11526268c36d86d510921cec39e862d09ea269432d82f70ee623d447b88fd11fe1f5c3e487cf0fa62144453882f10120e6c1cc85a9055a0a0c13f848502a6282a424c6db0daa1b4c39187270e5226a44ce897f0aea08dc3cb890712121f243e6885310920e6c1bf812f01c2027254ac3e3043e269c38489a095271c94313873a915722b44554a918bde133a547c5090e7d2a362d28a8b91ee2a2647c88a6950f287446b4a8585ee2a0e1ea896295031ae43c98a7f94ea235253ec33901920d8245fc8ef117d29ee07b8388909f1f544274a7986c20d9c19c8a6494ef1c141b0835f0132299253ac905120529ce076899c94e30d7c1b080c913c129be013800894db0ccc1c44a6b86720cdc0044a698aea1f5c44984d894cf15d42d24a65841e088c0044a6392122986477884894bf136452ec90914b723bc44a4a578dae1b4c52b4a598c8a1e0252bc2370c05210e3ea884294ab127c2744a538222294641d89ff91f21ff2361c9ff0d85293e378877111c6241447a4a4d911e2102525c0c309461332524c5f5148a17ca523c5410ee1291623a844093e7102c4f94a4391c61bc2520c05f006e1f9447887d886cb036c1b24a3f90de1fbe02f87c70fdd28f602a8066947714ec2d24a3983e60d4a51bc3bb146b08041a94a3183be095a517c1c100cd28ae0dd81c900cd27ce20783171462019a361ca2b12fe1b0c4d389f30d3a268c22686890e461ea41f4840513221d2c1948a2e9467283c4a54a31807a27aa516c62d145928be38f8a0f0e76252c316823713421c242e08603117a23043e487cf11ca212c378837706fe124c1c980e109e6246c4ce8a01092a266a516c6750be528ae397840b0f5128a60fd8352944f140c4ce4a2586461dd41aa8a2393d223ea447c7d3111d28861918354943f0b0415e81d90539287647c88f69403142439e46c38e4627fc4f987a914021b0c3bec3d90f051b0e34d89f913361a744d1869f0d1227bc32286790d7e1b0c338877d12c62684387840f0816019c4bf8a1b129610b404189ea94371c7c2e081f7046e17743018a19915e285e48288ba942b24144224a138012095404a838a9423000c0038228941f18c439d4a0d81f62672505c15d02b6012409981311413000402f87bb11e61f9a500c7a913fe27cc34e89a30d361a244b7873b0d7e18b431887810efe26844a583ab0a46277c4fc871103f624d44cd80bb14020d641918321132210544bf4a01926a25bc05d87110b8220e442087d70fa622ec4478a010c061b8425d84f50e79280611b8a008f7f1f8c3dec0010f7e1ef2503c5dd140b20fc501c8dd11692806205897e93ff18744fec7230e75129625284f293f70c841aa49f98a96156422b49f791f222224fac5490aaa115a4f9c7230f4927c6000844f0f7a23b443a49ef87b21e024f6c4550ad127ae13c827b03ae095a4f4c7cd1079279e3a5876e8633123418c86ce93cb23e441d48358fca23c441a49e384220d7a4f0c209042e0022260c0c1001112e625c86d90981277e2a7855f08ad277611d86910c0514e624085390b51276e294856f0b49) (q (ReplayFast.packedGroup 6 0x146628c851709d12fc6204840700cd2fbe5db87cd06a52fb610081f312a52fae59886cc97d30c8451c4be7862a2ac2320c72f0f561ea437f8641070e092c35347ad8836107403347ab8f5a1bcc3d549ed88a627b25f2c3c5084d2f8e18a80668ad7125426d45658ad611442b24be18dc61b845e84b2186aa20f641e8b210ee113b6070856d09d92f7e321829897bb081c14882b697b70a440f14bd986460ec41ac449b893615bc26b4aa38e8a1ec43cb47b791e21edc000486591da21923eec8ed0fb922565518894969b1bf43c187810a322d325ebc6770efd2f564df8721131d2f4e18584248243020c00d8121007d2f461aa8bcf949a12ea5e6c6310e812f2e3a58b578a761dc243dc87b089d2c3636d8b0c93ff07ec312826490771c3427e80b50a6604544ff883a94ef17043108b5714ee17725e4c72513a92d963898b64978f0c841bd4bc58dee132a5e1c55d09992aee1c5838905ca2aea5e0c38504d20d8a5dfcbb316221dc25dec76504552eee1d88ad297731bcc1c34bb78e121ba43768775176b22d42ee4bb38e1614cc25d4bb18dce12ea5d7c0e901ca28225d6c1fb14430c841ab48898762288241dc83b11122eae1ab8ab58dde12ea40fcab5103d2ea63858775174f2c4425d4ba58a021cf25d1c6f3141d2e8645985da973f1dbc5ceca870d792e6e1218a94973303b43908378972f18bc2fa4b95861e0c04033483585fa20d402f4acd835a16a245acacd11692e4e282873c97230f541af48038e12194c3b747ff91de1ffa3eac7d510051f9e3f3805e971f2e242ee4b8d94a204525c5c5c10c012e265028358970f0fa42154b8581b60d825c1c19d02911f3e3e7881e85370b5c14d4b8184960e1a5bfc7571351284e37f86f3000e0254509838b05ca0e225bec46f08da1e1a5bdc09f09752076477881c96f308641af4b7781fa0e2a43ac875089d29de458881a91c7170424a871d097a29dc471888696eb1bcc39d48e3920a238a5b9c599021d2d8604d8b6096e3178437584bc96df03ec1c44b6d87d20e1a5b5c5030e792da6285873c96cf0f743c34b65816a12f208dc11b04e52276121838683eb07d41324877913a1f0622787c110ed2d8e11983eb06ed2d860cc8148900322b440047cd907a20fc3e687cf11f622d43ba86e50bb92d7e1d6832314712d7638f823706ed2bde3a587af07de1c6c57b876e96b7018c187841f085528be1ed8425085a103c5174b598bba1b943b74ad58e122b525abc621046e09725aac3a307421d9c0cc8146963b2c743c0847315fd2d4e316873a96a31c4c05a835a91272414449422b86760ffc1d24227844e00141154b4f8e1a0eec1a94b4d88f218fc22b4b4b812e2d2628e8146968f071418a842a968b0f0453c4b438fd6234442c4b418c5e086c13b4b3f832e2cf6044806696770f643b44b3981f2019a481c903120a20e259bca1511e92cd606984ce9667102c3d34b3186360c24033487181120b7403347b98f7221c42274b2f8d1e15d43cc4b2d8b821772595c8f30f752ca624286bc964f1d143b74b2586460ec41ac8b2394461dba590c8ef11f52c7e31e86a905d20b8c1d14b1d8f0e1e0c58dc6670cee2bf23cdc49509b11e663cd86dd0f312c663a88398962f1b8c3748796962b28141a94b1385ce0b7413c4b1191f6222e477888a961f1c6c1f78378961b1ba43b844139012019c09f841307492026147880896171a3c35b4b0990e6113a404c41107451f4e3e9880888331cbc1c44417882e10640334b0785220ea23e3c7c710f52b162008ac4960b15d43cb4b0383220e941d48ae1832a2b82580c2ff00cd2bfe3ac8afd8eb6115a57dc55d15f30f7c3c14af78f2e2bd653a88f495e71034207806695e309e40eb827a93b71ed429985a89177276c45d4aef87fe0e22576c24700cd2bae52684bc95d31ca439f4307860e09e2573c7130e1a26c2572ca4d06b12b8e1a1834100112b5e56b89710e1e25d2570c2e100cd2b7e397841d07112b7623a84730efd2b6e1f1835e95b3142c3a04ad78e221c4c4d6486d91a221b256ac7450cc21dba569c74b0ee12b4637a85f2959f1bcc1d24ab3855a2acc3b74acd91ba23f2565c8b910860d5a564c1c70a1604aa563c40b0e5e1e9a562c40300cd223645a88dd11192b0e1238ab99572101c560c6f907192afe284899a957b0b6c55dc19500cd2ae62038384956f0c141238278956b1f3c41f480b8faa202a559c8fd105f23744174ab1860a019a557c8d7116323e44584aad84120d7a555c33706bd2aa61ec835e954f19e43c04aa589421332551c7cd11512a861de853b02b92a7e1de85410ee92016479880495372a6c41e4a9d87b20d8254dc8ef10592a26544888895330ce40608360950b19fc3c0482591e6209253cc33506bd29de24a870f0de122ce47788b294e3071c2de4a6f8e46283a534c7290e7927d639286270e7123de317874082a7054c4cd870b134e0f645378a6902a6266c38789a115261cec22689a30c5e18b44a589a514f2266c38789a114ee13d438589a70daa1b4c47b86ff0eae1d641af89a914ca17b43478095018a03043c389351236148c4fa899f0a1a1ecc0d684f30ada16943c989df94ea229247bc09f13361c3c4d08a7709ea1c2c4d386db0da61e0c3c0866b08f217b44fa89df08ae0d7c4cf89350a2e0ccc19c833712fe) (ReplayFast.packedGroup 6 0x6d2658c7510af232c263dc6bd0d72120463d4ccd8ea20fc4665c6930f29332665c85e5086221e2663c7271749331632a887499870f746544cc188122cc265fc3610446083c0628008997b205c1204cbb8d1e1c5c3c94cb98c8e170c2ee4cb781c2043a65ac4970a4a12ea659c68d0c8e1ae2658c3f30f2d2a06311868f150132be53f86b896cb1d6433587848fcb178445c88b71086223c1ab86ef16c90e76099839c81c707cc1ca8b51107e20bc4208c5f055a0aac0268049016a0c8c141827f050e21d443d87bd0fde126409980e30fc932b64bf8cab8e521cea654c42d084e0c3c5f84c8f991e13ba653c811107d32962e086210bb9328e24487b910fd32863e28884993f280c2ee4c9d911a177264dc67d0cd6115a64cc1f70bb9325e1c3838b033e325604a8102992722c42ee4c91955e1ae2647c0ff0b1e13a2646c4fd015e14d425d4c8b8ea22c12644c5cb0c4e17ca643c75118f1321629a84b899070ccc1af4c818c26185c17386a898ff1e4c52e84d698fb0b743534c7b8d1a21e2582c719160931e638b868f0f2931de076872106520e4c41c8841142a224c4008b9906f6136c08883ed07d608dc0198c758f9621ac2244c738e3e08dc3108c7296e703b424a84fd107221044498801111e2dca639c5c10c092dce42e8b73097531c6322877e98df0f7433c878698db23bc1ab4c6b8c8a1e1a634c5710af21a1a633c03303620452632c2830b920752631c03104c1318624c80e50fd1317e17a8047055931764cf85011339316e4b48c598cee115a62bc75918ab1d6c629c67d08ad314657e8782989f126425d4c4d8e461cf2625c71b04661a4c1bb8a630f2931261ee8c3a988f1c4c05a8354988b0cdc105835e98870ce406283609883120434346378c6e00060008829051530fe314873a8faf2d743eb825c987b0fbc38d832907262c3c617837698771e0c3c387590eb630e63418456985f08cc6174c37914215fa61ac3d912dd30ce393873c986309fc5044c2f845e2eba616c84d1066136a5e4c723179130ae17b86bc98531af440ec81d11b1300639286290e712cae030831c964b1c6c1bb4b098332026c0834acf879e015415b49f38dfa133247cc3ff078624142118301172a03e447c49058616108a47cc33b070a0e24379873307460a4412a48f3852221cc22b48f1864223041aa88ef93ca211a476c325064e1ef2475c8e918320af423b84d091d311e423a84d091371d9c44d83a491cf1d8c1d148e587860c0418788ca91bb170c18948db8df22b3a468c9530ca6255a465cac500ce04fc1d048a38a3a1d9c45188c986820ea2463c70509a123061908378915b0c841bb48a38ece002444d83430751185630a86f50c31226e0a280088cd30af43348456912f10344f94413879e104a441c74b164921763908b2a8f8b21743e2485b90ba216a227c8a3089d017e451805e8003228c000487d91a2220a40bc8ed102d21ae476886a90f323cc58447bb91e61eea431c8f310c51f8647987e08fa323c43e8485f91e2232a049c85f0125208e42f88229063217c41847f591de1fd200bc8ef002d1fce47c87f28fdb23e43f6485391f2214a3f2c8ad0fc91f0e45687c2906722b444b481391ba236a408c8dd11811fc648287f08a2b241428a42d5920a0b520eac90503a91fa648287e88de323a4378480d91d61bc23fac8e70de11fce47286f08c77232431d47f1918e18ea28ac89b0a2911a643e8468889f21e422742d590660b520eac81103a91fb640981d4831f20340c740938fea024a3f4c7f101251f963f9809280bf1fb402f47d18fca017a3e5c7e900bd005e3e580168f871f4400b40018f8600023e2c7c50001282e1d98a0a97ff30045ff48e38e1e238a5adc06116b52dc63878b7088270cec2094c05861e30125f0c6d317c11f3638487cc964b1c345924a1b8c42286a595c4f916552cbe3d98b2e93bb1c7c4ee4a378e1228da5ecc70d17b130061888c0097771c345dd48898e1a2222404c33b10112c3e1948b0e94db1ca45364a3185be28c25efc2e317bd2d2e0b38b4a984f1a3c612c5c10c05308e205842a9657125407684d8874f0e9c02f47f780022cac3fb4b218a822c82610c7950d720bcc3c986b9031a0bec3f5c7eb07f11eee3dd800085270a4c15c48578736217c42b4851920a214255ec0891579290e37685dc86272414521430386260c0c0334c1f85220e8a439c765074520ae227869710e623cc46647c7889e1f1c4154c1d8e6a03fc1c44c1b8dfe1ea228dc51b0a2e1ea255acab506a9306623c847b05792e9e5d38770982f0cec3b282950745305648981fb1241058e0b18428982311b423c86cc981b1d9431e863f18221e9a5ffc3c5181a2ffa609c3bd076224ca608c6f90745303e2be857b0d0d30363b18405078a0c24598813f07420e9437c834117be1e9a407c80f00bd06ce02f81b3101f1f94478880e9817018c030841e96431c341de80bb164113c611b868f0c0d13ae27586f709e12d0e3a2877087f70bcc17d83fb0fd72d0c02f43a791a21faa1d0c3a70dfe0e82604c32116b9301e28d851d0749301603081c916b60f0c2164c038e8a1e5a600c3c317ff10142144bfd834a10a234dc69b0cd21b325fdc35717f3207c12e4bf7892a12ea576c389070e03e45764bf581f6049a41ec74510792fce0df81c70ac9))) (q (q (ReplayFast.packedGroup 6 0x13f429985a49c2b08dc70a8c7893bf1e5c4ef85a49c2b298c1be4e138dfa1ea2657ccaf0f29384648388b10bb5383e05280b30f753836195837a9c1729d46a14e098c5e1cfa703c5cb0b9e095a702c1bf019e049a701c5271c031d243b84dff8ee21dbc233852710e92ff61f48bfc9867140c6194dfd8dee28026fdc723140115be2bb856f0d0d37e63948a009487290c1a94b2d8ca607ec5964df788162cc43628b3315bf1eac37f81a115bd37d639486ff0ebe1d841c483870b1a040c3d580070c1e095431886a69837064c0cb8c1a9be732a40e081b717e237326f8c7291bdf18bc39d4b9d973a1dda6f6c6e50ed92f3e05a8bcf120223ec421888b15692f3e05a8b0d0ee2311c3738bce9bd713941c44ce98d1233a26f4c7af164d379e31281fb04b90a2614487f09bcb0c9c3dd4de3866634d26f0c6230d221aea6efc6490e8e1dba6eec6930d1a1a1a5dfc4950a662efa546ca8d0ee1376e00d802704ed376600f802b04ed375e317821504e928ee0d68a3a8c3318ac30c4dd58eda2a2c2d14b8b8c3e1c5c3478b8a984f187c6134b7387262dca6e9c3d51905306e60d83889ba3140c5344dcf99f2102c0db8dcd972a10926e5c4ef09d2068404a81009b571acc620874d0f2921364268a61106624246d54dc983e609926e3c0d100112b6e1088ada95132a242d24a5f870e0e2c1f480e114be1e626e2cc891b4f369c2f84dc38fa237063ef804e9b7f04ac0968095020d36de3a68db69b7b125426b4cc58c8e33126ddc49f099536e63478c790f321d346344db78e9e1a1a6dac0cd06c136ce06984cf003e04a26d8c74f0f2531062428c409b5f03b427d8b990dde13626d6c729141d178e37585e28d9318b42f8846b0d9132960fd8ca49b5713643738b0489bb111426e4da98dde1b846174da7805611026d2c7251b4718ac39d48bb91761aea6d0c6570d71367e1908a289b3b1d6c2a5878292c330ec4b048bb917618026cdc40d0d4d347e3738d4296171ecc5854ab19b32347c5f881b7156210926ccc1c11b2f0c542164d958eb21e026c9c4ff0e712dce05a8b7317593646447884c91e302d4478488d8bb6223425b4d8f8cde115a3f0c0b50fc136361898838898303442604d8b8192362606e80089b0f14243a04d85835a043a58ec6710f022c7437d85f09b07298c63c4d81843218bc1b186f90e7535fe6578d429afb0ccc54e4d7b8eb61df26bcc705099935de3fa88fa9aeb13f4190870b016a0e445d98a4d06a935ce39384ff14a935c617282e70f4d35be3708495093218143dd8d6d90d2111a6b3c2df1acd35ae388820506ad307e1a08c1e9ad32e64696cd2d10b9359e0ef82989acb009c06f4aef86660e1a3f2c33b15dd1f86387839503f61f9437686eb15d60d5a0c2c5fb0c6501460ad815d030a01443f087e69ac7111c6b0c86b10e91f9638781fb0fc9357e3018601046a28fc2234d5d832604026adc8111095356626584cd1aaf00a42214d558dd21e526a9cbf116730e1c1c482511671344e3278d12852f0a5c0f14d51867a0cfc0044d4f81d6039c5044a7783ee0bdc32b8a7686570cac19687ba9a9b10dc43187da92670f5c4994a7f8f2629fc35b4d4b964e352654386b88fff1ffc4544d479a6e19846a2ca0311fa1dba6a1c7190aea1e4a6a0c76f150e1ada69fc70d0ca607ec3b78a2306a534f61c98d229a2b1c2c05785411a2a291a68ec3b11a3a34ee5118bba9a730c441ea842c9a6f198464c4d3587ae0d82699c5db0dd612da698c72709e604040cf84269a5f196c17b8b9e9a230f546884d2d906621325d2c729174917a619987290c4e320c66d82230bd2037c509870699bf337c49a4d2b8e1613f42998d150ed934a619983629a4f13e45fb49db89fa12140d889da9a4b04c40d3815a952f1af435c848509022a5a691c3ef0652322c5318b989a431c2c299876d11f6222c459870b0666320c1b081e5013e17743758bb29a3f2fc42134d1d872a339a25ec88b116617942ed81e50dd60d9c04f84bc9a3713f45d94d1986520fbc5ae8a63190d0fae1f683eb0f95345e09b880e9a2b23ec44584b88d931b4436483090d55344e2e18c989a23109c216830f15e505f60be818b0b49343e19785c50fe5343619884990fe5342e16882c904b9291e3a583b7148d2d8e1948b6299df0ca40748cee9a1321d42e287bc999721e46728ccb0d0d15f643a886b0d0e15f42234b91843e2e425b8c8b113ee10d40fe8b709a0f0fbc3ca4d058d1a1e5243bc423183a2e522a2c8770a89106620584189a0714f4680c6590ed9315619c800883d717140f54b6596ca315267fc68b0c0133062168cc1084d33f667d87bd03eb00c40fa4cfb83ce08bc12e4c2f86ee30bc1bc4cf98816109a67bc4470c0933d601881fd04c933ce13281cf04c533c6120826299df0fb41bc4cc99972332432a887898b3314c62c4ced85ea0992675c0330356045262ccc59139933a6116860299cf0c8c6234ce587ee0fd43f341eb83d61772671c1af0b5131ee35e8c7b090a1f9a006c25d001a098a670c0c519bf035c0044cdd8a4a169266dc33306c1336666a887899af120429885a299ab12ec23084bc99a71eec40a415982b212ea667c497026e14b4667851499a30fa463c4ccf892e144425d480f892e14942b885148fef1fdc07a418182fe06043cb41b5901e) (ReplayFast.packedGroup 6 0x1ca43d9810909aa13ec2ba844b113a17e40cc8d430d121a3c4d1824b0c3106663868729120e243450e88ab164e28ec1d88935033226422fcc6450ca6196c4d089630c5e0c2c10a8dd704f617cc2fc8247003e00fc2e6807b05820aec1e1829c9b03109421383051c5929164a9896d072625124a9c391072a251a263c95312ea0e3c4c3401b8c5e23dc6f782191b021bd400d85f50be6131c522401b800a006c6ed802904f617d416c85cb04ad364e57a8c869aff39a448349eb8e4e364a44ec00711391b0625380fd09e50c66318838d062e1d046d28dad06321b0436586cf08de123c03189ea8d831b043688e1d00c60b9c6bf4e1d8d56114c24789eb810e27aa2d9c5b3124d1b0631e86c10d5639b40318d7f9626387413a4b338e8a1ec43c945b38722263218cc3170b6609d413c801d007e018c18c848d0d5618f436845b3862e39b42d9848d08560b9412b8005007e2bc21c6c38d14de2692515c763082a1e9a1c6cb330e461cf427a86ad12360e346bf8e1f0a0a331c3208a2b0756194c1eb83c113221d2c4cd899d17c624d270fc7230e7a35fc329870909ea1cec30e8da51346267c4bf85c10f6a0e444b78e291cd6258c4c8874b076a1dbc5de88f5120223ec47f81e503de080c50b880b116622ac4ee85db1c3e0f5c49a853b035a2a2c29c8485141602bc05088609c3f36945568e1f1d1a10b403180831c4d39ae1e084051cd518ee34582870c753a365798e6b9c3e10926fac42d084a10347164d7f8e4637bc4d04be3892a15040578ba8895312a43834b898cae08045c48e7696671ab41c6891b134e35fc1ec864192de106e1c8897e871b102c391873d0836190439d8be3071a38b4599842a8837102c0328ac308361bfc19f87a909ca040a5f1c7230e7a331c5f180651586106c6f5c33f02052f8e20586410b5e161c5f18c22871b102c1c6806300ca0c14735438d88161c8c39d8641071a2cce18a826f00ce06841c2438d88161904391873d0e7610ac60d806700fa0e3437f8deb1be90e36391840b0856306c21286411b4a1cf439d8b330d4e114c22a863d0c86163427f84e50ac629b41c4838d0efe0cec13582bb07cd34ce3ba88fb111622cc6994e63877608041ac4a2b9c3e1094515842c9aff1d5c6d287230e7a283c70f87690f0610b421284790b6206545798d991afe146c22b4d7f88f21c8c22a863d0ac61e942b3858c9a8b133c266847308852a2e0d6853b0b522a2c3b9441b848e106c1c34bbd8ca6351473e4b9b84ea007413c489d867a2e6a3bbc33d11391dce3bb86d50ee525761d883b512b9026e04d8e6283330cec1ff83c507120e1c12382431d1a0c2c18a8067119606645de8298950f194c29986b9150e1db21a6c61f0d1e35fa1a4c5330e260d241a6877716222eca357c4f70a661c2c2ba874511f622a4484876d0b461abc6a14e9787ae310c74ace9500122ab619b8aac9d2b035c5d34c8b87de322a749c7090ca6352a70dc7091c353a461e58360974f085c1b34a5f8e162e9a461c4950e3a15d4461868f045a297a747c6531cfa22dc459888f11f6393a70dc6531c3639f2746c3c51c5a108a461c68f0e32399c46188bf01c224241c483e9165d3a2e386870912e93a2621182eb1c593a1e1f78c868193133406480089d0b0b8414c4e8393020e444b84e8187fe109273fc40d0d3e1e9a73ec7090ca639da73dc71b19ca1f9c73cc5790f2d39de2e0861f0bb91ace3da87450aea39dc6a186b30d62375273bc907121a2874455876d0d6a168a5dfc70b177d39c632987451ce1309e38b8c269c17382c4434e7593ee349a523c70b148d39ce4c1839112e539c63b68d1f8e2e347a737c06715e610ac0cb87a89cdb1b4436782e70c7a1aaa735c1cb085539a650e8ad49a3f1a3c47a8a171ccd230e2ba868f1cce230c45f88331212347c26c4e678b82187c3014e6598821acc3f84e638332040a730c5950b3e29fa2cdc8fd102623d453a861f0d1e2c2c2cd87929cbf0cf4127838a9cbb010409549c9824e006c09549c78a82349a4e2c9c9138e1ebc4e2427784ea021413b4e5b817602b448e4e598a762a325abc74516ad2dde19f8b7695831c94315873e870b2b041c24e578dce1e4a72ac1911679394e17082e503c519fe33f87689557083c5554e5187660e6a491cb5d1732248a5e8c71317a1393e5d8876c9c9b102c2124e4b87c20d92724c1fb064e028c1ab4e478dd6176a722c5290ae21692684c5c31a11390e34786029c830c541828bf100ce03e41c64e3f824a027c1ac4e3d976a2b5271dc72b1c7538062978e009aa71ccc6a948618f6e218421b4e3b8d4610343d34e39825a064c0944e37858e16a42d28079031a1f2a40bc8170f9538d616482c50c0538ce05383549c6307c43de4e2f83f61792716c1c1036e019a715c17302de11ec02e407380e601d435e4d9b88161cbc2138425183621c228dc5170a36366c3d245a780ea01c42d34e299b4a0c2c688821107aa0d7c1b38425066e04842068e2784ae09ca712c1cf06a5388e24f84ff099938863a386510edd387e18a8305062e1c8c5798427167e1ea43d5875f1b4a1a9a70ec01d007d386e45a8b2694a713e40768321016a294c6234a2b881a28aa33ac233045e2822220c3110cea17c42f986d1044211ac220432b8656339270cc72716a536a61c98da89c2f)) (q (ReplayFast.packedGroup 6 0x1ca438a8575147a274c4c4897715460e3c190890f109e248a51ec7231cca1ca438a89a7123625fc4d287450b9e00e40768e148b9f1ec44e24167852200143b383cf06823b5c0b3820d0b9e394c76e843b08ae19b446482bf033628f276ec5cf041a132c2fb855b0cda115a0b3c291000a1d9c1e78d451db6132c2ad81671192115a76dc291079e0014221847508ee3b6647282bc9daf0a440028767079e23cc1d0855b00b204fc2658475172a0af2465c9a50c4a2682126c6530bc9077e0eb81df049a2b3c4654ed58a06112a769c7571da31e0423c8782964b0fbc5924ecf8e1a279450e8b0d06a93b3619a8360960f02dc4764ae394a20d423b3c3cf02861d9c5718b0696e302d425d40b381662dc2052c0a5189d3b2e17d82f318d13b263dd8ec7902a0902473c40511cd3b163478c909d872dfc3c14d1d8a663472760c7631cfd1b2e367846f0d953afe29984b89bc30c8c6f04ebd8e1219840fb8ab29d77199c3c34eb98f2e0b4c3c94eb7836200cc0894eb5885a109c18d8af29b5f27dc50e8dae9d6727dc5d54eb1862e10b2757c62d0be123263b288c89b2b365422b4ead8e961c345ec8a230ee93aae14782b690e71d9c0a183a4887f18fc439402d887e00b2754c54f0f053a9e19b8360874f0e9c3fc80f48e5707e40f487bc8c271cac30a86130df6174c5638e3b04a53a961058ca7843a00225edc3410ba6081c5ed4a55893e29546e581a11a8a000c08046058c42170438f8237175a329c3024e938a6a02ec24a84f717a1393e73287389c9300f40924db58df236d2665c71b1995230e27b88c2950f1c3c543459b8e2e166a2e5c7250b9537de3978df68d9319cc364451b8ec2146a478c39111e12cb63868b2c994b1c446524d9f8e22392220ec72f083931861c78d9e975b1c445d6487f814a318214bc5d5052d1f46299870b0f621d143b888f514ea350c27b8893092a1c642ba84d711f6222c25b88ff11562c14169879b031216942d180770f9621ac224845b0fa221fc34784889b571ecc6d54c7b8f6631ea071c3b901c5230e3d988c29b731ecc6dc4d6f8dd635ba2f4c62f0bd133f61c98cfc985f0e4c6174a878f6a2a1a2cdc7b30b3534ce3858d32897b1c3c25e4cc98e1e33225d5c71317550d363d9834c9b5f1c2c727451b88aa146a6a5c7211b5d2f3e3858bce91e31c4c4784a818e2e2a026a3c7091a8d333e3d78d4a8eab1d546674c7f8e3231fa636c39118d9398e3d78e92977b1c245de4bbf89ee2efa596c62316592dce3878b729b9f0f6c6e748cb878a232a479c34111e539261ca8e489c371ebc70d4de18e1a398a5e5c3b71795006e6f8801a98370bcc6f04a538722294a20ec41d1835367e3888d9e9a6f1c2469b4bad871e2eb2681c70b1a05345e3aa8d1698cb0cbc6324c61865a3182509c00314250a4e3368292828b1d9c0a2429786820a5a407c74f101d316e61c8c5a960701845814b778e6a2dda360c7350d8130e63378c38852708341494cff892e12643e28cfe9d47077c12a4cff90de21ec2238cfe98db0c8438980b518da0dea750cb99101b213c406449b9126126a74fc6f514912d0601d8b411d3b09ec16c82569b67142400187270e521bdc069803b1b6638e671c81069d370a541d44e998cde1e02747c7b50ee53a3607684fb1b093a160dc8b949ce30f044c84e6d916a1dd2735c061007a041c0954e658e4626a235ac6b51cc936466c88b98913711ac24846db88020ea40ec829886b715d46b4435186a21b6c1ad4145828a0d0c003800308aa226c74283a89cd30eac2164e2787fe0cec1c34e1f8e6a026a6b1c5750ae2358a70eca1d0ed9376e06c8dc5818e00225b2c78716ca1e0a686c3ff078e109a647c7590cd61e02624c5fb0c661cea45fc8bf1212321a4b2cc4912c92ade55b8247060a323c00e8274955f195c2fc8aaf16152f4e1ff875d17a5320630e873a8b97172c3098c8108a618f46e24c8f80c600fc55b4c1d97e2307403344118676091c208838697a70f1c19d822b01360e2251dc3df0abe1e1a01cc03903310d261c3870509d106664a5839512dd00e632087290f66164c3c4896f0072269c39d862f0c5629a44d089a309ea17d449a81ad033202b44cd8a3b133a15d41a488a5115e169429185f9171f31244b145f98e22080432b8e7686931ca439d862b13461a3c38b862f1342285c53a8e67165e08b41f48348833317d449a87290e7618bc4d0862b1346170434787170e2229a427a861d0b26042425580b50a1a135429a819904860d244b1822d0402195c7338a190bb917d61ef8ab086931ca439d862f134218ac4d185c10e2218741c3831f067626441218963075a080432b8b8e84870f745e941998b821c5c38887b307d20ffc4c88751190e241c48589f71162343440884b9196a2e2c21a844710d21eec0f88cc88073369408487890b2606644ce8a3b133602d427e870d04b21ca41b4844d13460d244d0862f0072196c2fc896304860c2c6eb40398d1e1c5c29984fd0e8a1ecc695876d085e23d447d8a7511162ccc63c84bb0ada0fa424986c109e61ddc07f8009043617d43818387048e019c18a803904f50d2634785330e1a1d143d9861f0ca639c47478a87058a073c1028349047a12646694a3b8e5227ac24f84ff0c5e18ac2268d73191e114428b86199c46355c26541998e8a) (ReplayFast.packedGroup 6 0xe1c16c8c1c8dc7366c56343d387a61b4c64f89a3134e1c7c1de83bb12fe24d46e789628dbf0e544d4838d12950f4e1d58b7116fe1e0c76886d30b261c5420983d30dbe283c4d489a30a361c7c2b18ab112fd1b7e5b88b7f0f021dac38a873b0c3a327c36f86330d7e2b1a1e9c3ab16fe1e0c76887810ed619ac4ea89a913460eb438f899112fe0cec20a83d28dbb102c56387a90c1e0e141c381a11bd51b4e36987150e762a4c314862b0c3a2dc41a286dd0dc6066470a89a9134a268477287b51a7d1b4e2c987150e762a4c314862b0c3a2dc41a286e30da6066470a89a9134a26840fd8413133602d46358ee106ad104e5b889a907561c5439e810909fe3b6c2058cf9084a107404481cb1092269c1d883bb1322258c3b1841290932dfc4244ee9933e140476f4c7198e22672773c6ad0f021e0c35f866718b6145c3d24c9f96e226a24eac9a7150a258a36fc6df0da6252c4cd897f134e26840fd80b5175a1e0441f8645193d1c764ea871d137d12962c484a4997b075c12947e3997a1f8a638c6e10dbe1b8c369899b1342269c05a8c4709f207ec3ab883f17a2280c2918c710bb93b9637186d3134207ec1a98ee1940a3b82771c5511aad3b8636f86d3134e26846c085dd12c619141ee87689dbf268c76ec71d13393b6e4bf872113393b5e4a58621134526d64aa871d129d261627f8505136a1c844c24a55893e29542774a07940e0d4a765c16f02f214740a44c07816a31aa1e9cc0708ad059e1e981669b47132c01484cc9aaf132c2668add1aad2dc638b89a30e2a368c5b8894a9d8b294468d4e898e2a1cf2725c087011a09e270ac62b129520f641e83529bc70ec469f4b718e322dc45d2c56713392dc638b89a313362dc4313871b19592dc65b88ba498d71b7c37186d303f618943298a0706ad2e9638c871b133a25fc5d2899e96e302d41ca86e30da62dc41ab81fb13412dc66f184fd0b2602d435686e10da6210441f888f1406346c6468b710a46232c70a86df0da6268449a81fb0bba0f7c6354e159c2a273a6f1c71713461c6c6f14e1f81c21f9270ac1fb072a1b8437186d3016a0d5c4d3899f1082223c68d4a4d949a0d5a6f1c97f195618a44d24d818dbe1b4c6c04d838c4a17726c0c6570c4a3262547c62b0e4a2a3a426c5751099338e1e38780992312146714c1f877227ea52cca590d7130263e2886e97fb06fc4824be9814602c43e24bdb8a061c9c7044bcf8a662f3a478c0ed11e1196632d8cce82ef035c02b81768a8719642a18772975719d41bd4b6f8cb61dba36dc6db07492c961c38e1f07092c7e0df8422960f2c1c1a84159902e09020abc15702b12c466c188ea95a31b9c65d4acf89460022543c0d106cd2946588876c947b07cc1a849c58e6a2dba4d6c3cd06c1262611b81de92e70ca4592494581b6378a491c3d91906359466d49218aea2c145fe85a491e707ec1c7826091d70e3c60448e588161eaa464c38f17d120761e08aaa865b0cb4072837a8ecf07ec58a8ca48d4b153c22b46698cae17e430f8c908b9f0f146cc8ac51b0109164f5844a807f00fc122437d8312043a1bac70b0e1226b2181cec51ced09161ba8453079e0a44122834111ca239c15e867b0d4a0c0c14883cf048a239415b81d71d110dd60028767079e0a4447988e506072b140e0842c85d716ac3d2420b8c4a1c240fe84350499077e1be86e306e9010e41f89e9140623ec5ac403f807e0a441e788e5085900fe1e780050ece0a4447281dd048a0adc1058669008600fc0ef834111ce0c0c3b581c3037e38b420082eb183e23cc344874308b2173c4d2899f15ae0adc0f282bd0c8a20744a6894512b6244c01c87b6903b2b5c15b81e5057a191440e8921125224743128533150e1db447a88fb14ea22cc65c81691d961b7c3c9481d95ae25bc1ca899b0f6f02d429984fd0eda240447d884311162eaa2e7c5cf0f6e27623ecca51021d1ede3b587b51389175640e86b889db1c644b94303800a1d9c1818c39134d105e3948e26861b1bb436f837686070f3c14882451db10b762768796857f0b743544293806a1edc3ec4245800a1d9c1e78059052623ca0eec24517b506f61868b0082d30af415b864503ca17720b3c75d1091057e1c78916808708340b482be807f077401f8341052200143b383cf0086033c28481670e021bf41d183a90526057c18188c9057a0adc0b481d71bf22c242ea8417037a049a2eac5090baa18cc39f48c983362af416d8067010a04b2181c29305220f3c4728bdc82bf0d0414883cf07460ea40cd8293000a1d9c181866880870f3c0028767008623cc60f829107421bf409f8b9511d6057c211404385222394021446f8e8a2c120eec49f09fe059a0b4c66d131105961908b9880870a4c01f8341052200143b383cf02ca05a402182bd056e19a42f681d703ba18cc4648457158a11bc0318e2d011d17563838b1f0ba923263b2863d0e0e175630d849f08950a4e02a8ac482d30a440028767079e0d041038bdd159e016422b85d51192394c0cd806682cb1cec01fc341147a0a440028767079e1bdc379816707460ea428285090e6e0fa442488e505263b6c01f89230cd205a40b284d08cd30af433d866892471c9c491894a807f00145788bdd00f600fa51ec20b1c950a4e106829315a226263408456924726744cf87251cca)))) (q (q (q (ReplayFast.packedGroup 6 0x88c1b1438b83ae0e2a1bbca75142a1a4c11983769c8f10c432a8e4699ff0a440a34cdd892a33fa663c2f719b92d063d88cc696731d5c77347338e662ce2035c71b00d5086e10d8b408c77192c31d4ead8e3e3ab25fbc4f717ed36f627b8dbc8f5b1cbc3d644138e66104a1e4c3350791307639a8c1c99ff1b8467f42dd805a0b72750c7211d4134fe3978d3e8f6f1c4c3db43038c3e0c0a66ec62119b9331e1de8cc690931cbc4244b598e122d62625c3f518952bae3878aea94c71c5c76d40bd8e1e02f2035c3ef14c5002e035800a94bf0ef452f40438e12010a3b3c7110ecd18ee3a9863a955f187c5574ee58e1e3b92756c6211de12fde3898bf696af1ec45ab4dbd8e3236f25b5c73316d5104e19e841291e31c844784c6d805a31b2126c70904993a6e1d88eac8d5f1ebc35743e1879e3a6a0bbc3e102ed11be3d8846e9c930714724467f87ba19fa460c02d118122b601688ac8b131cb42c44f0987b22ab2671c75d19c536d61eb8db4804b11dc0124f078dd612fa193c32706a93c1607f80669c2331e42e08e109e07086464146798cf22bb2560cac113453a8e1918990988f0c846234d678eba359a6c7cd8f12c5359e5d883cd1dd51b2622986c899e70cec1c38e5f07421d947518d6699e333cc6784f0194460d4274dce9b0eca115a65fccbf06bd3a7636786d10cce1aaa723ce47097d376674e8dd89dff00f40964efd8d1e187c7314efb8cb61a3c6674cdd83ee195c1814b818e662e025d8c33519b90f261e4821f06bd297652e8b1688f7306423d8c1105c6287a005c00b1b85258619a83a290771e0c3ae89608dab1b545d846df96ee037a03ac0b509fa14cc75988a7036201d441d46038fde31a444286de8b4f0b3c30141138b4e044a77cc43109713bde315824b04e917362e685f29d6727947594eab864e3aaa233c74f0ae21e5a230c46108ce177a543ca8700112d060028b409deb2a640044ef38b820c4a5a0c62f168138be51b8a2315a92bae459888b0bc612da05ec0bd086a2bac7174eab81563bca717c0bd1ad5329e347866885ff0bfc755483d994e0d9a36bc70d1079179638686530c4a1db445a8e2e8bbf177c36b85e485bb285453a82dd118120ae3888e2e828f0e8c0a383a88d2f11d4342448398821a5c41588d309061fba76dc68f1db5313e38980ab189d051e0cd814694c71d444b98a630f2d3a6e1a181411d36115a748c0cd066a3a42779c49917a13bc611b8c249aab08dc4b943779aaa0dda777c75113213b960fe8ee480eb01d42d44b1d8c5a2c72776c0bb13f500960128442987f1c9461f49ad866a26b2604cc0908913bae2f687809dcb10d42f04ee19a8a00ac2674ea3851e3a8a76fc20106a13b6e50b8a750c061b9465d4ad195a213625e1c0cf1785281e38886e90dca281a719c18909b12c1e58383271c653b3e29d8ece9c770bd471d4ecb8b82188469b4cdd879a0d7a4ecc57119b925ae4ec85f912d53b163dd88150479055e0ab85a494bf150452f4aed8eba2bb255ac71313ca27dc55a4e898a1226aa72fc33b07460e1c16fc2df1d4538ee2d382649b9f3b2c0cd816e97ef14d405d8bf6960f1cac5834dbd8aea36f2583cb0706a5366e3998e5e9ae31f444d34d49929e1f444a645cb8c4e172a67cc0bf01960022663c7450a761c3454646dd8e1a1b7252fc0bb0e8a2c843778a5e8827001c20944ed805a13b44bd4bb587ba2a1259ac75f0ec2115a55cc2eb04a22ae221ec43d16692dae1258e40809b197402682ac9673092c72082788dc72ed43b742eb838a06e4033402d85d600b474485031dbd00b638a82eb16d6331c17583450e2a00b467c8e891db6142c2058b391c762b1c3d4860f082e0e1408c811d01f21b8c21580670b1a2e5403f85170a4205c41f34b398dfe1d8459c838700c2183c2c687aa99f327f4663402d85d6331c6fd8a93068a1c5439d873d1b4a142c76d87571c76102c56387a90c1e0e141c380f70232047c08e80f9067a330c21580670b1a089c03f8451005a0022175c2eb1235331e1758c9f1d12140c48d4c9f93521c644ce4c71825a133c00f8d44983b03ec3f245898ec216243d24c078c5a393a576c3d10f011eb63d68aec97c3266c27b899c96731eb459c4bd59a921dba5cdcbd50e361c644c14b938c56113238ec71d0e2e1c644dc4b718896186a4c9c9b10762264a558c24b173635424dac4a70e0d26161d789408d9b11fc36646df8912168a21dc43b08ad1b7602183528827093c54a438d8a661ed476242eb8e2a1cf41c68ee9071a104c17586d3998e267a209c7150e7618ac1a2819885d71c5439d862b152618a41758413129626944d089a7180e266a209c715071a0f4e5c9899e85d7042438a873b0e7a0e345b88a9313522dfc1e982eb0ed618746388e1487a71c5436e898485d7042438a8b7116fe26a439e83ab0f060f4c28682eb133a1c846cd897e87a71c545c98412871b04245b886df071a0f4c36987150e7a13d455889a7133602d42998be0871b327c08489b5071a30724dacc9f16e22dfc36987150e7a33e41ca8953136a34fe20587a909ca0e241c2833d1ae2095267ccc9f183b0f4c36987150e7a13d45588c1d1346266c38f80b517c225fc29a884918d70f7c49a4c1d8e2a1cf43698ab10b2604242864ab189fe3b7a424c40b19f2109404486e30dfe) (ReplayFast.packedGroup 6 0x105c3f283ff067623e41e182df01ee06fc5aa4ad38a662b4a5b7c7cb0d0e149465c4b59885a109c1878ac4969707cc57245eb971a1d043bf8a010bd62f1258fc75d078e1e0a1e8c29f072e0f4441d4add86460ec41a94309878a2b740e08e2d158a0c2256ec427159210b2566c3bb1c5d2b2618d8ac495370ef470843e187c205ca54ac3c71d0107fe1e283ff163d07b66ff81ed016207fa3a4c7490a4e1db2543c65b1855239e17b81f486ef0fd41bb408f803a023a3e4c7510f9121fe1da8b6e8bdf0cd44734363826621fa015c6f90dee0d8c267802b0bde351236dc7b31099054619a89ad1762100c5a581510db506ae0d5815c94f729f47528c451b120d9a52eca9914b929c619a8b7894cf1cb43d343098612109206eca7d155a002410b80dd06cd29765328aab150d274e29a8acc85330abc16b8298939710b4213840917cd27264458a669387075c2b38a9493830fcc52e49b980ae3c524bbc6ff019a34d24baca1d116207dc5ac46338c1e18ca332c1ad0cc9082619b820906c90c9e051832692cf14845c14955805a0c8c3a8831292a307cc17b835915360ab249ec53b0f6a3cb249dc40b14f509f6384827d1d9524b62168425038a2b12460c75107362c6409881331861024604889a501a6266a309c9c91cb91326314869d0c250a5e3d88d7f08dd034e2848567140237e43a086f70c5a3ccc06a80d312fd09f63308e6c81a714242b38df914021bdc3a0862d1e66030c069809f18e2399437986f90dea30046fd84c90996148c49689cb12aa00244bb893d071e2eb4190883913d2285442888fb115a230411680e11276073c2ac854b044e259c22b81e3052e0ee413e8b19132124ee4e589770e2224f44e989b90e8a0ef45648775008219846028966925b280437b85090ace30043798e650e8218b46388df91e66132426580c301a61be44d0896f125a25440e7894b1e1624d41dc8962925b3b8c2a389a712760eac1de83bb1826002467f892c92773c2c4a544c981a6110c2648add08d629c44dc8951139e26dc4ba893b13823a2c6ae4951934e25bc49a8709077a3c2c4a78d5d12a126e64dc89cb1386274c4bb893d0e223572799cd45099e000c7994d5d88de0ef44838a1d16ad31c606781bf18e118de31889a4812302444cd41cf87ba2a9a048c509179a269200ac3f1002a0fbc587897316321e5404881cf0c6d041604a8104822f045c04a8d5c930b227c1a9492f925e304c4c2492f92f20edc4974ad185ee2fea232c663055a11942ef48e98dfa1d6c3ac88e908ad1b8e38c889314ea2b4236ec7090dba281c37686e28c0f1a4411a86069e7f0bec1314d078ea2341a79ec1f304b9240e4818d429e771d2c1894e2f8f6238ba79cc3bb1c5d3a360568e8c946b1c4451a4f3789c6112a5d5c32919de2eaa533c8a914cd3cd60ca8dce968306b45a04f33803e04a2798ce650e753cbe17d82f30d0d3cb632d8bf9877e1dca440c8651101245601f89148f2f07cc190838f046e2fe45a7418787e60e6c0c387969e570c8c10083ad06a53b661728272852b0a5476c4bcf89fa2f3a2c0c3330e52160464b43f187e20e6416687949e530d644598f278dda360a78fc45108aa1a1278ec75d0f053c6627f8dba81e7136426b80f318e9388617b8f1e8693285c53a8c27171631e465d822d088a0fa42b6834896430c845904dff9c4237fa71cc33b074905263ae875b0291376600f8dd896b319845ac41299c7204a2704c1930205076e0eb81db070d062e0c588c096031e24298466d8e1a1c444e745cd8cda173252ac4ff13d638245c98a548fb31f644fd427784ee2c0413a4e3188763c6262dcbbb11db288c444453189fe301c600844d1e2107b64768355014607b2292c2051c6112d62988525096a3c7261ccc3918b6199c4b44f259bda1772791c6451b5d3be63b686e51b05383e28f8590938f02bc38589c69ab7258c3418d8e98b319145d44a6d889a13ca4f1c5311df1227e190832312f90b5613f82d48c87326c62c8667139918e631489fc8b0329b412a41d38e421c2c0e9437996ba356c63941d38e9613e424a80ed06520de46b48ea1108e214c4fb839903a60e6a289c33313c5074e28981870c72074c2c0889f1c1e3362254c32317a10b8e32182e30d4d0f8e1f18a8483c3078400384a89e43125c25d4f1f8c4a07dc12e41e783ce08c4632487d8a6a056a1bec17f06f9201e41c889310b90d76290835c8bc721f440344bf8bc612fa78ecd090bc118fe1978283163105463b2863e829b05440a684ba9b4f369c2f9495f807e257a0ffc1ff06a107b63de88ed03da2d3a780c333138932560eb8c9694cf13ec533484d81da13ec2ba884c94db1ca41998c9700ca0b9464a8a6c9c231c345ab80ad1e01352e3a28802962f187c7084a5d8ea204c42bc8b171ca121364268b9914ba352a786c3cd135a13143c1463f8c7e0ea25c6c6fd0eb21d6c7864665815a2e341a846518cca194443d4f1b840238f204dc33b01360e2278cc6730be133ce311894a8137026c6794f17845a309a6e2cdc509993c5606c81789e27009426940c99b4603226e2cda31b890f2e19a83cb17093c4627f872714a938f638486611c793c3e01580088bcf132c2f387069e1b10ec2654f0b98c23bc647788ea901b17044068b5c87c3156c2a683e09dcf0f8c5534edb81a2)) (q (ReplayFast.packedGroup 6 0x1e1c61a87590eb610ec37d8aff0cfa2e32629c6f31bdd2e362f887590eb610ec5bf875d0e861bcc37d834518a6315c2fb81e50c5a26443178627171a26941d78a01123606643d9868f015a0d4441c8a750ace3d8e6a1899c98a71d643ad89f9126a0f7c6298786971b15442828b8c9ec315d465d4edb9db633021c6c70b07193b860dd80669a5303542848f331dc234a230cc49f0c313d7e280873c9ebb15543c34f5b8d7e1622796cb7f0f01383e7ac87831c1e065c7964f598a9216b479685909eaf15443c140158e3600527a4c3b31e812eae1c98baa8c0b188430240f38e4203ca406c71f101930163298c0487e31d441f84f2b82fe06ca0c3c751030d378e3a58de28fb30e443ec43778e360dda36dc71b0db538c62288e309e370eec78d484d8e4221325ffc40517fd3a3638b8f489a970e4474646078c46181a683c71b1a0d2b763868adc8f931c6c3e44c478e223caa0b2c39102c9267e1c88c46925f1ebc6a54593872e24ba0e5c5930395158e2c985628ac3164c2b0450d8b261432247c593091d163e2c9858e8b1b164c2c645658b2615922ddc5bb133d16e62dc899e8b6f16dc4cf45b58b6a267a2dec5bd133d07260e4899e837706ec4cf45498a92267a2a3c547133d16c62d8899e838f071c4cf45af8b5e267a246c48d133d16b62d6899e8b0f161c4cf45838b06267a2c2c585133d122e245899e8aab15544cf45538aa6267a2abc557133d16ae2d5899e8a0f141c4cf45518aa2267a285c50b133d1406280899e8a0b14144cf41c38386267a7aac62b0e752da65b4899e95b32b644cf4b2387762c8a40fc81f05513d4e46c86b69cf31a3c45788b314ea236461041498292019c044817486fb0df473c4e8587863a127a5c6530c4a07ec36e435d8e1a28741ae440187862d640db8e2d172a10042124ec1976e3d2a08dc2eb048e046c56143e182820f8274cca1d13ee0efc2a08e9899fb33f413180330f952ffe7608bff06853cee12a8386970b0f5c5c2488188b610dc44084869dff0ca479d41c5838a3bfa7a8ceb5084a07145794f4f878224b265ec2d919793b5601e827a9c9307146444bc186662b0c72482eb17e22f0409245d58baa0aa25ffce2d17fd27d60df842a8b9727d476a85ca9e9b39946f749e78e1a279a54fc70d153d279e1d889e69e971f341ac4f498e8a188c32d82f70d1e1ebc6574f47872635522f7c30913210abe53c84050bde1d8c1574e138e861d2c4c883c114f210142f782af884a1e9c0ec82af17bd2946385854114a2271a6c5ce1314d929ae53583d506c231146c54a6b866e29ac6c5821d07aa0d9a7a2c7250e793d0e392873a9e5b068c21349c387b20d7c54e8027142208a44e189229db73cb472ac1b916612a561998eda84571d741e38a9507fe08ac21383051ca93d0631f88c099a70bac095423f92e62c3c11f80e519a53cf619183af06a528ae3978a2a9e5b3304212840705d53c561e3892c9df32fc42154edf87723b7a154c2f71e790a9e15482a70d713bde07c83849deb255445785f89dd30ebc1ac4ee3871e29da2f5c5090bd53a063868b3d877a2d5a4cbc3ff1d0225a621382d903262cf2479c3b112d2265a302c2370b820e3c1908713005a02d46368a210c0a2fec07680e9107220fc2238a170f9e21bc71a88f300661fba742cb591d0a24b276bc0d11de9051e0038291007e051a4b4c3bd077624fc01f8968968315d45a04a3d893e1cc4383497d85b2094a460c3b31181257e1dc8a3c926325f44af8930830315e40c085a49b0b02b46c243cd879a3c724fdc0ad077a27ea752c3d9085907b63a281ec9d3b1a7c20687aa9d331b543ba4ba98dd21bbc5d44c7d9cca1cf23cbc2f70f2d1aae3a0873d030a1c922fdc5fb0d552d562fd8b54934717ec63e42e38bf60b8a2c0c5fb0b01132626489a29bb317ec6ec4a6d8bf629b231cc6391345026e2fd809a9d1717ec74e4b819702268a736cef71345086e2fd821a9cbf17ec72f45cb8b96268a61fcc3f1345366e6cd89a29cbb17ec7744b6b96d6268a209c413134538562fd8ed695632ac44d1471d8bf61c7255ccab9134534fe2fd8d3e8e671ccc4d14b7196e2268a6d2ce1513452a3e54789a285bf17ec16f41dd83ba268a28dc5fb0a35354e6d289a28d9317ec3644c899aa6268a549cc891345284e2fd8a1293eb27d44d1425184a2268a124c2491345093e12789a28c1f183c4d146a38d46268a350c6a11345174e2e989a28497092c4d1460d8c1a268a313c6271345184630889a28e631cc44d147258e4a268a44bc5fb112d18ae31589a2946317ec51842558bf60952353c5fb0d4d095e2fd82568c37186c4d146158c2a268a30bc61713451a7634e89a28c1318244d1460b8c16268a2e8c5d1134511362fd844c8c5318a44d14a359526268a502ca35140a17e2717c3af1dd911c623884909c2317fc18941138362044a6b5c0b11ad537fe3798aa683db0eec0f64d898726074a04bc09712cd35fe0d086129abb067c3094d35878e24b42138cff862a2b121aece011bbe150c4f28cfe86871d8c3d387a91a6a2f7c1d183a106860d7269ac00706820d741d2487f8e9621fa355c2e90d5533fe583887498e30eec32d8de8802b1d4400a4c0d880a30343b44c31890a0bec35e4c0591fe22dc77c4c01911e1b525c1c3dd1d312de657f878296ab) (ReplayFast.packedGroup 6 0x26a41758991017e04ac4aa89350a16221c5fb44218e663b744ce80c112de1ca408d8027042609bc4b180f917ce36b44d285f9084222dc2fa873d111e24d45fb850a884303044b78963134e0eec39985c10236079430f85f91c3622bc4d48a17081627d42128a2b07cd0306060811a84df2b0c175812484db0c8c7744269823609a401e8bf10709046e08d88c304da04ac513811b118609b4095826f0a1509b6558811b007a09b477c426f8f5a046c4e5826f17e2108401e863704f509be461826f0e520e22461cab1048e230a558c11b139638a45f384211ded230e07c8383168e019a3d6c7ad04de1ccc3948a011be226a44cd88c31341046e61b811a8f5b09bc3d6840b168d26564dd89bf190e26521c0c5170b1909be558826f04e6046c1c0842a805300a46a84b6b875a2e22137c6f91c8209bc6554ab18df2376c1368e408e672dac7368b6b0e6600f41388ab11911030606089e08e6718ac3994e2984e6376e08d803d1df13736402813c9b87152422b4d618b2216e2642c451091616e40d185908887122c22141f581a207d248cc1c515891e3624e80f109b118d603b81b30b49168e53a85a30892350c434874d10f1168e3c683130b4618d248ac919122224546ed46358c6a35842244933878224ca61bc30505d525260b9802102e917f65d883d9129224647848ed703e901de03b85a489bb08b41b884dd0c290dbe377836f09b1168e53a88930aea1bac26b86e50bfa350a03bc0770b4530060e3842a836b272c64281bb17ce1092088c10f036a04425a6c7c1186d22861948cef07de1f246838b990afe1a343e088a0969319846e14a938496105a4dac339136907e60fc80b114411f36185862f042a0ae413a8a311525184605c84351e0e3b921cfc7cd18c1020e1e18b590eba0c2c1158243158a01f404182b704e609ec5a6839f1462182c3088706949b0f0c2b281bb03922e545628067051e30641d0851d0ad1100e1d183a908062d223dbc7b518011b5627e8533016a1c343db86e9149a1b52600c39509fa14cc05a870d03f6194c6028c010f6d318e1dd8bce83fb07f46314dc384021b725e3c02d178d33a60198f3e81bb0f6406e4bf99816072a5e0c53517f10c1e12483068183030407b8bc097ff1614581c50109d128ae5158ce9082d22063da8f4a8b6b204c50185df11021af223fc56d08fe16d22f4c6271906336c55585e90446160425380de955b2b141d148c19daa019a3c8c3c117fd1d962a4855508ad14be2aa877e802729d442883b50e8a1ebc32b81f705ee18946978d471d7a360468981eb08ca177c66786ed0dd601bc6668013030e37746e188c118ae14bc3c8851486eb0f5c6fa429986ea21fa0c8c335084a109c5f38b0303221d941d08b45155a0a62533ca670b1935365f3842a990b2fc40e489ca98af04cc09b89f098a7109421381bb17cd310e34284550ac530d60dd81c9172a2bcc212441d881610746e64b8d87aa144c7144b6d85820ae403e8ae08e6b1cd41a44b4b8376072403343e396fe0f8a58ec5010e7121163d88844944b03e41c48a13870a0cf412a499787b637ca36fc40717e2320c66d8a691c5a072401387d70dbe1432481cdf71845218e3a58a24908b0ef429d86d68d830f0c5ac842503922b122f9c417132e1f9221dc3d703863302112c1330142056a110c3d71885083e19987290e0d083643688a083eb0f641b340379a9a00da0e6c863086d06d603881b4813b1bcc6f785f3013a083c10f822318ae10ec3ab875b0eb21bcc37e86ff153a28d45a9873d089a115c1ec80091eba2a6404a850d09e6163c0d18aff032e10aa07ec3931a31027621d899b1296073462b8b6708761bec04e85f108e6369a04ec96f039a0f7458e8c5716ce17cc110820d03ca2dfc3ad87590e86189c04e89a51236115c3478c33147615544ce89350f66382c5fb409d889a1c4c3ae89910646148c3ab875b0eb21bf437f80b5072a0d5c41c8841142a223c6aa8d27001225fc22b85551426267407e86c1013a06742c741cd92de1d643ad85f308ae089462b86fb039a3c3c2f886270c5a18745bf875d1322315c2f981e50e861bcc37f8a3b12961cf40fa87130646258c49a89a512360eb405d868f1866142c1ac899d0f66240a0fac713064602d41ca83571072210441f8a1510a220043e78963126a2694154822d046207d20e6c94b12c617cc0eb81cd0e262dfc3ae899106461d643ad845718ae07943a186f30dfe0eb451d893501760d6441c8841107e28544288a751002223c3e78b6d108a246c0faca3516a61cf439d8d55134a13d430e897f05ee33ac1c381f5169521161918a3516a635544224b6d872a1cf448d8c330a162fdc4ce4b4b87d22302422cc330e7a142c4bf8935070e3a4c1f489bb0f6631e23ebc1d704a90896001800704491dee0e48bf08bef0ca41f7823707261f5a2f9c5f30eb61d6437d884508ad17ce21d899b0df61dec2f9862d0c3a17dc2178a930756314c3ae8991171a0c8c5bf86f30dfe1c4c4a589a507be0f7449a896301762d2c0f982f712360d641ca8839107e2fec42887cf045a08dc13281f512fe00cc5b68f4896970c8c39e80bb0e260eac61a83dd1696258a61ac4f5190a142a5c6c96f0dfe2aa2595c3d919052bfe0328b2a88771d6c3ac86fb08762bfc64d85f695ff2bfc2ac8b750bda))) (q (q (ReplayFast.packedGroup 6 0x109c216830b16b234445ad82cf123e159467b8911122d247e5ca83d5188a08846708f35056a0d9a488c3d5084e10b45ca8b59188a24441108ce11e6a015c004491187aa2d6468882cf16b610b41858cf7124e34e449289290f5e266c369891f092a26443a5870b12262e6c1948c450602094c29189ed12220afc4c783b71a32293c2dfc7250b7e2dc24c7c99b07aa10b41858b591a222d6c1678d39029627b42b282bf19ee263c49383931319263e1ea8b591a220b3c5ad842d0616109c67b86d317363114180825307d22644291870b131e1d2c1db8917123e24a419484950f5e2d0c52788f50b7e29d463c872516e133de2858612931f1c2c255814b0aca2c6436983d50a4602bc1c989831a4e222c47d8cf71a222d644c74cf7829615942918c35149a263e4c789910f5e0edc5a14b1987aa29a42d88ca88c77171c31d45a38aee38ca26bc57514ea224c6a1863f0f321ba437385a309ad21b62ba8a75142e1a3c2e08b2f0dc632ec31f85a703121d4443d885b07f11fe629b8d008fef0ca41f78b1884633ae403b87e681eb03d43fb87f90b9208c44368cf699d317241188e42963b1c9c58e4cc58a661c2c70e4cc39986258a2f5c5510bd51f36322865b0f9a258a658c5330e161db233ac71b07ee339433a8e0c97af1d2c1948d76975f102c03281a11427284c20c4aed8ec610143d347ad8f561eb43d349b38622258a4ccc55917ad25ee1e1896292930dc467481fd175d11fe3a288fb11b224243b686b70f26148c23f48e980c206e46bf436f8c8a195c5768962865718842ba84fb01da08dc1bd898906de22643ea88231d6e07f419548178d1e188c11b871f0cb60bdc74686b907ea0fdc46a88e1142a208c1968cfc896f13dc25b46cd8f66350a2c9c7b10e8a221c4458a7511f622a43ca876d0b521a2432286cc860b2664175840d060a1092257c71304e10b3e213842d1816067c16d806680f3194c384874b0ed6096430f8079059e164c40188f511fa29d440989a90d1e1c5c3ca8ccd07e62e22167c2590e1201e44b1830b0ca60f6c4b78c4313ce23d447e8a1714ea204c4d4861f11d1047e0cd894880f3187c2e086530e960ed408f87af0d1e141c71e8efd0f46350416783ef07e607bc03c823d902e08f208fc3b5053e1704329874b0d5a047c732897b1166280c0168323040203ec47d86f1177a1dd43da84af07a626ca5e1c68f17112dd674b893496530eac1ee8a0512c52c6e32286570f02299e1ee896293c317042188cdc9333109c216840f17cd23a638b8cb10ea21a3c6668b8b0c7e350c5c4844710d6331233bc3c307ba266232ec64f0cc621e231fc5711b61169e16985a68beb299c3d5429b87661d44728863f18ad089e17c8b288293089c14d899b068a15744b183df163e052457d8b650f0e264432283ad064626840f18a05174626920f1c94b0ece26820a4c3df03c603640638148844f089c4cd429b93360a6c113c3df044d0a6e4cd865d0bea096414d45f59236252c1c885f512fd19764cd85091bfa2f0a325c68f088e21bc435864b16161ae403c84810fde0fdc6dc464b8c9619746b18db110e90d9648e896b13010a6e1ef8afb16ea15743c3834516360f7c0f180c701b215745b2818502930524004422783c6036c4b7420984120d920f1c55d0f0e23a457d41498aba2bec3c387590eb6115c33b847d0dfe1bec5b28b1f1aa6089c4f0829b15fe078c16c814893c310b42128e531c59128e10085de86cb036c26888c7094627841b240c98dee032267cc6fb0ba21e047688684986f30dc69a4cd38b2e1ada644c4a3093e041a398c521033a163216ec49f0e620b72104c0db04120d9c1108f0e8d2f3d5c3c386fd0eb21a5c2654c3998721e1a00ac01515b92e2635c8b890d6d310e0e1842c984b109c612842492d325a421241938326019a612c1bb16610b5e212842705ae38b25f5c6b90d6e0b1c5c4c07910692e065c08f17070d2d063298b4096d73a745a585b88f3f1e7c2c38bea864f08b4612824a864b0c9c76283251c4906ce2b8874f13b23ae403b8181036513c631184f0943308dc5968a19184d2d1e63387ff13b52d066cf86250e1a22c46c185df03d621843768d6a83b71b7c0ed434d8e8a1acc1a64b25846e2f1a574c7b31a312b9604e83d91dd62caa4e1c33313852ac623585bc8e73141439c4a2b8a0a29a23a3cc231bee27f2345c7470d162f520d1c1a3070127d658f8ce308f2310a4e5c50b1e8925ae2858a68927715446ab49378ce22d4c31686f50d92369a009c3b50e1224bc47a890111f620c445980128a0f1ebc28340478092011c46dc3291e81230e2058ac70f561eb63b0858c8f47347c497477787560ec421183ff13211cce3998ee108551cce0e4842a8da316c421546c389f62d0231bcb2511b5141e6c9887e88431b3c368863d0bf5102627c866117c509c65fb80bb15c903ee38880fa84df1a245ea426999f224da103c13702621a1a0ebc7a30d85047e4b5897a8237102477b40fb86462daa07bc1c70a0e04b2060c0f7018237e44cd40f7823609c4134811f15d1030606080fb0a062b0c66940c1818237c44d040c1933a1254060896f0e52046c39985c10e1e108407b800903ae081c3bb841712c636b420589a913223bd44d240f78e1e1ccc2e08495018225bc394833f01ee24ec56187e504de) (ReplayFast.packedGroup 6 0x263c40f8962937f04ac04a812c932b34e44b1498f87560f7451c896292bb0bac215495b815e33ac25d8cd50a5a1a1a442c7ef1109255e3be8ed10ac511ee53c89f519c62c7c10e86830566228c2b143118d060f74188847b18dd25161ee8a9092870b9c12a4941992a160249fc2f71b4124ce32b8c2a9257018c03281ca92532fc4212492186520c4a48fc3ad1409087e10f89628f330efc4ba42c98d7a0b2435b46078c461a3c24284810f66224c50b8a750c7e171c53187990f2608d437286e70e9a36dc30088790b4635b22e3c6230d1e121424085750af2357c2e38c691ac6181a488c8870975229678788c709a21bf4556485d87b22972422c99112663b3233fc4950e8a1ec42ba84f718fd196611b861d1e850f0e1f483ef084a0f0c4c845ed892a03b45cc84f918590a5e1f783b5052d17a63a287b1035a15d427d8e588ba71c6c6de878d1811173e19088448a37196c5918b4e88030ee474943cb9a762b7216bc5d3001108266a580ad15c5044e42683f507ee03b42ba868f09ee21743718a5b0ff622944848cd7022636dc366417795122fda044c84319cd01fe4cd8533134d006616b82590f121874044896302ee26441e28309041210b4213852315fe2b1403f808d02ea050c1e58533003217a21e5c5011ac105de1a9861d076a05dc4d086270c5a26940cdc2f71df505de1da861d002607dc71e89a50b8218a2044c2d704b21dac3c4899707b62d645ad897f059e10b4213899107de2e54044819b079633dc28285011236266c4ce88f102ed0f2e4cb897f07b60b5c3b58019144e267448d84ff0726266c5e7817792de088415a8c4502ee0022104c25906a61d1427a8309080226944b182f70cb61db447a88fb11fa23fc53a88b3102622ac35c8a870d1e1a4c3468a35134207dc6c0824d08b608240d281c30b4a12146344209885a109c16d831d07d201a46018c69181e317208fc5330f620d4c3a28907121a2874455876d1686385c0d2842d084e02244c883090802269432d896281131dac1d883b512de258c11082b5188a2e5408f800880331ec416b825906a61d1427a84d50aea1c6410480891336143424a81bf085a109c1f48b05120e24344fb883309761e6c04f80e1024a02140208ac5000600646e743538e1a054c4b742d78f12052c4a58da50c5e18c42e789a1134a26445ba807884131ec43c485230a66266c044894b1b4a18bc31885cf041226844d2807913210226284891b0f621cdc30e82590112269431683091342264469e897f128a37cc4b7819912ba2d244b1408989aa112c38c85750f621d141a9846f166632ec1f48689146a109421382d71342022471682d90602186c4b186fb0e06004c556899086a709643d8890f120e210c50e835313220f2c200896f033207b44b143538f6234f443f897f1be6258a0abc7450c5a2694313868f0f6a1cdc27a89350a760d4c5138a010aea350c4cd8907121a125438587d113ee22ac0ab4353926a18b44d286270d1e1ed4317894b09ea187448d83531322146c4b7819914be1b0c2f4cba51335146e0a983c912c60bdc1df865886a713d449a891b035a18b44d286270d1e1ecc30e894b0ea20d4c4b781530a36269c29d83b716862a3447a8575142a26747a384ff0bd225fa1a9c7b3015a0e541a989630a72269c29d8c5a8a7302745424353872a02b43d982f703e6257c54d883f134e204c04e8a5886871a3c3d983ab07be0f741e3893512c626443a883430e26266c2b38509133a246c6a180ad072a243c421895e86870c8c0f984f50686246c5138a0104e2266a1a1c32303e60bdc34787b3005a02b41ca81ad0cca257c5fd8033107221044f4823510a229d4455863b138218fc29c868682c7269c28d896f0c5a2694313861d013a08dc1c783210baa39944d4867f12c607cc15488191036285450b89e511d60fa43d3868905c6295c5af835313220eac58f8c0d07420d0c4d181628bab0e3c11b89a7013a1ecc3478d1913220f1c67189d50c8a0bdc2ea451b8c5a2694313809d0efa0f645728d67191e1e047688aab12fe26442f6835f06ce1be419c800901a2115c48d85490a360e4c57489a88cef269c04e873b195a1be411b8a631032221c33b896f0efa2a740a9852316f519de4d3809d071e0aa403589630cee2752450c741144e14244cd80c1114226847a68def0036086c3e886f512de29241dd8215842a258a450c7410a12266c3858533144e13d4798834d8ca60d3241ec6cf0d9616fe2478e4b00c6021c12bcaf104ad15965078bcd0e4e14321eac4f712410afe5c989ea856b0f5429182b514d6266c5f982bf0aca293458c86d30b62264439e86f90e4a39941af83610422027c48d894b12fe3d1c42381531cea267215fc3d5188a08840b5883c856b0f5453d83d5084e10b45ca819b188a0afc15a8564857f0f54654891113363114216830b0602094c21383e916b2344469c86d3173625fc15f82210b7d0ad66708367056a05ba2dfcce110790afe4c883290a4627b415f85bf13ae24fc4ab89bb072636444e345bf93220ca4450892b127225044a18393092a1c2c3a587af1d4234642df48a1934e26441db88a10f5e256c6c489be914326441db874b0e1602bc1948a4711ea23ec50a885114ea222c459839b1a4e04dc4df894f132a0e4c51a88a1136e232c723491187aa)) (q (ReplayFast.packedGroup 6 0x13f43d887450b26277c68d856d092629b20abc4451336047c38785d700a200640848a830e2a027c37c872705de143410886ab172a26544d381a50a661ec44e0899c823f047c37c8b191341047e4d080190212111439e850d0e7601444cd8a830e2a087c5a98b190a720f2451a8b670e0a0ce44d389a5055e2644082874b14da15b465d811f02ad01464d480511cca1cec1db862713410ede00c8109088a399439e871513362a0c0288b23083a143408b81a50eca13f404f89a1043e386458c83e30e0a269c1578a6d0ada162c2d28ae9114e10947918b6c80a3399439e8109088a0064028850c855f269c045c7b51349014600c8715088a266c5418ba5021239943b2858900a20abc1db87b5134a30fc4d98995089a109436f81170ed212942068af3011601f434d8a1f0cf6115a3b4c19519c22fe21dbc5d71506399439d8589134e3b0c5bf8b7b030a26a439d8a830e2a111400c8b231092045c0b583b712ad1d9629185331d86269a2c4cb8d135101462eb8e650e762a0c5d2844513361c5404f8019055e26444d4894b164621240d2811712fe0e4c4e489a5030a0edc2c489a700a2183667089348b131da47698d8e876f162430684a480a30e4c27e8653076e1d9468a8a471b5e2a2c37084350862240442384851b52202c5b1805093930ca439d8a83088a266c61f89b3167237d421289a7126a0fa45238b3716b90abe7328a83055e26a24e0c9c91a4d1d963a5865307191c0e21a89e08b032bf44fc8af0888b2a0c53d42ef95060d7a15ac5850e463ab46398689088a1e9437e8bfe82430b8416d82b6803300645418bdd164503261678a7919ed006654180190e7a1be41af821102421c942e089a90da60bbc5d285d70e061aac4d98b950d820f0c15a899101921d44194899b0e1e144e48d899d12960e4c24a8ea0803326a45418ba50da60484282850b1336006437c835f06c2009c48d899d0012270411089a7126a1d1428985811349006639d80191506269c57e876515e1270657e876514a11c5654189c0803326a43a285051336142c36981210a2626943d7899d1236160449a81c30031144e369899d05de26cc360899106522a0c6218121187e17044d487450a0a266c387850b0da60da45cd84950626246c49a8887138d0bbe4d485130e2a26944ca81c705dd144e54185130e7a29a4379898d0f063b444b1cafd1b851c56541812108fe144e28582ef85de25fa23fc6530e121ebc3a0873d0c3a1be438a872506be1a3c0f2847f116639f2064c3d30a0a0322177ca830da6336c28982ee82432a0c5d2896302422682381c50b038e26543554121824226a45418a35043e2c641e48b670e061be437f8991145a1cf44d2850b123625fc4ea8b8312952ff63d78d1897071ebc07e412195060844629830b085a2d2c0908ed895fb1d645c14a5194d61df4341866f15f916063d7865314a10bbe5418ba506661ca45a7858105de325a4e0cba512c70d841b38339043a002223ac47508f2132a270ca5d18790416082811709ce13842728d30826704cc4b149459382258a188c31112c51a5e4a2896287870f0c4b142b5856a258a14fc29f0d2d2fce14f8f1e93eb0a7c4fa4bdf853e33e20a4c29f02912a46548896297bb30d44b1441d883a258a5c6cb8d12c50f8e1f189628d831b044b14a7b94f6258a041c08312c5265e4cb89628cf319e44b14791853e1e425b6cb6d12c52bfe14f8afe976b3a144b14147828e258a0dec1bd12c5270e14f89c287c30f844b14ba5988a258a0eec1dd12c5054614f815097072e0c4b143d187a2258a5cacdff12c52d565aa8962937326e44b14b5996b2258a14ac29512c5284614f8a1097270a7c7154b9197fa258a0e7c1cf12c50bfe17f89628a27144c4b1427784ee258a2e6c5cd12c52dee773896287930f244b14a2d945a258a553caa712c500fe01f896282d305a44b14145853e05125b3cdd312c5090e121896295b72b6c4b14b5b9bae258a220c44112c52d3e6548962964734444b14b199722258a43bc87712c52bc661d8962920b24144b14ae9972a258a571cc6f12c52b7660c896291f323e44b14aad97ba258a544c29f17bd1a6e34d8962950b305c4b14a7996b6258a517ca2f12c529ae5b38962901320244b1405580aa258a029c05312c50ac6158896286030c044b1466f8cde258a159c2b312c51a1614f868480af015c4b142918522258a1f2c3e512c50c2e185896284530a7c114405d853e017218ec29f0639287e50f896285770aec4b142bd857a258a02cc05912c51a0634089628d071a0c4b142b98572258a160c2c112c50f9e14f83e68cf719ec4b142138426258a10ec21d12c508461088962861f0c3c4b143db87b6258a1e7c3cf12c5298e1ff8e270fca0f044b443eb87d6394252fc9f7116212ec3758c9894bb00cc67642ef84a22d2a16aca171a160bbc11a85a705a9296e1ff8e5e94b30f047a78cff0321293641c8a15178d136e17486a682670f6c5fe40a18eb63aa2049c3310266028424e80931132136a51cc50b0b7616dc23684908a7314e44b149c1813a2ed245fc8bf184d0a3e147896282ef14d42ba817691e730dc78a42d385a20b4c456418b831a062a15bc2b712c5207e3a68d04854b23cc00442a3876a1d2c194823716ba211c4258853143a1f3c1cc8775054a0a8c12e43dd87ba) (ReplayFast.packedGroup 6 0x83c03e848d0b7616f428b8c330b21087e5f8897e841f01846ae41df838e2cc436388e90b75047e08f897f0182252a08fc121023e26444bf83ff0fca03e4598842b023a29a20ebc4271caa24b20abc07d1351047e08f81218e5225fa08fc11f12de0484500899a82431c4c191807d134225fc0fd8dd1133a3b6c09083ab07be09c449a41219352269c1d887d0823f01f439e8a01133626a4513897f1db60eac1ec8d70822f03044c1410592fe26844ce80ed046e293463040ff976226b45088d64813302b4767407d8e46026437f87430eae1d8c5d1899100fa00645a98c4d187e26844a589a702a6170476583b5140609f407f8e5d020a1b4c1e98329133a266c24a86f081ff269c03f853b170a24d203ec0990eae1e244b780ff020a01f44d3410581321d843af845712fe32b4245840b14d237dc368827881ff25bc08b836901321d8c4c887610ebe2e8c3ab894b08ae269c1c783b1020a246c08f89a101fe20e450a8a17024218a411b82b514e62f1a090c0991746252c3ab89a70ec626441d8875f0ec2115c08f80ff06d20e3c082891b0e461e247278b1d0e7213d44ce899b092a02d463b411f8916026437d862d0ce617c43cf847316d5045e1b4896f01321d8c4c887610ebe2e8c3ab86fb0f12252c22b89a7071e11641d881051236047c4cd8c3f0a6208dc4ce80ed178e211c4f280ff0c5a38c2082c0990ec626443ab89a707620c8c5d187230c72045c5a981e3020a268433089b2823f14cc1d8870d071e00b427e80b5133e35d455a88631082125c42387fd0c8a223c5b18cef18ce3afc343842f0c9a3abc4d040998132087c3918a3304b2026434e86890e4639fc0908b531cde26840348e1502ae267476e811f12fe08dc75688c503ae213c411891b072603b40ef832d03fa2f1c1f48bab12de39c421241d78132075c082411f8e46102c082811e82af1c8c5a980990d3a083c0ab897e82431c8c5a980990d3a1c8c73f8b4b0e8e25fc12c89a1041e170439983e9080a04844c840998e4639fc5768ac70f4e1e944c883e9081e2bcc598897f0132161424686cf0c5a18c431489a10b8204864a58b4b06521c8c09083d31d6a25bc4cd83d902a62da42898e13134d026639187a7081e2cc45638099129618c40b5c83d187d026656387230f4e103c598897f04b2095c0b5820f0131095e3918aed158e095c4b787a7081e2cc41f489911cfe25fc090c8eb108e27941c7872316a626846308c47075e28bc49a4117881e2cc41f487230c7204847a8897f12962d4c1d5811684af1c8c3d3840f16622bb44c887a5158e29bc5a98375187e26844bf894b041e0e043be825684f32dac3d085af0855095e00c89a7076a006439189a7126a384c29d827c82d71e24603872309921a740b58f37166a1e9210fc6c513f9087612b8278841f30cc1b48b0113362684107896f187e246c4a5821183f61812107c3691602266c39180190da630fc4fe8791132208741ba820f0422269a10ec0190e46384c29983b504fa252a108c75716763d6c4ab420f92960f641d580190e46269c03f8e1304f905ae34e86290d95048631c8631112d045e77880fe820b1c8c4ae8c0100ca1a7c61987ac81ff31844d040998896132203ec3451cca1dac4bf8105135201f404c811f0d3e32ac175890280fb32ac314840b089a01f46c58419094a0e1408b8baf0dfe0b9c2fa407d995603fc5988c231c9a05ac34f86bf1e0a38b403e812082d72394272873c8243102c09081579a7e1cf2090c6ff0ec60e1c1f382df0fae0aea08fc40b08960264264869f000e045c7048746822f102c5094007800e0cfc79d41059b5a25fa04cc40b11862b7c5634095884210aa00cc71515062e942608019123501463668d071305008673b8303115e0bb453a8cd1084900660288019088a266c27e8a83174a1c5404f811f0bae055c39d861d022e26943d9816b19c224d423d853513221d4401081ad084e2d3c21683e912fe0bb41858ae90e360ca40c2894b02f6277c1c9857118960264323865504210086028811f0bae006408b844502d62a0c38a8ba519c211ec4c88751133624d429a8afd134a1ecc0ab873b0c3a042439e850d09fa069404a8923020a00244bf821d00421c6c19483ef05de277c37f87050ada15e42b88b1b14da36941c98c4b01320bb421282b702420a7204cc7b309fa32bc63d868d0906237c45589d2812b0694028811f0bae006408b844502d62a0c38a8ba519c211ec4c88751133624d429a810914a226943d981570e76187439e850d09fa027c19c809501322b6c0c2894b041e01840bd8197032a2aec279842512fe1824176871b06520fbc1c989b513be312c3ad85710ac61164108868d0c8e32ba108c4fd0d0e310463387ff13a5083e08f85d7022e055c39d816b06722b6c0c28715013200642228a83174a338423d810914a22bf439e850d00a21e2457481cb084a018c03e8c0b143e2ddc3bc860b041d05ae0288019022e26943d981570e76187408f8445133613f45418715013e269c03f87450ca60e346d78d2b1a421b8424b88a711ae241c218897f0302276c6658cb3103e0bb41e141178032042422281570e7a14344cd811f0e1e01445418715013e283c61f89b3132a10940d283e90dbe045c0b589a700fe08420b5cafd0cf22b8c553831102d61d6c2b142118e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x26742eb80eb092612544cd83d30a0a154c08240eb8bae02540e180eb13360f4c28285530dee04162de8bc51b46110a075cc3f0b8202540758309132201f464f807113521d141a980911236048c082896e824702541848991038601c403e89a90e8a0d4c04883d708763094758897f07d20ca42894105816a0c8c6c68de081d726cc1ed8c42812b24d44ce807d193e01c44d4874506a6024448d8c3f012a13d4282899b092a02bc2a080eb134218b45a986f50d9211046d383bf18b103ae03889c7110e12542e0831301d603fe1df840881d700644d986c11d4625ba04acc3f126a01c41a9807d1352024448d8bcd0e8229a44a5861d0c5a25fc1c989a101da025400c89b307861b044b78c131e1502562e087450cc234dc1df8a1b115e351c50a878b131101c603e8095134e1b4c4ce8123126a052c04a810512fe269c61f807d1352024448d80eb0bae01c45e6873d0dee1bcc49d899b09f203fa038c095020a25fc048891b01da052c4d38c3f00fa26a407584f50a0a266c3878495015e03fc12c8319062e2e8c50781cf0df203d40a4896f06420ee43ec8c6d017a23c4529817f00e208ec52041499d4a047e2d8877c81ff246c2eb894b042225bc00c80ff023e2642082c0eb012a269c61f85c100fa26a404885d70e5229a46d683d30a02252c4cd899d17a61c3c24a8991020a048c49a81d912de07ec4aa883904d9048e0e183df0aae02846128ebb190a115a082c0950e520f4c4cd89a71b5a252c53484f500fa26a4048891b01d602bc05a812281eb07941008aa912dd03ae04a807d187e268431687410a0a24dc4d34095812a03ac4d389a1187e01f449b40eb934e025407587410c5a2682075c09501d603d433889a081eb1dfc04e89a081d70254356854b0986190c0758b53134103ae37a87370be2268204ac0eb01ea269c4cd894b187e024403e8631062e2e8c6d68afb133216fc04a892b1d1503d625580910aca252c075c091123609642eb815701d6135439385671336269c27e8c3f01ea24d418483df014226440918395020a0c8c1d681e30c8a28ec6ca4123926a0c244c883df187e266c12c809112de006408f897f165635f466081db19c1047e0fb87510c4217043878237072635541f78329108e212c40680b3102235bc14187ec81eb30fc38b8621133613f412c85d70122052c07a896f0032270c07f81f712fe26441c98d550bee0ecc1f7884705ea214c05988da81eb02bc29a81ad0c4213f40fd8395042204143f08eb31dbe0ee421a88bd0ffa21047558d850fa603d40c1887c81d730fc03e811f09da25bc04889a7133a04140758935029212ac5b981de820b19e40e78afd0eb60c4422b40eb815a267427d86210b820e5438881fb0bae3b7c1dc8839108220fc33281051002223c3e78a03006200cc3948bd31b0a2fdc65285e1132203ac331843705aa21943e5411f84b2175c0ab8091003230fc0eb814b134e267408f899103fa048c4bf41fd8e2e18840fb823707260cac1f785f70652211c42582f510a61f3c0fe8f4883b3052c00c80910e52270c4d341d7987e00640ab809103ae266c0ec81df92fe143453441d98e1e1c5c31085c10726076418489910ea235541f78329108e0de41ad87f31162111c24b8c990cba21a20ecc3930e2e24e419585751a59075e00c84ab134e05ae0a4893482471ca44e1411f84b20f0419a8b451d9a269c5088027079a1d7411481d908050246048862d00fa361c61f8937134e01f4048862d187e1d04285873b0dea1b246c38da70c8a110473284f518661c744cd81090f621d14299870b0eda23d447f8a7511562674069c5330e8a1ec42ba87d1160a169403b8eb9077e3caa048c07d023e0da40488631179a0c5c0698d530a1625741758317043a025401e848f08a617ec36540d381222f3428583170c62047c1b480d30856048c1838b131079034e0488bcd0a160c5c318811f06d20ba40b54091823e01f435681df041e034c4c88091134e01f4356870904fa087c0eb896e843f0064619821e812327444e783ef0122095c13ec3b1076a09e600c896e84af1f4461989b6843f055c14b899c83af26a41f787b101222b4c480884318c2252a069c20f03be047c03e8bb501a6266c0eb821f1351075e0eb8ac91259087e1b483ab078225bc1908bed043e273c26387b10a661b5a10fc94b06420e3c56689a681a72ed4107811f06d228042848d8701a6159c61f86f70c3a0fa46948f3303ae25bc04f83ab064219b45f68359107e280c4d085c10bba19844d3420f823e083c50080d31cca0fa41f78991078e075a107c9a1133630cc61f81df023e01f4387820f12de0c844a5838f1352267424a821f13220c245da84011269087e1f787511019083e61f8e1512960f6400c899b0e1e30fc2e08c3317c21c7c03e823703ee26a44ce8575092a083c3be87811da2148c322866708ae177450d888d0a1e22bc45b8695086a10c4449888f0f1a12ec4f8809f18ca26b44c8420f8dfe1d0c3ae8977153a264449a809f065214d4189891083bf142c08f836900fa071c3a0862903be300421683e901a6083c2468c0b0b7616f418483c70a2e27b42b485fb1821083e285874103be30040e3820f023e0da430980031866041a001c003008226fa08fc11f0a162f343a081df1802087c08f850b038e2f343a081df1802) (q (ReplayFast.packedGroup 6 0x18bc10d897f06421cec74f81e5042a030c47989910ea201441d68087121e04bc4218359013e02ec49a81bf07be36645c940c38a1622844d3408786421ecc3a8805107de0eb442b890e805715d427b868f0f662fdc0bb81af110e222c0d48a7511521b345978cd707ea36da001c071134a3d14001802b010e2682046c03d137e39aa043c01f1352071c47b8a690e7a252c4bf8087018615044b78db51269021e39389a90f5e007c385874500e2071c47b80610ada23a465d8591120e114428b8a1d0b7a1dc4248808d1cd101860e387270e5201c451c85bb00c2021c6df40c38f5e1d141c78b11164234641f4893517ca264202ece91126900ae00f80030a6601c4045870b13521d1425589a111ee172c6198be10252252c4ce87d10aea1acc13e8a811322196c5da400380061d04534897f134223dc0b1894a8007269c5348c33000623dc4d040038e7a1c940e3874100e206144a2802b00ba041c4df8003039e018c0428c0b0e650176032819f15fe1cca015c1c70c2604ac03180850e6610b41e38c0a803f266c284802b1336030c00f89a901aa269c28480710e821cf46fc805d0c3a1bcc09985eb02c625fa099c34504b227344c384c70d1e1a5c07bc23702d60aa440c881b142e279452b88c881ab266c02e80c31336175c284825900e206143a040c38186266a067c30b14ce10b2061c01f0186033c4d3850900e2269439e86f31da21e0c2a5894b11e6264406a8afd08ad033e0618071134a033c53383c71322252c06ac5090e7a1c9437b8c331bf223dc799809f01f62682067c01f134d030e284802a803f2afc00f4041831a2e2200fc9a9003e04a43d7874500e2071c015870d133637e4500856700821bdc3928db311ee351406180cf1cd604f451c856d1976241c50e87710a462f1444d85bc8083280439286f70ace37e43a081c700e2061421e80d501860104095810700c223a451c40418082018404385bd0b76151c2c840d5838e03dc26680410a8e018404385910b7500ae3a0896f1336280406a802a825301c44d2401f80e2266c4d2801f00bb1c94500401f8ace26a4038808b060e007c4ce403f8eee0eec574403b929631844bf401f8076007c01f805c803f148c17a801f0a7624d200fc0cf037e381409684cd154a007c0208061010a01ec644817103fe2d8202ec9a90e8a04a402e403f807601c404589a90e8a196c00c896f0e1a04cc0948b3d0ee224d41d5803e825301c404589a911ea29d410f8a35134100fe32d8645019e06fc702812d0252156c2a6803f00ae115c0b7829516c100fe094854d038a00fc1f08008838b2d840b78055008104ce291853b126a033c0df8e0507b604a64dc8d79154a27cc0b982ef028e2d8202ec071011604a201dc071011626a43a280c1134a2a3c38b868f060e00ec02e865b003225bc09988f514ea087c3c9856d038a01444db899112f61f320e2c2bf1ae504ce38687450ee22cf45dd83ab126a26445c880cf1231017603889a501161d1402e81299d1e1db41d5870d0db225ba02eca8f00e2269404588f514ea087c4ce8bdb134100ee06085230a760bd45258935019e06fc7028e23038a04a40838b090076067c0b8813308ee0172183c68f0e2e1d1432985c10e12187c18385db115e22cc53a88fb11b21e4c669876c860f187c38485c10ca61a3c38b8745085e0bd43b688f511fa23fc2cd8a1714ea204c455834d030218043c98c790c7e1adc54b84470b3a21ac71b42f58a4614ec26980cf12690bbe5678dc485ab0f6c49a4073836201cc08a416782ce24d20b5c3b902d50b4e2a98934812f025c2dc42bb9cca0f4a15ace6516d10abe1de870d0a8202ec7604297877a0d72026c2f703e601320e1c1c31269095e4c881fb1e7908ee574842884430b4c35c82c5058e22b210fc7451ec108762ee85db040607bc43042118c8a0ae2107ca1d116234dc3308dec83fb1d4c46e41e394ce330c1758407060210920efc7090f5e331a0edc72316d10766038808b1a39075e15f8f10800b18bc6a98def195623dc37a8505172e29240028dd8839f338c1e381451935060e3848653100622d46c141579b06252a0a4c8f90676392209ec3bb176a304a09dc39503f62d02082c807133d03ae09d88050fcd0256190897e81231ec41de8bce80fb1fbc328407180e2024403e891b13520d4c04a80eb134218b45a98e190e821be4286899d020a25bc00c8b85126a048e1df85e8820b03ac4d08e19133a18b4656807d135201c404a87b10122246c3618391126a348c2f740eb80fa26a403880950f62024448d86ad01d624d4184899104fa04144b7832302463ce45e78997133625fc2b38d231339048e048891b06320662082c0710d5a024448d807d1352025407589350612264413e87b100320f5c1108c3f15aa23ec4598ecb1d2a252a075c0eb077e0ef413c40eb81d614ec0d687b10e8a0d4c2f48771133a240447d88ff0ace202c44588ab133613f405789e3014a385c4e989d910fa05742bc806f0912178c09e40eb8a7606b43d8835304fa2f2c2f488f5120223ec47f899d10a229d4405888b1156159c4cd84fd191a02bc4f189d30dde1b84692815d00de12241f88884812b1b4c03e89a90122246c038899d012a0c244c8827d01d626843168b530e8232b437c850507de266c478896f07ae32fa075c0950386) (ReplayFast.packedGroup 6 0x67e1cc839b051604dc3e34193815e02b44b8417f870e0e24128819282ef170c32785dc82e302bc3aa41638732394413f8206827b1bfc3bf4133816a13e424a8ba917a10466418889881b725e46e4895881a300b438d896c8143084c17f40878f5e04a203ec0db126901ae1da8ad280c3196c57b83ef0aea141c028c72507a500ee3a5885511f60e641cd877504fe04dc098807c803f14cc747400380e226944d4801f000600ec03089cb0f661c942eb84ab00d625bc6a9801907b2014439e8c330e76195c4c884f50c3a02844bf8087133902861ec8cdb06662cac0688119071608a2043c5750e3212543a8870f1916241c48689091a1e20cc25e84350ba501ae01d80611352007c00189cb0f661c942eb84ab00e200b46198d5308962f84083899d00d6021c34481330eba0f1c4fa8bdf014206fc30d842705ca0ffc129834103c104ce4d4801f000600b401d8061139630cc4ce81070f6612ac5f0806b010e1a240fd844b1aa61c9438785d700e226443a883ad064609c449a81bf07be109c2168bdf07d20b6c57f861b160a0c7420f890f010a0e0c4218e3e80d715d424a81e3176a227c4bf8991071e322c03580bd121a08bc41985d2820f1c9407acda50e75018601d80f50a16041c4b783d916d21b4c7078060820f041c4c8803b01ea000c00f8133038e078c533842d14f20b3c1858cf68267142c07d80bb126a1cf42ab86f315f1041e01d80f5003e000c3878109072e0dbc5da81071172210c6198b1f000604cc4b782010a16007c3878557126a02ec1dc835906420486090873c82671d7428583d916d21df47ac8060820f187c2e08e7703ca080464c85fd12dd03d600189a9003e12ac2eb803b00421d444c8805112de1d343a7836f01ea0f44291810703f61b9c619813311e6253a099c7170c3e170408381f1040a1ecc387857509ee223421889f1189e221c449878d10d9041e3d9861f0b821c5c3878e77060622bc45b88b3142e29d445588d9171638d45858c41090a12042bc8db910f205fc43485a509ee111a07ac7b30d1e1c5c2fc8669155e22bc17882f90902224c50b8a75171615f443c8c411b7221a40c4844709ee1e6a028c07100323a444fa40218f661c3c028896f00320f6432b8a990042079407a8367066e371a028c5c10e2e1c3c0288907121227dc45885f9020e125427b8bf70fea24d419183e5132220ec1b785231cee0d1c25d410798662672028c7b30d1e1c5c3ca83e90f2618fc36680510c8e19541b786571322333408385790f661a3c30f85c10e2e358c7978c411175041e6198243129d01463d9868f0e2e1e4c2bc87950d9a041c6528050820f187c2e08717115e22cc50b88d91716169c5858447090a28fa028c68f0c3e170438785f91cee176c10281f100a223545f54079858e1ae2028c61f0b821c5c3878a171716278422383131bca21a201dc003003e26a4028896f005a01e43d989a70e8a194c65888f511f623f450b8a751166204c01d85c10c3e1a3c2fc8b2d197631e458586b90af203262d38485106900ee4d480790f66000c4d38653003e1d1465888ff115623ec459888b11ea29d4299805112de00b438784ab0076041c064861d1b4a26745f0820b03d615d462781810f7608c2083c02d021213d451381810aea2fdc75c86348077140c56089a900f2000c4d3801f00a225bc01d8503019100ee28187b30ca61d1465888ff115623ec4598901108623d453a8533005a1c3c084861d1b4a07ec2f2820b1b060abc2188935037e00ec13e8991183a25fc5d680ab0966041a01dcec10076027c5fa410783663422064c7250e7d021e27b85750c4a1ecc387893f11aa237c26b88ab19ad01e64d380870a1626a400f800300a225bc3d78741176a264406480790c5503265da899104fa0c8c4d487af0006194c4f388f510a200b453a8187199a23f4409850b0e82071c00f8107126a265c1ed80c8820f187432987af055e07ec5e18da4810f000c4d489a7003e01444b7850b010d030e0df8934810f195c10083bb125e24044218e1b0e4a1d0430e862b1b4a0abc01d8013126a26441e285f280a31c3c028850b038e2da43928db5126a269c34787410c3a006423f83bf0782398c4c882ed170e141a02ec2a10af21ad2028c7b30032195c4d38745196223f440988fb116623d453a8051144e1c3c4ce87270e7e187402e8da504160bdc5438d1303d624fc6c08013090a1204349899118d230747488c0312fe24d41fb8ce518f61eec09a880e80bb267453a8a170f661c5c2e08349171631e42d3864b12fd01464d380190fa20ed41df805d1321000e00f84ab00e226a4001850b00a200644d287b3010e26842e5868f0186269c51386cd0cb63314483408793422174028c071134a01444b78003010e268428589a9003e12ac03885cb144e251417b8623013a1dac3d9825909ea12542ba85d50cee25fc39b834314b61e044c886450ea22a0206ac6a51269021e028801f12de000c28184ed0a1612ac03889a91342172c06189a701aa0eec04340d58fa2289a043c50b134e14cc3d984f50212021c483890d12162874455881104fa0ef46588d03132224d432481bf11f225fc58883f509e20fdc6b18634818726a43a289a6810f1a3c3668a2680a325bc00189a10a1626a403889a50f66007c38985030956172c347894b0182))) (q (q (ReplayFast.packedGroup 6 0x34222b1c1c305aa158a2c1c531131905960b288f1108e25344f28c608ac313e44cd40898ca60ec47a589e7129a022448045038a62245a195c56d06550cfe05387e8857f06fc4a542478816030421081bb1696091c5618387057e0cfc26b82cf02050bd60e18405078a109a096c2f500aa014c0b78085025a04942818b088a630b54298414389fa2d1a029c05502f205bc0a181410ac22b7402985828563030c16a842315d204fc1d08291056205bc06580bf0011160e14880088afb2ba4212456985aa15960618563885a109c2078ae88abf031c06c8008882b04fc20a455d83860c721d4c47108521164574434186820ea2159cb3f0849084e20284628107299c04182b30426228a163ca67058d047608e8ab88ab72ba42164557846e0aa2263c40508e10f3624584c6860f0c1c26b41518eba0f340a88ce28aa72d3c3bd830085730ca461e8c2f08a60ae22a7c0c302f204940b781a916c115361ec8a7d04523c3c01388c71539152e20e845d08c610ec3984547838210b229cc40b08420c12298cb4f036e070457489288a3707040334301884a109c1808b4a8a2707246cb450f862a1362284c3d9003201c43be87811da2141e5f9848c89bf3994239873d0e0e137c1c0411f80320f6414f800318a6109c06f86f90dfe047c39e44f392ce05d2278c33301bd11e673284730b561cf214fc0710aa20a7a236c7831da219bc06a42b987d2118a02dc2bd0572008c02d42c188161084231408f859e11c2029c05308f211b404782c086370c6c21544ef881610aa208c33b048e18dc20844779e2605e20cec19d08ed100e1f784030866058a1edc9e907b513b648088fb10860f6e45983da89bb08045f744db9792118a26ac1c309a91366207840d00cd135e210840b08e113561eb842c883328541968b6308310d7e4c883ad12dd037e1af8a9d1422009c06f44d3818610b2264cc6b09061e1a263cc6b0f0d130e19d83c7074910560ba82b107410e7e0fd8b1510550bf60fd839e85131a24347841d082a118a08ac6530e1a1dbc3b683490e92279c30f83470b821adc242859f0b420a243fd88af1cfa176c007c34f001e0452144c61f0d7217040168a15142e088473382fd047220dc412828910f1010634788f511fa285c53a881313ba32ec0208c7887530bd4148814702860ea2260c87f127a12f603e884486e729d444987b3005a03b42ba84fb06e613643448e5688eb127c23a861886e7224c50a80ed0aea1b6c1b98bc6853f141414f447f8dc61fea0d0c4ef034211fa25dc08b179d12de2b6868908b909de24a84b684931ca462441bd83ca080413b81bd0492230225ac38909ca11c2252ccdb19060ccc394894089270fbc283449188e6136c238448f9cca0b3c58141cb9cca3d7a0a5c14b039512360a5856281bf052c06f405b8296016a0b7c16f126905d60ba893482e705cc49a43e587ca24d2245c557126906de0db893480ab015449a416d82da24d202bc0571269032e065893481b3036449a40d781ae24d20e0c1c1126912262ae8934878b0f1449a43d787ae24d205fc0bf1269031e0638934818b031449a40cd819a24d202cc0591269120e2af89348287050c49a413f827e24d20b0c161126905060a08934883f1e2420f447f8f12163a23dc7890d5111de3c4859088e71e944d444718f5226a2231c7a7135111763d589a888b3161c4d444538d4226a2207c40f1351103620689a888a31a8c4d44405880a26a2205c40b1351111634f89a888871a744d44415882a26a2220c761135110f63af89a888771cb44d444218e5e26a220ec763135110661c98cfc88131c445b741638766058a030c3b500c100ee1da803a84630604118436d86da2522203c6eb19b904ee3db813a81a71c6406941138f66044a201c3b311b50fd61c9881687e31c3c25a40f7871e03da1f3c7170c0d0f8e38b85c687c31c3c52f40478766011a1b9c37309b905461e3815083ff14dc0ff429f96ca0a7a1efc6490d150f6e3888a4287a31c3c30843cf8e1e391a10fc713043d073e3d781ce81330ef404c419b8c46066a104c3910411039e0608b548127039c04943c98e4217b21e1c3b110c50ede3858e98873b1c24602438b89f22f8a1c1c0710d550de61918de286eb0c8c48f435d872227ea0bfc72902fd01ae385806a809b0ee402642578e22095a1adc62512650d4e312893e869b1c5c67443498f6a1fe20fcc71709e100de1ca81f8801f003c01b434787762d221a2c4fd13a50d0e3938a5486631c4c77642a1872a0a82197c38f1649051e1a0814686571c843c641918782064218ec97b16b10c660608ab683b715246bd400383b6000a18bc3c114e1022e038808a84cf099c65e4081810211c2188cdfb00050c2635c865b134d0c1e2c189a882bb056c0ae804918ad0c161998aef12d20e2217ac3cf12690bbe22d845d0bbd0b6e6bb876e859f16144d442c7860a26a215fc6ff17710a86056895e81d70fc4075839a83570ca402381ab1e91096e5fb8a2683ab07dc2e28283065e07ac0ea825b05550a563e586870f7a0a1c198839c851721cc49a417982f224d2138c72106521fd2128c3bf0031087e4b988ef1c5d081e49a83db02e507fe231845b1ba907866e68ce4839f1d140e2c70d03e6146a0dfc071119506ce12c8cf3134906a62a78934802b0c841d880151111) (ReplayFast.packedGroup 6 0x1dfc4c8852303ce0572144cb7f032609644b7806b134231ac0388e651e5a055432282c10426118c44f835f06fe1d9c5228916832726844b7820100d602340c989130252399432b861f0bf222cc47d828912b2022c1dd893d08f21b744018991148a1d0c2028327878a397a144c96f1342064c09485f91172210c732807100d6244c100871116fe0a240aa8c6b078e134a144c96f0582084c4a9835f1309064e4d0896f040200b4035808d0326136c1dc8e650252187c2fc88af117222cc50b884311f624f449380ad01f60d444c885b3082e0a2419344db92de399409486570bf222cc47d81971322269c23cc08b13cd065e20e8405078a084c2388427084a065c438419392de01ac4d0819300e2269423c891b0456134e05684b981f6264223cc5f91172210c388830f923625fc0568391183d064e5bf8c6b00e239940aa8463081e13645f3854680d711644a589a1011a0c3c0c98071134a1704060897f0e3e269c73283110e7a054c3da8a591336289c4c8806b092a2f5a0c9c30f07b22dfc3be808d00e205540c9445984b20d8e0388184861f25bc04689a1025217e445988fb061e24f44d381290d5a06144b78129061e2684479899101f602ec222430f93421ab4046830f06c61116188899a86c717e445988fb0cae0d8c4d3430f861e06160c28f30888711042c6443b888a0c6e205842105d60c6c512806687331c44771437f92de0fa4202835f1e15091e070824686c70eec00f430f818631ac213850f09a50ad63818c8c848f08b41bf420782fa15dc3cd41d38e121dcc69988fb0dca2e820d1ced10f02141c3c141939cca118c2398c3303450596380849f16e1055e038898a81ff1a2422183531349023615d808d02ae081c4d080ff07b231ac0c983c71322299c03889a512de03ec5e48f5481ff144c26c80fe82af02345bf815709ae1164160842102ca023c15a81c700e218cc39d41c7870e37ac1c2416388a2136a0abc08d02c60ad448d8b7f02ca3994238815712fd0596046816307b225bc20583e902c60eac4d08e6507a61b4c15a891b133a05944bf4163811a058c07fcb7f084e03fc22e85ad0f05058e26c81c9085a058c1874097891605e404b817482c702340388b7f0f0611e40aac7811da205520abc08d07b225bc1d58b7f0ada023c1e9899d020a266a0aac63d0d09053e6718ed10d0904367688456811b02344d3408f8876023a046c1571342071c04640ff884e10940dd887080771984194874b0e1202bc2a0803b0eea222c47a890111fe21441b1880b07320e6c6928283050e09fc50581630fce053c21887bb0972080c08687c2811b01c4046840b048e135c6a9845d085610f44d1408d839604a432982bb1cca01c4046845d08e21d0c20e843d1aa6000c4c889a304fa10ac0e1891b133a0e2c4cd408d8396101426c89910a261d2c13e8155011a03fc295801881ff072c0948653057639cc74180ff07160b52046c1cb011905560e5820703a6081c0e5815483a7074c4ce42078006246a0e3c15708b22f9c0e3824709dd071e0ab81c708b2081a0e3c1c7059e055c4d0840509b226443a584dd0a16144c295c99d01ff0aec4cd80ff07ae1902285c4dd038e142c0e9c40513220fa415d899b076a074c4bf450b859e267226ec40513221d2c26c81c7059e055c4d084dd0a260eac54182d512de39cc1c8812905762604329838a89bb071c1678157134205564ce840513221d2c26c81c907d21c2409482bb003209f4329851312de0b5444f81550716211c5cc8980840f35342d78c7c838f055c22c81c70816091c6a641c788b2081c6a681c71235081e16784d9011b072448d850b011905561d8874b13ca214c50e888907361dd404f812f02aa148c1034453867a0e221b2c1c305aa10a217ec65703ee0f6c5038855105a0e64026828702c50bd65e4843d08a6118a0bbc3c1083a25820abc2bb02ae268403881770032266c4a580030da626940fb86570c4a269c157c70f1236267407f89c70dca32720bbc9a702ae25bc0bb89a10cc2080417a894d057e0aba17ac99b00e2131c4d0417782ae269c56b896f00e226841de82f502ee25344a388d10a8202ec20581cb0602253c4bd899106461d2c74d82fd071630520bbc96f077a01c40fd8365072a064c1a88841111e05dc4d781cb0a82349c4dd436580e20d94263c9a5095b07ec3128653055d0bd64b783bd15ae399403889a106420bd44a688d10a8202ec17e8913072204cc1e1894f13220b3c195c41d098d0bf605d854100e226940168bb515b2264430e874b1d362a7c0f8820511ea23ec50b888b11660f3c6d284071de50bd603889a512de26840bbc1fb0c4a194c157899a82af0aec17a815707ae14e44bf41579296266c4b782fd15ae158c4d3839500e2268410083bb16a220fc50189a10cc208044d281770dda055a17ec2f5123625ac4bf42f58ac60bf44cd83d70386252c00186d305ea109c4c883e9134e0ed448d839303a6267217ec9a712de0bf41c880710642158c56b817793420afc4d2899b040228dc41f8a030cc20eec26e846102ee128c3e780b50a5610d44a587b914ba37044a842fd8ac6269c4d0896f00e22b5c0e182bf1236142c61982f515b226440c2899b1b4a19841dd8321005a0e3c46482fd073e20e4291852b0a7a10d425684b111263bfc2db899d0656)) (q (ReplayFast.packedGroup 6 0x1c2401e81a5037221f409583cf0e82369462b840703f904ae30e861f037900f621583e909b200f413982470255058e00582d50aca0dfc1858912809f002c00c804e82bb02bc27e8625112222e41e880a513c634246c1406b8622249c1ca825900e2268407a82491319013e027806b134d03d611b85c1064218940fd8711175a2fec41c883f142e280c75686b11b0501ae0058b7f0d2d013e4d3806b0016013c56b896f01ea266c0058a6716fe05740b1815d179226840fd8e5b0016299c5bf808d1e5a19143418783091a145c23883e9080a264444f826d107220fc50a8851140625fc1d781fb005a0e3c4568b630cb208bc1cf85dd140e10c42e1819e82bb02340058a6716fe01c47328f2d0d0619bc0b7878281eb057407a416388162d3c26b8163056505be07f848c82bb299c5bf81290d5a3994796866f0f06043407fc517092101ae0058a6716fe0b1c7328f2d06c6356c3c1851708e611c4228840f05d6156a027c9a700160b545bf846d1e59008e2b4800b82ba04a417b89a10c4a195c0fb806b011a008c38487b500160efc29d893d0f322edc5ce839d11ea240447d881b11ae1214240888f10a220c4459835305560ab46c18cb90bbe07ac16680490dca1bac34c88cf119a234c43287dd104a21e442d8437051a04dc646839b0a2a00d42b9826504be0dac1fe400b82521ab4011808d0f6a2684384815d05ee189432b8259001601ac5e483d7009e01f453e8361108a0d9c37f8337076a1d2c7878bd5118e1a241cc856708e62bfc1c0404f8252023401187b513421c240ae82f70c4a195c0fb806b1792266c299820f11ae2a1c113835301fe120408d8991076a1d2c14c81831d7a240447d85c3106222cc155820b04fe013c34c885f0fbd008e01189a702521ab40ae8259001601ac5e4808d16fe0f645ef81550efa14e42318473081e10341c08a3d066e094c30d84e30e79008e01189a702521ab4005808d16fe0f640d14023934e002c1eb853902ba04a4356825900d62f240468b7f13de2f7c0aa877d17e6118c239840f0b1a1cf426f84e307320cdc4be861a803b0f5c06180cd06c23b341b3833704520074011812502f205bc28e8b6082b301c44eb413d836e146a08dc41d042501a64a680c11301002e04689a112de057400580690236065c06d86250cae0ee410084ed127a269a08dc07113420c444cd84c7134d01a60ae896f0236036c5bf896f00160ee40ae89a104021c440358bc9011a04a432b82f70c4a0f6c416804d18be0ab41558049030a264412b832305060a1c13f8839107e1f3c5018e211b061bac03482fd18ae05641208189102a0cfc3dd411b96fe01c4005815d04b225bc0358bc9011a26841888c330e7a1cec0d182bf17c20f1c4c8832303260e3c0e9898108160b0426b860f02360e1c2c6838117e604f20e9c3b9040212bc4ce419386462dfc1dc82010e2200b45e4898f1072210441f8893111e20bc501825b135e3a2432b82f700d20f746c18c5f03d60aac16581590dd6168c17e418580d601c45bf818480d3195c38882010772232441f8a031b061bac3e78e210466189468982f719f620e419083db105a0ab4024804d18be215450382fd18ae0fa41f68471052a15b42948514801701ac5e4835113420234035896f02ba01a40c981970016022c1bc80db872a246a005c62505ee195c1d6825904021c440168927072a311c1ed8839107e20b450a87cf1406075415682ab08ca036c71088e714ba09fc005804f19de1f8a0cbc9a1037e0a220c9c06902ba09644d0896f04021c440358bc9011a0c440cb82bf13220d7c094865705ee269c045874b1106351c5598b9f0b8a004424284811336013c05587be82bf1bfc22089c50b1901a60ae825912de01ac5e4808d13422dfc0388c6b1e5a1e0c0aa8ed10c8a1224160821308e6118c342899106be0fa420784d9070201a461982bf03260e540af4193913e01c41008711005a26141cf8839107e28543e78193123a26bc4c088e7185d064e21a891b057225fa0c2c405078e0bd40a7415d80d603d65e480f480d72684046806b02ba064c03881d304b206120e9c9a51296116410e85390626246c1d98e650e7a13d40e9897e843b0c4c48d81ad0c3e195c2e083ab07822644732873d09ea269c384808b127a14ec3a58a8b177a23d448088fb090207bc50b880b111622cc11285db056a08720e9c3290e3e187c32b85c103a6266c2b389a70e12022c49e874b15160b6c47d899d09021274459821c83a714d44d3808b03a50c4e18a894a83a71c7c384861f0cae17041da887f0e960ca40e988f5177a0c4c50b81ef0e050c561eb8399062a2f9c26c81b7084d11664c8840503210e661eb837f884a10b40e084d8832711645bf815d07b21df4046894b1e12064c03881a314fa399439e8009098a2e9a0c9c3d91e12183454e8ba718a90576035808d134225bc0c9862102ba0dfc14485f9117222cc42188fb054224f4493437f8c42399414486570bf20e6445c88b3104623ec46c837f072a0dd47108991045a107410984170d122634045835286ff3994493847906a3065c4c8428980e224944eb839501160d1a0aec19312de01ac04689a116fe0a240ae85f91172210c150891a82bb01c44b783b90c421c442e08925054206b40568839108220fc3e98a031a263264322866319c6) (ReplayFast.packedGroup 6 0xc8400b838f13421c4400581290f6618940fb8657134e01240b58489073e0f6c58f842f1212264478c8c8b133900be00b838f02520bdc4d0800b0f66329c3888625133602f448d8c3317c201dc4ce4017801604a44d08047129600bc38487450f5e005c6a985c10c3e1c5c0798a1714ea309c63c8cbb07d2169c0c68c5303220eac4c88bbd1dfa124c0f782f90479005e094800b005e1ebc4d08709008e252c00b84c111ea285c53a805d00161ebc3a289a112fe1ca41998b8107d211bc63c899d09fe2b0202ec9a1005e1c24094800b008e005c188894b06d20d0c188891b133a018409184bc802f04a4005802f0f5e1d143b580471296268432b899b00fe32c447a8a1714ea005c4bf872906662e041f48c791aa5005e4d081290cae002c01787af0e8a32c447f88ab11f6222c47a8a750e12011c4a5871b00ba2b0427a8181012e246c4ed80a5002e26445a283c11d9a079404f8aeb1766278c79084351bba332c05386eb0fe1029e14082851411005e09489a10cae002c3d78745196223fc45589db0e3623d453a88510e120ed457b8329002e0fbc075409789ea04240698a26805f011c4a58097008e266c01d89a11296002c0178d530b82000c48d86d30252269c4ce805f07b2158424a811f015e06d41f4815112fe26443a8832904e2238c42a863b024900be023894b005e025e06e89a6805f002c09487b3008e252c4d3802f07b23c24656897f19060304534821704d604ac286402f808e252c4d3899b1aa600bc4c881510321011e00589a1025225bc02387450f5e08041dd8bbd020d011e4b781291342029c18880470a0a246c53489a7053e017c1e380ad132203ec6a98947148a0c844d08129053e2ca40284047934e025c053800b062225bc09489a1129625fc48d8d53045600e40234097934e029c255896f02d6025a053c96f016e029c4d38129134203bc02f40a7934e02dc4b781291342029c077c94b133625fc6a980bb045612e205bc9a112de08040948657016e03ba02fc1290d5a070c2458c6b079a2c7c3c1875900be1a12077c3210e22252c4cd80031aa6246c73b8391016a2b2a05bc96f014e0ee404b40a7929604bc6a94097929604dc6a9405f96fa025a023c375132100ee4d0870f133500be4d0870f00160fbc08c4017815e15040058745025226841df87af1006240440588f510a223ec1f781ab0076011c1018435005e005a027c1290d5a002c0aa82e90eb211ea026cc8b07c2241a024c3b913421c44094862505ee07dc32b838f11920c8401a83db073e20fc05b80a7105a1f3c0268cfb10c100d64d081290cae07dc1dc82f7030620b415680490556317c02688550e221894005838f11920c845fd8a07073e20e441f8233045e28543e78a0313fe344c027828d104e20a441287dd0f7a017c2278ce5006a03bc09c81a70316063a0c1c71113d23ca20b7c7b3017600b4191826d107220fc4288a751a2e204c0c38ccd18f504de00581290f660c844d08aaf194e17e4502848509020bc44578a1714ea309c1b58db8826313e424a800b13422e646b483c91d42211c2bd84490b8627dc66c8868824b10d4218829a811b26842e0800b0d1e0ca43a8871b10a2285c53a808d07362e2c3ce84970262111c106857e82332684094861f0b820ca400587510e36195c64388bf162e241c48582390fe6204438140f3934204a430f800b0d1e1ebc3848657115e235447a80f281d715c407540f39cfa0a9c6f4405d80161c6c47e881311f622cc47a8a75142e04a43d787451342195c34785c10c3e39f465d89dd0d721adc31f805c812f11f404b40bd816a13f44d08201001604a43d98657144220e4420883f142a29d4400888f1406204c05e40e18402195c420883f111e1f3c5018813196a0aa40f5835319920b4476340bd996a1774039822119921b9473d404598d6030c092854f01c201143cd8119055901de24a800b0aea04a417b89a104021ecc1c78321017a04dc055807713fe33ec3dd88690fb6112401a8dbd112a38ea03bc495001615d43d989a11032206c410889306ee22c445580f307e201da09bc321071e08045d68bfb1072210441f8233112622ac3e78e3b01e504be4d0896f040200b456b800b02521ecc32b8aaf0d1e39dc6538485090222bc17682f1142e29d45c5863f025e111c366875113220f14036412f8f6621a443788790fde1d342bc8cba82572ddc004408d8ea22482036c42d084a0704562404f8016100c4d0401f882204f2005c00b003225bc00f804f001602344d0812b077a01b41ca8881025101b605683bd035a14ec38481290ca63a3c480884310160d740ad812f1cca25fc205806d132210744bd8e3880db14ec1de86531d1e240405681ad10162a840ad802d1a4a04dc640853b0ca63a3c47e881311ea285c3da806d1b4a32aa036c5c1152e38d4036883482c705841d0415f8f6a194c31281fb11c2235c42180230a6e04ea095c00b00cb0b540328427036e15f2032c2d5081e2ba41bf4023943a22c43848f24803f007c48d89a112de013c0118129095a111201ec31b08760194160815f08b9007e0b1896f1236111448d800b003e2ed44c8401f809e02344d0800b129601c44d2830b01761ed4329888303ca03044bf83bd003e23ec459888b1202202c47a8a17142a1d2c5df8a2703e20814191802d0a76)))) (q (q (q (ReplayFast.packedGroup 6 0x6fc4d0801100962eb41908839107e210c50a88511406013c000899080972634533855100b900064d081fb0e2232e41d7800b0ea20e54016801107de2c3c4b987f716c603941178001033e1954219846105de012c234405d80ba2632028cd9d1ab5013e48d80ad002600444bd804f00d60142029c4cb15623562026c5511b3a30e2009c311009a244c008805312b204a4356800b14560064282896f128e016416982d5038616f42db8081002605d4290819c80bb36746ad878680b32684388800b077a0d74511892e809b004402689a700a7299c7ab86f307a5013e2a88f1c809b04a4008800b1342194c3d7830b145600644b780d10d82264444f8d5304fa279c30f868f0f463bf447a88fd058a214453a8813030e2e22014cd79005236ea024c519008f068427440458ca61c2435b8d4111ae0d3c649401d8252004400c801d004e25bc4cd802d1342194c008801900161ec43a2891b196213f401c80b511ea240447d88fd0daa34ac1c68a750faa22cc40985d90862125c24c837d00e6377420480790f2900ee27e85330f621d1403a8eb30ffa229c483837d0c05009e013894a806b1d6c6ad84c908ad009e6a98129007600744d38027133500be24180d4804f002c0088243019e06541f4801912de009c72d814b005e14d43d9896f045629a448d899109ea00e41d78c87156a241a017c011019e018c12181950016107c6718b1f0106356a013c011019e090c1f48a671342187c2e0800b0f660c2c03681c113222b846438907116205a40b6805916f10086033828f074100764a5801d025200844cd8011003225bc4d0865300161ec43a28533196223d447d88ff14ea222c455802704b62b02013c0110616002c16a83d5144e2b02010c01d134204a4329800b00220c2c3d887450ed6006456b896f0b82187c010806900823a046f482d50186264c4828ac500aa014c55682688043268430f85c10ca60304008800b0f621d14658804112fd00764a5899b1aa6004400581291342269c0108bb51ddd005e6198be0802736ec23586188023002c008896f003a26840018017025200bc0ef872507a6266c0fb86d30cae189415781c307ae109c1f484d508961ebc3a282f7133a004c38c8991108a32bc5a28a6301ae0314344826705ae186a008c00b003a005c09489a1005e1ebc3a287090c4a0bdc0fb86571e360eec37685c5164e3af4697804306b223f422f806f002216d424380ab1941007601a800b003a005c09489a1005e077c12c897f002626445a2841707823b34013824f045100d6094800b005e1ebc3a289a10e121dac00b862505ee07dc32b896f005a0d1c78d83bb00721bb42e185c5164e3af46978975199e010c1ac890111f6117c03788a7120e1a4c41888b3123631a415584a300260c44146899b00fe20942598230803b04a4005802f0f5e1d144d087090ed6005c31282f703ee195c01a896f003a12ac18884c111ea240447d88fd14ea208c4598813049a2a1c11383091236120434983931cf633d40e6401d8016268400b81290c4a00bc3d7803512de1d14384876b05ee07dc12c8657133601fc0098cb1073a083c4c888f511f6223c46b890707823b3445982270612027c69b820b03d61a4c3758e7b1a3633243dd891b101e04d400e4035871e0d1a017c02f002e0964022896f070614140018035134e25fc02f83d909e1011601a802f008a1414090404593421c4401a802f0252005c17b8657134e266c4bf805f0e5225ac48d8a6905421b4c27a883910822f4c447899102e2038a01ac00b005e04a400b89a104b200d436980030706246c28283930076266c53b89a7133a017c1ec811f015e037c1f48151063e3bbc098403592de00d4255802f002e269c024805e806b00bc00b89a71336017c05d8034805f002c0238311008a00bc09487b3002e0bdc4d081f704b2195c0a989a712fe0c0c1c18567165635f420984c50a99011e022800b005e04a43d9801705ee26840fb82590cae1ab401d83030e4a269c4bf83d90e7a2cac6be8bdf060a009c0278229049e366c30d84e7089501160058045062212ac094801705ee26843d9896f194e1c94016802f0c4a07dc32b89a712fe246c0b58a690072159c27a83db140e26745e988d9121215d43668b0513220d6c1138eb907e6311c2408ddd18ea126c41c40458252005c17b89a100161ecc4b78ca70e2200bc31281f70d5a269c4cd897f14d213d4022891b007202d40708edf16a20d5c635835f063e1d7467183ff00b901160058a690252005c17b89a10f66329c08e8a27008a34344c84045801615d45348129002e0bdc4d087b3194e047427a8711005a18940fb8657072e1d441d6816f18d6109c21683e917e2021458280451212027c0c1402f8016011c188802f12de04a43d9801704b2269c48d83830ace267469e89910eba3c32023c00b005e25bc09487b3002e0bdc4d081f70cae1ab401d899b06061c944d383d90e7a13d4023891b009a26443ae8ce3066a054402ec43f029d01361c9800b0e3604a43d989a10c4a0bdc32b875106520fbc6258caf0d1a01341ad8227090231a43e4890f120e213c0598c3c809b0e4c09489a10c4a07dc00588d511c2235c50a882301661382023c4f5001604a43d980171342189412c8657003a289c28485350dfe1d7454e8991013e0132017c02f0956) (ReplayFast.packedGroup 6 0x2c3d880350022010c06c80c700de016c012894f03ba0022012c01105aa13fc78c802508ea00240ba8291027e2ba415e405b8722004416a8013001621341f4805a80df1c94262806d9b4a1cfa021c9a10ca600d41c8801300161ec43a2871100220b5402185230eda23d46d2837300d726746d289ea80bf02840044037934e004413c806900e200dc4d2405785aa06dc0e08ae9158a019c1478163057900de01a83950026002c3d8874500220b544d08379132200dc498855f00be260c27d857500ae148c02181b703822ba40338ac5051e0e840b08141114a0ada02bc9a10c4a194c0fd83950026002c3d887450e12005c02e85e50eda028c05881ff11f6218445981ea806f004c00587b11342194c312815f186207ec1ca87450642312c03585270a6e015c5d6809f00be26846cf8709006e004c035853700160e54190802d0276211c6178a730ce9015e009800b0f621d144d0870900d9010e008817302f2050402b80250012010c268406d8026002c4d08839107e29d45018e7b197221e2035c01300161ec41c987450642312c4d0862503f6194c384871b00ba1db401180a3016223ec423881b116630bc33a81eb06d901a600b899a80c7092c3158319048a018630b86150ba211ea017c0170022259457e802e80bf13fc24f8e23099e148c21785e4809726041888916807726c41888926806b246c00b8444804f20543f3803305f633c200bc071134a268400984ab0076009c008801912de07ec005870f0f66189401a85350176005c27e83950fc206b475984351382211c3fe88a7120e319c6c2817d00c2017c0254061872a00b41d78ccd187a3aac1d3405f801612ac4d08013002e13f401d80270c4a004400c896f0fc210c401a87b3035a07ec29a80bb072a3acc4538e450ffa319c6c2817d1bba0d1448388d7005a1c3c4c8836f02ba1ae442182f31b562eb43f540178022005c02581e31235013e39480e70291005e00984ab002e268400984ab0076009c008801912de07ec312870f006a02ec027899104da20fc5018cb900161ecc016883914ea333444f83af10a2061c42088ab111e345c29a89e319221a1a027c011176a246a00bc017123500d6008804b15fa0b5401a878303520432025c9a70077002c009801113421d143d88533009601c400c896f005a07ec02f81d909fa1edc05a839500ea1b544c88eb3009e19344bd8847114e241c01d8eb90aea15c44dd8879194616a40d2806102ae0cec1ff887680c3339411988ac80bf26840258011003225bc03884c71236004400c896f0096030c02f838f12fe26840258011003225bc0fd800b11f2264400987b10a662eec480884317b2027c1d887d1144e2834093405f801612ac06189a10096004400c896f03f601c400985330f621dac38783cb13220ac447c8ac5025a027c06580bf00ba0a9404a86d6809f004c00587b10e8a268432f84311a55012e255801d0027004c4cd801100960064001804f00be154c53389a680bf25bc20d891a809f000c008801912de002c02589a10e8a013c09487af0ca6017c1de8a9f11ea246c1c8897f0716041c4ce85010e69017e00c82d5038614c40268a451225013e0018011003225bc038804b13420e3c1ca84c70a05012e0018011009615740274055838601541b2404f8022002c009804b05aa070c0268531003225bc038804f13421c3c4c8889f04fa017c51489e911f624bc4d2405f802200644b7800b134204a4489808701110176005874513421ebc329876d120223ec42188b31e4e0d5a02dc42900ab0b5420a8ae8809f004402589a705aa122c02783cc809b0c2c216404b8022012c4bd86c106022af418e404b93422644026804b00a625bc25681288097264402689a10e1e004448d827903f6095c1d783231072210441f885110021f4c4478a0300aa269c0df839f0bba07ac21886eb0b86012c02d801114ce2d3c4bf405b934210d421880af00161d443878011034a2d2c161819f07e6256c2588c5702b501560088645134e299c3c38f5d12c501364d0870f009a1504029896f01760f0c329812880a7004400c404d801626843878011123602bc13c83af19ce20e4420883f142a21444478a0300a6269c03889a500aa148c693805b043e1fdc16581d100ba013411f8205086a12fa02ec9a10caa191c025405b94ce2d3c067894680970c8c1d7800b0ea200441f7821f0fee0b2c025405580222e3a029c01103762d2c0e48ae9134e299c02985490aaa01546ad805a80ab004453382e10601014e0088b8f134d013e337868318a1013600583ef13421c3c04640138622004a025c1d1033d010e37e84a1028d004e0088279025228ac0258013037e010c1d88991009a0044029809f01b224540638055072a013a02ac9310011014e0e182d505a605e40b98055027e2b1411d404f9342002c0098a190f5e1d141908c4b0ca60b4c0fd802d037e1c242558bad1072210441f89e9142a29d440087cf140623ec65c824d03d61db421784610a8a1444601879307ee0db43448bc7022208b427a8bc502ca132a026c013037e012c1de81290087268400981fb0096002c32987af00863d2c63083951456245a025c01104f20044038804d1456141402582d305aa070c23b80530b7a16dc06c80c70dfa0024040834109e501364eb8a670099012e48d80ad0026)) (q (ReplayFast.packedGroup 6 0xbdc38f8393046e21fc15188f512020fb4411841880430f1401040ab87fe2a12053c73105c60e82052c96f148a12ea051c339018a0d82050c03918c5027e2998c5a813b0cec1ff83c50515025e511899e802b018400a852e812b0ee4198408d80c2122c635878281032d2c0404089845e07a412e408786ce008c0044085804607d2010c1c1036e2b14010408389120f945784081883a10144bd83a880f7022c3d9815880f301842448c6b0f0901de03d82b68003381c0004005800a000203ac317000101ce10a800080df2d6c000406d928a0002035cb19000101a647b800080cf2b940004063991e0002030c09d0001017e7a6800080bb2a54000405b9bde000202cca350001014e5ed800080a31734000404b9e060002022c5e70001010e53280008083086c000403f9492000201dc9d5000100de40e8000806b2aac000401b80360002017cdf10001009e64d8000804b19ac000402384460002005c00b0871005e3408000802b19f400040138c5e0002008c2190001003e22083068017175c000c01713360044013831112362684008800b000200644b7801503f6003c00983951536269a00ac011001600644b7802d001e004c4d081290f660054347861f005e269c3a2853b077a3a0477e87a30ca623d447e88ff058a166c53a8813115606045c44015801600544a54001802e266c005800f002e004c4d0805312de0004011804b02ae00e43d9802f131a0ef47a58024805f00445338580804b2684388800f0026002c1de8e81004a2a6a011c00100a625bc00883110046009c007800b071e004c4d081fb0b9e056449380ad01e9008e0088023004f299c6ce8afd08ae0044341855914d5008e4d081290c3e002c00987b30b82003c00b8011004600ec3a28e810ca60102011c1290622003c02c802312b2075c4de40238016004c3d9800f003b13ec2ba8d4b01da11fa000c97f00a625bc00789a106420074011838f0622269c0df802704ae264441c883f1086246c50a885114060004094402380a625bc011899106221c940178f55122500be005801302521ecc39283ef001e0ebc3a8832113421c441c880ad1a460d547aa8839129e13fc16e402380a625bc00e8311004e008c4934027802225ec3ae8a9080470e44094800b001e004c4ac862b13d626f46a583730ff500764d087110016003c0098e811202210c1ae83111235003e007802f00220b54028800f002200bc24482d50f0d0056394807100c5003e0088015001e0da42c1400f9342003c00e862100161c5c00987b10e8a00541b48035002200644b783950252194c59683791cf1007600e800f0026002c3d8874513421c2400a8369006a004400c896f005a0e540fd83cb0252194c312839d00ba1db401188ab014602c447d881b11ae241c4598c2103d61a4c3dd8ec9004e09840858180803b004c29b800f006a00444d0801912de04a400e890f120e210c09d401d934204a4329800f002200644b781fb005a0074009800b0f621c2401b868d19722ccc45985971ea500de00a89a1002200644b7800f006a0e54009800b0f6204a41bc899107fe0cec7a5802d0a6e149c3a283690f82216401b8aa31d720fe40bd8043007d00de00980151342003c01a839500161ec41bc899107fe0cec329801d00220b542cb8417045a00dc1768423008707040bf40379852379a00ec1bf001f004c00587b10e8a268438480150022007400c896f025200b4329800f0eda23d447e88ff142e29d440988ab006e170430f868f0b3631e458586b90302032201bc9a10252194c384801300161ec43a2876d11fe22ac47e881311f622cc47a8a750e5200d400882d50086017c0c0803700b61204022894b19720c2c0f28e6c80b7004c00885a905921af40d88834806f00dc4a5404580261ca402f89a10252194c384800b0f621d143b688ff115623d453a887900ce08c2007c9a1002a04a43298011002600644b7802d00161ec43a2803500b6187c3478e61001604a434789a10c3e170400985370022006401c865312de00b43d887450e12005c0228cbb14fe243c48384850b421f544588a1d0bba176c007892e80b7268400a81290ca60044009801d003225bc0168729001600d4084804300be016c2e1868d008a2ccc4838a1d129611e400f8990808b002c0088013003204a401c89a10ca61ca44b787b10e8a1c242cb85990d6e350402288e104fa018202dc03500b6005202fc4f500d9016e00985270a6e21d44d08011003225bc02d80a30a4a017a02dc0130016004400c812900722684329896f00b623b423c40678aea01aa030c9910faa32dc3f2405f80260074021800b0022006409480391342194c4b787b10dba09f402dc9911526252a021c72900e2002c30e82bf048a0c641258060806f004c008800b0ae2119c2d283e9034a241200fc2d507fe007c4824015934e00544bf40258f463bf44808205058a210c1924015802200d401b801912de0054094800b0d1e268430f86530b820e4400987b10e8a1c4400b8011008224bc3b6811511aa238446b8a1714ea1f544588c2718f232ec73e83710b2a16641a7810e802b04a401a801100d200dc00c896f0722004c00587b11342194c012899113ce23d44808a1510a229d44218014804b004416a8025036e07045628067051e0e840b081411296077402f40258026) (ReplayFast.packedGroup 6 0x22c0948017000200ac732805b019e26443a583230072036c0e240398002399402d894a805725bc00b80011cca016c094802780b20086679894b01b225fa00fc08b12de1c3400b81290002399402d8c33003e033c4c8887f1202210c4a580db16bd007e02c80011866022c00b8e6500b604a4679896f0ace008406c8917003e2602010c913129a007e5228c62802f0004032401380b200047328071080a046c053832a800301644b780170622000c000801f01823744009812907721a3c3d9894b03e6266c4ce84af17ee1ba4705401f802e000c188896f002604a4619897f00b2266c015899c802700a40008017000625bc38681290092035c2ba801f1295000602c801700060c444b7806d00f62b9c0008dd1009e26443a889a704fa004c5ab812911ea1a3c53a8f62802714c4000c06d134e01644b78017000204a4347831100da000c03d87451d0223d453a8d430026007c4a5838f12fd007e029899c80270164016868f1d0223d453a8b330af21d1403d8d4311fa204c4808843142e0ef4573801319e6252c0658b070d76306c17d87ca8027014c08b83311355000603689a7000204a400b896f00da000c03d80b712fd000600b8001000601b44b78c330175000602c82d501860c44009830b00e624140208275007e0b94000401d942a0cba00bc059002e25bc01681291236007400f899b0e2602d40108729195600bc534861d0332252c27a850105ee07cc06b899d134e12540468bd307720a844c88839107e27a419181e70c7612a44aa87cf17f614b429f85ff11ce024c4f8402180b225bc00b891b003a007c4cd8713025225fc1c88021134e02341dc830f107220fc3e7802719e6155c4a5402780b2224c50a896f07220c84389802d00b601a439384f5133a03b44788105092a15ac5e3878f1c21008638983bb012e31c200fc05902521a3c4b784ab145614144bf806906420e44679894b039e03dc4d3401d923604a400b896f00da269c38687af003a266c00f83bd0a822d0c48088fb1086222c06a89c718ba29a200fc059002e246c094806d134e1ebc0e182d50a6201344bf8199129634642ae8990803b0164094806d134e1ebc4b7870d0e8a28ac282897f00d20e444a58d19162226441f4801d052e034c42380a8803b0b4c02a401780b204a43d9801d12de246c4cd84fd0042005c05089a7005e33cc4a58027054220e405e883e802f0074094891b00421ca44b7899b016a00e43d9806d134e024404f82d51322007c19d83ff013a011c43b80ab002e015a010c96f133602d438980390f6625fc01080a1012a00a601389a68043016401c899b12fe044c4b78321016a13f43d9802d00da269c03f87450122027c4c88021129608dc0a18c4b16220fdc3f787cb10de111c0fc88c5117a213c759832d0e55007602c81290f661a3c022844d003a00a4394896f123626742ba8049134e00bc5e9894b13220bdc3a88a811a86191448780c700f1012602c868f005a1c345998af518e1011e0248058808b01644b7844d003a00a40368129134e1c343a2868f00f61ca448d899d00721b0c6a182d5121e241c4858843143a20441a48045129633cc1a68047132201261ff809a808f1c3413e88891c06377c5f4887a808b0b54394896f0026007c1858073113a0c644c88051053a084423c40298e5235cc24f84ff13d6011c024851f0052011200ec05912de01c422680dd12fe269400e805900de01c422680dd134a1ecc4bf896f1236267401c857501da13ec69186e3132220e447a807702ce269a03bc70d03d901be02c8071089a03744d2897f12de01bc00ec0590f66246c00e899c80df0164038844d01ba26944bf8083134e1d1406f402180b20b54009830b00e60084037842304f628c403b8ac481bf016416a87b30d1e25bc48d899d007221340768d231a860fa44c8890f109e0cbc4a5802112090376393849f09fe01246e584cc81b31e5c02c40818842020206bc0590776066a069c0590e8a0d741de883913d2285453a88fb1976062c06940d592360d744bf40d39c02377c2a18b4c81a30e1419e8942819f0164210840b019d00f602c840b018200f2067c41d064d02ae4c880ab08ad032e02c83e312950086039813d0042058417f40bd902602f2064c05908aa03fa013c06118d61e0c3c081a9004d02f602c868f0179031e42182a0818b08d46a740bd87ce0bdc35d409580b214d40d684fd06421ecc34783b9012a2ad47558bd10fb2210445389070dce125c07487d31922341c05e8c78817307cc5684081810210744bd8808815303b4197400b80b20ca43a584950e1614ec5df8a47149e02e405488f511f623fc2e487c50f7a214444588ab10ce09dc005845b0b5206bc0a683ea81132fdc44588fb077a1f4412c853b161a2eec257899103e601642058421083a25ec72f400d80b214ec14b88471036229c19788eb19220624078800d05e60fec3e5872b0795003602c8237011200341498262817f0cd41e0841d080a0e8c1d28a890a95026621080ad0a76026462d87fd1322387c6c240bd83c221f205bc0590e8a0e3c05b8b1113220fa415840bb80b21d141888ae7005a04a44a38d49129e2534347832104fa0eec35784f7092a19fc4c88a6111161fd45d982b10bfe0d2c1f4830c8097016402584a4816f2ff402c40b39d0e0162058c0590c46))) (q (q (ReplayFast.packedGroup 5 0x18c76880fd006a115c4c881450012008c5a240079296006c0004005800e000c4bf8005025201643d78001001a246a002c0070002252c0088004802700041eb80a3006a010c66f8366800f0164000897f000e004c1288017803204a40a9819a802704a40038001129601d44c887b10166241c50e893d0031001e00083d7000e246c007c0cd153200d4043400780b2001c4a587b1000204a4006c3f50031001e5ba8001800e00040098a69001a003c00b89a6800f25bc00383bd0002004c53484f5001a000c5158e5b0396399402d8129123626740cc899b092a150409984a90cb602044c8401780c2005426b84570b5600943bf401380b2003400180070002399402d896f0026005c48d89a7148a02b4036803912be20e44bf899d142a02a200bc0011cca016c00680030026001c4b7894b00b21c3448d897f133a0354076801d1071004e02c800d000600042268501059e123c27586fd094e023c2078100801b007c1888039002e0004009840b001a001c4b789a7133a266c030806d09ae0ee40f98731095e130c751401f80b200040098a69002e1434255803909ea32ac30e800d000e399402d896f0252246c4d3899d033202b40368bd302d6257c0f989911072210441f866503ce20043e780310066361406282a8802f004c006801700c2269a00bc059000229a42058e6500b6135c16084b509ca0342009c017062200e4009800d000e25bc4d3897f133a266c0368321071e100200bc03900260034003896f134e01b448d81f3077225fc104899c8027003461985670072016409480710366001c4b78e5b0002399402d891b134e25fc4cd819900da0c8411b87130171003601c80130622003400b808b000e25bc4ce80891335004e01c891b0002003453484f50116001c00f896e801b016400b808b000e25bc0008e6500b6004c084831102522f84679894b12fe26741c7800c8027005c4b7800701161c340008e6500b601c44d28027002626445e5890110860352009c97b0025005e619891b0002399402d8007011625bc00b8a6909ea252c00fc3950131005e0008c33000e399402d8567123625bc1de80a51335001e0008e6500b604a400b801f011a001c01089a6800f016400f80030052070c00b80011cca016c038840b09de2bfc0e382d9000e0954081845280430164010896e8053007c00081ca803f007c014402b8886117200fc059002e0004732805b025233cc4b7802d0ed61c3432d808b0776007c015840b14d2033c27a899110fe1d2c47a88fd11fe224c40988ab044e00fc0848311018610ac4a582ed1a5e0f7c5ea8481133a266c03f86910ade081c31a403f92de) (ReplayFast.packedGroup 4 0xb7c0bb803d129606cc199838901f23c04007806b077e0c444c8808b13362694008874b0e16196c17b826e8017000c003842100e200340008003000e14e41eb853b0842298c4c8874b01160eac53484f5005e252c798861d08160ccc035891b0252054c0d6865b05ee2a3425b8bd48013000c000805d134e0f6400440078002000c0038cab00ce269a003c0030e5200040178a631296264413e8059002e0002002c70b0335000e003800312fe00140058014802300ac231400b80b21c7c00080070032001403883111cca017c619894b011626944cd8be119e60bdc32d800f077e2f0447e8813133a1ae4005868902362642007c00107ae003a003c97f000e004400280070002004c00c81291cca017c0e5894b0576196c39e899b09ea246c02c8541046e0efc38f8393015e0edc5d4884714e60dea003c005000e00560388e65001b00044d3806107b21df40318ed10192115a003c1290f6a0054000800d13361c2c2998007000a246c09487b5003239940588350801b04a43da800d002b14ec00380050002246c0a980190162264401b80be801b00041eb807d1d4e028c0434005800a269c006800107b20214004ca99006a0022006c97f02520014003800d002300044d383d9002a076c0318456801b1ecc02c8001134e246c03083d90076)) (q (ReplayFast.packedGroup 2 0x1c001896b000e0004001833300d600142058421060a0e1c53183ab07ae01c400482bb132226944cd874b0cb6246c1c5899c80130164167808f08ba10f417386a6800b0164003800100060ccc03580710da628ac017804b134a266c4a583ab0009001e005800900b2001c001840b00021084577800b0182) (ReplayFast.packedGroup 1 0x30002001c4b5400180060004004800507b2012a002c005134d002600386d2800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446896 : (runProg 6 (evenMask 217) (s2446896,get4 s2446896 0) p2446896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h36 h60 h92 h100 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u96 := (R (R (R Z4067 u32 32) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2446896 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3437,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z882,(R u96 Z1581 96),Z2615⟩,⟨⟨(R u71 Z364 71),Z3691,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1027,Z2025,Z2798⟩,⟨⟨(R Z540 u67 67),Z3879,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u96 Z1210 96),(R u124 Z2255 124),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z714 7),Z4041,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1378,(R Z2406 u39 39),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3514,(R u65 Z66 65),(R u65 Z66 65)⟩,Z909,(R u96 Z1634 96),Z2651⟩,⟨⟨Z441,Z3754,Z441,Z441⟩,Z1077,(R u121 Z2096 121),Z2843⟩,⟨⟨Z583,Z3954,Z583,Z583⟩,(R u57 Z1239 57),(R u101 Z2317 101),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z749 71),(R (R Z4108 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1494,Z2450,Z3253⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3569,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,(R Z943 u3 3),(R (R Z1760 u97 97) u100 100),(R u101 Z2740 101)⟩,⟨⟨Z469,Z3789,Z469,Z469⟩,Z1128,Z2143,Z2888⟩,⟨⟨Z631,Z3978,Z631,Z631⟩,(R u121 Z1279 121),Z2348,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u96 Z798 96),Z4147,(R u96 Z798 96),(R u96 Z798 96)⟩,(R u96 Z1527 96),(R u57 Z2490 57),Z3324⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3632,(R u71 Z320 71),(R u71 Z320 71)⟩,Z994,(R u37 Z1910 37),Z2771⟩,⟨⟨Z493,Z3832,Z493,Z493⟩,(R u71 Z1169 71),Z2200,(R u57 Z2921 57)⟩,⟨⟨Z680,Z4001,Z680,Z680⟩,(R (R Z1337 u92 92) u122 122),Z2376,(R u121 Z3143 121)⟩,⟨(R u65 Z853 65),Z1543,Z2565,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3456,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z892,(R u96 Z1585 96),Z2623⟩,⟨⟨(R u71 Z368 71),Z3708,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1044 u5 5),(R (R Z2034 u36 36) u39 39),Z2806⟩,⟨⟨Z546,Z3883,Z546,Z546⟩,(R u96 Z1217 96),(R u124 Z2265 124),(R u57 Z2951 57)⟩,⟨⟨(R u7 Z722 7),Z4045,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1390 u92 92),Z2420,Z3211⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R u65 Z70 65),(R u65 Z70 65)⟩,Z913,(R (R u96 Z1656 96) u128 128),(R u124 Z2678 124)⟩,⟨⟨Z447,Z3760,Z447,Z447⟩,Z1094,(R Z2112 u97 97),(R Z2856 u103 103)⟩,⟨⟨(R Z596 u92 92),Z3959,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1248 57),Z2333,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z762,(R (R Z4113 u36 36) u100 100),Z762,Z762⟩,Z1498,Z2461,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z264,Z3575,Z264,Z264⟩,Z950,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2755⟩,⟨⟨Z476,Z3805,Z476,Z476⟩,(R u7 Z1139 7),Z2161,(R Z2906 u128 128)⟩,⟨⟨(R Z651 u69 69),Z3983,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1299,Z2358,(R u57 Z3111 57)⟩,⟨⟨(R u96 Z804 96),Z4152,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1531,(R u57 Z2503 57),Z3331⟩⟩,⟨⟨⟨Z334,Z3644,Z334,Z334⟩,Z999,Z1931,Z2783⟩,⟨⟨Z499,Z3839,Z499,Z499⟩,(R u71 Z1175 71),Z2217,(R u57 Z2925 57)⟩,⟨⟨Z687,Z4013,Z687,Z687⟩,Z1341,Z2380,Z3155⟩,⟨Z866,Z1553,Z2571,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3477,(R u1 Z40 1),(R u1 Z40 1)⟩,Z901,Z1590,Z2629⟩,⟨⟨(R u1 Z389 1),Z3715,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1054,(R (R Z2060 u100 100) u103 103),Z2813⟩,⟨⟨Z570,Z3939,Z570,Z570⟩,(R u96 Z1223 96),(R u37 Z2278 37),(R u57 Z2955 57)⟩,⟨⟨(R u71 Z733 71),(R (R Z4053 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1397,(R Z2434 u103 103),Z3231⟩⟩,⟨⟨⟨Z155,Z3534,Z155,Z155⟩,Z921,Z1729,(R u124 Z2691 124)⟩,⟨⟨Z454,Z3776,Z454,Z454⟩,Z1105,Z2128,Z2863⟩,⟨⟨Z602,Z3963,Z602,Z602⟩,(R u57 Z1254 57),Z2340,(R u121 Z3039 121)⟩,⟨⟨Z776,Z4138,Z776,Z776⟩,Z1507,Z2474,Z3267⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3589,(R Z270 u5 5),(R Z270 u5 5)⟩,Z961,(R u101 Z1891 101),Z2762⟩,⟨⟨Z480,Z3823,Z480,Z480⟩,(R u7 Z1148 7),(R Z2168 u122 122),(R Z2911 u128 128)⟩,⟨⟨Z656,Z3992,Z656,Z656⟩,Z1309,Z2367,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z823 1),Z4157,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1535,(R u121 Z2525 121),Z3336⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3661,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1012,(R u101 Z1935 101),Z2790⟩,⟨⟨Z509,Z3866,Z509,Z509⟩,Z1186,Z2221,(R u57 Z2929 57)⟩,⟨⟨Z700,Z4025,Z700,Z700⟩,Z1358,Z2385,Z3181⟩,⟨Z873,Z1568,(R Z2588 u122 122),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3508,(R u65 Z62 65),(R u65 Z62 65)⟩,Z905,Z1595,Z2645⟩,⟨⟨(R u65 Z422 65),Z3724,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1072 u69 69),(R u57 Z2074 57),(R Z2832 u39 39)⟩,⟨⟨Z576,Z3944,Z576,Z576⟩,Z1227,(R u101 Z2307 101),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z742 71),Z4063,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1469,Z2439,Z3235⟩⟩,⟨⟨⟨Z179,Z3563,Z179,Z179⟩,Z932,(R (R Z1735 u33 33) u36 36),(R u37 Z2719 37)⟩,⟨⟨Z458,Z3783,Z458,Z458⟩,Z1124,Z2139,Z2881⟩,⟨⟨Z612,Z3972,Z612,Z612⟩,(R u121 Z1271 121),Z2344,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨(R u96 Z790 96),Z4142,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1517,(R Z2485 u128 128),Z3318⟩⟩,⟨⟨⟨Z293,Z3610,Z293,Z293⟩,Z970,Z1905,Z2767⟩,⟨⟨Z484,Z3828,Z484,Z484⟩,(R u71 Z1161 71),Z2193,(R u57 Z2917 57)⟩,⟨⟨Z668,Z3997,Z668,Z668⟩,Z1313,Z2372,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z843 65),Z4164,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u96 Z1539 96),Z2557,Z3351⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3668,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1021 u92 92),(R u101 Z1939 101),Z2794⟩,⟨⟨Z525,Z3875,Z525,Z525⟩,Z1198,Z2227,(R u121 Z2938 121)⟩,⟨⟨Z704,Z4032,Z704,Z704⟩,Z1364,Z2392,Z3192⟩,⟨Z878,(R Z1574 u32 32),(R Z2593 u122 122),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R u96 Z1582 96),Z2616⟩,⟨⟨(R u71 Z365 71),Z3692,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1028,Z2026,Z2799⟩,⟨⟨(R Z541 u67 67),Z3880,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1212,(R u124 Z2259 124),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z716 7),Z4042,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1384,Z2411,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3515,(R u65 Z67 65),(R u65 Z67 65)⟩,Z910,(R u96 (R Z1653 u92 92) 96),Z2654⟩,⟨⟨Z443,Z3756,Z443,Z443⟩,Z1080,(R u121 Z2100 121),Z2850⟩,⟨⟨Z590,Z3955,Z590,Z590⟩,(R u57 Z1242 57),Z2329,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u71 Z751 71),(R (R Z4109 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1495,Z2456,Z3257⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3570,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z945,(R (R Z1761 u97 97) u100 100),(R u101 Z2742 101)⟩,⟨⟨Z470,Z3791,Z470,Z470⟩,Z1129,Z2154,Z2889⟩,⟨⟨Z635,Z3979,Z635,Z635⟩,(R u121 Z1280 121),Z2349,Z3105⟩,⟨⟨(R u96 Z800 96),Z4148,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u96 Z1528 96),(R u57 Z2493 57),Z3325⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3633,(R u71 Z321 71),(R u71 Z321 71)⟩,Z995,(R u37 Z1911 37),Z2772⟩,⟨⟨Z494,Z3833,Z494,Z494⟩,(R u71 Z1171 71),Z2201,(R u57 Z2922 57)⟩,⟨⟨Z682,(R (R Z4005 u36 36) u100 100),Z682,Z682⟩,(R (R Z1338 u92 92) u122 122),Z2377,(R u121 Z3144 121)⟩,⟨Z859,Z1544,Z2566,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3458,(R u1 Z36 1),(R u1 Z36 1)⟩,Z895,(R u96 Z1586 96),Z2624⟩,⟨⟨(R u71 Z369 71),Z3710,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1046 u5 5),Z2051,Z2807⟩,⟨⟨Z561,Z3884,Z561,Z561⟩,(R u96 Z1219 96),(R u124 Z2268 124),(R u57 Z2952 57)⟩,⟨⟨(R u7 Z723 7),Z4046,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1391 u92 92),Z2427,Z3220⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R u65 Z71 65),(R u65 Z71 65)⟩,Z916,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u124 Z2682 124)⟩,⟨⟨Z450,Z3762,Z450,Z450⟩,Z1098,Z2117,(R Z2858 u103 103)⟩,⟨⟨(R Z597 u92 92),Z3960,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1250 57),Z2335,(R u121 Z3036 121)⟩,⟨⟨Z769,Z4132,Z769,Z769⟩,Z1500,Z2462,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z265,Z3577,Z265,Z265⟩,Z952,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2757⟩,⟨⟨Z477,Z3818,Z477,Z477⟩,(R u7 Z1141 7),(R Z2164 u122 122),(R Z2907 u128 128)⟩,⟨⟨Z652,(R (R Z3987 u36 36) u100 100),Z652,Z652⟩,Z1300,Z2361,(R u57 Z3112 57)⟩,⟨⟨Z806,Z4153,Z806,Z806⟩,Z1532,(R u121 Z2516 121),Z3332⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3645,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1000,(R u101 Z1932 101),Z2784⟩,⟨⟨Z500,Z3841,Z500,Z500⟩,Z1177,Z2218,(R u57 Z2926 57)⟩,⟨⟨Z691,Z4016,Z691,Z691⟩,Z1346,Z2381,Z3158⟩,⟨Z868,Z1564,Z2579,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3479,(R u1 Z42 1),(R u1 Z42 1)⟩,Z902,Z1591,Z2641⟩,⟨⟨Z410,Z3716,Z410,Z410⟩,Z1056,Z2064,Z2815⟩,⟨⟨Z571,Z3940,Z571,Z571⟩,Z1224,(R u37 Z2291 37),(R u57 Z2956 57)⟩,⟨⟨(R u71 Z736 71),Z4056,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1402,Z2435,Z3232⟩⟩,⟨⟨⟨Z158,Z3536,Z158,Z158⟩,Z922,Z1731,(R Z2696 u100 100)⟩,⟨⟨Z455,Z3778,Z455,Z455⟩,Z1109,Z2132,Z2869⟩,⟨⟨Z605,Z3964,Z605,Z605⟩,(R u121 Z1265 121),Z2341,(R u121 Z3040 121)⟩,⟨⟨(R Z779 u32 32),Z4139,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1508,Z2479,Z3272⟩⟩,⟨⟨⟨Z285,Z3591,Z285,Z285⟩,(R Z964 u67 67),(R u101 Z1892 101),Z2764⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,(R u7 Z1149 7),(R Z2169 u122 122),(R u57 Z2914 57)⟩,⟨⟨Z657,Z3993,Z657,Z657⟩,Z1310,Z2368,(R u57 Z3123 57)⟩,⟨⟨(R u1 Z830 1),Z4160,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1536,(R u121 Z2529 121),Z3337⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3663,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1017 u92 92),(R u101 Z1936 101),Z2791⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,Z1189,Z2222,(R u121 Z2935 121)⟩,⟨⟨Z701,Z4026,Z701,Z701⟩,Z1359,Z2386,Z3182⟩,⟨Z875,Z1569,(R Z2589 u122 122),Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3509,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,Z1597,Z2646⟩,⟨⟨(R u65 Z424 65),Z3733,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1073 u69 69),(R u57 Z2076 57),Z2834⟩,⟨⟨Z577,(R (R Z3948 u36 36) u100 100),Z577,Z577⟩,(R u96 Z1228 96),(R u101 Z2310 101),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z745 71),(R (R Z4105 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1470,Z2440,Z3236⟩⟩,⟨⟨⟨Z181,Z3564,Z181,Z181⟩,Z935,Z1755,Z2722⟩,⟨⟨Z459,Z3784,Z459,Z459⟩,Z1125,Z2140,Z2884⟩,⟨⟨(R Z621 u5 5),Z3974,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1274 121),Z2345,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u96 Z794 96),Z4143,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1518,(R Z2486 u128 128),Z3319⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3612,(R Z295 u69 69),(R Z295 u69 69)⟩,Z977,(R u37 Z1906 37),Z2768⟩,⟨⟨Z485,Z3829,Z485,Z485⟩,(R u71 Z1163 71),Z2194,(R u57 Z2918 57)⟩,⟨⟨Z675,Z3998,Z675,Z675⟩,Z1314,Z2373,(R u121 Z3137 121)⟩,⟨(R u65 Z845 65),(R u96 Z1540 96),Z2562,Z3352⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3670,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1022 u92 92),(R u101 Z1940 101),Z2795⟩,⟨⟨Z529,Z3876,Z529,Z529⟩,Z1201,Z2230,(R u121 Z2939 121)⟩,⟨⟨Z705,Z4033,Z705,Z705⟩,Z1365,Z2394,Z3193⟩,⟨Z879,(R Z1577 u32 32),Z2594,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,Z884,(R u96 Z1583 96),Z2618⟩,⟨⟨(R u71 Z366 71),Z3696,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1030,Z2031,Z2802⟩,⟨⟨(R Z543 u67 67),Z3881,(R Z543 u67 67),(R Z543 u67 67)⟩,(R u96 Z1213 96),(R u124 Z2261 124),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z719 7),Z4043,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1388 u92 92),Z2414,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,Z911,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2660⟩,⟨⟨Z444,Z3758,Z444,Z444⟩,Z1083,(R u121 Z2102 121),(R Z2853 u103 103)⟩,⟨⟨(R Z593 u92 92),Z3956,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1244 57),Z2330,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z758,(R (R Z4110 u36 36) u100 100),Z758,Z758⟩,Z1496,Z2458,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z247,Z3572,Z247,Z247⟩,Z947,Z1765,Z2753⟩,⟨⟨Z472,Z3792,Z472,Z472⟩,(R u7 Z1135 7),Z2156,Z2892⟩,⟨⟨Z644,Z3981,Z644,Z644⟩,Z1288,Z2351,(R u57 Z3106 57)⟩,⟨⟨(R u96 Z801 96),Z4149,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u96 Z1529 96),(R u57 Z2497 57),Z3327⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3635,(R u71 Z330 71),(R u71 Z330 71)⟩,Z996,(R u37 Z1912 37),Z2773⟩,⟨⟨Z496,Z3835,Z496,Z496⟩,(R u71 Z1172 71),Z2203,(R u57 Z2923 57)⟩,⟨⟨Z683,Z4008,Z683,Z683⟩,(R Z1339 u122 122),Z2378,(R u121 Z3149 121)⟩,⟨Z864,Z1546,Z2567,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3463,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,(R u96 Z1588 96),Z2626⟩,⟨⟨(R u71 Z370 71),Z3712,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1049 u5 5),Z2057,Z2808⟩,⟨⟨Z564,Z3885,Z564,Z564⟩,Z1220,(R Z2271 u100 100),(R u57 Z2953 57)⟩,⟨⟨(R u7 Z725 7),Z4048,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1392 u92 92),(R Z2430 u103 103),Z3226⟩⟩,⟨⟨⟨Z87,Z3530,Z87,Z87⟩,Z917,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R u124 Z2684 124)⟩,⟨⟨Z452,Z3763,Z452,Z452⟩,Z1102,Z2122,Z2859⟩,⟨⟨(R Z598 u92 92),Z3961,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1251 57),Z2336,(R u121 Z3037 121)⟩,⟨⟨Z771,Z4134,Z771,Z771⟩,Z1505,Z2465,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z267,Z3578,Z267,Z267⟩,Z956,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2758⟩,⟨⟨Z478,Z3820,Z478,Z478⟩,(R u7 Z1145 7),(R Z2166 u122 122),(R Z2909 u128 128)⟩,⟨⟨Z653,Z3990,Z653,Z653⟩,Z1302,Z2362,(R u57 Z3116 57)⟩,⟨⟨Z811,Z4154,Z811,Z811⟩,Z1533,(R u121 Z2519 121),Z3333⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3647,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1002,(R u101 Z1933 101),Z2786⟩,⟨⟨Z503,Z3854,Z503,Z503⟩,Z1182,Z2219,(R u57 Z2927 57)⟩,⟨⟨Z693,Z4017,Z693,Z693⟩,Z1347,Z2382,Z3179⟩,⟨Z869,Z1565,Z2580,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3500,(R u1 Z43 1),(R u1 Z43 1)⟩,Z903,Z1592,Z2643⟩,⟨⟨(R u65 Z415 65),Z3719,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1058,(R u57 Z2067 57),Z2817⟩,⟨⟨Z572,Z3941,Z572,Z572⟩,(R u96 Z1225 96),Z2299,Z2999⟩,⟨⟨(R u71 Z739 71),Z4057,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1408,Z2436,Z3233⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3545,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z924,Z1732,(R u37 Z2712 37)⟩,⟨⟨Z456,Z3780,Z456,Z456⟩,Z1114,Z2135,Z2875⟩,⟨⟨Z606,(R (R Z3968 u36 36) u100 100),Z606,Z606⟩,(R u121 Z1268 121),Z2342,(R u121 Z3041 121)⟩,⟨⟨(R Z782 u32 32),Z4140,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1509,(R Z2482 u128 128),Z3278⟩⟩,⟨⟨⟨Z287,Z3593,Z287,Z287⟩,(R Z966 u67 67),(R u101 Z1901 101),Z2765⟩,⟨⟨Z482,Z3826,Z482,Z482⟩,Z1151,Z2170,(R u57 Z2915 57)⟩,⟨⟨Z659,Z3994,Z659,Z659⟩,Z1311,Z2369,(R u57 Z3124 57)⟩,⟨⟨Z833,Z4161,Z833,Z833⟩,(R u96 Z1537 96),(R u121 Z2532 121),Z3339⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3665,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1018 u92 92),(R u101 Z1937 101),Z2792⟩,⟨⟨(R Z519 u3 3),Z3873,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1194,Z2223,(R u121 Z2936 121)⟩,⟨⟨Z702,Z4028,Z702,Z702⟩,Z1362,Z2388,Z3183⟩,⟨Z876,Z1571,(R Z2591 u122 122),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3510,(R u65 Z64 65),(R u65 Z64 65)⟩,Z907,Z1598,Z2647⟩,⟨⟨Z436,Z3746,Z436,Z436⟩,(R Z1075 u69 69),(R u57 Z2080 57),Z2837⟩,⟨⟨Z579,Z3951,Z579,Z579⟩,Z1231,(R u101 Z2311 101),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z746 71),(R (R Z4106 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1472,Z2444,Z3237⟩⟩,⟨⟨⟨Z184,Z3566,Z184,Z184⟩,(R Z938 u3 3),Z1758,(R u101 Z2729 101)⟩,⟨⟨Z460,Z3786,Z460,Z460⟩,Z1126,Z2141,Z2885⟩,⟨⟨(R Z625 u5 5),Z3975,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z1276 121),Z2346,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z795,Z4145,Z795,Z795⟩,Z1519,(R Z2487 u128 128),Z3321⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3613,(R Z296 u69 69),(R Z296 u69 69)⟩,Z992,(R u37 Z1908 37),Z2769⟩,⟨⟨Z486,Z3830,Z486,Z486⟩,(R u71 Z1165 71),Z2195,(R u57 Z2919 57)⟩,⟨⟨Z678,Z3999,Z678,Z678⟩,Z1331,Z2374,(R u121 Z3138 121)⟩,⟨(R u65 Z847 65),(R u96 Z1541 96),Z2563,Z3353⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3679,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1023,(R u101 Z1941 101),Z2796⟩,⟨⟨Z535,Z3877,Z535,Z535⟩,(R Z1203 u32 32),Z2236,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z710 7),Z4034,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1366,Z2401,Z3204⟩,⟨Z880,(R Z1578 u32 32),Z2606,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,(R u96 Z1584 96),Z2619⟩,⟨⟨(R u71 Z367 71),Z3707,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1032,(R (R Z2033 u36 36) u39 39),Z2803⟩,⟨⟨(R Z545 u67 67),Z3882,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1215,Z2262,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z720 7),Z4044,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1389 u92 92),Z2418,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R u65 Z69 65),(R u65 Z69 65)⟩,Z912,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R u124 Z2675 124)⟩,⟨⟨Z446,Z3759,Z446,Z446⟩,Z1087,(R u121 Z2106 121),(R Z2855 u103 103)⟩,⟨⟨(R Z595 u92 92),Z3958,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1245 57),Z2332,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z759,(R (R Z4112 u36 36) u100 100),Z759,Z759⟩,Z1497,Z2460,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z261,Z3574,Z261,Z261⟩,Z948,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2754⟩,⟨⟨Z473,Z3801,Z473,Z473⟩,(R u7 Z1137 7),Z2158,Z2904⟩,⟨⟨(R Z647 u69 69),Z3982,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1296,Z2356,(R u57 Z3110 57)⟩,⟨⟨(R u96 Z803 96),Z4151,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u96 Z1530 96),(R u57 Z2499 57),Z3328⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3641,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z997,(R u37 Z1913 37),Z2781⟩,⟨⟨Z497,Z3837,Z497,Z497⟩,(R u71 Z1174 71),Z2205,(R u57 Z2924 57)⟩,⟨⟨Z685,Z4012,Z685,Z685⟩,(R (R Z1340 u92 92) u122 122),Z2379,(R u121 Z3150 121)⟩,⟨Z865,Z1551,Z2570,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3469,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,(R u96 Z1589 96),Z2627⟩,⟨⟨Z386,Z3713,Z386,Z386⟩,Z1051,(R (R Z2059 u100 100) u103 103),Z2811⟩,⟨⟨Z569,Z3886,Z569,Z569⟩,(R u96 Z1222 96),Z2276,(R u57 Z2954 57)⟩,⟨⟨Z728,Z4049,Z728,Z728⟩,Z1396,(R Z2432 u103 103),Z3227⟩⟩,⟨⟨⟨Z152,Z3531,Z152,Z152⟩,Z919,Z1712,(R u124 Z2688 124)⟩,⟨⟨Z453,Z3775,Z453,Z453⟩,Z1103,Z2124,Z2862⟩,⟨⟨Z599,Z3962,Z599,Z599⟩,(R u57 Z1253 57),Z2339,(R u121 Z3038 121)⟩,⟨⟨Z773,Z4136,Z773,Z773⟩,Z1506,Z2468,Z3266⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3579,(R Z269 u5 5),(R Z269 u5 5)⟩,Z958,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2760⟩,⟨⟨Z479,Z3821,Z479,Z479⟩,(R u7 Z1146 7),(R Z2167 u122 122),(R Z2910 u128 128)⟩,⟨⟨Z654,Z3991,Z654,Z654⟩,Z1305,Z2365,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z814 1),Z4156,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1534,(R u121 Z2523 121),Z3335⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3651,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1003,(R u101 Z1934 101),Z2788⟩,⟨⟨Z505,Z3861,Z505,Z505⟩,Z1183,Z2220,(R u57 Z2928 57)⟩,⟨⟨Z699,(R (R Z4022 u36 36) u100 100),Z699,Z699⟩,Z1353,Z2383,Z3180⟩,⟨Z871,Z1566,Z2583,Z3390⟩⟩⟩,⟨⟨⟨⟨Z61,Z3501,Z61,Z61⟩,Z904,Z1594,Z2644⟩,⟨⟨(R u65 Z418 65),Z3722,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1067,(R u57 Z2070 57),(R Z2829 u39 39)⟩,⟨⟨Z573,Z3943,Z573,Z573⟩,(R u96 Z1226 96),(R u101 Z2304 101),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z740 71),Z4061,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1447,Z2437,Z3234⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3546,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z926,(R (R Z1734 u33 33) u36 36),(R u37 Z2716 37)⟩,⟨⟨Z457,Z3782,Z457,Z457⟩,Z1123,Z2138,Z2880⟩,⟨⟨Z609,Z3971,Z609,Z609⟩,(R u121 Z1270 121),Z2343,(R u124 Z3086 124)⟩,⟨⟨(R u96 Z787 96),Z4141,(R u96 Z787 96),(R u96 Z787 96)⟩,Z1510,(R Z2484 u128 128),Z3317⟩⟩,⟨⟨⟨Z290,Z3596,Z290,Z290⟩,(R Z969 u67 67),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2766⟩,⟨⟨Z483,Z3827,Z483,Z483⟩,(R u71 Z1158 71),Z2191,(R u57 Z2916 57)⟩,⟨⟨Z664,Z3995,Z664,Z664⟩,Z1312,Z2371,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z840 65),Z4163,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u96 Z1538 96),Z2541,Z3341⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3666,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1020 u92 92),(R u101 Z1938 101),Z2793⟩,⟨⟨Z522,Z3874,Z522,Z522⟩,Z1195,Z2224,(R u121 Z2937 121)⟩,⟨⟨Z703,Z4029,Z703,Z703⟩,Z1363,Z2389,Z3184⟩,⟨Z877,Z1572,(R Z2592 u122 122),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3512,(R u65 Z65 65),(R u65 Z65 65)⟩,Z908,Z1605,Z2648⟩,⟨⟨Z440,Z3752,Z440,Z440⟩,Z1076,(R u121 Z2093 121),Z2841⟩,⟨⟨Z581,Z3952,Z581,Z581⟩,Z1235,(R u101 Z2316 101),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z748 71),(R (R Z4107 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1484,Z2446,Z3251⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3568,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R Z940 u3 3),(R (R Z1759 u97 97) u100 100),(R u101 Z2736 101)⟩,⟨⟨Z467,Z3787,Z467,Z467⟩,Z1127,Z2142,Z2886⟩,⟨⟨Z628,Z3976,Z628,Z628⟩,(R u121 Z1277 121),Z2347,(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨(R u96 Z796 96),Z4146,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1520,Z2488,Z3322⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3620,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z993,(R u37 Z1909 37),Z2770⟩,⟨⟨Z488,Z3831,Z488,Z488⟩,(R u71 Z1167 71),Z2197,(R u57 Z2920 57)⟩,⟨⟨Z679,Z4000,Z679,Z679⟩,(R (R Z1336 u92 92) u122 122),Z2375,(R u121 Z3142 121)⟩,⟨(R u65 Z849 65),(R u96 Z1542 96),Z2564,Z3372⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3689,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1025,Z2011,Z2797⟩,⟨⟨Z538,Z3878,Z538,Z538⟩,Z1209,(R u124 Z2252 124),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z713 7),(R (R Z4038 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1367,(R Z2404 u39 39),(R (R Z3205 u122 122) u128 128)⟩,⟨Z881,(R u96 Z1580 96),Z2610,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446896 ok2446896)
