import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2369359 : Store4 := (node (node (node (node (node (lf 1335429) (lf 855786745484361882) (lf 2007251) (lf 1335429)) (node (lf 1253401) (lf 1026937276964839556) (lf 3391797) (lf 1253401)) (node (lf 1351717) (lf 16846135515) (lf 138548935098396) (lf 1351717)) (node (lf 16040452263) (lf 1099008066820260004) (lf 16040452263) (lf 16040452263))) (node (node (lf 110512261177481) (lf 68723839311925) (lf 16980599019) (lf 110512261177481)) (node (lf 1286173) (lf 15906513101) (lf 3490133) (lf 1286173)) (node (lf 99517413499013) (lf 121510733455517) (lf 131952938975276) (lf 99517413499013)) (node (lf 132503030833297) (lf 598057) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 14026940553) (lf 12953575583) (lf 1153060609606910172) (lf 14026940553)) (node (lf 12819095703) (lf 1745107) (lf 3539325) (lf 12819095703)) (node (lf 101716168319113) (lf 9298167940976408625308) (lf 123158187999296) (lf 101716168319113)) (node (lf 12550824083) (lf 139104127639781) (lf 12550824083) (lf 12550824083))) (node (node (lf 99516339626131) (lf 9445602264933327044768) (lf 17249050817) (lf 99516339626131)) (node (lf 123705863938201) (lf 14564253847) (lf 102264782405656) (lf 123705863938201)) (node (lf 1417261) (lf 141302345474209) (lf 131956697071716) (lf 1417261)) (node (lf 104465954128022) (lf 9298240007367613317292) (lf 104465954128022) (lf 104465954128022)))) (node (node (node (lf 13221568645) (lf 1126002723126591642) (lf 2056371) (lf 13221568645)) (node (lf 18790744089) (lf 972891882211819716) (lf 3359035) (lf 18790744089)) (node (lf 95119098552483) (lf 9224371956933029675162) (lf 109962437656616) (lf 95119098552483)) (node (lf 62126769446953) (lf 1099008066820014244) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 900812294652502148) (lf 68723570810925) (lf 2056411) (lf 900812294652502148)) (node (lf 121506572230797) (lf 14832738445) (lf 3440993) (lf 121506572230797)) (node (lf 8412526037914533249156) (lf 123709890928797) (lf 109963242962996) (lf 8412526037914533249156)) (node (lf 132504104607889) (lf 15906726059) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 7674638256168252833928) (lf 12819325103) (lf 17248936127) (lf 7674638256168252833928)) (node (lf 1318945) (lf 1728659) (lf 1376296) (lf 1318945)) (node (lf 828755251310133384) (lf 15101321375) (lf 116561655005256) (lf 828755251310133384)) (node (lf 169328347742228) (lf 132507057823949) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 99516071190661) (lf 117111747322053) (lf 141304224686305) (lf 99516071190661)) (node (lf 106113677861009) (lf 118761350283414) (lf 125354526933016) (lf 106113677861009)) (node (lf 95119232770189) (lf 9445746397716005126304) (lf 95119232770189) (lf 95119232770189)) (node (lf 12953526453) (lf 16175194287) (lf 12953526453) (lf 12953526453)))) (node (node (node (lf 13221798021) (lf 68723839311931) (lf 1126034062429536434) (lf 13221798021)) (node (lf 7969822190145161576596) (lf 181426532859980) (lf 3408193) (lf 7969822190145161576596)) (node (lf 125905692565667) (lf 53332555767837) (lf 131952670539816) (lf 125905692565667)) (node (lf 106114751783081) (lf 15168225446) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 112710479126669) (lf 21341134906) (lf 2072701) (lf 112710479126669)) (node (lf 990879889489084564) (lf 114912724066449) (lf 3285391) (lf 990879889489084564)) (node (lf 1384615) (lf 139103053717709) (lf 109963645616186) (lf 1384615)) (node (lf 1482931) (lf 1941613) (lf 1482931) (lf 1482931))) (node (node (lf 1220629) (lf 1581121) (lf 140754267521246) (lf 1220629)) (node (lf 53330676293657) (lf 186922681532436) (lf 1572928) (lf 53330676293657)) (node (lf 102816082665643) (lf 1585320401457348640) (lf 138551887888456) (lf 102816082665643)) (node (lf 1098979476296319124) (lf 132507057627309) (lf 1098979476296319124) (lf 1098979476296319124))) (node (node (lf 117110136348821) (lf 117111478853765) (lf 3514795) (lf 117110136348821)) (node (lf 8265006124671624773784) (lf 14564368585) (lf 98966515908636) (lf 8265006124671624773784)) (node (lf 1062946280693907596) (lf 15772459235) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12953526425) (lf 132507191877809) (lf 12953526425) (lf 12953526425)))) (node (node (node (lf 110510650499205) (lf 68723570860077) (lf 16443547861) (lf 110510650499205)) (node (lf 120407060603027) (lf 15705260236) (lf 3547567) (lf 120407060603027)) (node (lf 125905692598437) (lf 123709890978005) (lf 109962706092076) (lf 125905692598437)) (node (lf 97318390276241) (lf 827433) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 1433745) (lf 12953575599) (lf 1711436585126035516) (lf 1433745)) (node (lf 10805829783) (lf 123709085524113) (lf 3391869) (lf 10805829783)) (node (lf 3288670245) (lf 9298167940976811344076) (lf 131953878499386) (lf 3288670245)) (node (lf 1532083) (lf 68726792233005) (lf 1532083) (lf 1532083))) (node (node (lf 46732801187861) (lf 869299194036617376) (lf 140753462083774) (lf 46732801187861)) (node (lf 106113677910169) (lf 9002984002601856041108) (lf 1867876) (lf 106113677910169)) (node (lf 102816082649251) (lf 141302345490653) (lf 138552693194836) (lf 102816082649251)) (node (lf 12819308711) (lf 139104127393965) (lf 12819308711) (lf 12819308711))) (node (node (lf 10671562903) (lf 125908377182341) (lf 3490073) (lf 10671562903)) (node (lf 11476967587) (lf 123709622493385) (lf 116558702215196) (lf 11476967587)) (node (lf 12819243183) (lf 15772442787) (lf 12819243183) (lf 12819243183)) (node (lf 1531963) (lf 9445818464107209818288) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 10872832132) (lf 1126004372998078634) (lf 2007219) (lf 10872832132)) (node (lf 153933775577108) (lf 1646791) (lf 3424565) (lf 153933775577108)) (node (lf 29140078370853) (lf 14832853147) (lf 94569274638376) (lf 29140078370853)) (node (lf 1450033) (lf 1062975421309026468) (lf 1450033) (lf 1450033))) (node (node (lf 110512261243017) (lf 35738221912093) (lf 16980599003) (lf 110512261243017)) (node (lf 121506840682651) (lf 14832738501) (lf 3539285) (lf 121506840682651)) (node (lf 125906229502117) (lf 139103053766813) (lf 138550008840236) (lf 125906229502117)) (node (lf 106114751733905) (lf 7315742763) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 11879587985) (lf 12819325103) (lf 1139548161054703836) (lf 11879587985)) (node (lf 14966579351) (lf 14698586323) (lf 3383707) (lf 14966579351)) (node (lf 6789194545579406164104) (lf 1826911) (lf 125357211287616) (lf 6789194545579406164104)) (node (lf 1482805) (lf 130307900350637) (lf 1482805) (lf 1482805))) (node (node (lf 117110136283283) (lf 1153027619828400288) (lf 17248952545) (lf 117110136283283)) (node (lf 106113677893777) (lf 14161600663) (lf 105563317338136) (lf 106113677893777)) (node (lf 59926403964965) (lf 9445746397716005191888) (lf 138553766936676) (lf 59926403964965)) (node (lf 101167016493206) (lf 16175194347) (lf 101167016493206) (lf 101167016493206)))) (node (node (node (lf 11074117765) (lf 35738222026805) (lf 1859795) (lf 11074117765)) (node (lf 153933775577108) (lf 936859236700815496) (lf 3211583) (lf 153933775577108)) (node (lf 99517145063587) (lf 1810525) (lf 116559507521576) (lf 99517145063587)) (node (lf 1369155862660481064) (lf 16040648871) (lf 1369155862660481064) (lf 1369155862660481064))) (node (node (lf 1155085) (lf 68723570810909) (lf 2056379) (lf 1155085)) (node (lf 121506840682645) (lf 8707854109071898083468) (lf 3490145) (lf 121506840682645)) (node (lf 11342766243) (lf 139103322218701) (lf 125356405981236) (lf 11342766243)) (node (lf 7084346957107568115856) (lf 16040943843) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 10134659219) (lf 12819325087) (lf 16846282943) (lf 10134659219)) (node (lf 35736342732825) (lf 1744981) (lf 1409068) (lf 35736342732825)) (node (lf 828759099802173576) (lf 1827035) (lf 123158724870216) (lf 828759099802173576)) (node (lf 134702591025301) (lf 132507057823917) (lf 134702591025301) (lf 134702591025301))) (node (node (lf 117108257235077) (lf 125907840344261) (lf 1157563658807279808) (lf 117108257235077)) (node (lf 123708011454617) (lf 122060287819926) (lf 131951596797976) (lf 123708011454617)) (node (lf 130303739125901) (lf 9445746397715736690848) (lf 130303739125901) (lf 130303739125901)) (node (lf 12416622761) (lf 1958123) (lf 12416622761) (lf 12416622761)))) (node (node (node (lf 7231862348606289805445) (lf 33539064504365) (lf 16980549861) (lf 7231862348606289805445)) (node (lf 7969822190145161576584) (lf 1794253) (lf 3440961) (lf 7969822190145161576584)) (node (lf 125906229436579) (lf 68725987057693) (lf 138549740404776) (lf 125906229436579)) (node (lf 132503030849705) (lf 15973531814) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 95118293049477) (lf 12953575611) (lf 208915598770268) (lf 95118293049477)) (node (lf 990879889489084556) (lf 132506252353741) (lf 3449251) (lf 990879889489084556)) (node (lf 1368227) (lf 121510330736797) (lf 116560715481146) (lf 1368227)) (node (lf 12550840499) (lf 68726792478765) (lf 12550840499) (lf 12550840499))) (node (node (lf 29139004497941) (lf 1441187619047702576) (lf 140754267521214) (lf 29139004497941)) (node (lf 88521357631641) (lf 9003002018649834406084) (lf 1638472) (lf 88521357631641)) (node (lf 129204361732267) (lf 1585320401457250336) (lf 123159530176596) (lf 129204361732267)) (node (lf 9002839869819446395028) (lf 139104127590605) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 117110136283269) (lf 125907571875973) (lf 3547567) (lf 117110136283269)) (node (lf 8265006124671624741008) (lf 15101272265) (lf 102265050841116) (lf 8265006124671624741008)) (node (lf 1062946280693858444) (lf 15369789603) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12416524441) (lf 1153054011731837136) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 92919001325701) (lf 68723570860061) (lf 16443547829) (lf 92919001325701)) (node (lf 120409073885339) (lf 7315628109) (lf 3195211) (lf 120409073885339)) (node (lf 99517145063557) (lf 139103322218715) (lf 116559775957036) (lf 99517145063557)) (node (lf 132503030833321) (lf 6778593321) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 11678236816) (lf 12953575583) (lf 9445872513900345131228) (lf 11678236816)) (node (lf 12819112095) (lf 132505178546321) (lf 3416479) (lf 12819112095)) (node (lf 101716705222823) (lf 8265136760400524181660) (lf 138550948364346) (lf 101716705222823)) (node (lf 1466531) (lf 110016382146554406048989228) (lf 1466531) (lf 1466531))) (node (node (lf 86321931657363) (lf 1153027620231119024) (lf 137454927200446) (lf 86321931657363)) (node (lf 123708011454623) (lf 9003002017000365523092) (lf 1966192) (lf 123708011454623)) (node (lf 129205167022243) (lf 123710025212065) (lf 125359358771296) (lf 129205167022243)) (node (lf 12819308695) (lf 9298240007368016167084) (lf 12819308695) (lf 12819308695))) (node (node (lf 1253527) (lf 1026937276964864197) (lf 3522841) (lf 1253527)) (node (lf 11476983971) (lf 6241869851) (lf 123155772080156) (lf 11476983971)) (node (lf 11745452199) (lf 1876069) (lf 11745452199) (lf 11745452199)) (node (lf 1414164371881812010) (lf 1153054011731607728) (lf 1414164371881812010) (lf 1414164371881812010))))) (node (node (node (node (lf 10000343173) (lf 1126004372998078618) (lf 2056419) (lf 10000343173)) (node (lf 153933775577108) (lf 1646665) (lf 3506485) (lf 153933775577108)) (node (lf 55528894308389) (lf 14698569883) (lf 102265856147496) (lf 55528894308389)) (node (lf 35737416605737) (lf 1099004218327990436) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 756688309946753156) (lf 68723839311917) (lf 16980598971) (lf 756688309946753156)) (node (lf 86322065875085) (lf 15906480325) (lf 3318163) (lf 86322065875085)) (node (lf 125905692565637) (lf 123709890928845) (lf 102266661453876) (lf 125905692565637)) (node (lf 132504104607913) (lf 16040960235) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 14027071633) (lf 12819325087) (lf 1153060609204256988) (lf 14027071633)) (node (lf 14966841503) (lf 14295916691) (lf 1245208) (lf 14966841503)) (node (lf 828759099802173604) (lf 15101321435) (lf 131954281152576) (lf 828759099802173604)) (node (lf 169328817643556) (lf 139104127639725) (lf 169328817643556) (lf 169328817643556))) (node (node (lf 86321931657349) (lf 1613893) (lf 17248952513) (lf 86321931657349)) (node (lf 123705863938193) (lf 122060287918278) (lf 109961363914776) (lf 123705863938193)) (node (lf 90673421238059478307602444) (lf 8302034753247350751392) (lf 138554572243056) (lf 90673421238059478307602444)) (node (lf 104465954029718) (lf 16175194347) (lf 104465954029718) (lf 104465954029718)))) (node (node (node (lf 11074183301) (lf 35738222026797) (lf 1859763) (lf 11074183301)) (node (lf 6789122479188201341064) (lf 972888033719779464) (lf 3277119) (lf 6789122479188201341064)) (node (lf 125905424130211) (lf 68725718605909) (lf 123156577386536) (lf 125905424130211)) (node (lf 106114751783085) (lf 15973761222) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 86321394720901) (lf 68723570745373) (lf 16846250171) (lf 86321394720901)) (node (lf 121506840682637) (lf 1712209) (lf 3514795) (lf 121506840682637)) (node (lf 11342766243) (lf 123709890863261) (lf 131953475846196) (lf 11342766243)) (node (lf 8855301943827497320616) (lf 16040943787) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 10403094675) (lf 1564847) (lf 16846151871) (lf 10403094675)) (node (lf 53328528777241) (lf 186923151433796) (lf 1474612) (lf 53328528777241)) (node (lf 828759099802157192) (lf 1826975) (lf 125357748158536) (lf 828759099802157192)) (node (lf 828761849185206420) (lf 139104396091597) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 99516339626117) (lf 112713432342661) (lf 3416479) (lf 99516339626117)) (node (lf 123708011454609) (lf 122059885166742) (lf 92369446043676) (lf 123708011454609)) (node (lf 792728653582860428) (lf 9445746396616225063072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12416622745) (lf 1958063) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 84122371432581) (lf 33539064504349) (lf 16980549845) (lf 84122371432581)) (node (lf 102815008792731) (lf 1925325) (lf 3506497) (lf 102815008792731)) (node (lf 99517413531813) (lf 68725718556749) (lf 102266124582956) (lf 99517413531813)) (node (lf 132504104607919) (lf 925797) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 112711552966797) (lf 106115691405471) (lf 208915598770236) (lf 112711552966797)) (node (lf 990878240020267148) (lf 123709085556881) (lf 3219847) (lf 990878240020267148)) (node (lf 1433767) (lf 139103053717661) (lf 123157785346106) (lf 1433767)) (node (lf 12148170915) (lf 68727060930661) (lf 12148170915) (lf 12148170915))) (node (node (lf 46731190542357) (lf 1441187619047702560) (lf 140754267390142) (lf 46731190542357)) (node (lf 106113677910173) (lf 8117540287063797563540) (lf 1736788) (lf 106113677910173)) (node (lf 102815948431523) (lf 123710025212121) (lf 125358553464916) (lf 102815948431523)) (node (lf 1098977826827436180) (lf 139104127590573) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 7822230218758660702340) (lf 125908377247941) (lf 3408153) (lf 7822230218758660702340)) (node (lf 8265006124671490523280) (lf 15101272217) (lf 105563585773596) (lf 8265006124671490523280)) (node (lf 11879702699) (lf 1925347) (lf 11879702699) (lf 11879702699)) (node (lf 101716973658265) (lf 1153054011731837104) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 110512261111941) (lf 35738221977645) (lf 16443416757) (lf 110512261111941)) (node (lf 981871590655615122) (lf 14027432133) (lf 3293515) (lf 981871590655615122)) (node (lf 125906229469349) (lf 123709890977949) (lf 123156845821996) (lf 125906229469349)) (node (lf 106114751766673) (lf 925769) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 14026940557) (lf 1581247) (lf 1153060609606975724) (lf 14026940557)) (node (lf 10671579287) (lf 132506252353681) (lf 3441021) (lf 10671579287)) (node (lf 97318121824393) (lf 9298167940976811344028) (lf 109964048269376) (lf 97318121824393)) (node (lf 1466515) (lf 139104396091627) (lf 1466515) (lf 1466515))) (node (node (lf 99516071190675) (lf 1153027620231119008) (lf 17249050865) (lf 99516071190675)) (node (lf 88521223381137) (lf 9003002018649834291348) (lf 2064508) (lf 88521223381137)) (node (lf 1053937981860438178) (lf 141302345474265) (lf 131956428636256) (lf 1053937981860438178)) (node (lf 12819161239) (lf 8855504637150434525356) (lf 12819161239) (lf 12819161239))) (node (node (lf 1237139) (lf 954875284611965060) (lf 3522861) (lf 1237139)) (node (lf 15235113123) (lf 14967087323) (lf 125354795368476) (lf 15235113123)) (node (lf 12819226795) (lf 7315693637) (lf 12819226795) (lf 12819226795)) (node (lf 1414164371881811994) (lf 2056437) (lf 1414164371881811994) (lf 1414164371881811994))))) (node (node (node (node (lf 11074084997) (lf 1126004372998013082) (lf 2056403) (lf 11074084997)) (node (lf 18790686740) (lf 119310502109321) (lf 3522869) (lf 18790686740)) (node (lf 55528894341157) (lf 16846119067) (lf 105564391079976) (lf 55528894341157)) (node (lf 62126769446957) (lf 9003074083391570215076) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 900803498022609028) (lf 68723839311901) (lf 2056427) (lf 900803498022609028)) (node (lf 121506572230805) (lf 15906611405) (lf 3408225) (lf 121506572230805)) (node (lf 125906229436549) (lf 139103322218709) (lf 105565196386356) (lf 125906229436549)) (node (lf 132503030800529) (lf 15906726115) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 14027202705) (lf 1564859) (lf 17249034463) (lf 14027202705)) (node (lf 8191210140627843104918) (lf 1794259) (lf 1277980) (lf 8191210140627843104918)) (node (lf 792726454291169416) (lf 1843423) (lf 138551351017536) (lf 792726454291169416)) (node (lf 169328817643540) (lf 139104396091621) (lf 169328817643540) (lf 169328817643540))) (node (node (lf 99516339658901) (lf 55531042054213) (lf 17248821441) (lf 99516339658901)) (node (lf 123708011454621) (lf 122060287918230) (lf 123155503644696) (lf 123708011454621)) (node (lf 97318390292645) (lf 9445746397716005191840) (lf 97318390292645) (lf 97318390292645)) (node (lf 104465551376534) (lf 1974511) (lf 104465551376534) (lf 104465551376534)))) (node (node (node (lf 13221666949) (lf 35738222026781) (lf 1728691) (lf 13221666949)) (node (lf 7969714099905612644488) (lf 972891882211803272) (lf 3375425) (lf 7969714099905612644488)) (node (lf 99517413499043) (lf 68725987057749) (lf 125355600674856) (lf 99517413499043)) (node (lf 132503030849709) (lf 15973761190) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 95118293082253) (lf 1564735) (lf 16846119099) (lf 95118293082253)) (node (lf 720662262378037388) (lf 132505178579145) (lf 3309933) (lf 720662262378037388)) (node (lf 11745435815) (lf 139103322218653) (lf 105565599039546) (lf 11745435815)) (node (lf 8855301943827363070096) (lf 9224444023324234498218) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 14161191059) (lf 1564831) (lf 16040845503) (lf 14161191059)) (node (lf 53330676293661) (lf 186923151433748) (lf 1523770) (lf 53330676293661)) (node (lf 1400875) (lf 1843297) (lf 131954818023496) (lf 1400875)) (node (lf 1098979476296319140) (lf 139104396091565) (lf 1098979476296319140) (lf 1098979476296319140))) (node (node (lf 117108525670533) (lf 125908377215173) (lf 3449251) (lf 117108525670533)) (node (lf 7084274890716363292816) (lf 15101272277) (lf 94568469331996) (lf 7084274890716363292816)) (node (lf 1062946280693907620) (lf 1876195) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12953526441) (lf 1974385) (lf 12953526441) (lf 12953526441)))) (node (node (node (lf 92918464454789) (lf 68723570860085) (lf 16980549813) (lf 92918464454789)) (node (lf 102814874558611) (lf 1925339) (lf 3522881) (lf 102814874558611)) (node (lf 95119098552453) (lf 68725718556701) (lf 105564659515436) (lf 95119098552453)) (node (lf 106114751766697) (lf 827465) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 1302673) (lf 12953575611) (lf 208915598639164) (lf 1302673)) (node (lf 990879889489035404) (lf 132506252353737) (lf 3375485) (lf 990879889489035404)) (node (lf 1384489) (lf 139103053652125) (lf 125356808634426) (lf 1384489)) (node (lf 12148170899) (lf 68727060930605) (lf 12148170899) (lf 12148170899))) (node (node (lf 46732801155093) (lf 1441187618913386528) (lf 1153058959534047422) (lf 46732801155093)) (node (lf 123705863954589) (lf 9003002018649834406036) (lf 1835104) (lf 123705863954589)) (node (lf 129205167038635) (lf 123710025212113) (lf 131955623329876) (lf 129205167038635)) (node (lf 1098979476296204436) (lf 130307497500845) (lf 1098979476296204436) (lf 1098979476296204436))) (node (node (lf 10268893331) (lf 125907840311429) (lf 3424537) (lf 10268893331)) (node (lf 11208532131) (lf 14564270233) (lf 109961632350236) (lf 11208532131)) (node (lf 11879702695) (lf 1859747) (lf 11879702695) (lf 11879702695)) (node (lf 106115288604825) (lf 1085498367919390896) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 92919001391241) (lf 35738221977629) (lf 2072827) (lf 92919001391241)) (node (lf 981886983952621714) (lf 14832771277) (lf 3424597) (lf 981886983952621714)) (node (lf 125905424130181) (lf 139103053766869) (lf 125355869110316) (lf 125905424130181)) (node (lf 132504104607917) (lf 925737) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 11879456905) (lf 12953575599) (lf 1153060609606975708) (lf 11879456905)) (node (lf 14966579355) (lf 1008921229187940496) (lf 3506557) (lf 14966579355)) (node (lf 101716168335497) (lf 9298154428528259072156) (lf 116561118134336) (lf 101716168335497)) (node (lf 12550824099) (lf 132507057873069) (lf 12550824099) (lf 12550824099))) (node (node (lf 117108257235091) (lf 1153027620231053472) (lf 17249050849) (lf 117108257235091)) (node (lf 106113677893785) (lf 14564352199) (lf 92369177608216) (lf 106113677893785)) (node (lf 1053944579064422562) (lf 141302345474257) (lf 138553498501216) (lf 1053944579064422562)) (node (lf 104465954128038) (lf 9298240007368015970476) (lf 104465954128038) (lf 104465954128038))) (node (node (lf 1302679) (lf 1026937276696404100) (lf 3260721) (lf 1302679)) (node (lf 8338730055520019054755) (lf 14832853203) (lf 131951865233436) (lf 8338730055520019054755)) (node (lf 16040452267) (lf 1099008066820260036) (lf 16040452267) (lf 16040452267)) (node (lf 105015911211163) (lf 2007267) (lf 105015911211163) (lf 105015911211163))))))
set_option maxRecDepth 524288 in
private def p2369359 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3d607a82dc85ff03a417a8339055202bc2e2817085eb0c0c13180af006616e2131c30106060812130c049055200bc19f423f87ce0fea109c5bd0076063412f41f785060b920c9c42d0531046601980a90b72082207bc119070503ae0f084030b2218cc004838481bf037c07580e881b316440f140d385fe0bf4172405b8b1a13b200fc05b003e036407b850701a604f62318107873e1512069c05b003e036407b850704520c2c083824701a5041e00f80d901ee171c02d850704520c2c21580d381a614ba07bc46701d607c411e825c81b3016c00f862704520c2c27184df08ce08f41a3845508561384069c6230425016e00f862700b6034c271823d03de036422a840903be04bc076825c81b30d6c1a482610346169a069c1f305ea0d1c03d813105ce103c0f14091849a093c01d405b88ce0d741b084e303e604c4048402387ca0a6200fc62706160b2c21880e90682008c06c810709c6141c00f81a70326034c09e401f83e607dc126824f0c3600ec032805b003e03dc00141f783e618b209ec1f3034e064c01d824f00f207940f0813d0b220194046410788620b2c1858341020e08fc0fb8341099107de23281f7034a098a11fc46509be069411e825e820f119407480e301aa037c26f81a500760cf411f83e907920ce42b682fd08ad0366011830b0c4e08a41c480d9020e13a206cc46506160d0425980d90a1d12ce1148106871308a42a18107820e15fa011c30b004615141c4849f872a150a1c4c3410a0e0e742f0853c804710c416581610c620c2c3138229004613ac1db84390afe12f4259849f0202041c274838304ca0b32011c43105960584318830b068208a431a8101004607c411e838304ca0e241db84390c6f12f4259849f05990e26316851087070e241ff83828047041c08083410a1e07dc2b0839d0262153401181488c6b0c2c114857e8c6716440328007011918c615383df0c5f0a5c19c462b803e00ea2bfc62303890d0611486230afd0cf601d83e907e903a61a08293067903660fb823d01d218ac097803b01b20972316c1310c5701ec0f245e9803a17a2314c36f0c31189e1148057038e0c2c02b86128c4b071c311c48301ea10da310c3ad02b9187e0ab82988c3b055407f461b849e093401d81a701ba007c04681dd0295177e1ff85de8c330f9c1c6461786ee104230ac1c70c27161c167461185820b6a307c313086d1836029846c8c17015c236460983660752303c0890842095a16ec217086d022e02b808a85ab0b5420082dc8c0b0c3c16744ad842e071a11ac235012a080223cc4ad08f111de259847689030144045447388e611ea236c1c7090211b4301c47501150db620383fd06da0a7416946018262077a2ffc12303a917f603e81e28bf701ec17445f981a202122fbc07b03e607822fac101039117ce02b82d0825704ac0ef45f1841a094a2d2c03502e515d61398384884315d423b4213842615fa08fc5e7023e05241c08385054a002413e4093823e1692048c07b03c6024404980050b21075e1b7859c839b073420181d681e303c421e82a3084117be0dc8233040917b615383a9053103a607481a303ee09822f5c1b3039d17a608f8148824b010c01d4111824a044400145a986de16a213ac2750531179e20c811f04f20e122f2c0ed06d1178e0c9803a8bbb178c2ee84fe8bc70e541cf839d09fa13b427b85e186de0a0c2efc131072117762ee85df09ed01ae03582d88bbf0f9c141838d07260dbc09884fd073213b22eec3a1072e13b427e836f07ce04c41c745db880a114a0d4c41f0b5d06560d48195007517661e68298884701ec2d640f5896612f2078c441087e0ef41e68422806f03c401b80f481a7034c01d45d788060ff401785d4888b12cc24f444188820ff422245d58486174e01d8245812a0914102424382a2090a2e2c1510b891746137837e8977118425d449b89360a42121c2430405173e1a484548b9b157c112851c8b970924125803a8b93117c2e3c34708a916460dd85908b8b025401d45c38212050a0bec09b053102ee1028209017605f22e0c1d1039e01842b544218842108e21182988b3313ec28084ef08be16622dfc21d041614522dec23f029b090401d40f7829603dc0a645bb843a088429145b9838206fc001417d82fa00ea2dbc59b04ad16d61b7837e8b67105c0e745b187d200ea2d7c3e708a516b614182e88b33107c2cc45ab883216a61378384897f08f422944ad895a12fa0bcc179017600ea2d3c1910075169608680028b47042c0e745a1836a073a2cfc3cf0879166620a85988b3b0a0c1c8405d836e01740e8459b8ade124202fc05f0005163e1e0858e8b3310f421f83c50ae512ee20f843c895712b425544b986a212e425d84a680c7018c001459786de0e3a2cac113024e000a2c9c06300e6000a2c8c1bd0005163e1e982988b1b0cb418e82988b1711cc243458985820b92043c087090212ec23a458788e212122c1c3850b060e022c2c317086d160e152827c8b0300bc0b9457f82060712076c0db01da00ea250c46f097911c623884a08afb0c642bdc325053115e625d84b88aef0af41b445758966124a24bc473092d15ce18f857186620a62237c46f090515be25d84808adb109c214829881af039406b803a81cf039c12f456b8216046c00145698262052a2b3c26f05a5) (ReplayFast.packedGroup 6 0xbae141862885a310c423585610a9e147c09a834705e60a0c1b282eb057212ba10dc39907420e7c2c682d1043610dc21a830f07620fe41c0857f0a9a08ec15b83e707e50e060b08463070212da1fcc5610836159a168c399097a111416884d8879f118c1e742d18836048c1fc805105a209941b783848b1b084410c85430a8a145c2bfc41b0796159e09184b0833b06742c0421b84361612293c2b7047d147e0eb854e89cf0f94213845089c70f9c1e744ad868e12b2270c37702660e3a261c41b0246073a257c07f00750eee10882170a4d063e1dd818f095d0fe620d8123077d0e0620d83f9077e12d41b98380896f1584231855a896b11fc27d44b388e60222258c36f07010e1e1c384c8895b0bcc1b3425f858e10420a6c25f029a0652252c23d03d209721e7c3470aee024422c438789ba0e1c1e7443b88260f1c21d449b85660da21e7c39f09350e2e1e7838a893b0adc1b4449b883e10fc1ff841307320e842b0854d09330f9c06f44898a420f1c28f4487882e10fa241c1b103d2073a23fc06108fb01b400143f98a3a048c2ad43f188e60f560688088878b06c40f481d0877f06c40ea438b87aa15821c3c39f06db117426d436188c211742a2435987aa104c2214357809a01d21a4c26b06fd0cfe2cd81c4862312ac1a8404b8096000a180c05506220b3a17ec3c505310b7602b81c68553000c0dbc1b700c20742152c0b70166018404f429788160b92148c1850be1096612c84ef041a13ca12cc20f04461452121c3eb071908ee2ad83990a1908e6017816c846b10bc18442338832159a109c2a7054a0b6a103c1b9048e10ac10142018a1e0ed428841a1837e08220cfc3fd080e0b620c7c4a5031d065e25a849a8327126423e418f893a0a420c6c1b90ba905c6192836c82df06e412140a9848e02a20b5c4190b51028e0bf862080b3028c115831700b1028e05184c681bf0a0c1c640a98856116a051c4d103860b2c00f80a301be05ac054816e82d708e411d85bd005e02cc05b804d00ea027c000800d052e05aa0b7c0df0146134411e825f04b211940f78171042e05bc02b8615061e14340bcc39f0ab905be273816f09d505c629a853902df0c3c0cf40df8146134400f82cb038608cc06f416b82be05b20a1c0170285028e05184d082d30e641cf856082cf130c2444153861e12c20a7c04302f1039e202838e81bf06e405f80df02a600d40b482990136080206fc14f01ce037a0a9c0b70166003404b807481cf00d407340df81be02dc059816d0136025c1d48075053200141508048829f05bc2d2817302aa055c0198003053216e404b842f040905361a4836907e2116208cc1a1031e00ea088c0030b7203d60aa820281cf00cc0b585b9040e080c04d819281bf02cc2e2816c81b710b410140d585720d9203cc1d70a79007e00f80790995031e06a803a80f30c2c03c84d101be031c21882cb01d206340ce80e701b600ea075c07f03c1039e21882cb01d2031c0ce821281c30c0417e8454818f0c2c06380df88fe0d8402c84f2818f08f421882cb01d206e4131833f054e0aa40b8815101da02a6233825e814707c411e825880f3028c03c80a9031a06740a6832d08ce00ec2b685ce815308f423380e680f3028c2c68079065a031c054854480f301e404881a1033215141cf85068153118c054407980f21514063c3950a860e741cf853d0bc2141a05fc1b9085a055c1014079817e028c2c683bf0616046403c852f01ea120a054c56d07ca114a03cc58d077e04642978217095a071402b810109c605cc0b780e1005e02a40a983ad007601e4063835906ae0fe205fc0a301be1514117858d017e0f0c24f40df845e16341df80bf86160464297821705ba12dc26084c30932122424381fb038a053c080816e8147134407580a3033a06340cb830b007616f406f80d5033e044403c81e503c2102420785910066019405780bf08b60e2c17640df831a067421882cb007616f40dc85d5046a098c20283fd0bda059c19c82a3070e02b61ca84d8814703ac268843105960c2c051823d033e096406f80ad01c6035401d8111025e077c2048591022e05cc0b685ed02fe0bf422d419f83de07c4088c11100ae189410b84ce82230e7c26f40eb89a20c2c08884e1033e065c0c6819d0a72144401d85bd042e035425986250afe07c403c8051020a02342b0836f01d513862688111047a10c4165830b09c2037c07180d5007612cc23283e908a615b414f82a707f1138612f825903e21194259c539071213aa23dc0570c49098624c805708f60212094c0570961044621882cb046606e4131833905520a9c151830b0146067c0cb818d033a144401d85d501aa025411a840507fa02bc0b38051070e12c4055c1050ac1028e21882cb046606e41318339054e0c2c0e185a5020202ac12c81ef0146014425840a381560ce415482a702e2169407c829f0146044413081288963184c0e4426182e6001c130447f8456085c279438980ae085c312405980b21892109c23708ce0e2410941198b1a055c216811902e102ae07180ab0145115e258847e822302bc0b9809702210e26233842b0b9d0d8616e84c10932121c2ee805909590d6e14182ea85ff0ec40b942f587ce176c30c40a381d20bd405180d500760544103c2070812080217ac0e905ea0bfc19ec2a70671)) (q (ReplayFast.packedGroup 6 0xabc26b806f09a10096160841904de0bc4141828d051209c4012406f81a2061420c836f05820864037830b0466098e21b84c1092e162c293813982720712037c2c101a210641d08551062601bc208825f084e11b4028827505b501be20c84f7037606f4001827900de0b6a119c3a10aa10866110820b0a76062621581b9082106161bd836f02d614ac080823304320cfc0c481850a4508ce1b7852b0442082c2dd853b07ae0f0c1608263046508661b7816b0a5604041d88218855f132415783cd0c4f0e841cc854c8c470e8429e43cd866211742c6433187420e7c2a742af8c460a0c16082f105ca0d2c198850f072a090c288829908ba0f9c1e682af07e5188e17882c1050616b42c4834b066205a40d483e70c4307741c9433185060b0411983310bf3090c14c426984d20a622d8c09108aa114c1a685b08737144c2a8839b0ac511ee2a3847b0a7d098e0dc824704c507262a981c90aa6099c2ad448185a215220e3c1c708ea12022efc199031917460c3852686070fbc1814587884e0a620e3c56f0af2071a181c3030a26050c285430381a20c0c23cc14309a90c0e2b285590312161a13bc3d704ed09b600e826d08f10bf619182fc837f10ac0df8616813f02bc05b8303013d0ac62dd85470452145a00cc01904da0ac4147427784ee0e0a2dbc5d10a02088427a426384c60a62169c0bf0531002602b85f8800b045c0a38009000a0b5208fc2830bbd024e169800f05ad009e1b78093023e009a2c3c5b705b908ce1788232846b0c7416382348393161c16e4087810e072230ec10500ae0e6c0e485510a96121423886048c3715841cd854e8a47122429183cb0ac90cfe19f825686431564190850089df0994277426784ce17ca23dc30f08f517fe20d85fe80cf019c30d460d819a183230dc1b103da0742309c41b02461822305c1690a2117f628583990aa905560aa820687c30e642b1412d825a0f82055c511015614b22fdc39f0ac917c6194836484e309c403782d88bd310f4153843e8b670a5431742cf80ae0b3a2d4c32f0b51138e1fd82a107e904fe04d8299085a138a086c373021a04fc07f41a182b60682271c3890406056c00141a1885a06821d4c42f0136081206dc3a901b50f5621e80e306460f521c6c38d080a12fa0f8c1f103c1043e08784e287c306fc1bb81090c390f6e19082d6846b026c11a41938816064a025c3ff009506be1ed829507c106b60d68039035d00fe0f7803e8097102c0254063883a018a0afc00102bd047e2f4811e88470bdc21140eb833203aa1a4c36f0691169e1e385a689130e2c244424386ea090a2d1c42d0b65167605b80b10066068e04b80028323046c0e9414982ae0822012c0410049050e187822108f503ae08b8142807f04c414180eb0722068c0c8803e81d704c42ce840d0262168a01fc40d0b7a03ac01d4027807e009c0a4404b85a60b5c007804a8bdb0ddc096838e816b025c05a40c183c603040ef45e189fa01b42f04333863a0c22190c33306420a620a5c145000e052a095c1bb025517ae09881e28b47077c0a580210b7906d60da85a28bc7028c22d45e18006018427e4425884a171223cc2830519018e03182d6810711e404145db868a10a422a45d5861e10da01fc145007e05222e8c22b043e151a2e7c1bd0bf917160d982048b730a0c1c945b3885e0a6212fc42904bd168620d81130b410c4e189822b00a61892148c2830521062e1ca818a8b53107c21f41a988ba06a22d3c36f08260dfa071c337079a110a063c0e3018d16961f1837501bd166e1f18375071d163620980f08acf0d1c23184508a5710642e843b3876610d2293c0d104ad12e602b808705b9071e0e384b9086d13be080838486a30344187835089d30d2c14c44b980a20c2c16b42c5858a000a210c4b9086d022612a8421011105b6002800d0291057e08b803302e605b41d4815e89c7048400144af881617ea252c1bb0266079a250c1150b65127616082d287e30c8c14c43d5877a0a62078c3c7087a03c4202837e876b0dbc1c842d181a2182a0bdc17b05a104461c4811081eb06fc07a43898382025c10242d181f6057215ec1a70bc50aa608a85ea85230d1c2c4421b876a041410cc435094207120c1c2a909dd053603e82c90b5900ae267838700561354262839f09b60e841cc8183043213641c0823d08ca053210cc1ab0a560bac29441ab861e0e220c1c3a1073206ac26c84af030506ae1dd83d4832710041bf418389c60e020b2c3f1098100ae26a8387005612941cc839f08ca12942b0841b02ca148410c8183061e10dc25e84450c0a01441e241658ac20dbc20d812307f20e141d8826502ca060e233855c82cb0c3c31b843280570e7c1d08399005613a427282eb09d500ae1c3821b05a20a441cc83a1073e163421b84bd088a0b3c02880550bba02dc01584c10326136c1ea85670b36106c1c083bf0202060c0b283b10355060e0c181850a4e14f2148c3a1073e136c18782910762159c1c081ab86de0f9c1c783f307ea0af40bb81aa85230e641d0839f0b1a10d426084970ace0a4429e849d0a810a461d0859b052208bc2d2449d868e12722d2c36f07ce186422c83470506152a2cdc4e30a39159e271823a85a30e1c1cc83a1073e163416883d5861e10dc260847307aa1342168c2d1096e12be23183818a96) (ReplayFast.packedGroup 6 0x14d420f8415066a091c0dc8443040a02fc1ec817c80df01bc160801f0206041e083813c82e3091c0dc81e6827b15841cb854e820f0e741ca854c82070dbc20c82190bce107c076c591082101be068821f05820bc4141806f05ca090c028834b018e09a416a40c7859615cc190406f85820bc414182e504860d0c1a5808508ee12a41a982ad04d20a2200ec419004d002602b801f00fa00240018475003a15bc2fa8146804b0b24208401f80de007c11e802508ce0d1c2e38459080e0f9c05581070a21009600f806f018e142c012850f072a144404383970a11031e00f850d018e0c4c276806f00ae054c1878605020218542228217045212f42828503086610ac2f7809502de0ec40ce803a804b007c03781030a221434063831309da020401280ec820708f423283e7027204f422c8429069a0a640ca84e281db007c08340c7803e01bc11e85130352144406383950a1d031e00f806f018e144a03ac4130bd1007e0378075057206ac076823d04a2007c23385db068e171c22c842b084e15ec2aa853307ce085c10d855681db01bc11e808100de01d40768467068e11642e3842b02e103b623385db068e171c22c84270532119c08183ed01d904f6213813c835701bc11e82850852109c15c807500de09440d5801f0af6119c1a3845907ce0a420d5c06f00ea0a14214842707fa06aa0b8c3ed02e106ae233834708b20a641f6808b0bc905e61778275093905c6076802a827f00c405b410385de05c2045c2a1053a16d203ac1dd00ae01d4045810309f60c5c115861482070c4c2ee408b8116189c13b808b80de022c2af80c7847a118420f828c811701d40ee85dd019a0984180407583ba01bc063843100ea022c30e82710ab610ac081408b84ee01d603781dd018e01d4138842b0116040e0d583a10a61022e1d0854a80eb01bc0ee80c700ea022c21583fd00ae054c0d581030ada14541eb834880eb01bc03a808b810e05e203ac06f03ba031c128801f00ae0b2c04081c302a60c3c30281ab0202128c2228473097a10cc1d884cf070608dc1c4808b04e609ac0648075016208dc2588403027d031e063862704ee031e0ee82cb00de020412b83fd083e10ac21384290532031c119425780de095c2308413097610fc2f483c107e107760378081050a0ff420f842b084e10a40ee85530ab20a6418984f9074217f42a480c783ae0d2409a833d018e00aa0eec2b703ba177418984d683bb0a1420f82b70856157c29d81dd0a010ade15b82770c4d0ae6142841f09b90ade1428081004a109c214827507fa1014198837f07920a62148c39f0aad001e141836f058e0b24001829904e60d241508385000e0a2a146c413097e07de22a85e903ed0a161cf806f0272136a13bc06f010e05a2138c1390661095e09c85fa83ef0fac27441dd842a183209ec3eb097d04e623283e7097d021e232828307ce0e32037c06f010e141c1a381390a1604f411082dd090a11bc23884bd0be610d4132837d0762143c2da819307fa02ac284839d0a22071e1f38566827b021c09c850b00ae01bc2838513083e117c2e382470a0a082c30a830b070d04e60378087068e0bbc09e851108c604e209ec08700de0d1c17785890506041e1ce850880330a6401d80190005021e03780870c46071c29f81070a8e007c1a3828305e60b94203813d06c6115415c8090820f0d1c20f845f08a20f9c08341c7868e0bbc2c482830c4504e61f3856708b2109c214809105320ad419283628253117c0e3408780de04e402b839f010e0884312839905ba0c2c242846f08e212f42f9843504ca0ec423680c902520cc41f383ce825312b41a784b703260d1c055c2f303ed021e037839f0252021c1a380ab0736186c20f80f187ce1142055c12906621634119408780de0e7c094834705e603c4043856505060d6c1f3862105e9021e0378347083e11441f381c302720e7c02b80ab010d03c609480f105d61592078c2f3068e107c20985c701e20a1428f81dd06b504e6037839f04e204e412b8627055e0d1c231827684af0e842a7413984420a3423182b7068e0bcc1b1836b0616032421b84c1092e162c09c8256851b0a342ab4271873e01bc094829104e208ca148c12904e21564146c2f9052109c620f834708a209c40e3c415038d09de16082ef06de0f9c173845903ba0e3a138c3e70aad071e20f8327087d04a622f84630ac901be03781058a1a0e642ad83a1073e0e042ae406f80de04a429f850700ae071c2a3847b02a616dc10b82290202041429785170a8610ac0aa81b9048e0e2410280bf0006026c13b8298838f09c41cf83610b1a1512094c4c900de04a40e3847907c1071e094806f038e0c0c14641c78442071c14186290bf504a60378129059e0b442fe42cf84160e6429b8247035205a2094c129073e0a36168828d055f0e842a4428d85d6155a094c41f01a2087c10e820b02520a3418582af059e098613084a2855f13e428d81850a650a361ac83a10a310616123833706460b4a094c41306f6107c0c2830b051a04a4080839f091212c2146c4f905060cdc19185f8830b104c1bd8443073e1222037c4c900de0614138c3990a85061603782af04760614137c3a109a5071e1108232830b06140e383ff0506098e30c8168838f03441f0826306160b0417881c705ad061611083e080df))) (q (q (ReplayFast.packedGroup 6 0x103c09c800e800b001c00283a1073e139404384ea801f108c1984007800e014c17b826e800f001c029834700f60b9c1ad8407038e0cc2003c00700a6189c14184af04c5001e02980070032188a003c00700a6005426b8019002e01ec007840105ce0d0c1a6836f07420cc42a883e7061e0e3c30a8341084204d40288519019200ec08c83cb011e01041fb400f85960dbc1d0800e803301ec1418423029a075c1ad8243058e04d4099834d0031005e1e68423029a075c16381330b1e000c1398192802b014c03d8057005a005c2db82b1048e04440c68065002a0374047402d8416087410f822106f6104c1cf8523087a110c22e84ff0a42061429c400780a600b4003840108460aba003c2af0506108c0eb82430266001a016c0530582011c20c836f00f60b9c2c88411084e111c226802d094a017a023c419008d014e00284c4809707cc004c13100120362023c27900d500b620c82d905ae038413a402189da0bf4281401f857a15a200ec04707e9006e0998390801f152c2a48551061e10dc26084bd0b1611140e284ef0599002600d81f3026207940f1810302da053c0464005801e001400e802d003e04c400483470042012c1f38053020e016425c855680b30e7400f854905ba12142378471097a17cc21a826507620edc07b851880a715441ce8564809700241a380210b2e014c083402d805a106400f813d00960f9c083404b803e04c401683ff071d00b600f8009068e0bbc09e82c105ce012c1f583e7020e0b0401680ec8097002400f813105de0e3c27083750afa012a029c0e70acd00b6214857b02f1007600f8131000a002420f845f003a0d1c22883e7004212e42ab839d0a9100861798283052e0e4200ec12900110016004801f0042015c00b82470009005e0e180170776088429740178202151a002c5b70562001401683470386116c1f583ed01ae005c1dd822100b2177c2974017856216dc2a3820b0a7606e4088818d040a00cc00b8199013600740244005868e0bbc160813105ce01f403f800508b6093404881db01ae066407585f1000601042e1400586520fb401d80d7033217c40028041000604240a340218012007c04081c300ae117c1a381290b8e114412383eb07ce00fc126824708be0084048403f813e087c10584f280430cbc2d480d70882104c1b482b5008e00f41ee80b70166057c1ab401d856a0a62007c00f003d002600f8009001f0204098823d03de077c2018409037a04e401f8027020d002600e801f001204c4007802107ce16e41c7854b06de0722010c55d072a0e742ad81d70a95003e2a08057043e088410e820b09f6157c28e8535048e014a004c00f003a002423d82d109a9002600780c705ba0b4424284710042002429e40218be6099413385430b4e0e742a2400980f20244063800f05ba121423885f304ca007c098828303ae16e4010839105160f9c227840b06ee011c00482ec818f107c00f8131001e007429f80c7023d01e60d4800f003e04c408b82d10a8a0e541ce80790a85047e2ab8395073a15540eb8480822f007426a400f801e015e0e1840507fa101c20f842b0432047a007c01d003e070c0078131005a015c1238117023f151c1dd852e822f050c080c20b0a75015e00e802d00ae16dc00f81c3022e151c0a9830f0c0a0eec1148101088a14bc28b84bd031a10cc0cc802f05fd045e0a1820b0b7614ec0c681110332045c00b8146805b14fc1108558801f00740078247025a007c098811f018e00b208fc091003e04c408f828303ae16e4121839107ce1124227840b06ee17a421e82ed07ba0664004412d8a7e082c299400f8352007c00e812d005a007c0988283072210340f3807f06ee16e41f6824303ae003c01d80090332057410385bf013f14bc10a84f4805b00b42a2839d0a7900b61058107003e04c41b78413076a133c0b882e30311003e00f813103ae0a0c2dc824307220fb4206837703ce01f403f80030076005c01680090332010c023815d0516081c007809e8013002424f8544825b14fc10f821d041613e428d853300a706e4103812d07120814001809b031a045c30f819907b2160200ec01d00a5052e1c48002803b007c0408131047a04f40f785cf03be00742048139020d040e098814b0b21014e268810307ce007c1f78053026204f41c7859b07260ffc206836f02c6152c1cb855a82c70884068831308da01440b1839709a5058e160822109fa0f6c170817103ce14dc1178255091e12440b3856f0af207f40fd81c5086a10dc17d816307460a6c0c74103803e04f40818419020d040e00f813d00a60674081855c833b007c09e822101a2041c00f813105820dbc1da80ed071e10242138429089611b413a81e700a20b840cf413d82620b04178814d05060b941c8824306960ddc001826d0531031e1f3859b018d014e02984d081db0dbc2f380ec80a7014c00f83e70262166c2dc838f080a0dbc0638563072e1542063c45d0b6211440d3834b09c60a62037c45d087d014e037801f00a6157c2ae8131018e040e1ce854a818f0b0417882830b5a0b941c8824306960ddc2b8804a80a703440818107003e04c416082f1050616b41c8824306ee012c2368053018d040e00f813106de10642f3838f0b220fac236825f00a2014c13a80c70c2101be10f821d041601bc2af85990a3a) (ReplayFast.packedGroup 6 0x100405540138026032c0118255092611dc042402185e60352009c005099a17740418013083e06c40108065073e0e54087850f00be0dbc012406588ba06c4084813702d204141b7825e804306c4009841f090e10f42f4832305320e9c20882c901120e7c01081eb00c902262438323087a17a414c83bd021204dc08240218616107c2868299004203441d285d108a212541a183108107004c22f8083098d004e009805b800a1332019c09701ba00ca02cc42b08a211541f485cb01ae016a020c11f09ad004e0d880130a020164020405b82420c742bb4059873e15941f38058808302342e085128027047c26b84c705960204009846300b60e7c04480410175022601182cb010210ac045802b0192022202dc1b10046042407284c903d606dc04781ce8027008c1658081025a016c009839f008304dc123824d049e024406b802b027a0c740714013848e0934127810901ca024406b8013027a15b2009c34708a2091c126824f0362024406b813d027e0a64163831d0272097c30b84ad06d202641b78003007a0104047827b00da004a09fc1b1075a0eac20882c9011e073c0ea81d901fe11f209ec29302790426087851080b70d1c16580810b8e1164215805b011600ac1f680d681170cb42b6405b8b8e109c1a384590bb606c409f80d702120a6402d851106d20e54045850e827f06c40c081df026707ac264412d826609341a3809101ae04b42bb831d0b0e048209ec32d00620a92099c5c70bb604cc2c34139858e0cca072c187076e094c0728490826b061c26d412188a20f9414c832d0935008e0028022822f083c26340f7883e105c026808708ba13fc28882230a420e641c583f880bf105c1cf839500be143c2ca84b081c30e5c07b405987420e642a880590ac5021e0fb84528107105c2d44023810e1334011822f022e03ea02fc3950a1e017c1e0836f04be0a62011c22f022e107c0418023070e105c20f82cb06da17242f480e10675008e20b8023020a0c8c1c34105820a038e14c85110c160cc41b883eb01bd008e22e80e300de114c0708022822f06c420b804c820b017c305408789ba020e00284cd010608bc08b4083810608bc08280868107136c090822f084e10a414c8083098e04ce231834705660cb422c836907d2035a096c0d7065a15da090c22f010e02ec082c2110362041408fc1650ba902ee05d84db022f0e7c26481b10211021e04384ce81cb15e421a40a982b2056c14c80d700760cb409f40878856021a025c06d0095021e0438227098e02a411780e501eb06cc101815701ea081404a838907520c3c1a7843104a211f42ff811102420a640e6801b08d611541a18351094e15e40b4843303d6080200dc3d10035039601a8086800f072c0c482e3000d02a6215822f010e089c26381b3044a089c1c480a90a3a03d425a80030bfe04840e681eb047502a60d98203044a089c21880810152054406b811e815306cc1d48203040a094408b80e5068e05fc05441178b9a0d1c22d817f01ad021e11780870192032c06881170856047a08cc1190005039604a81b30a3a03941f7834708b600ec04f83ad0146077c14c800103d60cb415a8031035a04a61b2804905e600a208fc1b30406132c26384d701ea055c0c683a90712000c017811980da036208bc42b010e034406580c90bba08bc08b84d6820b042408241178366081404a83a90406058416583470b8e116c231817f075a028c00080f901fa0a6401d832d056a0d9417980eb820e106c2c1409f875a05ea043c087013e031e25984c0813f07e404f83b301d610e41dc80c681d70ecc04f81f9062a031e11881970915021e04180c70996131c1cc808709b1031e0fc822f0462031c246404780da011a063c45709961324303818b018d039628e8521085602ee23185c6816b13641cc84c880a308442674035844a132a019c1b300c200d200dc0330242006a01ac0eb016a039405d803500a1018e205837700c502be01780af0471024e1e4837e80c7024c031406980d2049c0e9406780ce131a087c1b103d61702084c1eb0c01026e0f585ea809b07ac08481cf03a206d403e809a801b06cc212841703d6073c0e881b5001a0134001410983d6078201fc03f09e100b60fa802c802b094400a40178376005a015c137005500861538020820706e4122401581420052037c41f00dd0406113860e80bf104c02f40fb873e1322042c0cb0109031e08a81eb0552073420d812b0bc102be0ff80ae8107032c02a8083018d03de06f855081db06cc073c15501cd03ae0aa859c8033168c00c40e788fe18240908003012e037405a80b1006a00bc05d8051885e014206ec31d065a014206cc299065a02da016c3ff06ee00b2063c2270b09027e186843681370034001408f8ad6043c281408d83d6144a043c15508fe184a02fc33700bd021602a808480ff06c40f581d080f305d41fb406b836207ac25040658ad6073a02fc3d30885003e21d800f0b4d01661b780de80af033c111825480a30a64216805080a70c7c13a40518382025c0a48298809704840ea404782aa000a00ac20f002900b62b5800300d2074a00dc11902e500660be8204802f079c07d8202802b00fc292400f8546003a008c20b0999003e2d383c704fa0044258400786ee006a002c05300f6012c2648005000e08f403d81f10812)) (q (ReplayFast.packedGroup 6 0x21a01ec397012100ce20e82c105e2037c01e82d8805302d426c807900b5007605684da80170074014800b00b5007602284d9008600cc040839509b600d400e4033808600cc02d841d00e20232022c4c500f6010e004803f80361342004c009016900ee0978084803b00fc02482c1008600ec03282990852011c00e804d008a0182009c4650026138c03a407b80f60122044c42b08a9002e11e800a810b09340ef40758b7a15b402b40738362016a02bc3e708ca114a017c22300ae094c017813480df00fc228406d88360dbc037401d81860222007c02f083e003c1e3807507c60072024c2c1008600fc1734041809201040014061814203ba01bc0a1006d0146050805080a7028404e404980da131a020c061098d009e0048026803f07ac00f402d883a00b201cc36f00a50036039800c8043106c010402d8b26084a00dc04b09a9002e0f481b10016006c0f0400788320a540034017802e00b406f401d803a0fca018c373022616aa017c041007200fc01740018a0e0004285402f8062107c0178084808300c4045841f005e0a640208049010b011404240318116024c02085d9012600c401784408127107c01780f080e301c426340338066131a041c36f083e020c1e2806f009e1652048c4e50002152203cc39509b601e4265408f8afe132a03fc4c3099501de0b083de805b1034016406b879201fa02cc1230995014e0938574801f169c209807700a6107c007402780d604c4013401d803a0162046c2c100860b5a045c03500c9008e20f80228037006c12d40238826008a044c0bd061100260f9807b0011021e0d8809a804b1074012400d883a0032042c09108a9007e0d881310182007a041c417090501fe1bf829d07e501e608a81eb0262066c0a24077883e10ea037c1b1082101ae09885ce80c70c14183841080970004262403d85e20ffc03182830b4a034c134403b807a00ec025406986de14aa022c04d008a012a032c03f09cd001e1498006802f0bdc00b405f869e11aa02cc34f057d00de1a7803680a30d3c074404d86ce135a025c36309ad012618d84d6808f0c6426b404385de135a020c34509ad00fe1a384d6807b0acc26b403b864a135a01cc32b09ad00d623184d680670ca426b403186aa135a017c46909ad00a623384d6804b06c40f581d280470dbc20840178506005a010c1ed036201a200dc25d02ee02e409240198582104200bc2c900ee0ba200ac317019a180c2bc843680270aec1fd401181a2031c080400d836207ac0c8400b836207a40ef400784ea024a000c01304a2002c0038001002a00fa000c0130016001c12c8001083e105c0118013022e004c12c81610a720e7c00b40078016004c0038011099d001e0008013082e002c003839f001a006403584c88033028428181eb00fe06d40368182802f14540358504800f000420b841f000e136a006c20d099d002e02d8001048e003407d80130002107c0dc824701ee091c0dc84170712013402f84170372091c02683a9010e1174082400780de11741ea400189ba000421580068003000426e8013044e131a000c00109ba001e02880128003001426680070806106c00082470206005c05f800b0042144c0888019003617ea010c41b002e002c11d824701e9005e005801707c2144a00bc0350025002e123838903d615ac095847d03990006003840300020554019816f048e02fc1d480d70bae0462000c017000e106c1288081048e0d1c201804101ae080c1d48205001611540ad80950002118c14c803b035a06bc1968031056a0d9402482ab050e00a200bc017022a00840128249049600ec06b8199015d009600380170042100c2e28203075202540a881570076035c01780d8804300cc0234017800e07ac123812b068e002e20185e30405001e26680210366001c0258155048e052a003c1b3059609440408007077e091c103810307120ea407c80030146002c229846b002e02dc2d98339067a057414f8078802f028c0798039008a010c0ae80db07ed001e123806100da000c0d9820301f203f40e78007002d00860d9802101ce016401e832d063a009202cc1b3048e081c08183a90152028c1a3845a807b01b40d98061000609440408247068e010406b82350b8e080c102846302b6025405281ad053200ec15a8128804b01b403080a70006068414c402183660b2c012846301da0084196831d06ba0d7c14c803d03aa074408e811b02820a041478106807b01b403080a70342000a010c025059606cc1a3803d0082035c01085d280830924101817f08b500f61a3823508c606cc02082490892172c06b803d053201640ea80b10236042c0d1405980da018413e80030216056c1bc83af070a06ba01ec1b3056a00c405b80b300da01840ff8003021606d401e8373021a03fc09d804880830d1c11a8203040a116c0bf809f012a0eb405180d700760a6400082b5006206fc1b282df076a00f60d7827f05550096012831d03660cb414c834708a20eac1d6841104120b24053856b03a9009601285c704920d1c22882350596035c2e58369095a0ad401e8299016e0eac03680610ad603aa012c34700b1008e22e859e8027016c00984170836008c2b18025072a1592012c013082e008c20d856307fe0f9c07040238082004c012841b068e008c08340258082004c1fe81c68047) (q (ReplayFast.packedGroup 4 0xe00e8002800b00140038009002e00640114009800e00f40138009001d001e002800680470a6416180730045009e20f82c10091002622e8008801f14a41ce852c800f001c266400d83d6009a003c1b1000e0034198802c801b003401e8029006200e40078044805b003409980270991003e1628049005a109c03b4009801e0022024c06d001100c60188008808f020c004404580b20022021c07f0011009e0138008807300e400440238046002201ec069001100ee035800880430084004403386de0022017c08f001100a60b58008804b075c004401f8b2a002200ec5a1001100661e08008802f0f4c004401388360022008c4130011003620c8008800f00241b78419000e15b400c400b869a014a004c4d907321364004801d07ce11941cb800b080a15b424c84e3034a1422005c3e700ae09040ca801309a5002626884d9072a0034005800909b2136c00b801f072e154400884e4803f02d426d845d083e002c00480cf00520f9c2d78451045e0d0c062802f057a125411f84ab055a0d4a00bc05b016a07d40d8801f0bee00ec127862a801b02b402d80b509b6005c05a805b001a136a00bc04b09aa0f9c2f68593006500361f38016801302d426c80ad09b61344004805b001a006c03883e70065003601e8071001a0094085800300fa) (ReplayFast.packedGroup 3 0x2004402d81b1000607b4003400380b600040028011008e00fa000c05b000200840f6800303da004c02e400780ba007c0e7400189ba016c00480150016001c26d8005001a0e7c000400b800a016c0068009002a00040d880130066014401b802b048e10ac024800f005e011430485c500be013c031800b0111005600684c9002a001c1cf84da802b06c40f48043001f08b400284d5098a015400a400980b6004c033805b000a006c00484d0801b004c0988025001900260d8801303d20022000c00109bd002600e804103a1001e00383fd00660f9c01a803b0ad9001e1f3803500dd)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2369359 : (runProg 5 (evenMask 217) (s2369359,get4 s2369359 0) p2369359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h3 h28 h44 h58 h64 h94 h124 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u52 := (R (R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u116 := (R u52 Z2647 52)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u91 := (R (R u3 Z3905 3) u27 27)
  have u107 := (R (R u3 Z3923 3) u43 43)
  have u115 := (R (R u3 Z3929 3) u51 51)
  have u127 := (R (R u3 Z3937 3) u63 63)
  have good : Claims4 f s2369359 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z1494 u94 94),(R u121 Z2933 121),(R u65 Z22 65)⟩,⟨Z546,(R Z1763 u97 97),Z3564,Z546⟩,⟨Z864,(R u101 Z2310 101),Z3978,Z864⟩,⟨(R u71 Z1174 71),(R Z2589 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z186,Z1513,(R u121 Z3136 121),Z186⟩,⟨Z652,(R u101 Z1934 101),Z3713,Z652⟩,⟨Z907,Z2362,Z4013,Z907⟩,⟨Z1224,(R u60 (R u52 Z2667 52) 60),Z1224,Z1224⟩⟩,⟨⟨(R u71 Z367 71),(R u127 Z1589 127),(R Z3208 u94 94),(R u71 Z367 71)⟩,⟨(R u71 Z748 71),(R u121 (R u107 Z2093 107) 121),Z3879,(R u71 Z748 71)⟩,⟨Z1010,Z2381,Z4072,Z1010⟩,⟨(R u121 Z1280 121),Z2784,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z472,Z1657,(R u127 Z3294 127),Z472⟩,⟨Z797,(R u107 Z2205 107),Z3944,Z797⟩,⟨Z1076,Z2477,Z4154,Z1076⟩,⟨(R (R u91 Z1390 91) u123 123),Z2805,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1498 u94 94),(R u121 Z2941 121),(R u65 Z65 65)⟩,⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44),(R Z1865 u116 116),Z3589,(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44)⟩,⟨Z891,Z2325,Z3987,Z891⟩,⟨Z1200,(R Z2593 u116 116),Z1200,Z1200⟩⟩,⟨⟨(R Z191 u67 67),Z1518,(R u127 (R u121 Z3143 121) 127),(R Z191 u67 67)⟩,⟨Z687,(R u101 Z1940 101),Z3760,Z687⟩,⟨Z914,Z2368,Z4022,Z914⟩,⟨Z1228,(R u101 Z2736 101),Z1228,Z1228⟩⟩,⟨⟨Z386,(R u127 Z1594 127),(R u127 Z3246 127),Z386⟩,⟨Z758,(R u121 (R u107 Z2106 107) 121),(R u3 Z3899 3),Z758⟩,⟨(R Z1020 u116 116),(R u127 Z2418 127),Z4105,(R Z1020 u116 116)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z2791,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z480,Z1749,Z3304,Z480⟩,⟨Z801,(R (R u107 Z2220 107) u123 123),Z3954,Z801⟩,⟨Z1108,Z2485,Z1108,Z1108⟩,⟨(R u91 Z1421 91),(R u127 Z2841 127),(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1504,(R (R u121 Z2945 121) u123 123),(R u65 Z71 65)⟩,⟨Z595,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3615,Z595⟩,⟨Z897,Z2342,Z3995,Z897⟩,⟨Z1213,(R (R (R u115 Z2644 115) u116 116) u123 123),Z1213,Z1213⟩⟩,⟨⟨Z288,(R (R (R (R Z1579 u15 15) u23 23) u27 27) u63 63),Z3158,Z288⟩,⟨(R Z701 u94 94),Z2050,Z3823,(R Z701 u94 94)⟩,⟨(R u115 (R u91 Z952 91) 115),Z2372,Z4053,(R u115 (R u91 Z952 91) 115)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2753,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z440,Z1606,(R u127 (R Z3258 u123 123) 127),Z440⟩,⟨Z777,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u3 Z3909 3),Z777⟩,⟨Z1051,(R (R Z2458 u44 44) u64 64),Z4112,Z1051⟩,⟨(R Z1337 u94 94),Z2795,(R Z1337 u94 94),(R Z1337 u94 94)⟩⟩,⟨⟨Z485,Z1753,Z3337,Z485⟩,⟨Z807,(R u107 Z2251 107),Z3962,Z807⟩,⟨(R Z1126 u94 94),(R u121 Z2519 121),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u91 Z1426 91),Z2895,(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨Z180,Z1509,(R u121 Z2980 121),Z180⟩,⟨Z632,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3620,Z632⟩,⟨Z903,Z2356,Z4005,Z903⟩,⟨Z1220,(R u60 (R u52 Z2662 52) 60),Z1220,Z1220⟩⟩,⟨⟨(R u71 Z321 71),(R u91 Z1584 91),(R (R Z3184 u58 58) u64 64),(R u71 Z321 71)⟩,⟨(R u71 Z736 71),Z2055,Z3874,(R u71 Z736 71)⟩,⟨(R u52 Z983 52),Z2376,Z4061,(R u52 Z983 52)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2773,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z459,(R Z1653 u94 94),(R u127 (R Z3262 u123 123) 127),Z459⟩,⟨Z790,Z2167,(R u3 Z3927 3),Z790⟩,⟨Z1060,Z2464,Z4138,Z1060⟩,⟨(R u91 Z1372 91),Z2799,(R u91 Z1372 91),(R u91 Z1372 91)⟩⟩,⟨⟨(R u91 Z525 91),Z1758,Z3437,(R u91 Z525 91)⟩,⟨(R u65 Z843 65),Z2260,Z3971,(R u65 Z843 65)⟩,⟨(R u71 Z1163 71),(R u121 Z2532 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1447,Z2909,Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1495 u94 94),(R u121 Z2934 121),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R (R Z568 u4 4) u11 11) u44 44),(R u115 (R u107 Z1799 107) 115),Z3566,(R (R (R Z568 u4 4) u11 11) u44 44)⟩,⟨Z875,(R u101 Z2311 101),Z3980,Z875⟩,⟨Z1182,(R Z2590 u116 116),Z1182,Z1182⟩⟩,⟨⟨Z187,Z1514,(R u121 Z3137 121),Z187⟩,⟨Z682,(R u101 Z1936 101),Z3715,Z682⟩,⟨Z908,Z2365,Z4015,Z908⟩,⟨Z1225,(R u37 Z2710 37),Z1225,Z1225⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1590 91),(R Z3209 u94 94),(R u71 Z368 71)⟩,⟨(R u71 Z749 71),(R u121 Z2096 121),Z3881,(R u71 Z749 71)⟩,⟨Z1017,Z2382,Z4073,Z1017⟩,⟨Z1288,Z2786,Z1288,Z1288⟩⟩,⟨⟨Z476,(R Z1658 u94 94),(R u127 Z3298 127),Z476⟩,⟨Z798,(R u107 Z2211 107),Z3945,Z798⟩,⟨Z1083,Z2482,Z4156,Z1083⟩,⟨(R (R u91 Z1391 91) u123 123),(R u115 Z2833 115),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1501,(R u121 Z2942 121),(R u65 Z67 65)⟩,⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z1867 u116 116),Z3608,(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z892,Z2329,Z3990,Z892⟩,⟨(R (R Z1205 u8 8) u23 23),(R u115 Z2639 115),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩⟩,⟨⟨Z247,Z1519,(R u127 (R u121 Z3144 121) 127),Z247⟩,⟨Z691,Z1957,Z3762,Z691⟩,⟨(R u91 Z945 91),Z2369,Z4028,(R u91 Z945 91)⟩,⟨Z1229,(R u101 Z2738 101),Z1229,Z1229⟩⟩,⟨⟨(R u65 Z415 65),(R u127 Z1595 127),(R u127 Z3252 127),(R u65 Z415 65)⟩,⟨Z770,Z2117,(R u3 Z3901 3),Z770⟩,⟨(R Z1021 u116 116),(R u127 (R u107 Z2420 107) 127),Z4107,(R Z1021 u116 116)⟩,⟨Z1330,Z2792,Z1330,Z1330⟩⟩,⟨⟨Z481,Z1750,(R Z3316 u124 124),Z481⟩,⟨Z803,(R (R u107 Z2221 107) u123 123),Z3956,Z803⟩,⟨Z1112,Z2486,Z1112,Z1112⟩,⟨(R u91 Z1422 91),(R u127 (R u115 Z2843 115) 127),(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨Z87,Z1505,(R u121 Z2977 121),Z87⟩,⟨Z597,(R u101 Z1891 101),Z3616,Z597⟩,⟨Z899,Z2345,Z3997,Z899⟩,⟨Z1215,(R (R (R u115 Z2645 115) u116 116) u123 123),Z1215,Z1215⟩⟩,⟨⟨Z290,(R u91 Z1580 91),(R (R (R Z3179 u58 58) u61 61) u64 64),Z290⟩,⟨(R Z702 u94 94),Z2051,Z3861,(R Z702 u94 94)⟩,⟨(R u115 (R u91 Z958 91) 115),Z2373,Z4056,(R u115 (R u91 Z958 91) 115)⟩,⟨(R u121 Z1268 121),Z2762,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z452,(R (R Z1628 u28 28) u64 64),(R u127 (R Z3259 u123 123) 127),Z452⟩,⟨Z785,Z2164,(R u3 Z3915 3),Z785⟩,⟨Z1053,(R (R Z2460 u44 44) u64 64),Z4133,Z1053⟩,⟨Z1338,Z2796,Z1338,Z1338⟩⟩,⟨⟨Z486,Z1754,Z3339,Z486⟩,⟨Z809,(R u107 Z2254 107),Z3964,Z809⟩,⟨(R Z1128 u94 94),(R u121 Z2523 121),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u91 Z1428 91),(R Z2906 u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨Z181,Z1510,(R u121 Z2981 121),Z181⟩,⟨Z635,(R u37 Z1913 37),Z3663,Z635⟩,⟨Z904,Z2358,Z4008,Z904⟩,⟨Z1221,(R u52 Z2663 52),Z1221,Z1221⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u91 Z1585 91),Z3205,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z739 71),Z2056,Z3875,(R u71 Z739 71)⟩,⟨Z1001,Z2377,Z4063,Z1001⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2776,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨Z467,(R Z1654 u94 94),(R u127 (R Z3263 u123 123) 127),Z467⟩,⟨Z794,Z2168,(R u3 Z3931 3),Z794⟩,⟨Z1067,Z2465,Z4147,Z1067⟩,⟨(R u91 Z1373 91),Z2801,(R u91 Z1373 91),(R u91 Z1373 91)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z1759 u97 97),Z3439,(R u107 (R u91 Z529 91) 107)⟩,⟨(R u65 Z849 65),(R u37 Z2285 37),Z3973,(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),Z2541,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1469 u25 25) u61 61),(R Z2910 u116 116),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z1496 u94 94),(R u121 Z2939 121),(R u65 Z63 65)⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z1818,Z3569,(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z879,(R u101 Z2320 101),Z3983,Z879⟩,⟨Z1193,(R Z2591 u116 116),Z1193,Z1193⟩⟩,⟨⟨(R Z188 u67 67),Z1515,(R u121 Z3138 121),(R Z188 u67 67)⟩,⟨Z683,(R u101 Z1937 101),Z3756,Z683⟩,⟨Z909,Z2366,Z4018,Z909⟩,⟨Z1226,(R u101 Z2729 101),Z1226,Z1226⟩⟩,⟨⟨(R u71 Z369 71),(R u91 Z1591 91),(R Z3210 u94 94),(R u71 Z369 71)⟩,⟨(R u71 Z751 71),(R u121 Z2100 121),(R u3 Z3895 3),(R u71 Z751 71)⟩,⟨(R Z1018 u116 116),(R u127 Z2411 127),Z4075,(R Z1018 u116 116)⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z2788,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z477,Z1712,(R u127 Z3299 127),Z477⟩,⟨Z799,(R (R u107 Z2217 107) u123 123),Z3948,Z799⟩,⟨Z1102,Z2483,Z4163,Z1102⟩,⟨(R (R u91 Z1392 91) u123 123),(R u127 Z2834 127),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1502,(R u121 Z2943 121),(R u65 Z69 65)⟩,⟨Z593,(R Z1868 u116 116),Z3610,Z593⟩,⟨Z894,Z2335,Z3992,Z894⟩,⟨Z1210,(R (R (R u115 Z2641 115) u116 116) u123 123),Z1210,Z1210⟩⟩,⟨⟨Z284,Z1520,(R u121 Z3149 121),Z284⟩,⟨Z693,Z2011,Z3763,Z693⟩,⟨(R u115 Z947 115),Z2370,Z4030,(R u115 Z947 115)⟩,⟨Z1230,(R u101 Z2742 101),Z1230,Z1230⟩⟩,⟨⟨(R u65 Z418 65),(R u127 (R u91 Z1597 91) 127),(R u127 Z3253 127),(R u65 Z418 65)⟩,⟨Z771,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u3 Z3903 3),Z771⟩,⟨(R Z1022 u116 116),(R u127 (R u107 Z2427 107) 127),Z4108,(R Z1022 u116 116)⟩,⟨(R Z1335 u94 94),Z2793,(R Z1335 u94 94),(R Z1335 u94 94)⟩⟩,⟨⟨Z483,Z1751,Z3331,Z483⟩,⟨Z804,(R (R u107 Z2222 107) u123 123),Z3960,Z804⟩,⟨(R Z1123 u94 94),Z2487,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u91 Z1423 91),(R u127 (R u115 Z2850 115) 127),(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨Z178,Z1506,(R u121 Z2978 121),Z178⟩,⟨Z628,(R u101 Z1892 101),Z3618,Z628⟩,⟨Z901,Z2346,Z4001,Z901⟩,⟨Z1217,(R u60 (R u52 Z2658 52) 60),Z1217,Z1217⟩⟩,⟨⟨Z293,Z1582,(R (R (R Z3180 u58 58) u61 61) u64 64),Z293⟩,⟨(R Z703 u94 94),Z2052,Z3868,(R Z703 u94 94)⟩,⟨(R u115 (R u91 Z961 91) 115),Z2374,Z4058,(R u115 (R u91 Z961 91) 115)⟩,⟨(R u121 Z1270 121),Z2764,(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨Z453,(R (R Z1629 u28 28) u64 64),(R u127 (R Z3260 u123 123) 127),Z453⟩,⟨Z787,Z2165,(R u3 Z3921 3),Z787⟩,⟨Z1054,Z2462,Z4134,Z1054⟩,⟨(R Z1339 u94 94),Z2797,(R Z1339 u94 94),(R Z1339 u94 94)⟩⟩,⟨⟨Z490,Z1755,Z3433,Z490⟩,⟨Z810,(R u107 Z2256 107),Z3965,Z810⟩,⟨(R u71 Z1158 71),(R u121 (R u115 Z2525 115) 121),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1434,(R Z2907 u116 116),Z1434,Z1434⟩⟩⟩,⟨⟨⟨Z183,Z1511,(R u121 Z2982 121),Z183⟩,⟨(R Z647 u69 69),(R u101 Z1932 101),Z3668,(R Z647 u69 69)⟩,⟨Z905,Z2359,Z4010,Z905⟩,⟨Z1222,(R u60 (R u52 Z2664 52) 60),Z1222,Z1222⟩⟩,⟨⟨(R u71 Z364 71),(R u127 (R u91 Z1586 91) 127),(R Z3206 u94 94),(R u71 Z364 71)⟩,⟨(R u71 Z742 71),Z2057,Z3876,(R u71 Z742 71)⟩,⟨Z1002,Z2378,Z4067,Z1002⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2781,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z469,(R Z1655 u94 94),(R u127 Z3292 127),Z469⟩,⟨Z795,Z2169,(R u3 Z3935 3),Z795⟩,⟨(R Z1072 u69 69),Z2473,Z4149,(R Z1072 u69 69)⟩,⟨(R u91 Z1384 91),Z2802,(R u91 Z1384 91),(R u91 Z1384 91)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z1760 u97 97),Z3534,(R u107 (R u91 Z535 91) 107)⟩,⟨(R u65 Z856 65),(R u101 Z2304 101),Z3974,(R u65 Z856 65)⟩,⟨(R u71 Z1169 71),(R u52 Z2553 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1470 u25 25) u61 61),(R u121 Z2931 121),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z1497 u94 94),(R u121 Z2940 121),(R u65 Z64 65)⟩,⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44),Z1859,Z3570,(R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44)⟩,⟨Z882,(R u101 Z2322 101),Z3984,Z882⟩,⟨Z1197,Z2592,Z1197,Z1197⟩⟩,⟨⟨(R Z189 u67 67),Z1516,(R u127 (R u121 Z3142 121) 127),(R Z189 u67 67)⟩,⟨Z685,(R u101 Z1939 101),Z3759,Z685⟩,⟨Z910,Z2367,Z4019,Z910⟩,⟨Z1227,(R u101 Z2732 101),Z1227,Z1227⟩⟩,⟨⟨(R u71 Z370 71),(R u127 (R u91 Z1592 91) 127),(R u127 Z3240 127),(R u71 Z370 71)⟩,⟨Z754,(R u121 (R u107 Z2102 107) 121),(R u3 Z3897 3),Z754⟩,⟨(R Z1019 u116 116),(R u127 (R u107 Z2414 107) 127),Z4077,(R Z1019 u116 116)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z2790,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z478,Z1726,(R u127 Z3300 127),Z478⟩,⟨Z800,(R (R u107 Z2219 107) u123 123),Z3953,Z800⟩,⟨Z1103,Z2484,Z1103,Z1103⟩,⟨(R (R u91 Z1393 91) u123 123),(R u127 (R u115 Z2837 115) 127),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1503,(R u121 Z2944 121),(R u65 Z70 65)⟩,⟨Z594,(R Z1870 u116 116),Z3614,Z594⟩,⟨Z895,Z2341,Z3993,Z895⟩,⟨Z1212,(R (R (R u115 Z2642 115) u116 116) u123 123),Z1212,Z1212⟩⟩,⟨⟨Z287,Z1553,(R u121 Z3150 121),Z287⟩,⟨(R Z699 u94 94),Z2049,Z3816,(R Z699 u94 94)⟩,⟨(R u91 Z948 91),Z2371,Z4050,(R u91 Z948 91)⟩,⟨Z1234,Z2748,Z1234,Z1234⟩⟩,⟨⟨(R u65 Z422 65),(R u127 (R u91 Z1598 91) 127),(R u127 Z3257 127),(R u65 Z422 65)⟩,⟨Z774,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u3 Z3907 3),Z774⟩,⟨Z1023,Z2435,Z4110,Z1023⟩,⟨(R Z1336 u94 94),Z2794,(R Z1336 u94 94),(R Z1336 u94 94)⟩⟩,⟨⟨Z484,Z1752,Z3333,Z484⟩,⟨Z805,(R u107 Z2250 107),Z3961,Z805⟩,⟨(R Z1124 u94 94),(R u121 (R u115 Z2516 115) 121),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u91 Z1425 91),Z2859,(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩⟩,⟨⟨⟨Z179,Z1507,(R u121 Z2979 121),Z179⟩,⟨Z631,(R u101 Z1901 101),Z3619,Z631⟩,⟨Z902,Z2348,Z4002,Z902⟩,⟨Z1219,(R u60 (R u52 Z2661 52) 60),Z1219,Z1219⟩⟩,⟨⟨(R u71 Z320 71),(R u127 Z1583 127),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z320 71)⟩,⟨(R Z704 u94 94),Z2054,Z3873,(R Z704 u94 94)⟩,⟨Z970,Z2375,Z4059,Z970⟩,⟨(R u121 Z1271 121),Z2768,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z456,(R (R Z1632 u28 28) u64 64),(R u127 Z3261 127),Z456⟩,⟨Z788,Z2166,(R u3 Z3925 3),Z788⟩,⟨Z1058,Z2463,Z4136,Z1058⟩,⟨(R Z1340 u94 94),Z2798,(R Z1340 u94 94),(R Z1340 u94 94)⟩⟩,⟨⟨(R u107 Z523 107),Z1757,Z3434,(R u107 Z523 107)⟩,⟨(R u65 Z840 65),(R u107 Z2258 107),Z3968,(R u65 Z840 65)⟩,⟨(R u71 Z1161 71),(R u121 (R u115 Z2529 115) 121),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1437,(R Z2908 u116 116),Z1437,Z1437⟩⟩⟩,⟨⟨⟨Z184,Z1512,(R u127 (R u121 Z3132 121) 127),Z184⟩,⟨(R Z651 u69 69),(R u101 Z1933 101),Z3710,(R Z651 u69 69)⟩,⟨Z906,Z2361,Z4011,Z906⟩,⟨Z1223,(R u60 (R u52 Z2665 52) 60),Z1223,Z1223⟩⟩,⟨⟨(R u71 Z366 71),(R u127 Z1588 127),(R Z3207 u94 94),(R u71 Z366 71)⟩,⟨(R u71 Z746 71),(R Z2059 u103 103),Z3878,(R u71 Z746 71)⟩,⟨Z1004,Z2380,Z4070,Z1004⟩,⟨(R u121 Z1279 121),Z2783,(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨Z470,(R Z1656 u94 94),(R u127 Z3293 127),Z470⟩,⟨Z796,(R u107 Z2198 107),Z3940,Z796⟩,⟨(R Z1075 u69 69),Z2475,Z4151,(R Z1075 u69 69)⟩,⟨(R (R u91 Z1389 91) u123 123),Z2803,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z1762 u97 97),Z3548,(R u107 (R u91 Z538 91) 107)⟩,⟨Z859,(R u101 Z2307 101),Z3976,Z859⟩,⟨(R u71 Z1171 71),(R Z2588 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1487,(R u121 Z2932 121),Z1487,Z1487⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2369359 ok2369359)
