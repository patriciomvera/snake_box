import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2435190 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (lf 100617059360931) (lf 100344827939109294114897932) (lf 62129856929895)) (node (node (lf 647215) (lf 102264782405656) (lf 647215) (lf 647215)) (lf 4228259887) (lf 15101272265) (lf 8523800631)) (node (node (lf 119307280507017) (lf 136351656640566) (lf 119307280507017) (lf 119307280507017)) (lf 450601) (lf 1013431976714698912) (lf 3227913)) (node (node (lf 53328528793629) (lf 126459138850916) (lf 53328528793629) (lf 53328528793629)) (lf 140200551833775) (lf 136904835915945) (lf 3227973))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 128104984289417) (lf 1827023) (lf 140203773485231)) (node (node (lf 5436088337) (lf 109961632350236) (lf 5436088337) (lf 5436088337)) (lf 8781505959783715651750) (lf 68725987057755) (lf 8523833451)) (node (node (lf 102815008792731) (lf 647235) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844155546) (lf 130307497435301) (lf 3293467)) (node (lf 15100813469) (lf 55530236715013) (lf 1925227) (lf 3440973))) (node (node (node (lf 1122313) (lf 10200743943) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 132505178546321) (lf 132507057856721)) (node (node (lf 1677893651) (lf 11274936360) (lf 1677893651) (lf 1677893651)) (lf 97318390276241) (lf 1826911) (lf 139104060407996)) (node (node (lf 88521223397525) (lf 136352864600136) (lf 88521223397525) (lf 88521223397525)) (lf 16980091067) (lf 127558852591782) (lf 3309867)) (node (lf 3020202019) (lf 98531217821735768159698950) (lf 68727060930661) (lf 3408225))) (node (node (node (lf 6198790635083801870468) (lf 15033171975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 90673421238057828838834188) (lf 65427317907527) (lf 1007715)) (node (node (lf 47832446984211) (lf 123156845821996) (lf 47832446984211) (lf 47832446984211)) (lf 3959840787) (lf 12986944728738600517712) (lf 140203706269886)) (node (node (lf 4228112407) (lf 16913129596) (lf 4228112407) (lf 4228112407)) (lf 69823216672799) (lf 62129454227497) (lf 3522869)) (node (lf 125905424130181) (lf 8560262138234951729288) (lf 130307900350637) (lf 3506535)))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 14832738501) (lf 69826572574767)) (node (node (lf 1695889) (lf 13892780056) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 14564270233) (lf 2039929)) (node (node (lf 7969714099905612644488) (lf 109963645616186) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120623129) (lf 7181475939) (lf 3211535)) (node (node (lf 53328528744465) (lf 139653278580836) (lf 53328528744465) (lf 53328528744465)) (lf 12685025441) (lf 132506789388457) (lf 3293511))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (lf 1044928033423917192) (lf 62127843418185) (lf 9372022478413690945710)) (node (node (lf 10805715081) (lf 123155772080156) (lf 10805715081) (lf 10805715081)) (lf 26941055115281) (lf 53332555702301) (lf 8255135803)) (node (node (lf 1286173) (lf 15435874371) (lf 1286173) (lf 1286173)) (lf 4094124077) (lf 127558718357668) (lf 3440927)) (node (lf 15100813457) (lf 125907840344261) (lf 109412288176133265261609002) (lf 3408215))) (node (node (node (lf 40134926016521) (lf 11543830572) (lf 40134926016521) (lf 40134926016521)) (lf 129205167055019) (lf 8855378520966094717072) (lf 1085498367919587536)) (node (node (lf 1677893637) (lf 125355600674856) (lf 1677893637) (lf 1677893637)) (lf 132503030833297) (lf 53332690001951) (lf 69826438225983)) (node (node (lf 121506572181645) (lf 1695830) (lf 121506572181645) (lf 121506572181645)) (lf 12684992669) (lf 62129454243941) (lf 3457325)) (node (lf 55528357437477) (lf 44535120453701) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 15436144742) (lf 24740957921293) (lf 24740957921293)) (lf 130304812884139) (lf 103367511432038939215052822) (lf 8389599349)) (node (node (lf 86871620378758) (lf 136350985551916) (lf 86871620378758) (lf 86871620378758)) (lf 1499191) (lf 12986944728738332016672) (lf 3252619)) (node (node (lf 10805829783) (lf 15301640278) (lf 10805829783) (lf 10805829783)) (lf 12819325103) (lf 66528037642313) (lf 3391803)) (node (lf 1026915284114751620) (lf 12175328519692063703106) (lf 132507057823917) (lf 3539307)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 7046832169) (lf 14832738445) (lf 110621361578709332567638062)) (node (node (lf 927837191354318982) (lf 126454038577176) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 136903761928345) (lf 2040024)) (node (node (lf 972865490711117960) (lf 123157785346106) (lf 972865490711117960) (lf 972865490711117960)) (lf 1531963) (lf 1876069) (lf 3326223)) (node (node (lf 10805829789) (lf 139653412798566) (lf 10805829789) (lf 10805829789)) (lf 104466222547104) (lf 136905372803273) (lf 3424585))) (node (node (node (lf 73735) (lf 3539325) (lf 73735) (lf 73735)) (lf 32438747504683) (lf 62127843385361) (lf 62129856716849)) (node (node (lf 14027202705) (lf 136349911810076) (lf 14027202705) (lf 14027202705)) (lf 11215841098488869093392) (lf 16980386013) (lf 14020088513050675216444)) (node (node (lf 51129237069845) (lf 17046683715) (lf 51129237069845) (lf 51129237069845)) (lf 68723570860077) (lf 108203214782563847118798918) (lf 3391779)) (node (lf 11208532131) (lf 15369609413) (lf 130857723322538) (lf 3539287))) (node (node (node (lf 92918464454789) (lf 12483354682) (lf 92918464454789) (lf 92918464454789)) (lf 1053944579064430763) (lf 1777813) (lf 1085498367650955440)) (node (node (lf 10537345173) (lf 138549740404776) (lf 10537345173) (lf 10537345173)) (lf 16174686353) (lf 105784551419033653416149022) (lf 14093884496544365527102)) (node (node (lf 8117414157133615939732) (lf 15302516836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135011022429847708) (lf 66528037642343) (lf 3211569)) (node (lf 6778363941) (lf 99135754527527676485877768) (lf 59930162339885) (lf 3424613))) (node (node (node (lf 95117487743109) (lf 16644104312) (lf 95117487743109) (lf 95117487743109)) (lf 130304812884109) (lf 53332287348761) (lf 1024117)) (node (node (lf 1677910025) (lf 109963377180726) (lf 1677910025) (lf 1677910025)) (lf 34638307581975) (lf 123710025179297) (lf 3416479)) (node (node (lf 12819095707) (lf 16912449622) (lf 12819095707) (lf 12819095707)) (lf 12819292319) (lf 132506789404901) (lf 3522875)) (node (lf 56628540137507) (lf 15705161932) (lf 139104127590605) (lf 3244399)))) (node (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (lf 128104447402149) (lf 778319) (lf 140203907735783)) (node (node (lf 5435957261) (lf 139648178307096) (lf 5435957261) (lf 5435957261)) (lf 16040452267) (lf 8255168603) (lf 8523849851)) (node (node (lf 50031738724379) (lf 136351925076026) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550600218) (lf 107598382910851810972958756) (lf 3178773)) (node (node (lf 88521223381137) (lf 138555109113976) (lf 88521223381137) (lf 88521223381137)) (lf 581699) (lf 9150666052579048063176) (lf 3195211))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 132505178579145) (lf 111225344864161882050265136)) (node (node (lf 1812127763) (lf 100066832859176) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 14832738461) (lf 139104127525053)) (node (node (lf 85837127663781805736280084) (lf 123158724870216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8389107741) (lf 108203214782563297027211302) (lf 3211559)) (node (lf 1351717) (lf 1630279) (lf 62129722712109) (lf 3539291))) (node (node (node (lf 92919001391241) (lf 1105999) (lf 92919001391241) (lf 92919001391241)) (lf 59926672416811) (lf 14832836757) (lf 958563)) (node (node (lf 1237015) (lf 109962706092076) (lf 1237015) (lf 1237015)) (lf 417827) (lf 123160269275294) (lf 17114710238)) (node (node (lf 4228128799) (lf 16107823216) (lf 4228128799) (lf 4228128799)) (lf 69823216705591) (lf 66527500754985) (lf 3391797)) (node (lf 125905424130211) (lf 114912455598217) (lf 132507057873125) (lf 3359079))) (node (node (node (lf 918820095555379332) (lf 85772107743256) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709976289488486540) (lf 66526963769417) (lf 8121147479)) (node (node (lf 88520954929301) (lf 123157516910646) (lf 88520954929301) (lf 88520954929301)) (lf 12752183462) (lf 123709622460577) (lf 3522821)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (lf 105015911309487) (lf 136905372803303) (lf 3309887)) (node (lf 127004935774371) (lf 7315529805) (lf 8855504637150434525356) (lf 3375473))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506545) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 14027432133) (lf 69826572574827)) (node (node (lf 9961593105864873607174) (lf 10201096216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 16711950553) (lf 7986798679)) (node (node (lf 88520954912905) (lf 138550679928886) (lf 88520954912905) (lf 88520954912905)) (lf 450585) (lf 1013431976446263456) (lf 3326217)) (node (node (lf 53328528793625) (lf 131956697071716) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833759) (lf 128108608430249) (lf 3342661))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 1958095) (lf 140203773452463)) (node (node (lf 5436219409) (lf 10469629980) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 53332555816989) (lf 8523833435)) (node (node (lf 10604478619) (lf 704579) (lf 10604478619) (lf 10604478619)) (lf 103366643761306) (lf 129757943210180) (lf 3375389)) (node (lf 10805780625) (lf 11953832472922519257092) (lf 7449976939) (lf 3457357))) (node (node (node (lf 40133315338245) (lf 10201653272) (lf 40133315338245) (lf 40133315338245)) (lf 102815948431523) (lf 132506252353681) (lf 132507057856689)) (node (node (lf 1946329107) (lf 13892911144) (lf 1946329107) (lf 1946329107)) (lf 132503030833321) (lf 53332690034775) (lf 139104060407996)) (node (node (lf 88521223397517) (lf 138551887888456) (lf 88521223397517) (lf 88521223397517)) (lf 103916399599773) (lf 1071984270166769830) (lf 3326251)) (node (lf 55528357404707) (lf 113263121064070) (lf 62129722662989) (lf 3440993))) (node (node (node (lf 7379382255801213173892) (lf 15033491552) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307602444) (lf 12618104422856315822150) (lf 1007667)) (node (node (lf 47832447049751) (lf 125355869110316) (lf 47832447049751) (lf 47832447049751)) (lf 499749) (lf 106389051217826615441096736) (lf 3162371)) (node (node (lf 6375858207) (lf 17046683727) (lf 6375858207) (lf 6375858207)) (lf 11732412989545260630046) (lf 66527500738633) (lf 3359031)) (node (lf 125905692565637) (lf 8560262142083443753096) (lf 139104127639725) (lf 3539303)))) (node (node (node (node (lf 10872733828) (lf 3424627) (lf 10872733828) (lf 10872733828)) (lf 1384489) (lf 15906480325) (lf 69826438324327)) (node (node (lf 1433759) (lf 10201251864) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 16711884953) (lf 13872496543863466164312)) (node (node (lf 972865490711134356) (lf 12482895930) (lf 972865490711134356) (lf 972865490711134356)) (lf 335897) (lf 6778806307) (lf 3244303)) (node (node (lf 10625473221738958618640) (lf 131956831289446) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 104466222547104) (lf 136904835899593) (lf 3342663))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (lf 1044931881915957384) (lf 62128917192781) (lf 1974385)) (node (node (lf 11879456905) (lf 125354795368476) (lf 11879456905) (lf 11879456905)) (lf 62125695672361) (lf 68725987057693) (lf 2072701)) (node (node (lf 18143888236565) (lf 16107044931) (lf 18143888236565) (lf 18143888236565)) (lf 4094124061) (lf 129757741613220) (lf 3178785)) (node (lf 8264866511433774596240) (lf 15369576645) (lf 16040960235) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 12214255623) (lf 40134926082057) (lf 40134926082057)) (lf 129205167022243) (lf 8855446076609906966672) (lf 1085498367919587504)) (node (node (lf 1946329093) (lf 126455112319016) (lf 1946329093) (lf 1946329093)) (lf 11879653521) (lf 69825498701855) (lf 14093884496544902529118)) (node (node (lf 121508719730837) (lf 15033172047) (lf 121508719730837) (lf 121508719730837)) (lf 16980091053) (lf 66527500755045) (lf 3522861)) (node (lf 2751766533) (lf 48933166964805) (lf 62129722466349) (lf 3539297))) (node (node (node (lf 24740957888517) (lf 16107044871) (lf 24740957888517) (lf 24740957888517)) (lf 130304812916909) (lf 1777753) (lf 8121131109)) (node (node (lf 100066162565254) (lf 139649520484396) (lf 100066162565254) (lf 100066162565254)) (lf 4228309031) (lf 12986944727638820388896) (lf 3293443)) (node (node (lf 12819112095) (lf 15435874390) (lf 12819112095) (lf 12819112095)) (lf 12819325087) (lf 66528037642281) (lf 3440955)) (node (lf 1026915284316102788) (lf 1695949) (lf 139104396091597) (lf 3195245)))) (node (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (lf 89464347790445215167578120) (lf 15906480269) (lf 110621361574202983892762670)) (node (node (lf 1187857) (lf 131951596797976) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 1117015867454455960) (lf 16712007896)) (node (node (lf 1269787) (lf 125356808634426) (lf 1269787) (lf 1269787)) (lf 34638576050203) (lf 59930162274341) (lf 3490065)) (node (node (lf 10805829785) (lf 136355548954736) (lf 10805829785) (lf 10805829785)) (lf 12752126112) (lf 136905372803241) (lf 3457353))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (lf 32438613270563) (lf 62128917192721) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11216124826914795094032) (lf 15101304989) (lf 14020088513050138345532)) (node (node (lf 18143888187405) (lf 13422420040) (lf 18143888187405) (lf 18143888187405)) (lf 68723570860061) (lf 108203214782563847118798886) (lf 3457315)) (node (lf 11476967587) (lf 13758931077) (lf 1941613) (lf 3359067))) (node (node (node (lf 92919001325701) (lf 13422362631) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064422562) (lf 1810629) (lf 1085497268139327664)) (node (node (lf 10268876933) (lf 139649252048936) (lf 10268876933) (lf 10268876933)) (lf 8855234388183685070992) (lf 105785658223678075989245982) (lf 14093884494345342271550)) (node (node (lf 8117414157133615939724) (lf 15435874383) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1564735) (lf 62129454243913) (lf 3309873)) (node (lf 55528357404677) (lf 99135754527527676485861384) (lf 68726792233005) (lf 3457381))) (node (node (node (lf 95118293082253) (lf 16912539772) (lf 95118293082253) (lf 95118293082253)) (lf 6936768500368374268044) (lf 66526426882121) (lf 958565)) (node (node (lf 2214797333) (lf 12214460470) (lf 2214797333) (lf 2214797333)) (lf 93696104730988573316399126) (lf 123709890961617) (lf 3449251)) (node (node (lf 14966579355) (lf 17046683734) (lf 14966579355) (lf 14966579355)) (lf 17114325175) (lf 136904835916005) (lf 3211583)) (node (lf 56628540203047) (lf 1679437) (lf 139104127590573) (lf 3285391)))) (node (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (lf 97318121824393) (lf 909391) (lf 132507192058031)) (node (node (lf 2214731785) (lf 92369446043676) (lf 2214731785) (lf 2214731785)) (lf 12819226791) (lf 6376087579) (lf 8389615723)) (node (node (lf 32437673615379) (lf 138550948364346) (lf 32437673615379) (lf 32437673615379)) (lf 94905178115550791936065562) (lf 107598678058756990325784612) (lf 3227927)) (node (node (lf 10805813401) (lf 139654620758136) (lf 10805813401) (lf 10805813401)) (lf 811075) (lf 8855486620552901755048) (lf 3244363))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (lf 10994736881380318601250) (lf 132506252353741) (lf 13577312605488242360368)) (node (node (lf 10109040946669330530323) (lf 102265856147496) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 132503030849705) (lf 16980353181) (lf 16980476124)) (node (node (lf 85837127663781805736280076) (lf 125357748158536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570745373) (lf 131407277777063) (lf 3227943)) (node (lf 24741763391523) (lf 56630687899719) (lf 68726792478821) (lf 3211615))) (node (node (node (lf 110511187435657) (lf 1695879) (lf 110511187435657) (lf 110511187435657)) (lf 59926403964941) (lf 14832672917) (lf 1007735)) (node (node (lf 47830433718291) (lf 11543371820) (lf 47830433718291) (lf 47830433718291)) (lf 417811) (lf 139652943691934) (lf 17114710206)) (node (node (lf 6375612447) (lf 16643981391) (lf 6375612447) (lf 6375612447)) (lf 69823216705583) (lf 57731273269289) (lf 3424565)) (node (lf 125905692565667) (lf 8560262142083443769540) (lf 139104396091627) (lf 3408231))) (node (node (node (lf 918828891648401540) (lf 92369177608216) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 53332287234073) (lf 8121147447)) (node (node (lf 119307280507029) (lf 125356540198966) (lf 119307280507029) (lf 119307280507029)) (lf 12752183446) (lf 1013431976714764496) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 132506789404873) (lf 3350935)) (node (lf 100617059377319) (lf 7315497029) (lf 9298240007368015970476) (lf 3408241))))) (node (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 14832771277) (lf 69826572574823)) (node (node (lf 1302673) (lf 109961363914776) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 15101272217) (lf 7986798647)) (node (node (lf 119307817394313) (lf 139650191573046) (lf 119307817394313) (lf 119307817394313)) (lf 991287) (lf 1013430876934635680) (lf 3178765)) (node (node (lf 53328528777241) (lf 136354743648356) (lf 53328528777241) (lf 53328528777241)) (lf 12819341489) (lf 136905372803301) (lf 3211591))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (lf 1044931881915957412) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 82209907429036952849055752) (lf 13892812828) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695688749) (lf 68725718605853) (lf 8523833403)) (node (node (lf 12483526811) (lf 15033172035) (lf 12483526811) (lf 12483526811)) (lf 104466155389082) (lf 129757943210148) (lf 3490077)) (node (lf 123705863905425) (lf 11953940561512599404548) (lf 7449960547) (lf 3244369))) (node (node (node (lf 40133852209157) (lf 11274616839) (lf 40133852209157) (lf 40133852209157)) (lf 129204227498147) (lf 8855446076609906966728) (lf 132507057660081)) (node (node (lf 15944596496389) (lf 11274993704) (lf 15944596496389) (lf 15944596496389)) (lf 11879686289) (lf 69825498701915) (lf 139104060407996)) (node (node (lf 121506840682651) (lf 139651399532616) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021037) (lf 130857387475110) (lf 3391789)) (node (lf 6778298403) (lf 126457663250566) (lf 62129722662957) (lf 3473761))) (node (node (node (lf 7379454313395251101828) (lf 15301927012) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318390292621) (lf 12618104422856315822102) (lf 811059)) (node (node (lf 84022336846697872777953286) (lf 126455380754476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 303125) (lf 12986944728738600517664) (lf 3195139)) (node (node (lf 86441664369572614550798358) (lf 17047347326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11732696719070564040734) (lf 66527500738601) (lf 3522871)) (node (lf 774711505958748292) (lf 647245) (lf 139104396091621) (lf 3359083)))) (node (node (node (node (lf 1089541) (lf 3473779) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 13758931085) (lf 69826438291503)) (node (node (lf 1695903) (lf 123155503644696) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 136904298930377) (lf 16712007896)) (node (node (lf 972861642219094152) (lf 13893058618) (lf 972861642219094152) (lf 972861642219094152)) (lf 991273) (lf 7181492323) (lf 3260687)) (node (node (lf 10625756950164884619280) (lf 136354877866086) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 12752224432) (lf 136904835899561) (lf 3375433))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (lf 1044931881915941000) (lf 62128917192777) (lf 62129856946257)) (node (node (lf 14026940553) (lf 126454307012636) (lf 14026940553) (lf 14026940553)) (lf 62125695672337) (lf 68725718491165) (lf 14020088513050675347548)) (node (node (lf 51129505521691) (lf 16643981379) (lf 51129505521691) (lf 51129505521691)) (lf 8389107771) (lf 1062977070777794724) (lf 3277089)) (node (lf 1335331) (lf 13490495621) (lf 15906726059) (lf 3473751))) (node (node (node (lf 79790579942186610048679940) (lf 12214919222) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 837765199746654370) (lf 1810649) (lf 8892402629997261095088)) (node (node (lf 10182728842672787832836) (lf 131952670539816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16174686377) (lf 69825364451415) (lf 14093884496544902529086)) (node (node (lf 121508719730829) (lf 15034081376) (lf 121508719730829) (lf 121508719730829)) (lf 16980091037) (lf 57731273498697) (lf 3522863)) (node (lf 6778331173) (lf 99135754527527676485877828) (lf 68726792429645) (lf 3375461))) (node (node (node (lf 42334217805837) (lf 16107233392) (lf 42334217805837) (lf 42334217805837)) (lf 103915460010125) (lf 53332287348809) (lf 991349)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 4228309015) (lf 123710025212121) (lf 3326211)) (node (node (lf 14966595743) (lf 16107044950) (lf 14966595743) (lf 14966595743)) (lf 17114325179) (lf 62129453998121) (lf 3473723)) (node (lf 1368103) (lf 1925325) (lf 139104396091565) (lf 3309933)))) (node (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (lf 97318121824421) (lf 663631) (lf 132507192090855)) (node (node (lf 1140957193) (lf 136349643374616) (lf 1140957193) (lf 1140957193)) (lf 11745452199) (lf 6376104027) (lf 16712007896)) (node (node (lf 32437673631771) (lf 126456320278586) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550665770) (lf 107598678076773038304280644) (lf 3391763)) (node (node (lf 123705863954585) (lf 138554572243056) (lf 123705863954585) (lf 123705863954585)) (lf 12617908384) (lf 132506789159081) (lf 3490121))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 101553310987325458780586000) (lf 13577312605488510992464)) (node (node (lf 1543675923) (lf 139648446742556) (lf 1543675923) (lf 1543675923)) (lf 97318524526761) (lf 139103322218701) (lf 114852565098911132447113276)) (node (node (lf 51129505521685) (lf 13893173320) (lf 51129505521685) (lf 51129505521685)) (lf 4094009373) (lf 108203214755541699262988326) (lf 3522851)) (node (lf 11476983971) (lf 15369543813) (lf 62129722712165) (lf 3391835))) (node (node (node (lf 110511187370117) (lf 13422878792) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 1810581) (lf 974965)) (node (node (lf 10537312389) (lf 100067101294636) (lf 10537312389) (lf 10537312389)) (lf 450611) (lf 140202833862815) (lf 115457101795695841518534718)) (node (node (lf 8117414157133615890572) (lf 15436734566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 34638576148527) (lf 62129454243881) (lf 3326257)) (node (lf 6778298373) (lf 128107132035271) (lf 110016382146554406048989228) (lf 3506533))) (node (node (node (lf 95118293049477) (lf 17046683655) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488486564) (lf 48934106505241) (lf 8523817079)) (node (node (lf 1677893641) (lf 13893025846) (lf 1677893641) (lf 1677893641)) (lf 105015642742935) (lf 123709890961569) (lf 3482023)) (node (node (lf 12819095703) (lf 125359358771296) (lf 12819095703) (lf 12819095703)) (lf 17114325167) (lf 128108608659657) (lf 3244351)) (node (lf 88858040197222780681601030) (lf 5436448837) (lf 130307497500845) (lf 3309935)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506553) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 128104984289447) (lf 1712335) (lf 140203907735727)) (node (node (lf 3288473609) (lf 100066027552796) (lf 3288473609) (lf 3288473609)) (lf 16040452263) (lf 12765696389844770185242) (lf 8389615707)) (node (node (lf 10404368998033204142098) (lf 139650460008506) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466222637226) (lf 107598678076771388835266596) (lf 3326231)) (node (node (lf 123705863938201) (lf 139654889193596) (lf 123705863938201) (lf 123705863938201)) (lf 1613893) (lf 9150666052579047833768) (lf 3293515))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (lf 96218878664867) (lf 132506252353737) (lf 13577312604388730732592)) (node (node (lf 1220629) (lf 11274838056) (lf 1220629) (lf 1220629)) (lf 16174686383) (lf 139103053652125) (lf 16980476092)) (node (node (lf 85837127663780156267462668) (lf 126457259802696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12685107373) (lf 130857454854342) (lf 3309863)) (node (lf 2751766563) (lf 98530627489893313900199942) (lf 59930565189677) (lf 3318163))) (node (node (node (lf 110512261177481) (lf 704519) (lf 110512261177481) (lf 110512261177481)) (lf 59926672416805) (lf 120960776175764) (lf 974947)) (node (node (lf 47830836387863) (lf 13892943916) (lf 47830836387863) (lf 47830836387863)) (lf 3959873587) (lf 1843297) (lf 17114579134)) (node (node (lf 4228112411) (lf 16644694136) (lf 4228112411) (lf 4228112411)) (lf 69823216705567) (lf 66528037642341) (lf 3473717)) (node (lf 95119098552453) (lf 7969930299079227113608) (lf 132507057873069) (lf 3424615))) (node (node (node (lf 918828892453707908) (lf 94568200896536) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 66526963769369) (lf 8523800679)) (node (node (lf 88520954929289) (lf 126456051843126) (lf 88520954929289) (lf 88520954929289)) (lf 12282282134) (lf 8302034753247350751392) (lf 3383707)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 132506789404841) (lf 3547567)) (node (lf 127005338443943) (lf 5167947789) (lf 9298226494919463764140) (lf 3441009))))) (node (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 15906513101) (lf 62129856897071)) (node (node (lf 1433745) (lf 10201194520) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 16711885001) (lf 7986667575)) (node (node (lf 720660063086346376) (lf 12482797626) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691323417) (lf 6913040483) (lf 3162383)) (node (node (lf 53328528777233) (lf 138553766936676) (lf 53328528777233) (lf 53328528777233)) (lf 12819341473) (lf 132506789388489) (lf 3227975))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 53331750395977) (lf 9372026984762365821102)) (node (node (lf 9731940489) (lf 10469687324) (lf 9731940489) (lf 9731940489)) (lf 62125695688745) (lf 68725987057741) (lf 8255266875)) (node (node (lf 12483543195) (lf 15301640259) (lf 12483543195) (lf 12483543195)) (lf 1548349) (lf 1062977070777794724) (lf 3522845)) (node (lf 15100813465) (lf 13758963909) (lf 7449960491) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 11275395112) (lf 40133852274697) (lf 40133852274697)) (lf 129205167038635) (lf 8265082710607389065360) (lf 132506789224625)) (node (node (lf 1946361877) (lf 123156577386536) (lf 1946361877) (lf 1946361877)) (lf 16174686381) (lf 69825498701911) (lf 2089087)) (node (node (lf 121506572230797) (lf 704591) (lf 121506572230797) (lf 121506572230797)) (lf 139100906021021) (lf 1908841) (lf 3440941)) (node (lf 3020234789) (lf 1646665) (lf 68727060930637) (lf 3490145))) (node (node (node (lf 1155085) (lf 15435874311) (lf 1155085) (lf 1155085)) (lf 130304007577771) (lf 12618104419557713690646) (lf 13651140118578578866226)) (node (node (lf 100615985504407) (lf 131952938975276) (lf 100615985504407) (lf 100615985504407)) (lf 11363716799950563344404) (lf 12986944728738600452128) (lf 3227907)) (node (node (lf 10805829787) (lf 15033172054) (lf 10805829787) (lf 10805829787)) (lf 12819325111) (lf 57731139051561) (lf 3359035)) (node (lf 1026915284316102818) (lf 876623) (lf 132507057823949) (lf 3441003)))) (node (node (node (node (lf 872488965) (lf 3506547) (lf 872488965) (lf 872488965)) (lf 57727649128487) (lf 15906611405) (lf 110620845065368920025317422)) (node (node (lf 1695919) (lf 125354526933016) (lf 1695919) (lf 1695919)) (lf 91277957943850287122169894) (lf 123709622395033) (lf 2040040)) (node (node (lf 972865490711134344) (lf 12482953274) (lf 972865490711134344) (lf 972865490711134344)) (lf 991257) (lf 6913024035) (lf 3293455)) (node (node (lf 88521357631641) (lf 138553901154406) (lf 88521357631641) (lf 88521357631641)) (lf 12752224416) (lf 128108474212521) (lf 3408201))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1400875) (lf 53331750363153) (lf 62129856913489)) (node (node (lf 11879587985) (lf 131951865233436) (lf 11879587985) (lf 11879587985)) (lf 62125695639569) (lf 15101305037) (lf 14020088513050675347516)) (node (node (lf 15944730714125) (lf 16912449603) (lf 15944730714125) (lf 15944730714125)) (lf 33539064438813) (lf 1892455) (lf 3359011)) (node (lf 87650737709102135901454371) (lf 125907571875973) (lf 16040943787) (lf 3490135))) (node (node (node (lf 84122371432581) (lf 12482723847) (lf 84122371432581) (lf 84122371432581)) (lf 1053937981860438178) (lf 1777861) (lf 1085498367919390896)) (node (node (lf 86321931657349) (lf 136350717116456) (lf 86321931657349) (lf 86321931657349)) (lf 132503030800529) (lf 69825364418591) (lf 14093884496544902398014)) (node (node (lf 6936696433977169445004) (lf 15301640271) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905906333) (lf 57731273498665) (lf 3178801)) (node (lf 3020201989) (lf 99135754527523827993837576) (lf 68726792429613) (lf 3391845))) (node (node (node (lf 9887797112474236461060) (lf 16643981319) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130304812884133) (lf 66526963769431) (lf 8389566565)) (node (node (lf 2214797335) (lf 12214362166) (lf 2214797335) (lf 2214797335)) (lf 3691307031) (lf 123710025212065) (lf 3350935)) (node (node (lf 10671579287) (lf 16643981398) (lf 10671579287) (lf 10671579287)) (lf 12819292335) (lf 66527500509225) (lf 3506491)) (node (lf 56627600613411) (lf 1925327) (lf 132507057627309) (lf 3211631)))) (node (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (lf 92919941079177) (lf 647239) (lf 140203907735787)) (node (node (lf 3288473613) (lf 138548666662936) (lf 3288473613) (lf 3288473613)) (lf 12819226795) (lf 6241869851) (lf 16712007896)) (node (node (lf 32437539397651) (lf 131953878499386) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124558541550665754) (lf 107598678076773038304280612) (lf 3522835)) (node (node (lf 15100813471) (lf 139654083887216) (lf 15100813471) (lf 15100813471)) (lf 565315) (lf 136904835670185) (lf 3162443))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (lf 58827831894059) (lf 123709085556937) (lf 13577312605488510992432)) (node (node (lf 1812111379) (lf 94569274638376) (lf 1812111379) (lf 1812111379)) (lf 11879702701) (lf 16980353229) (lf 14020088509751603462204)) (node (node (lf 85835946946058649289785356) (lf 13422477384) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 8389107757) (lf 108203214782563847118569510) (lf 3162407)) (node (lf 93469629776035) (lf 1026932878649892996) (lf 68727060930667) (lf 3490139))) (node (node (node (lf 110512261111941) (lf 647175) (lf 110512261111941) (lf 110512261111941)) (lf 26941055131685) (lf 14832836805) (lf 1007733)) (node (node (lf 85772108734596) (lf 102266124582956) (lf 85772108734596) (lf 85772108734596)) (lf 483379) (lf 139653010940110) (lf 140203773386943)) (node (node (lf 1302559) (lf 16107044943) (lf 1302559) (lf 1302559)) (lf 34638576148511) (lf 66527500755017) (lf 3375413)) (node (lf 95119098552483) (lf 128107132035269) (lf 110016824868412175078228012) (lf 3539301))) (node (node (node (lf 112711552966797) (lf 17046757502) (lf 112711552966797) (lf 112711552966797)) (lf 8707655931444491223180) (lf 66526426882073) (lf 8121147495)) (node (node (lf 5972893717) (lf 12214517814) (lf 5972893717) (lf 5972893717)) (lf 104465886920854) (lf 123709890896033) (lf 3514795)) (node (node (lf 14966579351) (lf 126458870415456) (lf 14966579351) (lf 14966579351)) (lf 17114325151) (lf 128108608659625) (lf 3277119)) (node (lf 100616656707747) (lf 6241787981) (lf 139104127393965) (lf 3342703)))) (node (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (lf 128104984289445) (lf 1695943) (lf 140203773485287)) (node (node (lf 5435957257) (lf 102265050841116) (lf 5435957257) (lf 5435957257)) (lf 16040583343) (lf 1810525) (lf 8389615675)) (node (node (lf 10404369013426501148690) (lf 13422362691) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104466222637210) (lf 107598678076773038304034852) (lf 3244315)) (node (lf 10805813393) (lf 55530505183301) (lf 9150666052578913616040) (lf 3342667))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 123709085524113) (lf 132507192074417)) (node (node (lf 15944596496403) (lf 109962437656616) (lf 15944596496403) (lf 15944596496403)) (lf 11879686313) (lf 1135030266232406172) (lf 16980345020)) (node (node (lf 85837127663781805736230924) (lf 131954818023496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12685107357) (lf 130857454854310) (lf 3522857)) (node (lf 55528088969251) (lf 98531217785703672605851654) (lf 68726792478765) (lf 3375457))) (node (node (node (lf 110512261243017) (lf 1106006) (lf 110512261243017) (lf 110512261243017)) (lf 90673421238059478307651620) (lf 52232775721031) (lf 974899)) (node (node (lf 47832447000599) (lf 11543429164) (lf 47832447000599) (lf 47832447000599)) (lf 3959840803) (lf 53332690018385) (lf 140203706269886)) (node (node (lf 6375596059) (lf 16912449615) (lf 6375596059) (lf 6375596059)) (lf 69823216672815) (lf 62129454227529) (lf 3506485)) (node (lf 125905692598437) (lf 8560226109437932765320) (lf 139104127639781) (lf 3457383))) (node (node (node (lf 647185) (lf 100065759117336) (lf 647185) (lf 647185)) (lf 3288719399) (lf 66526426767385) (lf 8523800663)) (node (node (lf 119307817394327) (lf 131953610063926) (lf 119307817394327) (lf 119307817394327)) (lf 104465886920854) (lf 1013431976714764448) (lf 3178761)) (node (node (lf 18144022470681) (lf 139653010145376) (lf 18144022470681) (lf 18144022470681)) (lf 140200551866543) (lf 136904835915977) (lf 3178821)) (node (lf 127005875314855) (lf 7315628109) (lf 1957999) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x267e2ae854b1315 0x267c4c085511305 0x11bc23e888a933f 0x259c239893888fb) (w 0x11bc23c89369343 0x130c27249a19342 0x12a427549a38946 0x181c29949a58856)) (q (w 0x11c423349a783e6 0x2a4d4c68701be 0x7fc11549ab8366 0x20843a749ad8afa) (w 0x20a43ac49af8e0e 0x20a440a4759902a 0x1bb24d9c8271363 0x1aba376c0030dde))) (q (q (w 0x1bcc3ad49b58d3e 0x8b40d88208936f 0x12c435d49b98456 0x1b9c408879a9377) (w 0xfc24dec00307d2 0x17ac1f849bf896e 0x270e40087d29383 0x1ba437349c58eba)) (q (w 0x1c22374c0030dcf 0xc04186e51046 0x27262c9868e938f 0xb3c11680ad0ca5) (w 0x20d43b149cb8b12 0x273641a87d88ec7 0x110c28049cf8f9a 0x274e245869093a3)))) (q (q (q (w 0x94a4eac829104d 0x275e13d82790366 0x199a4ecc9b71055 0x1f6c404c6f11012) (w 0x24402c89b893b7 0x8224dcc377059a 0x1cc05949dd836a 0x278625584e493bf)) (q (w 0x1bbe04186ef0e21 0x1cc13d47118f16 0xb340c9839293c7 0x1bf4403866693cb) (w 0x26e61b989b893cf 0x20924f4c1a50121 0x1ac440389eb906a 0x11dc49b48078cce))) (q (q (w 0x1d8637d876093db 0x1eaa4f7c5f107e1 0x27ce41c89f19032 0x11924f7c5df13dd) (w 0x205a37ec6fd0f4e 0x20d441949f59032 0x27de1da852a9067 0x1f723b2c6fb0ec9)) (q (w 0x20cc3fc47dd9032 0x27ee4ea87fa93f3 0x27f641388290f81 0x122c34949ff89ca) (w 0x1f1e3e487c69403 0x1afa501c5730d1d 0x5d40744a058976 0x1e62503c2f905fa))))) (q (q (q (q (w 0x20c1f487091046 0x282e30386011413 0x1fe2506c3590d9d 0x5cc0914a0f906a) (w 0x284e41987be9423 0xb343284a158d96 0x2866166822a942f 0x43a50dc2cd0c95)) (q (w 0x148a50ec48f034e 0x2a50fc3ab0b1e 0x20643e84a2190a2 0x122421e85048fa3) (w 0x28961d585229447 0x14a2513c4910d2d 0x28ae2c78a298756 0x1d1a516c489021d))) (q (q (w 0x21c40054a2f9032 0x28be517875a9463 0x1af23a2c8290e89 0x12ac09f4a338696) (w 0x1bcc3e14a358672 0x12442cb8692946f 0x8ac0d881e89473 0x20a43e74a3b845a)) (q (w 0x24251fc7fb147b 0x26c43e74a418572 0x20b440087488f9f 0x1bee37d87268e93) (w 0x1c9e15c81fb0455 0xbf24d8c36f05ed 0x7dc17b4a4383ee 0x26c60fd89b0948b)))) (q (q (q (w 0x146a523c36b0121 0xdcc36d4a49938a 0x141c2a5851a9497 0x293e0fb8222949b) (w 0x20b2528c4870d25 0x1d243574a539002 0x6c4005474984c6 0xbea52ac22b045a)) (q (w 0x1a7c3584a5786e6 0x1a642e786ae94b3 0x297640a868a94b7 0x186436d46f18de2) (w 0x298630e809094bf 0x1aea531c1ff0451 0xbea204c40b0812 0x127c35d440b8706))) (q (q (w 0x17942924a658b66 0x1b162f686c494cf 0x1afa534c5db07e1 0x29b62588a6b8696) (w 0x8b2537c3051171 0x242538c2c303be 0xd9c17d4a7383f6 0x29de2cb8a5094eb)) (q (w 0x8b23ecca0f0fb1 0x242507c22b0362 0x209253cc37506ee 0x17ac5344a7b9066) (w 0x12ec1a686be94d3 0x29fe21b850494fb 0xbea540c3ab08b9 0x131c3674a8386fa)))))) (q (q (q (q (q (w 0x291e1b48a46950b 0x88a543c46f121d 0x17dc1f84a8983ae 0x1bdc3924a8b8bc6) (w 0x1c962d986ba8def 0xfa2546c3790639 0xd4c17d4a8f8f32 0x2a4e30286349523)) (q (w 0x2a3254ac29b0455 0x69c1ca4a8d847e 0x2a6615f8a88952f 0x1b3a54dc1cd1309) (w 0xc5232fc65f0cc6 0x196c3684a9d8d4a 0x19f429946d18da6 0x7b40ff898d0a0e))) (q (q (w 0xf3c04f83cc8da7 0x168c2d28514953f 0xb9c4ec86ae8b4b 0x1aba550c2d7065a) (w 0x160c1e14aa38d32 0x10cc31e4aa5878a 0x2aa62838516954f 0x131c3684aab8cd6)) (q (w 0xa4c0484aad8c0a 0x110c2814aaf815e 0x2ace1ba86da9563 0x2ad616882bd0121) (w 0xf8252fc37314bd 0x148a55bc055075a 0xaec0484ab98bb2 0x2aee1d583da8577)))) (q (q (q (w 0x1d9a55ec6150a7d 0x39c04849eb93d6 0x2b062f286ba957f 0x2b0e0f083b50a51) (w 0x1c62562c5751451 0xc06686e31042 0x2be0578090819b 0x26cc357471982da)) (q (w 0x15742e0868b158f 0x1c343f987769593 0x68c16583928eef 0x79c00381ea9597) (w 0x7ae1b3831e83cf 0x1c123d3c8350f4d 0xfa403787971042 0x1a3a3cbc42b0866))) (q (q (w 0x5bc0914acd8b0a 0x19bc52d4acf864a 0x145c33086ae94b7 0x2b4e2bb822495a3) (w 0x2b562b6842d07a1 0x145a4f4c19513d1 0x1f4c56bc6b50cc2 0x1d7437986f51056)) (q (w 0xebc29446f38eb6 0xa540da82528deb 0x2b661d8852a8eb7 0x194a56dc1f705f1) (w 0x3f41114add8b2a 0x2b862bb852495bf 0x1b02571c58f0a49 0xd4c17c4ae58696))))) (q (q (q (q (w 0x141c2e2851695cf 0x2bae117831495d3 0x13aa3cdc79b07d1 0x15c42924aed885a) (w 0x2bc6206852a95df 0x2bce34587cf1555 0x94257ac1ff05f1 0x12443484af78522)) (q (w 0x1a362bf868c95f3 0xe4a57dc173024d 0x27141734afd86a6 0x6dc1a98aea938b) (w 0x2c06283853095ff 0xb344d64b038776 0x1c263848082960b 0x2c1e33785c10d5d))) (q (q (w 0x1f4a576c47b15d9 0x61427547d394a6 0xac44d7808294a7 0xb1415b8090935f) (w 0x2c2e1dd85349613 0x281a586c19f148d 0x27ec31e4b0f83ee 0x145a589c6af1623)) (q (w 0x199435a8b158fa6 0x226258bc66f0cc6 0xcb452c4b19861e 0x2c760fd82f89637) (w 0x14b258fc42f07a1 0x29dc4694b218bd2 0x1e7e3cf83e89647 0x1a7c592c4ab0d61)))) (q (q (q (w 0x2ca6249845c964f 0x104403c4b2b8976 0x2cbe4e68824965b 0x1aea598c2bf0719) (w 0x28dc3d54b338bd6 0x28de30c853c8f57 0x1ff2380c8110e01 0x8aa40bc8171032)) (q (w 0x2cde0ff8b3580be 0x2ce633c855d0d15 0xa3c0c8110f01 0x1a2a371c8210dc6) (w 0x1a643674b3b8cf2 0x2cfe2618462967b 0x2d0616b832d05cd 0xb3c5a1c05d0455))) (q (q (w 0x2d1e12181b6968b 0xf8a5a4c5af049d 0xb341c94b4b873a 0x2d3e2c38522969b) (w 0x260a5a8c42d0c79 0x2425a9c5cf0b92 0x197428b4b558596 0x108c20e865096af)) (q (w 0x2d6e02c80b296b3 0x2425aec7a71025 0x29021c1c3810706 0x156449e4b5f8596) (w 0x155c4654559917e 0x23222acc5590ade 0x22725b0c1d1038e 0xc3445c4b63867e))))))) (q (q (q (q (q (q (w 0xdbc0484b65860a 0x3642324b6786e2 0xd4c2ff86cc96d3 0x15442b4893c96d7) (w 0xbe40738a7296db 0x1bc44134a7385f6 0x108c20f85428de3 0x149e0ef8526904f)) (q (w 0x2dbe182830f10fd 0x243a4efc44113bd 0x2dc6488891d098e 0x2dce33c867b11ed) (w 0x2dd6163819f13bd 0x1c325bbc4050895 0x1ddc041470d8fe6 0x1fce34c86b08eef))) (q (q (w 0x287601d80391439 0x2de6210841d0a05 0x1caa5bdc5e90a4d 0x20c0c587071042) (w 0x13841e484628e57 0x2dfe2ff863496fb 0x28225c0c6190c95 0x9ea5c1c4cf099a)) (q (w 0x48c18f4b8583be 0xce4196889e970f 0x2e2e2d586da9713 0x2e3633b85510d15) (w 0x2e3e202840f0c9d 0x2e4643d81cd111d 0xbda5c9c05f0221 0x21ea5cac03b007a)))) (q (q (q (w 0x9e25cbc30f061a 0x1f25ccc40f0822 0x2d6c0888411004a 0x20cc4094b9b80b2) (w 0x1e6441187ee973b 0x1c7a3ccc3e90c1e 0x6da373c0030dce 0x16c4ef4245848a)) (q (w 0x277e121831c8e3f 0x145a5cfc5570d15 0x20d43b34ba18cca 0x1dc63be87708ecf) (w 0x260a5d1c831062e 0x2a625d2c5650ad6 0x1441114ba780b2 0x1b9637280029753))) (q (q (w 0x20a3bbc77706c5 0xdcc1c9470d8e1a 0x2eb628385329757 0x10fc0484baf8c0a) (w 0x2d2614c8b489763 0x135a314c4230c51 0x108426c44d78842 0x136e21084da89b3)) (q (w 0x822313c4230c4d 0x108c3124209807a 0x81e01e82068c4b 0x3aa4eec29513b9) (w 0xec07440eb8076 0x111620e844481d3 0x111a225c41d0895 0x10742244447883a))))) (q (q (q (q (w 0x18e01c80628893 0x192030c03900c1 0x108438c40658072 0x2abe2118aae8e33) (w 0x10d25bbc41d16ed 0xdc1de4435882a 0xefe01b83be877b 0x1321e0c0370781)) (q (w 0xe5c1d1404d8062 0xe961cb83a48747 0x134a268c41909a1 0x106c30944d38832) (w 0x183e20d860e8c27 0x392308c41b0c21 0xd40fa40338066 0x7d63358a4c81cb))) (q (q (w 0x2aaa526c58914e1 0x122455b4a718a96 0x2ade3388b1a9557 0x2d12511c1a71445) (w 0x19c45a04b1b8b2a 0x269e34289a69683 0x2cea59cc66b1671 0x19c45504b3b88de)) (q (w 0x1bce33786f29543 0x2b223ccc41b0f31 0x10543cb4ac98cde 0x2d162368b7c8f2f) (w 0x72001c6eb0005 0x1c2c041401d8df2 0x1be638380828dd7 0x292041c70f0105)))) (q (q (q (w 0x1c5405d40a58e26 0x2ee38b80ba8e0f 0x6ba0b2c72902c9 0x1ccc0d7470b8e62) (w 0x1c4e39781ae8e1f 0xa3a0d7c735035d 0x1e741f4428f8e9a 0x1c563d1840087d3)) (q (w 0x1272200c7a10801 0x1edc24e47178f6a 0x1cbe3dc849c8e53 0x16a224ec7b30939) (w 0x1f942d447318fd2 0x16a63f385a88e67 0x199a39ac80b0ccd 0x2034333474d901e))) (q (q (w 0x1c4e41a87128ccf 0x1cca24ec8350939 0x20043c94733906a 0x1e7640087de8f27) (w 0x1c3a3d0c8010ffd 0x200438a470f9002 0x1e563e487948e2b 0x2923d1c7c90f5d)) (q (w 0x1f2439440a58f92 0x1da641487688e53 0x1c2a383c8290e0d 0x20a438b470b9052) (w 0x1e4640c87908e2f 0x1d2a39ac8190e69 0x1df439f474b8efa 0x763be801c8e7f)))))) (q (q (q (q (q (w 0x6ba05dc77d0175 0x1df414741af8efa 0x1cde4108736851f 0x1faa37cc8210df1) (w 0x208c372477d9046 0x1ebe4118a8e8dcb 0x1c6a3c3c8110f0d 0x204439d471b9022)) (q (w 0x1e263de87888e77 0xa390c7bd0e41 0x1ef404140038f7a 0xfa63de83e88107) (w 0x1c72381c77b0e05 0x1dec3a1471d8ef6 0x1d563bd87548e87 0xefa1dec3990779))) (q (q (w 0xe641e043bf8732 0xef620b83bc8783 0xf021dfc417077d 0x216c00543c1882e) (w 0xf0e20f83c28ef7 0x27721e2c41f0789 0xfc00547b3807a 0x1ede42c800a8f6b)) (q (w 0x2a3dcc41f1549 0x211c00547bd90aa 0x1f7e43b800a8f93 0x2a3f2c8690015) (w 0x213400547e790be 0x1fae421800a8fd3 0x2a3ffc8730015 0x21b4005480190c6)))) (q (q (q (w 0x20363348b3a9017 0x26e2407c69f1541 0xa403c481186ea 0x25942638b3c9033) (w 0x41a410c35306da 0x484190482381d6 0x279a414ca470122 0x13143cf86ed0a16)) (q (w 0xadc1628828906b 0x1440594829867a 0xb6416d86e880a3 0x16c22080b290b3) (w 0x218e1be832490b7 0x11fe239847f1115 0x11fe23f89ed1109 0x2532439c46f1291))) (q (q (w 0x253243bc93508f2 0xafc1c5487390e6 0x277607382fa9373 0xd9c19e838b1612) (w 0x75c0fb81b693db 0x187c2d84a8f8486 0x2a960b780ea9543 0x296034842f0149)) (q (w 0xf0259dc08505a5 0x18f2388c4170e22 0x8c44e34b7d8556 0x2ece2bc868e938f) (w 0x2ed600187410471 0x183a5dbc42b1411 0x2ee62d380830fea 0x239a5ddc6a70629))))) (q (q (q (q (w 0x98a5dec8dd1382 0x1c4a154c2a900d2 0x28225dfc2330a1e 0x1b125e0c4c50996) (w 0x141c29a46c58696 0x1bac3c383be9787 0x19f430286cc877f 0x2a1633f8a84978b)) (q (w 0x2f1e21784271781 0x118a5e4c2930c49 0x2f2e36589f393e6 0x14f42a0829d0c4d) (w 0x2f3e54288f6979b 0x2a125e8c6a51789 0x28fc31b4bd38d4a 0x2f5e47a83f097ab))) (q (q (w 0xbe417e817501d1 0x2f6e2d5862497b3 0x146a5eec1c90a2d 0x28f43c74bdf8fae) (w 0x141c2a7851697c3 0xee42ff853c97c7 0x2f9e2a2895497cb 0x235447d8ae911f9)) (q (w 0xe3c1b88b0895d3 0x19fc4b74be9872a 0xea61d48b4e97d7 0x18da5a7c35d0d9d) (w 0x145a5f6c6030b6a 0x1b2a5f7c5b50a12 0x13045f8c6050cfa 0x2fd61b88ab497e7)))) (q (q (q (w 0x20e25fbc34b17d1 0x230c1f84bf98e6a 0x2ff630486cc97f7 0x2d3a5ffc6a506b6) (w 0x279a5a7c6a50996 0x10643654c018736 0x56c3674c038836 0x1f1c274415982b2)) (q (w 0x105420d863a980b 0x30260c384ea980f 0x1c220dfc1bf0a2d 0x27021afc36106be) (w 0xfc24e0c98312a2 0x17942f88c0b92b2 0x17b42fb8c0a981b 0x270660689c09817))) (q (q (w 0xfc2606c4c10d9d 0xdcc17c4c0f92c2 0x304e3f786129823 0x2fd61ca8bf5071d) (w 0x2d9c36784c113a1 0x278c5b349d186a6 0x305e3d38466982b 0x18d20dfc50b037d)) (q (w 0x1b3260cc4150836 0x24ac5044c1b8c06 0xfa43f64c1d90d6 0xd6436645d58baa) (w 0x305660a838a8fdb 0x15ec60fc2030a7d 0xd7c5fe8a089843 0x142c3744bfd8f5e)))))))) (q (q (q (q (q (q (q (w 0x7b417c4c238f36 0x309e2848514984b 0x2f72614c7ef0c1d 0xb144f14c2b8a12) (w 0xd5c1aa86ea93c7 0x30b65b3838e86ab 0x18dc219842b1415 0x5fc09c4a0b8c7a)) (q (w 0xd24454417f822a 0x28542704c2f91c2 0x17241558b12942b 0x30ce2e78bdc9863) (w 0x20cc2318be50d95 0x18d25f2c67f0f4e 0x1b2a61ac6af13f6 0x1aba61bc67f098e))) (q (q (w 0x173c61cc9c3105a 0x27ec31b4c3b9866 0x18d261fcaa3187b 0x118a620c6cb13f2) (w 0x1192621c7e10f46 0x16f46154c458f46 0xbec1028abe9857 0x2ec255fcb6705f2)) (q (w 0x2ec627f850509aa 0xaea623c1ed15cd 0x6d412742bb859e 0x1cd4415424f852a) (w 0xc7419f81229893 0x16245334c4b864a 0x11ac5b884e494cf 0x24344f74c4d9222)))) (q (q (q (w 0x76c0f1800a989f 0x314e226869098a3 0x19b448c8c4f0d76 0x244a62ac6711236) (w 0x1af262acc550ce6 0x1e8c3f04c4f989e 0x26fe48689be98af 0x31664868a690d79)) (q (w 0x1af435f85e3137d 0x3176241869098b7 0x136a62fc0d31441 0xeec60b4c6182da) (w 0x319662d88d698c7 0x319e0cf82cb0729 0x2d9c0c88a410719 0x14c2520cc67185a))) (q (q (w 0xc2c4404c2d9886 0x292c4764c4393a6 0x273429885ff0606 0x141c1dd85170f9a) (w 0x244c48481d10b8a 0x310c45d858d0b2e 0x235c347854718aa 0x1a0c4e988810696)) (q (w 0x9741734c43921e 0x1b2c549863b0cc6 0x1f1441987610f42 0x181427487bf0f96) (w 0x244462a891d16e2 0x151c621890f0d06 0xc9c48784710d1e 0x614063834b11ae))))) (q (q (q (q (w 0x3174488834d113e 0x22ea331c9d31102 0x31a62c08c438616 0x10b448485971885) (w 0x1a3c63489150cc6 0x274c4408c5d1222 0x245c2c98c428cc7 0x274c440868f0cc6)) (q (w 0x14c262ccc590cc7 0x18145498c698fb2 0x1b6c1bb84d898d7 0x26fc2d58c6d8db2) (w 0xeec635891d0d7e 0x244c4848507085a 0x3174488858d0b2e 0x316448b868f0a8e))) (q (q (w 0x1a0c33186bd0b66 0x121c34849bf921e 0x14bc4df859b18d7 0x1a3c3318c4f18b2) (w 0x84c0f68a06937f 0x23b431e88050e7e 0x724025842d060e 0x15fc45d89090556)) (q (w 0x244c4df89150b02 0x1af446b85b3189e 0x198c62c891718b6 0x1a3c2a389d31102) (w 0x12e62e891110a2 0x1a32183c4c709c1 0x171431b4663890e 0x313e634863a937f)))) (q (q (q (w 0x14c262cc5810d1d 0x1e9c2314c5b8776 0x2f8a638c7bf18df 0x113c2914be3839a) (w 0x31d62c88a5098e7 0x1b2a5dbc433176d 0xa8c1114c778d46 0x18ec63cc1b90082)) (q (w 0x1e543d0851b07a6 0x20dc41e883b147a 0x31f650984e898f7 0x282263fc39f0799) (w 0x1a845e04c818d46 0x320e3028bc50da2 0x32021a7c34f0d85 0xf0c2a04c818d42))) (q (q (w 0x1be4382806e990b 0x2f342d58c7280df 0x198429847058a7a 0x10b42744c73978a) (w 0x3226584838c990f 0x30fa62bcc5708d1 0xe7428a4c8b8c0a 0x305c3c64c8d87ba)) (q (w 0x127c3584c8f87a2 0x19fc3028b029923 0x324e0e6851e9607 0x2c025d7c549175d) (w 0x2c062a4867d0c0a 0x325635689fd09c1 0x325e2a983bb07a1 0x313a05ac0b50065)))))) (q (q (q (q (q (w 0x32662a983bb0c0e 0x17045818b2f1545 0x326e53d8aa2965f 0x32762e0855f1625) (w 0x278c296802300c5 0x163415f81df045a 0x327e0f6853693c7 0x27822a1c5810a85)) (q (w 0x154c5494ca1830a 0x77c1124ca3885a 0x27f43584ca58b1a 0x247434c8c55189a) (w 0x1ac2626c04b1236 0x180c50449ff93fe 0x1a6c3574ca78c12 0x181c31d4ca98b6e))) (q (q (w 0xeec5e54cab8aaa 0x32b6266867f0c0a 0x163448a8b2f1225 0x12c48d8c550b02) (w 0x19843564caf8a8e 0x2c4658886b69963 0x3222659c58d0d1d 0x32260cf819116ce)) (q (w 0x2e2419b88d717d2 0x246c4868851064e 0x120c6264b898096 0x32d60b482fa989b) (w 0x31341b9838d1612 0x2144644889f0956 0x2e24025891b121a 0x5f434884831222)))) (q (q (q (w 0x32e626c86dc996f 0x12ac6268cbb996a 0x32dc1c38349113e 0x24445c4804b1236) (w 0x32de0be86910906 0x32d434884831971 0x32bc61888ba9973 0x1a642a38c55085a)) (q (w 0x30ea657c04b1236 0x22ec48989150a0e 0x245c4e48acd0af2 0x246c62a8699195e) (w 0x1a3c2a38b890096 0x24442438909121e 0x32e2657c6910906 0x235c657891d06e6))) (q (q (w 0x18fc5254cb7996e 0x3be07784648c7f 0x1f1c36e84c1190e 0x1fe4401865b0f4e) (w 0x10b42e4863d1626 0xe4c151863f122e 0x3154657891d06e6 0x11ac5c4804b1236)) (q (w 0x274c440868f0a8e 0x24442438909121e 0x32be65b86910906 0xdcc1c982bf1885) (w 0x227c2558185189a 0x32bc46b8be90692 0x120c4408911196e 0x2434428869113a6))))) (q (q (q (q (w 0x12e5c4804b1236 0x2aa62e081cd1551 0x2c425c4c3bb08cd 0x12ac5884c438556) (w 0x292c29d82f8989b 0x282265bc373195f 0x138265cc4c90986 0x27543d44c7198e2)) (q (w 0x32fe4e68536997b 0xe2a660c5730d25 0x2202661c35302fa 0x12843cd4cc593a6) (w 0x331e35886af07fe 0x1284664c69d0d61 0x33362c686929997 0x1ac234bc5930d2d))) (q (q (w 0x32f634e8b3f197a 0x2f8628a8be10799 0x2a8a667c0d108b9 0x6841ca4cd18fa6) (w 0xe3c38c86dc99a7 0x1c6616582b914f2 0x1aba66ac17d0725 0x192a66bc69b0b7e)) (q (w 0xc0c6624cd98586 0x102a025c04b11da 0x1214440440b81ce 0x336e1dd8462998b) (w 0x26e04f809b09d1 0x28da66ec679121d 0x4c1d24a378ae2 0xe3465a8aae99bf)))) (q (q (q (w 0xe5265ac373071e 0x27c31e4ce18336 0x77c292409f813a 0x33962f48a2499c7) (w 0xf7a673c1910121 0x67c6734ce9842e 0x33ae2b8852299cf 0x1ba2676c0c30dc9)) (q (w 0x11cc4874cef838a 0x12c543891899e3 0x12c66e8918950f 0xa0c13f853299bb) (w 0x2464678890899e7 0x5a40864cf18096 0x39c0874cf58222 0x27a462f811099ef))) (q (q (w 0x243442881fb03ee 0x2ace3118ab293d3 0x317e193833518c9 0x145a632c5c511ad) (w 0x26cc55147cf8f9e 0x1b8c3bf83a299f3 0x1dfe2618b448dc7 0x33ee25184c509c1)) (q (w 0x22ec025830d1231 0x33262528cc899fb 0x33dc52280531441 0xae45b3809101ce) (w 0x33fe48688510596 0x340625884db09fd 0x12c48c830f1989 0xe4c1b88d00998b))))))) (q (q (q (q (q (q (w 0x33140d38cff1756 0x220418288ed19fa 0x33160258919061e 0x27541c98c9113a1) (w 0x245c40988151066 0x24344288ac90d16 0x12c48c867518aa 0x33c45d5891d0d32)) (q (w 0x27460d3848519fe 0x170458acb1514b5 0x245448b88d70a0e 0x160c2ca81b91532) (w 0x34c11582231442 0x274402f811113d2 0x33fc5d5891d18aa 0x26b24e8c1a7090a))) (q (q (w 0x242448a891700be 0x27442b1854b0aba 0x246c19c848519fe 0x23b444081a7198a) (w 0x12c48c8305061e 0x2e0448e49d199fa 0x1adc35885b30d32 0xc1447649e998aa)) (q (w 0x12c48c805f135a 0xc3c4404a21859a 0x245448b8a211703 0x158c2a5855d1212) (w 0x2886025891919fa 0x27d4648c80d121d 0x15f44f48cc59056 0x12ac02589190672)))) (q (q (q (w 0x12c648891893d3 0x2b2c4f28a609923 0x1a6448e88110c96 0x214435b86b10b66) (w 0x3242408cc55121a 0x2044530c82b13ea 0x20464f484ab0672 0x5f436e84c113c1)) (q (w 0xc144768bab06e6 0x1f1c3588699123a 0x1a2c40a881d13aa 0x20442ca890908f2) (w 0x31544f489150cee 0x220451084ab0672 0x24644e88911061e 0x1ada408ccfd0096))) (q (q (w 0x204448b85c1198a 0x2884255833918aa 0x12c48c89d11222 0x170453086b69023) (w 0x288440882cd122e 0x33f462a83390956 0x47a408c9d11222 0x7140ea80b90dce)) (q (w 0x41c05e82e7027a 0x11945ad80d900ce 0x13843518181084a 0x2dc454284e50cbe) (w 0x68c02c891d121e 0xd4c5b383730596 0x2434428884f120e 0xc3c4408a8718aa))))) (q (q (q (q (w 0x12c48c830511da 0x2e667e89d11222 0x1bec40e87c71596 0x1e9c419881f0ec2) (w 0x2a1c62a868b1026 0x2744488830f1102 0x47e025891919fa 0x199408380bd05cd)) (q (w 0x39c484851700be 0x171431e842d03a2 0xae448b88d70122 0xe4c15182cd057e) (w 0x28f44868851023e 0x1f1c05c881b0f42 0x1d8437d8815103a 0x204c3d38833103e))) (q (q (w 0x22045438c550d16 0x244418288ed061e 0x12c48c8cfd13a2 0x130436e8b70823f) (w 0x2e408f817d09ca 0x1d8437d881d0f8e 0x204c3d38833103e 0x24445438c550d16)) (q (w 0x2e6025891913a2 0x245448b805f1609 0x158c2a5855d1212 0x220466e80b9023f) (w 0x2464182830f11da 0x166205cccfd0096 0x39c17f46e780be 0xae45b3809105ff)))) (q (q (q (w 0xc3c48c48518596 0x1c9428b49e18096 0x1c963458815147a 0x47e025811f1231) (w 0x1c944f4c5091845 0x242c06180cb05ca 0x246462a884f120e 0x127c408891b0096)) (q (w 0x274448884a90946 0x74453588d685cb 0x246a392c8111236 0x145c2d988110d76) (w 0xb9439282e70cca 0x207c40a8761147a 0x23b4543811f0d16 0x12c48c8c55060a))) (q (q (w 0x274448880b9093e 0x337467e89e11102 0x47e21684e08173 0x2e44088c5f1235) (w 0xb960ff82fc8173 0x1c9625184c509c9 0x1a6e34d85bb0d5d 0x2bc2408c32f062d)) (q (w 0x17cc35e484f8826 0x247419988b491af 0x246e4ae8a68920f 0x27ba057c167015d) (w 0x19845e549d192ba 0x19fc23684c7185a 0x160434949e18776 0x2886016800a93df)))))) (q (q (q (q (q (w 0x1502530c8a507e1 0x1502534c1ff0b02 0x2a1e0f081d90f6a 0x281a578c6991649) (w 0x150401f83c30922 0x12462c0869303fe 0x8a2503c5c9101d 0xb9a055c2250156)) (q (w 0x29ec59e4b059742 0x42c00f810e964b 0x2dc6032810e967b 0x181454984df0d95) (w 0x1e8441288330a92 0x18542a244df905a 0x1e6c11b86ea9743 0x2f2e244845c846f))) (q (q (w 0x5bc0744c2381a2 0x2edc318873298ab 0x1cce02e822c8c63 0x14ca5dbc05f0459) (w 0x2a8a62fc5070a92 0xd641794c91864e 0x31143f04cc585ba 0x3116263860518be)) (q (w 0x181441289cd18bd 0x33c60d5839299bb 0x23fa67ec5ab0c51 0x5b436e4cff8606) (w 0x34060488a790726 0x340e21184210db1 0x3372682c30311e9 0xc0c47b4cdd8cfa)))) (q (q (q (w 0x2ebe33e8bae9a0f 0x342628385490a2d 0xd7c38484cb0d9d 0x17046844d0b8d02) (w 0xd9c1c64d0d8cde 0x344621284e09a1f 0xe2a689c30311f1 0x343268ac33f19ce)) (q (w 0x21e2668c5c119a2 0x19bc6684d178956 0x19bc2e08c3e99a3 0x346e1ac8bd29a33) (w 0x8b268ec4070895 0x348602b8d1f83c2 0x317a691c6c909cd 0x5bc0f54d2583da))) (q (q (w 0x7ec68a82cb0122 0xd9c19f82fb05f2 0x34a62e48aa29a4f 0x34ae02b83af07bd) (w 0x1ace35b86570d65 0x8b235bcc5505f5 0x841154d2d83ba 0x30e46864d2f844a)) (q (w 0xe0417c4d318b82 0x27f43594d3383f6 0x27f60c284ab09d6 0xbf269ac42d08f6) (w 0x139a01dc03b007a 0x7b463c4d378982 0x14d41e88d0d0c7a 0x27343c887d10f42))))) (q (q (q (q (w 0x141c412882b105a 0x17fc6164c798b82 0xdb436e86db0982 0x31e4357869f0096) (w 0x10b444586830776 0x29dc4428483111a 0x1a44235868f0a8e 0x19bc62c88910a0e)) (q (w 0x224c659888f0b82 0xd2c43e4c2d9392 0x31e62d985c50d7a 0x14c4636c5ff18d9) (w 0x273444586830776 0x19cc0e88d090f9a 0x34e6283834b10fa 0xfc42d584d90db1))) (q (q (w 0xe3420784f502d6 0x1c6435e86bf072a 0x120c69c4d3b8d22 0x22244218c791a76) (w 0x2724449868f0a8e 0x223c62c88910d22 0x31a431a4c799966 0x1a0c1dd8c6d1a73)) (q (w 0x141c26e842d1116 0x30b463c889698db 0xe32616ca77110a 0xcb4025871906da) (w 0x30b419388891086 0x1af42d98c6c9087 0x1a3c2a38843112e 0x30b462e888d064e)))) (q (q (q (w 0x27244498c591122 0x29dc4428cb3111e 0xcdc0e882e69087 0xafc4248718985b) (w 0x22741a488d49093 0x27f621689fc98db 0x31e61b98cbb0725 0x874048817705ed)) (q (w 0x1b7463c8cbb8596 0x33c263cc3730d1e 0x33c6043808b0572 0x33c436e842118f1) (w 0x2d545d54c7986e6 0x1b7421084f109aa 0x2d563488d3306e6 0x31e46738cbb0725))) (q (q (w 0x1b74210868f16aa 0xdcc5ca83731a66 0x31e6181884c96ab 0xeec2e28c690c71) (w 0x235421685070d06 0xa8c18188f111fa 0x136468380851a02 0x1aec1a584ed1a26)) (q (w 0x151c62c86911a76 0x14c2276cd030d1e 0x1a141dd80df18ae 0x240c283897118d3) (w 0x16ac2768943131e 0x1b6c26085ff0c4a 0x11ac34785470dba 0x18ac62c8c790d22))))))))) (q (q (q (q (q (q (q (q (w 0x32ee181890289db 0x13c46784d339086 0xe4c699834d0dba 0x29dc27682b9071a) (w 0x13b65aa86911086 0x17140e889c51a11 0x19cc16b80c709e3 0xc0c47e889d11aa)) (q (w 0x2716193834d0696 0x340c4e28c791a75 0xdb40258cbb18b2 0x13b64218b5509da) (w 0x2d544e2c30311f5 0x13b64218cb309da 0xe324e2ccb31389 0x12c1b68d031092))) (q (q (w 0x27f419383330676 0xe341ba8ce69093 0x1c641c649fd872a 0x1c666338c7914f2) (w 0x1c64633c3031139 0x1a4423585c11092 0x74457447199a0a 0x20ac3e8830311aa)) (q (w 0xd24025869f0d5e 0xc9c2e0866f067e 0x32cc424871918ce 0x11ac347854718b2) (w 0x1aba38cc5c10d22 0x8d42d448499892 0x1e8c3a645a98c02 0x1f6a574c4670e9b)))) (q (q (q (w 0x8cc0e185350e16 0xb74283868503e2 0x1a1638c8d128387 0x1a14385c30311e1) (w 0xc0c47e4685938a 0x2d5424186848e33 0x13b4348884314ee 0x210c5aa8cfe89db)) (q (w 0x1b2a276c9c909da 0x32ec44b46858d32 0xbf40ba82f89087 0xe7c1d089bc938b) (w 0xbbe177853496ab 0x2c2e2a685071615 0x13a23d5c7ab08d1 0x15345e14c67885e))) (q (q (w 0x31e60fc853e9787 0x2f4263ecc7d1509 0x18144f04a7b94f6 0xc0447d4cbb8aa6) (w 0xc2c45c4cf19192 0x1e746924d058606 0x31ee283883b18f6 0x160438c8cbb1a0d)) (q (w 0x240238cc68f1a0a 0x1c2a683c303061e 0x34146838a770e32 0x23642c68ce28e33) (w 0x16cc2e085c91276 0x2284693804a99c7 0x1f1c5518ca1065a 0x24d441b883d13aa))))) (q (q (q (q (w 0x150a692c67110aa 0x17fc302893d03fe 0xf0c6718d25186e 0x1a6442a8471098e) (w 0x2cc22a1ca77126e 0xd345204b318696 0x317c6238aac99c7 0x163449d89cd1066)) (q (w 0x160449e86050cfa 0x17146844aad8d1e 0x2362623c67303a2 0x139424f8c4714d6) (w 0x131c55687bf0f9a 0x338c4508185126e 0x1a4449d893d08d6 0x250c347858d0b02))) (q (q (w 0x29dc49a88550a86 0xc2c45f45438e32 0x150e2a18c6b10ab 0x12f61a684bd0d81) (w 0x19fc26380ef09d1 0xd0435b81ea81df 0x7ec1bc82f88d6f 0x2ab61b382f886f3)) (q (w 0x2ae05580630451 0x349604380630e4d 0x21a45878ac30fc9 0x3b438c85470aa6) (w 0xfc1e14d338a86 0x34cc0ff85411a77 0x150c2a383c70e32 0x1c161e187049a67)))) (q (q (q (w 0x1b1c69988471196 0x154c18583c70c56 0x1a4e2a386930a86 0x260443281ff1909) (w 0x154c2af86931192 0x150c1e387190a8e 0xce44ff46938616 0x219633881850956)) (q (w 0x1fec1718a3d1a19 0x1a642e08a93186a 0x1ada171c6730c0a 0x28fc54946b786ce) (w 0x2a4a642c5c5188e 0x1d843d082e70a26 0x1b3441f883b18f6 0x321446f8b3106a6))) (q (q (w 0x12c35282d70656 0x338c45380c70d6e 0x25a433982e312e2 0x181465d894910be) (w 0x10b423d80ed0cfa 0x263c51988e485c7 0x144e2d985c10b8a 0x6141a986a518f9)) (q (w 0x1adc4568b310096 0x255443480ed19c6 0x301242fc96b098e 0x2a8c158882f0312) (w 0x1d44025832d193a 0x180c30487af1a4e 0x310425384a1115a 0x263c34c8c9510ca)))))) (q (q (q (q (q (w 0x10b423d825510be 0x25544a988691252 0x19cc4b584c70cfe 0x329c0c18c868ea3) (w 0x327441782ad0f8e 0x296c62084a70942 0x11ec34c8c95066e 0x1f2a42fc673085a)) (q (w 0xb5c27482e70ec2 0x12c0c280c7066a 0x263c67186b7115a 0x1d4447281d110be) (w 0x19fc26386730a26 0x254c4b589551302 0xb8c494886910ce 0x11ec076868f0b1a))) (q (q (w 0xc2c2a18719085a 0x34ec53442e38d26 0x150c1e3871905c6 0x3494010822485c7) (w 0x144e39381fb0572 0x129c2508ca70d09 0xe3c1a98bd28d0b 0x234435b834d0096)) (q (w 0x6140c4889b0d0a 0x131c274817d0306 0x230407688c50cfe 0x11ec41c88bd108a) (w 0x3bc4624189885a 0x10b423d818913e2 0x171457288b681df 0x2d8417341898b66)))) (q (q (q (w 0xd2c44d88b7018e 0xa8c1c68327069a 0x2f4c1a981890c7a 0x3b435b804b05ae) (w 0x62646288c90ce6 0xcb40258b6914e9 0x62446885c11546 0x1e84462867f098e)) (q (w 0x1e9c419876113aa 0x1efc3e587c10f8a 0x19cc2af842d08f6 0x131c46241899192) (w 0x62407784e10d0b 0x3be629842d08f6 0x626297859b0d1d 0x3302349ccbb1189))) (q (q (w 0x1a4c46585730e0a 0xc2c171884701de 0x18ac3638543078e 0xc3c46740ef8e32) (w 0x150e2bb854085c7 0x34bc11281d71461 0x1d46263896e8e0b 0x2d9c02e82cb0455)) (q (w 0x21c40ff858305f2 0x2b9c368484792ba 0x217e4e688330da6 0x1b2c3528a751231) (w 0x31143ee80d91072 0x18142a481ed0da6 0x2662369c4710cfa 0xd241a588b11942))))) (q (q (q (q (w 0xb5c5fc8c3690cb 0x19cc0f589190d4a 0x25bc23888650a0e 0x311c4748c550f7e) (w 0x152433e885f0f9a 0x3b4423898d0c0a 0x26344b786d305fa 0xc3c4a08751108e)) (q (w 0x1b4e0ee8ba885fb 0x25bc65d82e51319 0xb9c0798c8690bf 0x20fc41e87610f8e) (w 0xc3c42f486588f6 0xa8c31e485f85fa 0x1d741a687a10716 0x22c440782e71332))) (q (q (w 0xc3c0be818501e6 0x2cac4584a3385ae 0x2f4063839d1332 0x2754173851f14b6) (w 0x1f2c3e08761147a 0xf1c339830f01da 0xb5c2e281d10abe 0x270c5ab47cb8652)) (q (w 0xb9c1a9875d0d9e 0x1f2c64380f31466 0x137435282d70652 0x157c216847b0ce6) (w 0x24623e5c5c503a2 0x26340ff87cb155a 0x157c216830f190a 0x31540f547cb85fa)))) (q (q (q (w 0x2bd44c64a33867a 0x28cc48c86a517e2 0x2f4c4b74a6981da 0x28cc48c8a6906a6) (w 0xc3c07687cb11d2 0x74447447cb90be 0x19cc193834910ca 0x1f1c64381851162)) (q (w 0x217e187847b107a 0x2902432c0d51461 0x349c48c82d710be 0x614458895d10e2) (w 0x11ec41e87c7190e 0x1d4417e87cb061e 0xb2c5d442fd861e 0x1f2e16587328ea3))) (q (q (w 0x263442fc1ff0a85 0x21c44a083c31976 0x347429643c392de 0x28ce2c783af1a56) (w 0x1f2c5198b0f1461 0x28ce2c7887101da 0x29a60ec81e11461 0xf0c42383c51466)) (q (w 0x261443884dd0c56 0x1c6418582e305fa 0x3052077c0ef061e 0x11b44b742fd8692) (w 0xc940b78c4a8787 0x141c2a6851682df 0x211e20184488e33 0xfc2318c6330c61))))))) (q (q (q (q (q (q (w 0x75428d463392ca 0x43a519c6730742 0x2b9e042805901d6 0xf32595c7d30d69) (w 0x1af25abc42d0aa6 0x2a40324b618bc6 0x2da667a80ea8153 0x1f7a5d4c1b5040d)) (q (w 0x30161a1815500ea 0xf1248cc04b1231 0xfc3dc43c5807e 0x206620688188f73) (w 0xfc260ac95d07e1 0x178c6054c45921a 0x314e2f28cea9817 0x2ef2171c30b05c5))) (q (q (w 0xdc3884bbd9816 0xea62f383a88e23 0x348263dc6811989 0x163c6954c7d8b1e) (w 0x1a6e337869a9943 0x2efa369c2c10da5 0x19bc6194bbf85be 0x2c0e2a48b029867)) (q (w 0x2c9a655c2a71955 0x245874b278666 0x2a1e2bb8a86961f 0x292616c6711859) (w 0x255c60e40a5830e 0x32b63518cac983b 0x2aa2371c3970dc5 0x19bc6984aa98aaa)))) (q (q (q (w 0x33ae3418c16998b 0x30ea5e0c4191781 0x2de45d84c3b8cde 0x2e0e20c8b829763) (w 0x32e264cc6831931 0x19bc64e4cb98832 0x329e20d8ca6993b 0x2f1a644c3491911)) (q (w 0x11d46344bc78832 0x2d561cb8b5498d3 0x282a680cd031a01 0x10543184a0b980e) (w 0x2ff66018bfc8c63 0x2f8a41ac4191069 0x19c45544be38ce6 0x278e1a489e29553))) (q (q (w 0x2ff226fc67d09bd 0x300441a4bfd8d02 0x347602c8106906b 0x303e2f785dd181d) (w 0x14aa5a3c1d7168d 0x6f43744d218bea 0x129c35941bd8396 0x23542a78c3a8397)) (q (w 0xc72692c5071172 0xd4c18a4d2b8b5a 0x2d044ec86b49a63 0x2f5a4ecc69f0ce2) (w 0x12ec4814b418972 0x34f62ec85249a67 0x34fe5b282cd0729 0x92652382490641))))) (q (q (q (q (w 0x29e44828bd311ed 0x2094419838d06a6 0x2d0412488ed156e 0x23e40a2819f093e) (w 0x339c0c88ab50342 0x516699884d11ea 0x5141ca42499a7e 0x2d06682887e828b)) (q (w 0x24040a282cd13a6 0x20cc5e741458492 0xe3c1688a788493 0xa343654bcf872a) (w 0x27d4345428d8d9e 0x2f3c0c88ab49a67 0x5c41c749fd93fa 0x34fe2c28522979f))) (q (q (w 0x291c0908ab50715 0x23d455a83949a83 0xc344804d43909a 0x5445e78d429a8b) (w 0x7243a44bcf828a 0x35126a1c66f0b9e 0xcc46a188fb1a7e 0x103420984bd1206)) (q (w 0x54c033802500f6 0x2ad445c838f02e2 0x23540a282a3059a 0x27f448286a5179e) (w 0x30b2012c8f5109a 0x941ca44bd85ae 0x291c6a0831e804b 0x213447a802511da)))) (q (q (q (w 0x941688394804b 0x941638394804b 0x27f64d98a5a804b 0x192a5e7c5790a7d) (w 0xe3269fc651080e 0x23d44268191156a 0x1dc13c4d41804a 0xcb447d84471a4a)) (q (w 0x240c2c285910b26 0x1a94360864f0c96 0x1abc12488248b0b 0x1afc481832d0ce2) (w 0x2f3c47e85850b66 0x23e40c88ab5028a 0xa6c14b83530342 0x24143528ce7053e))) (q (q (w 0x350452388ed14f2 0x23d4012819f109a 0x940cd887f1a0e 0x5163028bd4804b) (w 0x1b0a124c3690641 0x194084429b8826 0x1260248b1e8213 0x104e35e840f0d7d)) (q (w 0x24fa2c2c5c10a3d 0x24ea5e7c9830ace 0x2f3e5e785610ada 0x34962f085f507e1) (w 0x350612183430645 0x2b626a2c6991509 0xf1256cc1db0bea 0x21fa1eac3d50a7e)))))) (q (q (q (q (q (w 0x245864d478602 0x2c241a18394961b 0x264c2e089989a93 0x246a44d4b930a) (w 0x277c5868d4102e2 0x7e45a34b0d8686 0x35061808900968f 0x35262b0814517c5)) (q (w 0xbe26a0cb651a81 0x20ac5684d4d8406 0x353e3ae89b71386 0x264a0a2c1451a11) (w 0x34ea5d2c8cd174a 0x15245ea4d0994a2 0x2f8a5eac5c5188e 0x3546357882b0fa2))) (q (q (w 0x40c08284bf08b9 0x18c1ca8ce1034e 0x88c1128595076e 0xbe2044c08907d6) (w 0x23d43e687671a62 0x224461830117c6 0xb5c4a8869f0b66 0x2f9c2f48961065a)) (q (w 0x6cc0da826704d2 0x24341298251000e 0x107c04783ef0846 0x12ac5304089845e) (w 0xfac0d3819b129a 0x340c4b2410387de 0x94e2bc853c820b 0x343c5f3c30111e9)))) (q (q (q (w 0xc1447a4d319186 0x164c4ae8d0f1aa7 0x9a613482671a62 0x14d4698c3bb1291) (w 0x2226aac7cd139a 0x99c5ac895904d2 0x21dc5cf426792b2 0xb345ac4269926a)) (q (w 0x2f9a5cfc58910ef 0x2e7c6abc8c3155a 0x108421186e09ab3 0x93c6ac85fc9ab7) (w 0xfbc1f5808904ce 0xd0454b408992b2 0x2054134830f1112 0x19dc0e88a71147a))) (q (q (w 0x16542c9895d0cd6 0x99e2d988770c86 0x2554134c57d104d 0x9441278d5704ce) (w 0x2246058bbd1382 0x2264ac808f07de 0x292c4b286a513cd 0x145c3e6830511ea)) (q (w 0x19dc33582d703a2 0x285c2a3859312ba 0x141c2d9841d0846 0x99c486826912aa) (w 0x9a44aa83ef1382 0x2e7c2fe408f92b2 0x3512128c3ef07d6 0x23c128426786a6))))) (q (q (q (q (w 0x2562047c8dd12b2 0x355453842519392 0x24d4283867703a2 0x151c2be859512aa) (w 0xb345cf865112a2 0x16cc4ac841d0846 0x257404781ed11ba 0x7fc47a408f84a2)) (q (w 0x23c461425192aa 0x19dc33d8250811f 0x1a2c239894884a3 0x27061b986de90ef) (w 0x1a2a54bc6990209 0x27d45e185150796 0x209441589cd0fa2 0xc9c1ca43cb8a0e))) (q (q (w 0xf2c35686af0206 0x24d454b830f1112 0x151c2be859512aa 0x108c0f682510ca2) (w 0x230c16185b3083a 0x25446058c0f0cde 0x40e4ac808f0bd2 0xfac1968d0f1889)) (q (w 0x21da128c32707de 0x944357882b13ea 0x194454b8595126a 0x19bc161841d0846) (w 0x9a44aa854b0cee 0x354c2f489510b66 0x302c60781031186 0x2d62081c959011e)))) (q (q (q (w 0xb0c081895d0b26 0x23e4ac88c3011e 0x2d642bc8be312a9 0x19bc551882b0fa2) (w 0x19bc6a84103864e 0x40c08242698d32 0x40e60785b304d6 0x25344a488210719)) (q (w 0xce448c8a6119a6 0x20cc1638269065a 0xfbc1f58be30f9a 0x16cc082867d0d12) (w 0x9a4129895484d3 0x108c6058c0f0206 0x40e0478959083e 0x94e35282d713cd))) (q (q (w 0xc7419283470245 0x94c48c8367011a 0x1a243398be30f9a 0x2f9c4aa867d0a0e) (w 0x1a3c2bc8d0312ca 0xfac28881030bfa 0x2242d9895907de 0x2b344a84089811e)) (q (w 0x2de2044c9590112 0x21cc444808d834e 0x13ea081c46b08ee 0x121404642698962) (w 0xc2c444408d9112 0x108421189c084d7 0x2574186808e868f 0x19e44a440898112)))))))) (q (q (q (q (q (q (q (w 0x2a1466184e4811f 0xd0435e43cb898e 0x15e6186895c88ef 0x15e446182cd0c9d) (w 0x2244ac841d0846 0x230a439c9d31043 0x224324859304d6 0x25644108423083a)) (q (w 0x31744a6408990e6 0x208607482fa84d7 0x21ce18589d31111 0x48a43bcd311269) (w 0x66c1c549598252 0x10cc0c384e894c3 0x2d662e486ae952f 0x1084211836d0dc1))) (q (q (w 0xfae1f783eb188a 0xfbe2e384ad0d65 0x72a2bcc8730af1 0x160441341cb8b8e) (w 0x1b862bc88c303fe 0x107c21185770a79 0x230a439c5791186 0x160429e45798af2)) (q (w 0x107c21188c392aa 0x152428a4b798af2 0x25442e0866f0a0e 0x121c1ed839d0756) (w 0x24d441b8597147a 0x18144a48cbb186e 0x15e420f841d0d32 0x414135808916f2)))) (q (q (q (w 0xd4c17b88f484d7 0x2f1406c81ed05e2 0x27344198c630a6e 0x11cc1dd8b8d1026) (w 0x154433a86990cd2 0x224302826b12ba 0x1fcc19c88a496f3 0x120427d849f0966)) (q (w 0x20cc4ea8c37129a 0x10742108813102a 0x1a64135895d0cd2 0x2de449a80890c0a) (w 0x9ac081895c96f3 0x19a45bc8b8c8207 0x40c044826b12ba 0xeac6748ac496f3))) (q (q (w 0x15dc413841f083a 0x9445b748278af2 0x237445282bf19c2 0x2b2419383370672) (w 0x2de44aa887312a2 0x1a6404485790206 0x2524135895d0cea 0x10742c78aba84a3)) (q (w 0x252255dc579083e 0xc244ae41038206 0x25941a388f504d6 0xd1e046830984a2) (w 0x25542ae887312a1 0x25743348b8d0d16 0x21ce081808904d6 0x19a44528b2707d5))))) (q (q (q (q (w 0x9444b2826b12ba 0x20544ea8347129a 0x9441f58964868f 0x8bc089831887d7) (w 0x26e413a815106a6 0x237415f81df0692 0x127c4a885b30b92 0x2b2435780d10336)) (q (w 0xc2419688890d62 0x19a42bc83eb0d3e 0x40c044826b12ba 0x20544ea88130ece) (w 0x270447a4103868e 0x257421084230cf6 0x946128896504d6 0x40e128810310e5))) (q (q (w 0x1dea128caf50af1 0x25241dd89351942 0x25442bc841f083a 0xbe40f68c5f0a6e) (w 0x154456d8813139a 0x15e412889550c0a 0x354c0448d5b12ca 0x9ae1a0831e84a3)) (q (w 0x2f4c48683671aa5 0xd4c4098833129a 0xc3c046425184a2 0x3022046c94904a2) (w 0x23408242518866 0xc261dd8b56811b 0x15744aa882712a1 0x2c0218cc0890aa2)))) (q (q (q (w 0x1a3c4a8859710ee 0x22462c89551966 0x41440989cd0af2 0x24d2046c08d12ba) (w 0x28f4623434794ee 0x22465d834687d7 0x230c4a481050af2 0xd1e2bc841f0846)) (q (w 0xd1c4a6848304d1 0x40c4b0841d0842 0xd1e336868a84d3 0x25740448569011a) (w 0x11ac240893504d2 0x107421084b109f6 0xd1a081c10312c2 0x257404684930632))) (q (q (w 0xc66076846b04d2 0x107649a8569068d 0x11ac18c88890912 0x9a44ae8089011a) (w 0x254455d841c8633 0x2534046846f1672 0xc64134895d0112 0x23c044c1031292)) (q (w 0x255437088f4811b 0x2574082867d0d02 0x262a044c089011a 0x22c2046c98d0b26) (w 0xfdc274408f940a 0x15845ee410389ca 0x158428b41058b8a 0x197432a810484d3)))))) (q (q (q (q (q (w 0x1a0433f88f6820b 0xfde19386be8633 0x22fa20ec00501ad 0x260220fc5810afe) (w 0x2c41154421999a 0x19fc4624423815a 0x2b0c05544938616 0x124424940ab950e)) (q (w 0xc6433f867d12d6 0x15e625b8c148927 0xeda055c5770155 0x2a1c56940238046) (w 0x19fc249896e8cf7 0x2241f844938cea 0xece1d9845c87e3 0x9cc5cc802b02a9))) (q (q (w 0x170428b46e180ee 0xcdc4ce477b839a 0x178c319482791d6 0x25ca439c4130d7a) (w 0x24243bc9910d06 0x22452340918112 0x22960448ab49113 0x29e2461c08914e5)) (q (w 0x2241c148dd8112 0x23d60448b668707 0x20a2486c08913d9 0x22458448298112) (w 0x25260448bf6926b 0xaea4a6c08917e9 0x22455f42bb8112 0x25560448be892a3)))) (q (q (q (w 0x32224aec08919cd 0x22452049618112 0x27060448d2692cb 0x21424f6c08919c5) (w 0x22405748518112 0x28160448d14815f 0xbf2520c0891619 0x22469242fd8112)) (q (w 0x29ce0448a8a948f 0xfc2044c08916bd 0x1a0c4b64a798762 0x2ad625b83f09517) (w 0x2aee46586831189 0xbda55fc30b11a5 0x178c5fd4ad386a6 0x2c3665a8a4a9613))) (q (q (w 0x2d7e525803b1969 0xc2c6828cb711a5 0x2d9e34785810926 0x255255dc4ed1575) (w 0x2aec43b496192c2 0x124c0768b670616 0x2d9e30e80909577 0x23a42fb85e31829)) (q (w 0x17ac21c864896f3 0x15bc2b5893e973f 0x2634341896e9787 0x2f9e1d6845c97bb) (w 0x2fa62fa85e11829 0x14b25fac67912d9 0x1dea5fbc3b10bea 0x292a3bdc65d0caa))))) (q (q (q (q (w 0x17c435d4c098c3e 0x159449d4c0b896e 0x17dc1f8456f8ade 0x31162ef83f0981f) (w 0x3226257848114fd 0x3286480868712dd 0x24265aca790a51 0x17c41f84cb783f6)) (q (w 0x334e5128cc38bbe 0x24ea539ca730d85 0x24fa670c5690aba 0x338667089830ac6) (w 0x2f7433b867912d5 0x338e2ef852a97bb 0x27064e0803d1559 0x1172673c61f0a89))) (q (q (w 0x1ee429f4ce9817a 0x2bd417147b98a8a 0xc3c4cd8d0706e6 0x2aec5ee84931576) (w 0x226433f888a8927 0x226433e88909577 0x19f433f896a9a07 0x124c55d487790ee)) (q (w 0x2fac4cd4d1593a6 0x30f661e86ae9a4b 0x242693c1990221 0x16c6934d3180b6) (w 0x81407380909a4f 0xec1c182f905f6 0x354e02781109aa3 0x355644586831121)))) (q (q (q (w 0x355e01d83831185 0x339a6acc2030a81 0xec460a800b0406 0x14aa1d8c871076a) (w 0x2a8460a45f38be6 0x2c43254aa193a2 0xb240cc871e99cf 0x1c7e25d8cce8593)) (q (w 0x1b4c1608a891461 0x2a2615d89ac8da7 0x333e43f86871115 0x1fd2584cb09116d) (w 0x1af2001c6130006 0x176460a4345868a 0x177460a4d5b8bce 0x33626aec8e90bde))) (q (q (w 0x19fc4b64cd98afa 0x32bc3474d5f932e 0x124c68a8ccf06e6 0x274c2498d5513a6) (w 0x68c0c98090995f 0x34566578d24999f 0x196c32a83371861 0x35560f1852a9a4b)) (q (w 0x102c49a4d61876a 0x3534518440b90e2 0xbc138852a9ac7 0x2b540208d6303c6) (w 0x1e443e384e108c2 0x12ac593882b105e 0x102c1c583491162 0x246421683730caa))))))) (q (q (q (q (q (q (w 0x1a1c4808871121a 0x3ee07d82fa8817 0x23a4249840b1129 0x32bc216856d1a4a) (w 0x4440278d508817 0xdcc230cd6301a6 0x7fc428822a95ab 0x2bdc6058aa09a4b)) (q (w 0x2c344a483930682 0x345443883731812 0x1b41314aa1995e 0x2a846504af78b96) (w 0x333c56a4aa1995e 0x124c44a8d151566 0x18e256accaf10e2 0x157c2168517147e))) (q (q (w 0x1224242894112f6 0x74456a865d0caa 0x17fc47482a30b8a 0x292c4a483931326) (w 0x2a844c2837314be 0x225468a8ab3199e 0x328465788710926 0x32bc5f5465d995e)) (q (w 0x124c2308894947f 0x25bc343890106e6 0x11866578a3f1336 0x264a550c1ff10a1) (w 0x25ec51b83b10816 0x3ec24289411a76 0x233c32e89990912 0x266c1b983931542)))) (q (q (q (w 0x25bc3438901147e 0x32bc4388493112a 0x1dea07dc46108d6 0x352c4c285611872) (w 0x233c52f899301f6 0xe3c1c983271542 0x25bc343890106e6 0x2254438865b0caa)) (q (w 0x266c32e89990926 0x333a07dccaf147e 0x28fc4cd80fb1566 0x124c657889510e2) (w 0xbda07dccaf17ba 0x19d44b943b183fe 0x3ea205c0fb0cf2 0x12ec1a74461861a))) (q (q (w 0x23140ff8c10869f 0x118420580fb0cf2 0xf3c54f804c8817 0x3ec2058b7288c3) (w 0x124e5658d568817 0x3ec344840b17b9 0x12ac33889fe81f7 0x1e64365440b8d32)) (q (w 0x18ac5de4655851a 0x105c1df465d8bb6 0x1cf63c4873c877f 0x11923bdc18718cd) (w 0x204c345478982c2 0x27fe33487f28f33 0x119251fc0391a61 0x176c1f84a5f96ba))))) (q (q (q (q (w 0x2b5614a8ba8953f 0x22c25aec31d05f2 0x31bc4094b738916 0x2e5465b82f69753) (w 0x2ef66998838972b 0x66602c8199020d 0x2425f5c5eb153d 0x33c0cc8107031e)) (q (w 0x2ea4345418f80a6 0x20720ccc5570776 0x1ce40724ba98f8e 0x276c5814c098dca) (w 0x25d458189789873 0x242581c58d0b26 0x75c11182b50582 0xb0637886b0856b))) (q (q (w 0x2bc2633c7350ed5 0x161c5124ca193aa 0xeac2c383da995f 0x141c2a78c32996f) (w 0xea42ec83f09a2b 0x15d466943a9995e 0x34c6263896a99a7 0x237c46c8cbb11cd)) (q (w 0x22bc65d88a09a67 0xeec62b4d57915a 0x2fc262bcb0b08da 0x4d46434d6597f2) (w 0xeec2368462826b 0x199e38786669acf 0xf82387c0d31461 0x17c6b4c3ab0b1e)))) (q (q (q (w 0xaec5558a549ad7 0x298a52ac05f0b2a 0x298e0ff8577150e 0x2fc25d4cba90d15) (w 0x206a6b6c68b173a 0x305c41247938f26 0x26342ad8940982f 0xa41db4d6f8ab2)) (q (w 0xede042807a8053 0x2662091c1710245 0x22fa6b8c6710cda 0x2f1c2754d7388f2) (w 0x162c5124d7589ca 0x35e600a80cc9aef 0x48e18e81230645 0x324a607cc0f0d85))) (q (q (w 0x11b408f4c938ce6 0x196428f411f898e 0x1e8c6b345198a32 0x75c3f4451f907a) (w 0x18145ea47e983ba 0x31ee06c8c7a9acf 0x23fc47b8cbb11e1 0x355e6ab88a69af7)) (q (w 0x202457487db05dd 0xbbe1dd854d0a0e 0x31ca6bec52f0789 0x31ce30289cd1066) (w 0x1a8e35184c50d9d 0x1af26bfc5f70d85 0x3c0374d81953e 0x2e3c14c89d6801f)))))) (q (q (q (q (q (w 0x194a208cb990822 0x6c440049d78bd2 0x173c3e98a70971f 0x17140a24b9994b6) (w 0x172464541458392 0x18142a48d189b07 0xe641cd85309b0b 0x155c2ad88ce9b0f)) (q (w 0x362e0f682129b13 0x36365e28b9d1719 0x4426c7c1ff0f71 0x246c35e4d9180b2) (w 0x365601081109b27 0x2426cbc4b50d75 0x1cce2ca82bb0e66 0xaec39981fb0449))) (q (q (w 0x745ef47338b2a 0x7603581d3008a 0x194432985db0c51 0x300c4fc8c0697bf) (w 0xe5c1cd8514980f 0x1af42098a9e9b33 0xd162f683449b37 0x15ae44a856b10f5)) (q (w 0x151c4cf8b3719c1 0xa620680288bdb 0x35ba59bc20b1a81 0xd2c46b4d418416) (w 0x34760d18d1c91af 0x33926b7c4790785 0x1a0c5854ce58ae2 0xefe01b83be9617)))) (q (q (q (w 0x16124ecc32d13b1 0xf5469d45858cde 0x36762078b0887ab 0x63a15ac0090569) (w 0x1524642418f800a 0x16a635385a8990b 0x318a602ca411809 0x19bc6a74c638d06)) (q (w 0x315e3418c569a9f 0x3a4f4c39b13d1 0x1a0c28f400f812a 0x147e33e8c72812b) (w 0x102a568c66f15a1 0x153c0a2440b8672 0x2cbe2a98b2e828b 0x72639c4a11979))) (q (q (w 0x1a0c177401d8742 0x17ce0ed85f285df 0x3a2d4c5b90b51 0xaac0a2400f8062) (w 0x5163378b2e8063 0xef200ec0c50039 0x157428d40c58e7a 0x1cf61cb839b124e)) (q (w 0xde01b80350a69 0x141c28d87d30d61 0x2212493c66f0a9e 0x3a2597c88b1976) (w 0x34c6a94cbd82d2 0x367e419828c9aa7 0x2bbc2918d591441 0x154c2984aef8ae2))))) (q (q (q (q (w 0x34c22e4d598c0a 0x34c5f34da1876a 0x6560ca8cf697cf 0xaee2ca82bb141d) (w 0x25ba6d1cda11461 0x34f465a4da58776 0x19bc2e78b14996b 0x369e24a8462962b)) (q (w 0x36a623d847512cd 0x5526d5c7a719b5 0x7b45d74dad81aa 0x154c2aa88be9b5f) (w 0x36ce28685309b63 0x74458a4db58b46 0x174c2df879e9b6f 0x36e663787568b7f))) (q (q (w 0x454265865f1021 0x7643da465f8d4a 0x36ee34c8b068f6b 0x2b403080211451) (w 0x861d583e107b6 0x82030ca410fc9 0x118a010c4870b16 0x2ad435f43e18f62)) (q (w 0x24f457a88be9b7b 0x15962a585650ac6 0x19ac2b184730d15 0xb7c1198a9c9b7f) (w 0x370e4f4851a9b83 0x3716601869912bd 0x23ac47484ed116d 0x93e2d7824e9b8f)))) (q (q (q (w 0x1b7436d84d516cd 0x2fa65f488e896cf 0x6ee0dd81ef177d 0xa662d782990c49) (w 0x148a2d7c5ab07e1 0xbe26e4c4090be2 0x176c4bc4dcb86fa 0xb5c4764dcd87e2)) (q (w 0x17ac6cb4dcf85aa 0x2d9e1c18b669b2f 0x2441c186230db5 0x2b762208adc8707) (w 0x3746356866104d1 0x14aa658ccb10a2d 0x7546774a47948e 0x31a62ff8c6899df))) (q (q (w 0x1c625c4c7a31711 0x37562e78dd383a2 0xe5c48f8b571251 0x103c2fd4b578732) (w 0x375e0ec82248bf7 0x24626ecc5c11a69 0x19cc4c34ddb8d3e 0x179c3294ddd8ce2)) (q (w 0x37860d882f89bbf 0xb345d581a916cd 0x378e3e9851896cf 0x5540938027076d) (w 0x14c005412782a2 0x2da408643b78072 0x37962e78ad096d3 0xad24ebc58913ad)))))))))) (q (q (q (q (q (w 0x12ac16042b583ee 0x30ce2b38c329bcf 0x1b2c36882811901 0x1f4433282688503) (w 0xa1c36646d185ce 0x1a2a143c35b062a 0x27345808bf108be 0x28f440a87cd1066)) (q (w 0x149a640cc4708bf 0xe9c1f845278b1a 0x37ae2ae85849bd3 0xd0c4ae823f0491) (w 0x36ce3008db28493 0x1b3a6f6c8170d15 0x57e1ae831702be 0x1ac41ff8db50ba9))) (q (q (w 0xed459443ff8d5e 0x2ca626384688bab 0x1942630cc6109f5 0x1e043d24db58882) (w 0x172419d86b28f4b 0x312662486b49bdf 0xb9a6f8c1850815 0x592524c6731492)) (q (w 0x132408a846913e2 0x27c634f89e682cb 0x1bf23f6c6a50fd9 0xff428c46fd8cfe) (w 0x2a7a1fec5d104c6 0x1e0a6cbc9bb1b2e 0x8ee1d1823b0e86 0xf123a1cb8b1375)))) (q (q (q (w 0x7c68083dd1566 0xe240d480d7000a 0x12042048a7f086e 0xe2653e84b10d7e) (w 0xdd41c3841d1761 0x29f41c483f10e86 0xe2625886bf0902 0x10fc50e88dd0db5)) (q (w 0x12040d384b10a0a 0x32241f885ab083b 0xe261c489bb034e 0x120453f843718c1) (w 0x6c43dc47438962 0x363c46948dd83ce 0x266c182830d120a 0x270c62389910d1a))) (q (q (w 0x19cc0e882e70eba 0x177c2d582d71312 0xd2c1f8891d11d6 0x1afc3a183270682) (w 0x2f41c489971376 0xe266cb84b10902 0x6dc0fc820316c9 0x1a3634688dd1336)) (q (w 0x69c28283d90221 0x152452480c71132 0xb5c34689910a0e 0xd040e888b5123a) (w 0xe7435f8327069a 0x16b42d588eb1312 0xe9c1f883ab0bc6 0xeb43ef8d97132e))))) (q (q (q (q (w 0x1204258838908ba 0x10745b7468d9376 0x26ec2d586db06e6 0x12c422e83a707e2) (w 0x21c45d8441d8902 0x107462e8375070e 0x26ec35f85ab0db6 0x11741d383f10d1a)) (q (w 0xe2624084b10712 0x163c6b58ac30f69 0xc04467441d9456 0x1ed659b88ce8d1b) (w 0x74419a8db905cd 0x273c38c4a1d8ce6 0xce457849cf9616 0xce4650883694ff))) (q (q (w 0x19cc4044ab39a8a 0x2cae2e78b2a9013 0x2dc25c5c1a30729 0x45c4e34b71967a) (w 0x1a9418b8a9d022a 0x27ce4f986d4938f 0xe541c681a31111 0x19bc5958d149763)) (q (w 0x31862558dee9657 0xaac1738a2f04c5 0x3ec1294a2f838e 0x17c2c1822884a7) (w 0x26ce4d986b28453 0x2b5e51e89d515ad 0x166a644c42b0dc5 0x367c4124ca18a76)))) (q (q (w 0x232a680c6990fe6 0x2a3c47e4d8f89da 0x11bc4b54a8f9196 0xd0c12481529b2f) (w 0x36b603a8dac9b3f 0x12cc6dcca410fca 0x239445689150342 0xc9c19b8339065a)) (q (w 0x27ac3574df3931e 0xd7432f49eb862e 0x311662286ba8cbf 0xe541c783710111) (w 0x37de15e838c9beb 0x379a6fcc9c91319 0x19a449e8b6d08f2 0x1bf7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,20937592543552548705730212672303054852),(7,23576857594766550171230217),(14,2353017036080757964170407656497157),(16,9187509983536232071320),(17,1026932878649893001),(18,1085470876504399926),(20,125357748953229),(24,38387674926352966432956457),(25,10256632915856673923090),(27,13208400238713586335751),(29,1499271),(36,812120101421584147896101838865),(37,16711630906),(38,9740061028098951421956),(40,62870636635070970534658181),(48,8486344542155005001830),(49,900803498022609028),(50,900812294115631236),(55,1582216129874555527191914881269764),(65,14942214005766452543494),(68,97318121750662),(70,8597218659179732795494),(71,1139547057784029212),(72,95668115996806),(74,14130669884555758592073),(77,12986944728738331500553),(79,13577312604388730216457),(82,1062181872851422762905601449992),(84,900812295256481924),(85,8523427196330986225816),(87,797232802361991302),(90,10256632915856673923093),(92,102261359853597),(93,15975105562108967944211),(98,162183737049159),(102,163418362088262686699541282820),(114,10846928735012546469922),(116,10604445847),(117,12215107735),(119,69826572460057),(125,119),(129,12986944728738331992096),(130,13134617770966043172905),(132,4381495701185263034733794614706308),(143,106390158108042179981795401),(145,103366643761308),(147,4462635249165772413813401645719700),(154,7139687984254186017595323293343765),(162,314474553079777633937241219132),(172,14093884496544901898271),(175,7748657933327505630536693407170591),(178,160629395861199314706343932094713879044118),(183,104466155389079),(191,703177749821822150881258446868),(196,9187559537975674339431),(199,6420228132309881241733),(202,8302007711304795758728),(204,299617157098849205631429828681),(215,130869835760325128897200163),(221,15237474508084322050083),(222,14647012054643261980678),(223,107598678076773038303813667),(225,257522661737771761182796259363),(229,14020088508101597700156),(243,125355869667493),(245,103366643867802),(250,13134626772667739963428),(259,1035923583082487970),(260,1035927981531652258),(276,8523301078498788278425),(283,65798611401359282513404559324264660998),(285,2150123606636259107719760406921220),(290,1058441031329284259),(292,6899861494824130789510),(295,131403183644839),(296,106389641527147773028442129),(297,1860056472877809723),(307,14094172729670302965847),(308,881448370989410184924271812644),(309,139100973129882),(320,4259615215970089092412976636790541391918923782),(323,7748657933327505630536693407170607),(326,14093884496544902397999),(327,130870278536229392593797158),(332,131957436235947),(333,1139531665762648205),(340,742796666782169733297973993489),(346,6752287546632903573640),(349,72845196984096996843389062),(352,2535603294400404433199147340464188),(356,8892235962171398496401),(369,16644374553),(370,127005875314838),(375,2474741204868184493689532695633970),(382,584363013392979985889118888070),(383,855784545655709849),(387,106390158035981836896362576),(388,812122821726079750340384202820),(396,12214853751),(418,139104395681965),(419,1693419988264484952),(423,139104060022941),(426,119686534117683002794442758),(431,118479416146543790589607942),(444,102816619552937),(449,9408879909721712230534),(452,139103322054782),(465,1459208065542299652),(466,1459221259950268420),(468,16175112393),(472,1040435979809530006),(473,990910679035838597),(475,92919605436553),(478,179226167279687),(479,3763460089245669244944),(480,179227241136199),(481,1116958684795838537),(482,1884359),(485,63477776672428870512534530815850905687),(490,130855911088294),(496,15938518356124035113030),(500,14942340130748496445506),(501,1878063173933506605),(503,14020088508100255383581),(504,1917132),(507,16980344893),(510,7221280614359363798183568682098724),(511,19084583902737279529970280242140964969524614827044103013236780),(512,126941195970631135958433804),(516,16980222149),(517,38388006895683750492110877),(520,4888645092908910103338716476342445),(521,16980222140),(526,1031443075413909657),(527,1121524415822626856),(528,9187514495380249952356),(529,1044950023857815697),(538,12396644407632368042000),(546,1080987069898653896),(547,1008921229187940496),(548,1080978823225868432),(549,1080987069898653840),(559,485944323932286800167783973318337881743447),(560,54503702640835042062978554688285376516),(571,16980476091),(574,83571004678233),(575,109961364316249),(584,136904701305001),(585,1148522370866421913),(590,15237560095721850101786),(606,11363757354887802101780),(616,12913153249393756520478),(617,12913288357382577635358),(619,17047486687),(620,15034212510),(621,17047478430),(623,7727912532637671866965966688362585),(630,140204444033176),(632,287236245069096512786018967572),(649,8560190070743765426328),(652,13134568226422339960868),(655,124826276857169123924820030),(659,9187541524126652276905),(673,1040457421292904614),(684,1035937876733272169),(690,7379553414026456014949),(693,9150341748867803717656),(695,1026930674324283433),(700,1139547060871864440),(706,107599010140684363212816420),(722,107598678090285486655184964),(724,126941380505638513257439277),(727,16040960204),(735,123315045777652445849600045),(746,614087478753853800771482714245),(758,594280134381001623245652172905),(761,1139536612960870563),(765,9298240007368016109740),(775,13503521126143666995246),(776,13503584177088541573166),(777,13503584176538450182190),(786,1080995317913796782),(787,1144046262788374702),(788,1144045712696983726),(792,37726371512884956802973384372658518878577282498566),(793,139653681873022),(799,1148550411768488113),(810,519972560624373217060128007931353023217730),(814,139104396091436),(815,945881095376780154737839562781),(817,16711999689),(819,2474746160557239697332207651946531),(829,1040457419816509606),(834,756674562896945192),(838,136350717116471),(841,50779570405772536815624232),(843,136905372663977),(845,1711436585059000380),(849,14093884494344469831742),(857,1711436585126035516),(859,139100771770520),(866,139104395952301),(872,69956870547575367779617375823159656468),(873,74959784150756118559260792),(880,507612242114560930430376452229),(881,22972247214591635689095172),(882,14499438098204019703812),(883,614090803631944185719062470793),(884,14647012050793696116740),(885,14610172612439680614406),(886,15089733908562725355524),(887,15089787958356128956422),(888,14056963984600561680472),(889,765084727195193116863389728804),(890,1044961021121560709),(891,3514653),(892,14351918195407746891782),(893,3547421),(894,15237582613719718486038),(896,3252489),(897,3350793),(898,74961960898085863579500664),(899,15384809751750262292499),(900,14462598659850004201478),(901,109963377180697),(902,14794640053176776130566),(903,1116981778298609784),(904,3763523139640452431888),(905,124825206662251983023669283),(906,128452353245149422426816524),(907,15385134048311526514714),(908,107598678076772488548261924),(909,3252503),(910,3350807),(911,1139529466135158937),(912,3318043),(914,106390158035981287140098077),(915,1044935730609332360),(916,15827855906080555753498),(917,193132549993065123368197554182),(919,15938536370522813063194),(920,130568490019389275818967082),(921,72845197047150690564292742),(922,15532708014096953131058),(923,3186983),(925,3252519),(926,107602810205998942274478116),(927,3547433),(929,1144053408674193609),(930,3416365),(932,2535603292888877971567018068181004),(933,3547437),(934,12655015938598263078962),(936,761199607497760901),(938,3350833),(940,3088693),(941,128655344099495),(944,3547445),(945,3383607),(946,3547447),(947,3383611),(948,3416379),(952,3547451),(955,193137688850243785514731831302),(957,106389051217824415410790417),(958,3219821),(959,7140254967139149950700523096711237),(960,3252549),(963,3252551),(964,103367511432038939214995487),(968,3449161),(969,3088713),(970,3514697),(971,2292174757820739162940198795452420),(972,15200662117170553880664),(973,14610298737421724516418),(974,3481959),(975,15053020595190753755202),(976,3481969),(977,3514711),(978,2761029),(979,3383639),(981,106692057435979169445494806),(983,14499618272979467206722),(985,126456052408487),(986,136351657033848),(987,10872717391),(988,130857387237542),(990,109962035494984),(995,3514721),(996,92369849450536),(997,1044945625811288209),(999,113945538629749841471488036),(1000,3449189),(1001,3121509),(1004,3023207),(1006,3449191),(1007,139648849444990),(1010,126454709911654),(1011,10872717398),(1012,819750251279982646),(1013,89070643478552),(1014,14093884494345341984823),(1017,14020097521899197399100),(1023,138549337817212),(1024,123156175028320),(1027,309521886412797387749083021362),(1028,15385134061506270085170),(1029,131952268050544),(1030,13872514559910437724247),(1031,563009331008929812),(1032,777463219196379063835288641562),(1035,3088753),(1036,108312365498509),(1040,104465886855320),(1041,6715335505642343530632),(1043,1144052855360962621),(1044,6899879515820582477958),(1049,3383679),(1050,309054892253195811177102440716122681313377372537405444),(1057,138550680158332),(1059,1080978822957408400),(1060,309521886412797393247043813426),(1063,125907840041101),(1064,6752305561031614341254),(1066,109962437656601),(1068,1787965339372404740),(1069,72845197015620544632070284),(1071,1040457421293019305),(1073,1148520721598988442),(1074,1116981778567045240),(1081,1144053406190903422),(1083,17047535735),(1092,105015910989958),(1106,132503030710406),(1121,7010586999660439797894),(1131,16980418733),(1134,8781690635955538796707),(1146,105015642554502),(1155,9371783744745506840637),(1158,6899906537417675579526),(1164,12483231802),(1165,1139547061341757560),(1171,2535603288959610947528625515470884),(1178,97318390186118),(1188,1139511322649821318),(1190,1085470876571533446),(1192,1040432129505362054),(1194,846777346870739078),(1196,10604470301),(1198,95668317429894),(1200,846777346870714502),(1202,846777346602279046),(1231,1080990369707925609),(1232,123158725075033),(1233,106389051204313617468227613),(1234,106389641527145573267013661),(1235,108203030288100962167349295),(1236,12618009843414642122777),(1237,94019318235268),(1238,8892371075659052949640),(1239,193133457167108237248782532614),(1240,100617059377302),(1241,1697925786243924028),(1242,14020088509751603200059),(1243,3449141),(1244,855787294904623264),(1245,16980476129),(1246,2150158270771006118228631549427716),(1247,111225344864159682825420845),(1248,102816619503773),(1249,3481957),(1250,12282282143),(1251,234974296769479821985978733210093401540263387787739140),(1252,16712081577),(1253,8892393618945487437969),(1254,3383655),(1255,287234733911822009344501006372),(1256,1139547061073256568),(1257,2039961),(1258,3416445),(1259,8892362082203693588649),(1260,4612172457768638513172),(1261,13245311748956968730674),(1262,104465886863513),(1263,855787295844180131),(1264,38387453524891685003911241),(1265,616565474636986240824618754200),(1266,1085471975143628953),(1267,15237560108917600305202),(1268,250093812170447533423001124868),(1269,2535603292888877980580815332327450),(1270,1139511322381361286),(1271,136904701575337),(1272,124826203092717423957598258),(1273,2576168112700718162342902378315838),(1274,3449209),(1275,129757741351045),(1276,3137905),(1277,3121521),(1278,13909417057455933194285),(1279,14020097521899532943420),(1280,16712007833),(1281,16711999717),(1282,7010605017908649369734),(1283,4612194957623893983252),(1284,2150158270771006118235229424582662),(1285,500914421643819640010762882085025894088710),(1286,115457101795695840444506167),(1287,1044931881915932808),(1288,14966554779),(1289,3137889),(1290,2576168112700718175857000131002448),(1291,1085498367650955433),(1292,1085495064887869576),(1293,1085498367919587497),(1294,19608161693956804907775734624582606868),(1295,129757741654185),(1296,108312969625734),(1297,1085491220020011161),(1298,129757943210185),(1299,136904768561305),(1300,127558718398628),(1301,125907571646628),(1302,905311496300576904),(1303,2353039321115683229208564346290188),(1304,136350314561656),(1305,13134550210374361751557),(1306,85838345315523856779345932),(1307,1148550411634647238),(1308,136902687924377),(1309,70126110045674207448203396),(1310,3416421),(1311,905319193217540233),(1312,102815948365981),(1313,100616656674966),(1314,855784545857069206),(1315,125907236135076),(1316,257522057164172482776117051412),(1317,17114710199),(1318,1085493415888887944),(1319,6752301057431852834952),(1320,16712007881),(1321,106389051208817216625811481),(1322,72845197114704684572156038),(1323,17114259606),(1324,14020088509750529458235),(1325,14020097521898190503981),(1326,15348236069760230293592),(1327,13909376508015984435222),(1328,855787295105851545),(1329,1040457420286271624),(1330,16979435613),(1331,1139543212245196964),(1332,1117018613012013176),(1333,16980345005),(1334,16980385965),(1335,100066833408040),(1336,13134626775416653520932),(1337,139102986404013),(1338,12550856854),(1339,16711753897),(1340,15705350341),(1341,14056991003448674074683),(1342,2072733),(1343,14020097521899197440029),(1344,1031445275444060308),(1345,140200283398294),(1346,14093884496543493054526),(1347,1040457419346722981),(1348,72846303851795112734556294),(1349,131949382205543),(1350,846779546565206189),(1351,69520134489337097496215592),(1352,12282150975),(1353,111225861386506744800010320),(1354,8560149534498828394632),(1355,106389641527148872540069905),(1356,779215655409049736),(1357,1117018059966849061),(1358,94905362591999278646181930),(1359,139104396091596),(1360,8523220018103743357062),(1361,14020097521899197530172),(1362,12215083159),(1363,111225344855152483302244369),(1364,13134644792563942072361),(1365,1044945627757355141),(1366,12550856870),(1367,1076457628526428294),(1368,8892344075504449749137),(1369,38388006981253792612728861),(1370,16980459741),(1371,208915598639163),(1372,1085496718383685828),(1373,139648178249752),(1374,1085496718383702182),(1375,139649252048921),(1376,139104396026076),(1377,127558718136453),(1378,127008962584740),(1379,13909408048608418037820),(1380,309521886523486867637536489532),(1381,104464947290257),(1382,16712081637),(1383,855786744947376279),(1384,940942028867007175288410308644),(1385,100616455241791),(1386,126455314186407),(1387,8458074324795401645828788655194148),(1388,125907840114851),(1389,104465886945443),(1390,8892393603552794452113),(1391,53198971810228306418278551),(1392,1062976521021759652),(1393,1062975419631083684),(1394,139104060407981),(1395,7969813187894178947217),(1396,2474746160557239868493734651248662),(1397,94906986175694842307764274),(1398,106389641527147772021833753),(1399,72846488535441619977429126),(1400,114852638899398225428971549),(1401,2454463750953957205017653802631204),(1402,127006345191593),(1403,742798178566701107933872422941),(1404,16711753881),(1405,14966800539),(1406,11812470847),(1407,6369149558818104308601549350199346),(1408,13208440776058035019846),(1409,59488003708314058966838066847687565385),(1410,7221300425027028199148617258532884),(1411,14020088513050473963580),(1412,9335119966570180608040),(1413,13208332683068834390054),(1414,140200350507142),(1415,100616656674968),(1416,2535588436701712380475322606780464),(1417,2535603292889062655211325952065584),(1418,314474552747727231760134938660),(1419,309517654655852345188011106340),(1420,139648178307193),(1421,1085478022457639057),(1422,104465886994601),(1423,812120101421584147896101642248),(1424,8892375604548789969060),(1425,1144051208039677992),(1426,14056991010046750736446),(1427,14020088509750864994333),(1428,846789374619841371450957676566),(1429,309521885859327508242703425577),(1430,995381289220677764),(1431,60451899362949148435030040),(1432,139100973015209),(1433,139104395952333),(1434,8560194570494699421849),(1435,16644489257),(1436,13872496541113680330839),(1437,8855234388183685071007),(1438,972865490711134341),(1439,103367511445551387431854150),(1440,100066833662006),(1441,8560194570494699421841),(1442,7140254967139149959708272107266117),(1443,1040434329870999715),(1444,131403183644834),(1445,8560262142083443261509),(1446,132503903215776),(1447,14093884494344469569567),(1448,111225344855152483302449200),(1449,1080989263283986477),(1450,2150185509078721673959301611405318),(1451,99140403611455553110999107),(1452,114852565098911132782395437),(1453,62870636635070971071570060),(1454,8486358061202238005416),(1455,17114300599),(1456,139103993036973),(1457,851283146124476444),(1458,12215189625),(1459,9408924968809408045190),(1460,972877585339023496),(1461,14094388937636923261046),(1462,1035937873579090025),(1463,12215058553),(1464,65289373713512167852130448),(1465,977366891315003420),(1466,8892235962171398430856),(1467,1080987070704001168),(1468,1139547061072363564),(1469,8892375604548789969065),(1470,111225344855152482161369129),(1471,13577880060690827116624),(1472,102264782921786),(1473,2576128491667288936085706539925510),(1474,71335072812822378862420108),(1475,855787295844057244),(1476,129661648049189520411271190),(1477,103365905424529),(1478,13872496542763753201752),(1479,1008898136825954400),(1480,1026913084218056728),(1481,7969898756287098986644),(1482,7010586999660775391376),(1483,11275534457),(1484,314474553374925539114781876260),(1485,36724304899068945175001638352756875409),(1486,3137913),(1487,9335137999664684048585),(1488,1085496718316322982),(1489,115154685603103580226994202),(1490,9150666049826107293801),(1491,6383334649110935576721),(1492,13023946316472826789976),(1493,140200014905504),(1494,108203214782563847118823462),(1495,13208440776058035019814),(1496,846779546095263878),(1497,16712081639),(1498,2150098839976533167854894152990724),(1499,8560194570494699405465),(1500,2271904729128194741340886767108102),(1501,94904624722236330264117290),(1502,14130750960895399886936),(1503,124825391170226766032961571),(1504,2576128492272046993798200480104454),(1505,1080973869852729385),(1506,14093884496544566927422),(1507,2576128492272047016320048250077190),(1508,1080995317913796785),(1509,990902432094691476),(1510,9372026982013452738758),(1511,1080989268317118505),(1512,14093884491596093177915),(1513,14093884482798926413883),(1514,4169459613248996638765),(1515,128656552149046),(1516,12282282136),(1517,1080995318115123374),(1518,16644882551),(1519,628950013407439410043406385326),(1520,19275996696640531701773554442528407620),(1521,1603340847884836905),(1522,1022608598670229541841816715351),(1523,990910678767444101),(1524,1117023015084687404),(1525,16980517101),(1526,111225861386506195044180016),(1527,107598678099292685909925924),(1528,14093884496544566927454),(1529,14094316844858177626215),(1530,131949516480624),(1531,1044961021390069924),(1532,14130755464495027208242),(1533,128656552034344),(1534,4259615216634763967248433248561690547450937350),(1535,14093884494345543311407),(1536,15237560108917600051250),(1537,1720444884832141391),(1538,628940037776913478527738871934),(1539,38387896309805346844172336),(1540,1338772745269375909803418336673796),(1541,16980418765),(1542,14094316844858177667134),(1543,1139539363350675629),(1544,17114259622),(1545,14462814868371346866222),(1546,136355146989688),(1547,14056950457307058716694),(1548,1657386792527921231),(1549,115457101795695841719967806),(1550,594245072691046850945888796688),(1551,1071984270166646947),(1552,8892402627246401446051),(1553,990902432094724249),(1554,12752183335),(1555,107598678076774687773073476),(1556,14462751817976563679278),(1557,107598678072269438676475945),(1558,11363757354887198122004),(1559,1008910226822627356),(1560,2535603292889062637183731960750121),(1561,107599010086637867270250537),(1562,2535603292889062664220725840838716),(1563,14093884496544365551703),(1564,172883715516384028882422290192462401577010),(1565,309521885896220999688657412137),(1566,2535603292889062664220725840674864),(1567,2576175539736601717350269737992240),(1568,2576168112700828914875934930878544),(1569,20771540473460427820853842794745536553),(1570,139103590645964),(1571,1603343596663906349),(1572,2535603293493636245479785067151410),(1573,104466155389086),(1574,20771540473460427820876360792882413597),(1575,2393604140929073032062179803185200),(1576,125905692565638),(1577,1139543212379906244),(1578,10403119255),(1579,255046177048825342514161827862),(1580,16711999657),(1581,886400735498763035597200875593),(1582,2040033),(1583,108203214796077944535818278),(1584,14020088508101597437981),(1585,15237474524030059487254),(1586,6862963476685583589434),(1587,11621998270470528188466),(1588,4847753417934376430721919024029721),(1589,2040009),(1590,851280388755390492),(1591,15237542081323072151622),(1592,292183169190877665041144479814),(1593,2535593389368157999788778764943420),(1594,16712081609),(1595,14093884494345342271579),(1596,1071984270166532259),(1597,11437661439066603184166),(1598,1031434827398979717),(1599,812120101569158104334538973254),(1600,172883715577236210360597756091398424813613),(1601,4259615215139179625607818890244983145778774022),(1602,4685981958111746457645),(1603,106389641527148872540430368),(1604,2292152470063664610789291982897156),(1605,2576175539736601708340871392886832),(1606,484597983870541474002600122614133746868322),(1607,2393581851358646594441729036959752),(1608,14020376746176210174060),(1609,13134568226422339960873),(1610,2535603292888878138225496202870864),(1611,812122821726039217393512292360),(1612,279805582334304714428468559919),(1613,14130777986341454839868),(1614,309521886228262383120697229360),(1615,108205022599515166275854406),(1616,72544367770009054574084263),(1617,111225861386506744732852297),(1618,9187509969790659010726),(1619,2576145827663652890332513010057222),(1620,14020088509751939129404),(1621,13577312601638340780073),(1622,38387564200845929960104009),(1623,132506990715081),(1624,7708197100478817945883887130083364),(1625,16711983273),(1626,132506722279588),(1627,8892362086603887812806),(1628,2150175607069896720337866078683142),(1629,4685981958111478079561),(1630,10805772439),(1631,124825944802264998270779430),(1632,136904701681880),(1633,16980484325),(1634,37783433377474536360345636),(1635,65804493416524609682464924346641563708),(1636,14020088509750462349341),(1637,14020088509750865256508),(1638,136904567357609),(1639,95668317397126),(1640,38388006967746293205008420),(1641,139103724937417),(1642,12752125985),(1643,14020088509751536091181),(1644,8892402629997193699497),(1645,103367511472574634463518793),(1646,14056991003448674394150),(1647,1459221259950268425),(1648,1080989268317249641),(1649,1139539913710534820),(1650,1085494519158874285),(1651,8892402629997261103249),(1652,120960776175637),(1653,15237474524030059462678),(1654,118779396900493377734230020),(1655,14647169694374115295238),(1656,125356540756068),(1657,108203214755541699262816303),(1658,972864940955304072),(1659,7969817686545936883848),(1660,13909417057456940220476),(1661,106390158035981287140491293),(1662,1144045712898310318),(1663,131953610063897),(1664,314474553264303617621537292335),(1665,1144040759390822424),(1666,12215189529),(1667,16644489241),(1668,16712007879),(1669,65139919988403118505392991128179048454),(1670,13134644792563942072356),(1671,103366643867824),(1672,12987449133546267705432),(1673,123157516910617),(1674,13134644787066249257001),(1675,5756068766866727477272),(1676,314474553079809160784839671856),(1677,14093884482798926389303),(1678,761192459732680849),(1679,8560320671284265549957),(1680,1031437027764445348),(1681,871548175147294562115559874592),(1682,70126220757662196755923078),(1683,7969898749689559416977),(1684,114852638899398226502713389),(1685,1067482317055295675),(1686,8560081978854747472005),(1687,1044931881915957381),(1688,1035897740129476703),(1689,72542928649196196112113708),(1690,309519165960682791220285775897),(1691,12987512183940916576288),(1692,2393604140929220610521119094079558),(1693,1638599),(1694,1085496718383685796),(1695,1085498367650930864),(1696,1117019164847710249),(1697,309521885785355860172880551948),(1698,14093884498192760496190),(1699,100065759010840),(1700,38387564223370526038818857),(1701,9298276037813899034733),(1702,127006345191587),(1703,93394131737694472273100836),(1704,1148544910854660240),(1705,972865490711093381),(1706,1062975419295572101),(1707,72544035579957352780800028),(1708,886403455877045606088843010118),(1709,1117025214645706872),(1710,1117025214644813868),(1711,139654083829872),(1712,129757741424773),(1713,9150625496539746828408),(1714,2576168112700939608848426888577074),(1715,4685981958111746195501),(1716,8449581673792694198408),(1717,8449581673792694198425),(1718,21103969186674342085033905772875726936),(1719,136345952133193),(1720,16913465461),(1721,7379454300748182659112),(1722,479138676269290048259153030805254326976518),(1723,136905037226185),(1724,163418362088262686699541340166),(1725,72542928694232192385818678),(1726,1630311),(1727,1139531665762648237),(1728,139104395821244),(1729,2576175539736601690325920241811501),(1730,38388006967746293205008432),(1731,13208400242012188368963),(1732,1116985073611890761),(1733,89466672332403930195853320),(1734,314473646680619381538012463166),(1735,9408961000353125154856),(1736,7969754636150751002769),(1737,1139547061341356152),(1738,7969736621752241520773),(1739,1035894441594593369),(1740,13134604257418583777347),(1741,16980517052),(1742,9335119975916029444136),(1743,66497819940297229514932358),(1744,1031445275443667077),(1745,74961850415803443956621432),(1746,1116958685198360647),(1747,103367511427536988922372166),(1748,123151275597849),(1749,124825944770734302314553417),(1750,8117414164280642871429),(1751,13208620927740382339173),(1752,900812292034994279),(1753,108203214796076295335501894),(1754,8892402627796157202577),(1755,38388006927212796845719597),(1756,569518915928171771021810180198),(1757,14020097521898996146236),(1758,16980459708),(1759,13872496543862459392073),(1760,94905362591999278646140963),(1761,3969690553638714926067063953873865666218475524),(1762,1720513604644421711),(1763,6346364577776732045352),(1764,139103792046285),(1765,140200283398310),(1766,9335119977567713362016),(1767,12483739699),(1768,63145550647122476797166258505247957028),(1769,107598678076772488548261933),(1770,107599010154194612339154989),(1771,8560320671284265795747),(1772,309519165702428374188352053273),(1773,102262970998904),(1774,16913301621),(1775,8892375604549595537584),(1776,104465886912675),(1777,14056905430107817541668),(1778,940942028866989159237881798692),(1779,20771662187728113116767417761861697565),(1780,15705120965),(1781,107599010176718108034105380),(1782,13614242126831532441688),(1783,14020088508101261893661),(1784,38388006895683750492086297),(1785,1135033565034889277),(1786,846777346602303622),(1787,132503903371439),(1788,1085493965375864934),(1789,313093010802761303683531653700983045193757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2435190,get4 s2435190 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2435190 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d626fecc5d1319 0x1a945064b598662 0x37fe2e48b7c941b 0x380634e84a10d59) (w 0x375a701c2d70635 0x14c68f4dd783ee 0x16246eb87e51a3f 0x23f44658891059a)) (q (w 0x3816182830d061e 0x26047028acd1319 0xcfc1b38a609c0b 0x158c3788a5a9c0f) (w 0x26346b7898f11ca 0x1a3c193834d0692 0x16449e88f514c2 0x19cc07d886900be))) (q (q (w 0x66c5d589911c0a 0x216c2b24e09859a 0x27d44b58091101a 0x63c013882b01ce) (w 0x263c4728a3b14b6 0xc9c1a68349131a 0x14444348a610d1e 0x66c5d589911c0a)) (q (w 0xb347048727045a 0xbd40c787e48acb 0x1c9c507822b0aca 0x25aa0c7c2cd1c12) (w 0x23922b2c353150a 0xd341a4898f14b6 0x27542b28a61064e 0x1a2c40988151066)))) (q (q (q (w 0x164c2ca893d1ade 0x1a940c78547011a 0x381c5d589151322 0x19cc31580fb0336) (w 0x97a0c7c2cd1c0a 0xacc0e885a3046a 0x1fdc3a988e50c1e 0x30dc37780831662)) (q (w 0x1a945a78287131e 0x219c16b832b164e 0x19cc31580fb12a6 0x1692159c20b1c0a) (w 0x40c59486550792 0x6040b084e91346 0x2a1461b828d0eee 0x343a081c4c70ef6))) (q (q (w 0x40c34c898f0682 0x131c3bd82b3122a 0x28f44ea87c712d6 0x1d9c3d388330e96) (w 0x204c40f8815103a 0x254c49488670d16 0xb34339862b01f6 0x35bc0c788ad05d2)) (q (w 0x381449e85630d12 0x39c01581068207 0x21a466780910fca 0x9b401381e882c3) (w 0x9b442d816084db 0x283c3938ccf0716 0x144402f8595045a 0x58643482cd1c0a))))) (q (q (q (q (w 0x40c4c6808d0d1d 0x18ac249899102c2 0x41c01587e48207 0x8b4507822b05ea) (w 0x1641b78ccf059a 0x586081886911ea 0xa1c0af8bb90d99 0x204c3b38833062a)) (q (w 0x151c04684790d16 0x3ec4a9886702c2 0xd4c70286730c56 0xb5c43488f50126) (w 0x1a940c788ad0656 0xdcc4c88367122a 0x9b41ca408d8206 0x16543e5885b0576))) (q (q (w 0x333c02c808d127a 0x40c47a836f06e2 0xb34702851110d2 0x40e187898c811b) (w 0x16543288cfd15b9 0x37e20b0c441010e 0x2360468891061e 0x2340c7c30511f9)) (q (w 0x274c4c6408d9bf2 0xc2c186889104db 0x2222046c08d1196 0xace1c7839505a2) (w 0x67c4ae88891bed 0x182159c33f0566 0x2c3447e406181aa 0xcf407783031322)))) (q (q (q (w 0x2244046898b10d2 0xc1454742bb81a6 0xd9c18e43c9861a 0x35c1e4826c8acb) (w 0x18603082bb0fca 0xda44448ccf15cd 0x64c5c340d78916 0x64c1c742bb8716)) (q (w 0xaee43482bb0112 0x20c43b08c2d0841 0xaec1a0898f18c2 0x232c4c6848b01ae) (w 0xba416a8301060a 0x2394046898b10d2 0x7dc55640d7915a 0xbec56a8ace8577))) (q (q (w 0x23f415d8367155a 0x34403080bd01ae 0x2642030c0d30fca 0x35e077830b1b1e) (w 0x2244046898b131a 0x184448830f00c2 0x2a64373822480c3 0x6e40e888e5057e)) (q (w 0x2ce440f876105ce 0x1a2405e898b1302 0x4b427443c98cda 0x1a94263811f1c06) (w 0x1f1c40987670656 0x2642210c42d103a 0x2db434584211496 0x8bc14c8a2b127a)))))) (q (q (q (q (q (w 0x11bc1e481d9036e 0x232c47e81f712d6 0x1f94195830d060a 0x224406880d3115a) (w 0x262c07d866d061e 0x18448a82d7011a 0xf263388ab280c3 0x262a210c06104d9)) (q (w 0x35e448808d01ae 0x186030898d0842 0x108619b85c91885 0xe541c782c51111) (w 0x5060a082488b47 0x744345875905cd 0xb5c07d8981133e 0x12246b542498652))) (q (q (w 0x68c1c388c28b4b 0x1b9e43481110d7e 0x3fe66780ff1361 0xfc23a9c1d9149d) (w 0x7840178ce3109e 0x2243a987e5076a 0x1b9c07f810701ce 0x23d4461402f90d2)) (q (w 0x224447e802f00b2 0x184434830f060a 0x36e2017c30d1196 0x17543f243438686) (w 0xd0e1a18a410336 0x1acc25387af1825 0xcdc7008ca91546 0x172431e8635054a)))) (q (q (q (w 0xc3415845d58cda 0x6c173409d813a 0x1c2200dc3a50032 0x35141ae86c90136) (w 0x20cc04e863b0c26 0x1e8440e87c71026 0x27541968ca91036 0x19b407d868b102a)) (q (w 0xa14701409b8fde 0x25740a88113062e 0xf341e0809b04fa 0x1e1c3aa801b07a6) (w 0x331c3cf87af0f02 0x1a7c25384a11952 0x245416b8ab7065a 0x175447283490686))) (q (q (w 0x1d844ea87950f42 0x205440e881b0ece 0x11e43458813103e 0x219c49e8b6d085a) (w 0x3ec4a9892910d2 0x19b4344806109ba 0x263c288808d1316 0x8fc625409b805e)) (q (w 0xa161878890813b 0x26e04d83ab1846 0x27d42d28b6d1019 0x37bc186882b1196) (w 0x2244255808d1316 0xd0e4b583c5061e 0xfc453c81e31a41 0x48c12182470fca))))) (q (q (q (q (w 0x22b41a188e5067a 0xd0e017898f0136 0x1a7c6fd83ab1795 0xce44488343122a) (w 0x263c04d88ad061e 0x2344c580fb005e 0x20344b5402f80c2 0xce4359882b13ea)) (q (w 0x2344c585c10956 0x1b0c1a588e48137 0x23921a1c5b30b8a 0xd0c28c81d114d6) (w 0x26c4c7845d073a 0x205451e80611302 0xbc4cf846f0d16 0x3ec336808d1316))) (q (q (w 0x329c140863a80c3 0x12a4274877b0302 0x10b467d811f098e 0xd0c5bf8a4a8503) (w 0xc1447e82811322 0x184244893d085a 0x20cc4a9892910ce 0x1e8440e87c71026)) (q (w 0x25ac237868b1036 0x267c4c0809b131e 0x19b4046898b005e 0x263a030c28501f6) (w 0x26e03088ad14fa 0xa161a482bf0729 0x239419b81d11bc9 0x2244465819b050a)))) (q (q (q (w 0x260404d830f061a 0x275451e8061115a 0xbc4cf868b102a 0x365c07d866d011a) (w 0x263406b826d005f 0xd2c5b0402f805e 0x20bc3ea8dd080c3 0x10cc157863c8137)) (q (w 0x115c22d8110850b 0x24345468cce855f 0xdcc36e43438696 0xf0469889908783) (w 0x20743e384e10982 0x10b423c85690d16 0x19b4017849f01f6 0x274c4c6808d1316))) (q (q (w 0x41c22c810e88af 0x17c01789b1199e 0x274c4c6830d1196 0x297c59c45d590d2) (w 0x175406c85a51302 0x2344c580fb098e 0x24f44b5846f078a 0x263418688cb08ae)) (q (w 0x1164083408d93a6 0x13640c980e719ee 0x137404689910782 0x115c49e805f005e) (w 0x274c4c6830d1196 0x23f4182826c805f 0x35c081402f805e 0x37f2017c02f1122))))))) (q (q (q (q (q (q (w 0x22440178977061e 0xbc5368976811b 0x40e19b8d2881af 0xfc21e2c69f16b1) (w 0x25dc4dd85df0e86 0x6945584457805e 0xece06983b288b3 0x175636e8a11063d)) (q (w 0x2ec41c782cb1111 0x12144bb46e78682 0x25da3a1c08d005e 0x37cc1fb802f0962) (w 0x232a1fbc02f12ee 0x21a40448753861a 0x14c52287e48eab 0x23f447a819501ce))) (q (q (w 0x21a418688cb060a 0x25dc0468743010a 0x23d456d4195805e 0x16402987e50f0f) (w 0x232c3a188690222 0x69c18288fd061a 0x1f2e0178977011a 0x2340698adb0fc9)) (q (w 0x23940dc8a06909f 0x245402c8ba70446 0x234434836711ea 0x34c3f2884f03ee) (w 0x23f446587cb017a 0x6543aa8305061a 0x11620cac98f011a 0x2d9c1b888f509b6)))) (q (q (q (w 0x69c166839310d2 0x63c0178977011a 0x1d4c0ca898b0e86 0x9220c7c08d04da) (w 0xfc448a85db0bbe 0x1aec35f84070682 0x26344b5866d08e6 0x12c4282893d18ba)) (q (w 0xbc4bb808d034e 0x63c06b88e50e86 0x267c31e4195817a 0x31741c9898d0546) (w 0x20cc3d086cf06a6 0x1a9417387570eba 0x19cc0e8891505ae 0x1afc4c085b30682))) (q (q (w 0x262c36384570d76 0x2f40ca8a230712 0x35c47283f701f6 0x13fc2608505084a) (w 0x63c04681a70962 0x35e01789770e86 0x232c1db80ad0f0d 0xc14186811111fa)) (q (w 0x141406b89d3131a 0x2340d388690962 0xbc4bb818f0e86 0x2366d98b82805f) (w 0xc1401dc03b1099 0xb342c4865281af 0xf401c8a18831f 0xe606b88710b26))))) (q (q (q (q (w 0x21c20cac36d0db9 0x21c2124c0d718ba 0xba136c0d70d1e 0x14bc2ce43899406) (w 0xfde2b8802e876f 0x166222bc9ad005d 0x14bc31444598a5e 0x166630c802e8ae3)) (q (w 0xba29ec53d005d 0x14fc01745418a82 0x15162a2802e8a7f 0x1892104c52f0411) (w 0x14bc103459d8a5e 0x186629787b2840f 0xba2bdc57b005d 0x15fc01745758aea))) (q (q (w 0x160e2c1802e8aff 0xba2c0c581005d 0x15f401745778aee 0x15ce2b9802e8afb) (w 0xba2cdc52f0b35 0x185401741ff83fe 0x187e30f802e8c2b 0xba311c623005d)) (q (w 0x186c017453b8a76 0x80e101802e8c37 0xba0fcc1f9005d 0x81401741fd83fa) (w 0x1896562802e840b 0xba2acc52f0ab1 0x30840174629983e 0x1d4e4a8802e8e87)))) (q (q (q (w 0xba3aacbe5005d 0x33040174787946e 0x1f2e62c802e8f67 0xba3f2cc53005d) (w 0x2af401746638cc6 0x213e5e6802e909b 0xba248c491005d 0x2e84017485b950e)) (q (w 0x150e2a1802e90cf 0xba434cb47005d 0x339401740ab8156 0x22b64f7802e9123) (w 0x2b5233dc67b005d 0x353401748cb8a5e 0x107e20f802e91cb 0xba47eccd3005d))) (q (q (w 0xb9401747b98f72 0x2456692802e85cb 0xba494cd63005d 0x14bc68143b18762) (w 0x21de2978876927b 0xba4a8ca89005d 0x2bd4017495399b2 0x25de2978bdc92d7)) (q (w 0xba4c0cd51005d 0x298c017498b9542 0x263e2978b5c931b 0x355a4c8c52f1a81) (w 0x217c017499f8a5e 0x268e63c802e90bf 0x2f7a4d6caef005d 0xe0c01749ef8a5e)))))) (q (q (q (q (q (w 0x280e2978b568707 0xba503c52f17b5 0x2b8401742298452 0x237646e802e9423) (w 0xa62017cbb3005d 0x14bc5e442998a5e 0x58629781609433 0x21c201cc03910d9)) (q (w 0x14be4e980d781ae 0x243e483010075 0x16042a0403b800a 0xec06b803f007a) (w 0xfe65d87e6807b 0xec29784ed0fbd 0xfc06b8009000a 0x9b42cb87bd007a))) (q (q (w 0x1412488010072 0x1601d80d70012 0x2b4c28f40098016 0xeec2ab8c6301b2) (w 0x132c0ac84e48017 0x227401288fe8073 0xee19789c6804b 0x23fa01ec30f1125)) (q (w 0x144d5403f860a 0x246002809081af 0x2292124c0051111 0x14557426d800a) (w 0x21b600288c28a5f 0x2432438c00511e9 0x144144889800a 0x229600289349053)))) (q (q (q (w 0x2532461c0051291 0x143a948f5800a 0x24360028c508ea7 0x257249ac00512a9) (w 0x144b24949800a 0x255600289ec929b 0x2ba428c00510a1 0x1450240af800a)) (q (w 0xbf600282fc92bb 0x2452044c0050111 0x144a84915800a 0x25960028cce92a3) (w 0x29524c5c0051315 0x1439949ab800a 0x26b600289ac8e67 0x2ec21c1c0050705))) (q (q (w 0x1451049c7800a 0x28160028d9e93db 0x2582159c0050565 0x142d14961800a) (w 0x50600281408b47 0xd0a07fc00501fd 0x143734343800a 0x160028df48dcf)) (q (w 0x224a510c3051325 0x28de4c98a2393a6 0x48a522c4c71be1 0x2d6a091c2431482) (w 0x64c45242438596 0x25b2527c5a3138e 0x19c453f4a55898e 0xdcc6a2899694bf))))) (q (q (q (q (w 0x1f3417b883306a6 0x7444e7871903da 0xd2433888e716a6 0x25b44aa894d132a) (w 0x11c58f494d9306 0x128c2548c1c94c7 0x46438b87a894db 0x138c2138c1d167e)) (q (w 0x18344f9471794da 0x27ca536c6a506b6 0x298c38b860b1522 0x1a940c2878d0f7e) (w 0x29546d583bb14da 0x265a38bca75122e 0x2534457871709da 0x151c2c685811516))) (q (q (w 0x37406f868f11fe 0x25b4449893f12f2 0x11ac24584870906 0x374a38bc0d90d22) (w 0x2dac17c494d8ce6 0x231a4f9c2030c52 0x231a52ac30b14ee 0x298e446830b09da)) (q (w 0x231a543c97f13a6 0x2a2e6598a898616 0x2c0c4bc83eb0fb5 0x1a3c46389671392) (w 0xfae54589750616 0x2a2e18587cb118d 0x23844e9888d07d6 0x2a36635893900c2)))) (q (q (q (w 0x2a3e4e9830b1119 0x223453b83eb1271 0x2a3455a8a6b11c2 0x274c54788c70f96) (w 0xb9a1f5c97d150e 0x39c0484a6b8656 0xeec64f800a950f 0x2a364e686050aa2)) (q (w 0xe4a249c3730925 0x1644384a9190e2 0xd044e34aa192d6 0xe341b78964955f) (w 0x1a946c64ab191ea 0x343c14880ae9567 0xd9c18e81eb000a 0x92418f40af8682))) (q (q (w 0x2af606c8c628523 0x2cb2562c30d12f5 0x90413a827903ba 0x2b3e15f89650346) (w 0x2002569c1dd1001 0xad4569827b00e2 0x26e4438837100b2 0xc3c47c888d159e)) (q (w 0x231c15f897b060a 0xd3c1a586c3158a 0x36bc17c40718bc6 0x117c28a434f92d6) (w 0x178e2ae850712ce 0x1c455a834b181d 0x14aa038c97d07d6 0x43a567c5f103b2)))))))) (q (q (q (q (q (q (q (w 0xc1447c4ad592ca 0x29c0568b5a95bb 0xdbc4388a0f12ca 0x29e0fb8adb10a2) (w 0x189c3528c810f71 0xdcc1b7891112fe 0x23e40fb8adb155a 0x2b3c4ba855d060a)) (q (w 0x25e41f6866d01f6 0x189c2a24acf92ce 0x2a343a981ff010e 0xf044bf868b1026) (w 0x3fc08380e709b2 0x25e42b4846b12ce 0x122449c8d3b15ba 0x241d980d300a6))) (q (q (w 0x3ec1f68b33159e 0xece4bd88e10cda 0x1aea567c4890839 0x21c456d4ae19b9a) (w 0x2bbe03e88010486 0x7fc02880270ea1 0x1a2c4098a8d0ea6 0x22426c83c112fe)) (q (w 0x259c029810701ce 0x214411147518ad2 0xd344e081270202 0x20045778a4303ee) (w 0x24e422880ff0ea2 0x49e4d0862b088a 0x200457780f91485 0x49c22e871f01a6)))) (q (q (q (w 0x117a07cc62b088a 0x24444bf8c470d4a 0x29c15d83730b06 0x25d4400855d15b6) (w 0x3e4244841d17ce 0x2b8418288f912ce 0x238433680fb0766 0xdbc43640a792f6)) (q (w 0x21b207cc9650346 0x444093c05910e2 0xaee226845501f2 0x192a1d9cdc10075) (w 0x15f416685db0c2a 0x117e15d8adc883b 0x29a38fc5df143d 0x25ea053c97b08be))) (q (q (w 0x1a942f1445f860a 0x292c1a0897f1222 0x177c2d589750d7e 0x3ec57086bb0b66) (w 0x1e622f1c3ed0cda 0x24e44d08751951a 0x114c2f1479992ce 0x117c47c45e3873a)) (q (w 0x178e053897b0bc6 0x1d4a33dc1ff0cf5 0x2f422780f91b22 0x14643eb876105ce) (w 0x25d42f681d10b8a 0x244416b83290cf6 0x23e44c581ff155a 0x178c20e8979060a))))) (q (q (q (q (w 0xe74470897b0cda 0x68c5ad45e3814e 0x29722f6c98b0ea6 0x17b40fa8a3d1342) (w 0x2b7449c8563073a 0x1034201897503a2 0x178c1f88a791bd2 0x25ec33680fb014e)) (q (w 0x18542d840a791c2 0x178e18688c6881b 0x25f41f5897b014e 0x2ccc1f8407180e2) (w 0x2892053c41d156a 0xc3c44645ed8aea 0xfac4bd807110db 0xfae0308dbc80e3))) (q (q (w 0x2ac44bec19304d9 0x1bce37982e6943f 0x2dc252ec32d1369 0x83465f4a8d81ce) (w 0x19c452e420d904a 0x9940908a0494bb 0x1b32132c829114a 0x274c22f4a058d32)) (q (w 0x2ac4181888c9563 0x16966be85a49563 0x2b766eb8c7d1001 0x2b8629181d913d9) (w 0x7fc58d887112d5 0xc2c4e488c695df 0x25ea57ac97b111a 0x232581c86d0d1e)))) (q (q (q (w 0xab44e68c6f0852 0x322c4128c35054a 0x172434c8aa30c0a 0x25fa046c3bb0aa6) (w 0x1f444158aa314c6 0x1c42e483370ce2 0x2c344a68a8a961b 0x1c44bc85c9111a)) (q (w 0x218c62a8a829517 0x25d42c68a8890c7 0x24e2541c88d1516 0x25ec5818a83090e) (w 0x2a0e470886d15ea 0x231a52aca551119 0x25ec446830b199a 0x25fc66888ac9513))) (q (q (w 0x1c41858a63118e 0x7444ba8979111a 0x2bd45418a8912ea 0x238419b886d12f6) (w 0x298e4e988ad80e2 0x2a0e1868493118d 0x23e2544c6711ba9 0x25ec4568ab11506)) (q (w 0xb942f14a8394c6 0x2bd624483e29517 0x178a4fec9fd1b7d 0x34ec4fe897510be) (w 0x1c419b80fb1272 0x17c48a4b0392ce 0x178c58dc583161b 0x141c6db4b039606)))))) (q (q (q (q (q (w 0x2b7258fc3370a96 0x178a56ec5e30112 0x2b7656e8b2d8b1e 0xeec3458ceb1025) (w 0x2b7449c89a10aae 0x259c5818b1f12ea 0x19c407d80d901ce 0xc342304b0380e2)) (q (w 0x318c0198001074a 0x1e5426788130776 0x16fc38e8703103a 0x2a8c2e9879b0f02) (w 0x1a2c40a89d519ae 0x19c419b80fb0aae 0x259c4d08199099a 0x19c407d894b124a))) (q (q (w 0x25fc49c807101da 0x23e44bf8b031516 0x2b7447c45bf8a22 0x2ac44568a830b7e) (w 0x1c0e4708a6312f6 0x12245148b3d171d 0xbdc0c985bf165a 0x25fc581870306e2)) (q (w 0x2a0c4708a6312f6 0x16fe4568ab111f2 0x244468e80bd0979 0xec43b08a7510e2) (w 0x178c52d8b1f1062 0x25fc58185bf12ea 0x22b4531897b1506 0x1c419b8ab111f2)))) (q (q (q (w 0x68c3a943b191c2 0x16fe33c8966897b 0x36422f1c48916d1 0xb744f847038346) (w 0x1bd62c786f48e3b 0x3a2456c87105f1 0xb960ff82e5138a 0x196c33087cf0d15)) (q (w 0xe8c3d284348cb7 0x1d6c13b43f587ea 0x16459082251032 0xb0c52685891a7a) (w 0x1d6e2ca8bb6886b 0x127c0898ba3156d 0xcb434f8155029e 0x16cc5c247a585ae))) (q (q (w 0x1c46dd8aa312ea 0x2c3449c47cf8762 0x20662a3854b0ac6 0x2232470ca3914a9) (w 0x238449c89d31b52 0x27c658d89a091c3 0x2f9c3818b7707b9 0x26ac40080d3075a)) (q (w 0xad602f83b1056a 0x17c15a819319ed 0x23e44f889a11afa 0x25ec1878305111a) (w 0x149a15ac46b11c2 0x1abc1e785b3073a 0x1f6c3f089d50f2a 0x7b402083bb0a6e))))) (q (q (q (q (w 0x1634652822d12ce 0x19c407d83b103be 0x5144b343cf80e2 0x181434c83cf12ea) (w 0x25fc19c82bf0aa6 0x13b4248893912f2 0x21b44bd8a771392 0x344c15a83b100e2)) (q (w 0xf3e4e98145911a 0x271a22fc8f908be 0x2974293c911067a 0x1704345881513aa) (w 0x16fc0388669056a 0x51440c83b1057e 0x283c569458d88be 0x16344bc85950eb6))) (q (q (w 0xec415f814500be 0x115e55084568b1b 0x141c51988591011 0x1a6c256879b08ae) (w 0x275419c86b11992 0x1a643458815147a 0x2494430849312fe 0x1c433482b51296)) (q (w 0x20641d882bf0b7e 0x163449c845f028a 0x1a6e19c80708b1b 0x1a6c583869f0a4d) (w 0x25e4345881513aa 0xec415f88190b1a 0x1c4334845f056a 0x26c215ac1450b7e)))) (q (q (q (w 0x149e4b281fb15be 0x16360a2849308bd 0x1e644bc85e90869 0x7fc51589390aae) (w 0x22242df86690252 0xad44ba81df0a4e 0x117c0a283b1057e 0x10d6038858d12fe)) (q (w 0x88c2c6c0591521 0x25d40ef8527086a 0x5141d882bf056a 0xf3c4bd414588be) (w 0xafc1d84145828a 0x9546178394856b 0x22a41d882b50336 0x27543e742b5828a))) (q (q (w 0xcb45e88073106e 0xe2c488835310e2 0x7fc61789491382 0x25e44bf867103f6) (w 0x1c44e484ed1a26 0x51445483b104aa 0x21b2038c2b5111a 0xafc0384145856a)) (q (w 0x1c61d8814512f6 0xad44468bd91a25 0x2b14463407180e2 0x2c5c379414580e2) (w 0x1c454788c6856b 0x20a41394071828a 0x11d464b4145867a 0x64404e89488763))))))) (q (q (q (q (q (q (w 0xcf4527409d9b5a 0x10d61df8462879f 0x117e21384a709d5 0x14f442785ab0a45) (w 0x105c20d85308b7f 0x11e423189468d37 0x1ac620c841701f6 0x1eda379c2cd1669)) (q (w 0xb343adcdd71a3e 0xc1444388f30f33 0xc344608589061e 0x1d6c1518c4e8f9f) (w 0x154420d8417082a 0x200618288f28eb7 0x3ec3e789570eb6 0x2eac10e88508eb7))) (q (q (w 0xc3c4438801034e 0x206623c8b8c9013 0x1b9c414c6a51215 0x20244b18dc517e2) (w 0x24cc40c8071034e 0x19b420c875b0b1e 0xc3c44387dd1072 0x154434d89cd1026)) (q (w 0x1d6e3e7895701f6 0x1d6c3e7c30d1181 0x258c3528bf08eb7 0xd0c1a5890b16be) (w 0xc142e088f312be 0x106c20b84151a72 0x236c3ee88390832 0x221c3ed8a3d188e)))) (q (q (q (w 0x253c2a5869b061e 0x20a2404c0fb0eb6 0x258c6e286cb155e 0x221c47982cd0926) (w 0xc3418783051182 0x1f7441c880912ae 0x1d6c4a7854b0d36 0x1a6e20c841b01f6)) (q (w 0x299c2c485e515c1 0x32c0618c088eb7 0x1df42eb825d05ce 0x1e7429b80e50e72) (w 0x301c41f883b0ec2 0x255c2a88c411806 0x228c485832b0eb6 0x3ec3558955015e))) (q (q (w 0x106420d8417082a 0xf9c1f2808110ae 0x1984332866d1242 0x1a6c283894f0a1e) (w 0xc14479830d1182 0xac439b874e84bb 0x301c29b85c901ca 0x105c20a85511882)) (q (w 0x20403f84190836 0x255c2c4879880ff 0x371441d879d00fe 0x221c479825d12be) (w 0xc3418783051182 0x253c287866101f6 0x23ca03fc69b0a0e 0xc1446088870926))))) (q (q (q (q (w 0x1fc4b1830d061e 0x1fc4e9895a80ff 0x97662e80708103 0x13b44ab896301de) (w 0x221c18588c11392 0x20403f895b0563 0x206246807080ff 0x251a158c9d30561)) (q (w 0xc344ad43e588e6 0x3ec34543e78562 0xac44ad84790cda 0xac4358895a8837) (w 0x106e20d88130f4e 0x1236158895b0ac6 0x11e42b48ded1831 0x14a40ec87b68baf))) (q (q (w 0x12344a785771586 0x12361f388c100fe 0xf1c294cd3b0f0d 0xf3234dc96300fe) (w 0x1a6c4a746b18f26 0xac44ad841b0ac6 0x15a4358868a8837 0x12341ce841b12ae)) (q (w 0x19b420b841501f6 0x105e158895b08f2 0x127c48583410d85 0x371460184e10d4a) (w 0x204c40e88330f8e 0x15a42eb868b0b66 0x105623c8419082a 0x221c182845711e5)))) (q (q (q (w 0x255c20cc2cd061e 0x1fc07d8417082a 0x2304158895b0cda 0x1fc20c441587ce) (w 0x23044ab82b112b6 0x77c508441787ce 0xd2c25886c08833 0x17142e088db12be)) (q (w 0x17244dd895e8837 0x106c4a7841911b6 0x27d41f2868a8833 0x10641f2cc190ffa) (w 0x2304336807f01f6 0x15a420a807107ce 0xf9e158895b082e 0x15a433680fb07c9))) (q (q (w 0x16cc158895b082e 0x2c3440043e587ce 0x24cc2c182b112b6 0x221a03fc07f07ca) (w 0xac44ad807f061e 0xd0416689c680ff 0x256c03f87ce87cb 0x1204038407f8562)) (q (w 0x6860d080708563 0x1c21f3c48300e1 0x121403844158962 0x6760ce8070882f) (w 0x1c220cc4b300e1 0x12d4038441b886e 0x12062578070886f 0x1c221dc43b00e1)))))) (q (q (q (q (q (w 0x13bc038448389aa 0x10f621e8070890b 0x1c221fc43f00e1 0x13e403844438886) (w 0x12be2798070891b 0x1c2258c4f700e1 0x69c038448f891e 0x12ce27a8070834f)) (q (w 0x1c20cbc19700e1 0x69403841a98352 0x12d62828070834b 0x1c226ac4fb00e1) (w 0x140403844ef89fe 0x13d627e807089e7 0x135a038c50300e1 0x137426c44d789ba))) (q (q (w 0x111626e844489b3 0x111a225c4dd0895 0x137425f444789ba 0x6ae26e81aa897f) (w 0x2dea26ec48917cd 0x1a0450644f78b12 0x13ee34087ec89f3 0x1bca121c1a30485)) (q (w 0x19f46ac44fd8b2a 0x140633f8b2889ff 0x36da281c68319b5 0x1a0c1f04505866e) (w 0x175e3378ad687c3 0x196a34dc0351811 0x1a940af46578cae 0xa1e352828682bf)))) (q (q (q (w 0x27aa210c6710841 0x170404d465b8d3e 0x1ac63418a6c8137 0x6620b2c18102c9) (w 0xcbc1d941998cfa 0x123c0d384b48767 0x1cde20a86be8de7 0x194a3a7c7a70a05)) (q (w 0x19e46df477d887a 0x1e4e0d3810a8f0f 0x12d23ccc61507e1 0x65c04847b78902) (w 0x181c152863a8f9f 0x200650f88f48fdb 0x22ea404c08b1675 0x15a445f4819861a))) (q (q (w 0x81e0d882069053 0x1e6a375c07f0dd5 0x1fc37c479b80fe 0x20e03f80828df3) (w 0x1c32384c07f0e11 0x1fc377470d80fe 0x1e7e03f879e8ddf 0xfa23d7c07f0f5d)) (q (w 0x1fc50443e980fe 0xd7e03f835e909f 0x1ba1aac07f06a9 0x1fc641406f80fe) (w 0x216603f8d0a90af 0x8da430c07f16a9 0x1fc4d7423780fe 0x1cae03f872a90db))))) (q (q (q (q (w 0x27a23bbc07f0eed 0x1fc007488780fe 0x223603f8dc2801f 0xea451c07f1379) (w 0x1fc1ff403b80fe 0xa0603f828087ff 0x14f203fc07f0765 0x1ba437543b38bfe)) (q (w 0x302c20a8c449153 0x231e3448d069183 0x247246dc7810f35 0x16c3a948e18d3e) (w 0x2a3247cc11111e7 0x136c038490b810a 0x24863f8860e9223 0x168c1c681a90491))) (q (q (w 0x16543be45a3867a 0xa5e14b80908efb 0x2582492c63f1755 0x123454849338692) (w 0x110c038448d8886 0x251e5ce86ca9273 0x252e0cb81a90121 0x13ba14bc16b052d)) (q (w 0x34ec29e494f82ee 0x45c08c88a292af 0x21c40d4800492b7 0x2586044839292bf) (w 0x12724b1c17309b1 0xec4ad84a50d92 0x5c0af8ca700de 0x30fc332809917fe)))) (q (q (q (w 0x30ac0df83fd0a32 0x30c461d8d43020a 0x17140e482ab0ac2 0x20cc3b383310d32) (w 0x1be0408694802f 0x27e45e840998b2e 0x131c0cc41059526 0x10dc35d44a588e6)) (q (w 0x1b2619889b48d2b 0x19220b0c2cf02c1 0x18f2167c5230806 0x1e844e1851907ea) (w 0x25d620a86ba92cf 0x10544bccbeb0d75 0x15f40ff884c92f7 0x165421e83e2909b))) (q (q (w 0x10943168c8c92ff 0x268658780088c5b 0xb0242dc85b0c49 0x18ca4d5c4790ac6) (w 0x2743ef49af8972 0xcf4602894906d2 0x24204ec9af1482 0x9ec11f84070166)) (q (w 0x1f7c01586e1003e 0x290403b81530242 0x99404e81410c66 0x234a00fc33d135e) (w 0x1d40a281dd0602 0x91c2b287df120a 0x22d419e8a41003e 0xcb419c8827123a))))))))) (q (q (q (q (q (q (q (q (w 0x7fc556401f8d56 0x506519804c813b 0x1a2a0a2c0bd1859 0x257c1c6415388f2) (w 0x2241c64265859a 0xda6002895f032e 0x1382319c1a70725 0x2ea408f40a18142)) (q (w 0x442370c46f0ad2 0x1392413c05f0912 0x151c3aa40a18142 0x1bd60f086f489cb) (w 0xfc24afca7d1135 0xae44b249af881e 0x26f6166838a9377 0x2e4a070c0e108c9))) (q (q (w 0x10f425a49e9891e 0x110c12449eb8562 0x27e60ff87b893e3 0xfe61fd83f90799) (w 0x25b2504c1d91455 0x16ac3dc4a0d88de 0x211c05681109423 0x34ec42f4a1f88ba)) (q (w 0x1ee2526cce10aae 0x265c35286cd0bfe 0x245c4b5835306e6 0x204c41981ff013a) (w 0x24fc5268bf50d16 0x149c2c647b98cda 0x11cc3dc458d8446 0x2c6c49f899312da)))) (q (q (q (w 0x29723dcc98b08ae 0x261c48988e316a6 0xfb42228416949b 0x14408889f90c4e) (w 0x2c6c004802b004e 0x68c043898b08ae 0x293e4b583730ea6 0x1b3432b86a518c9)) (q (w 0x295634588131066 0x203a15dc2bb0d75 0x298e48c89991a96 0x1a2c31a842d1281) (w 0x20ac4fa86710b82 0x2662533c82d0f42 0x20ac4fa8a67068e 0x26743368a54868f))) (q (q (w 0x23845834a679332 0xd1e1a38a671b76 0x2614526866d0de1 0x44420b87b9068e) (w 0x14193835101a2 0x262c22b809d1636 0x24542c08547131a 0x2d4c407434781f6)) (q (w 0x23864c3891311c6 0x2b4433086cd120d 0x20cc51e89d50a2e 0x170431a87f90ff6) (w 0x25c4239894291c7 0x298c33688e111c6 0x1f45ad84250f72 0x11ac08880bd01a2))))) (q (q (q (q (w 0xfb42d582bb068e 0x75c46e85ff0c4e 0xdcc07d8a4f000e 0x27458d896b06a6) (w 0x26340dc898b08ae 0x21c48a85810a8e 0x1e55087530346 0x262c0038aa10445)) (q (w 0xca4278400783fe 0x1ef425287de8577 0x34c33683478fce 0x25cc5e8890e88af) (w 0x19b425244f192da 0x1bf637e88128f73 0x25943818a870215 0xe4c67b808891bb))) (q (q (w 0x149e4dd852691c3 0x1a22bc4570e1d 0x28c43368493068e 0xbd45658090868f) (w 0x14c08388e381ce 0x7ec0fb8457068e 0x274c2938493000e 0x2241c282fe868f)) (q (w 0x115e29380050b1a 0x163622b81fb11c5 0x2f4a1a3c34708ad 0x28b2471c68b173a) (w 0x1634293834700be 0x17c247810e868f 0x16410d8a90920f 0xea22bc4570a4e)))) (q (q (q (w 0xd1c20b403b9b82 0x149c2c68457021e 0x16443882f6868f 0x1c3a10bc347042e) (w 0x259410b81071486 0x85c087848b1362 0x116210bc9b112ca 0x274c22bca3103b2)) (q (w 0xd1c01583c7000e 0x12d40a58b9a8a4f 0x9942c984430da6 0x238417a822b0a4e) (w 0x44410b80e70112 0x287416d869a8297 0x28cc29888b10c1a 0x315c51e879d01a2))) (q (q (w 0x151c3d487ad0a0e 0x131c28088e9130a 0x6b40eb81d9141e 0x35bc518899b0776) (w 0xba4105892d12de 0x85c073808901b2 0x21dc1a3802b017a 0x2245d58697000e)) (q (w 0x149e088821701ce 0x274c5188457141d 0xf1c003814b0a4e 0xac10b80e70112) (w 0x23820a5c3470222 0x3e40a5845790e2 0x122e245814b824e 0x21c416b809300fd)))))) (q (q (q (q (q (w 0xe4c5b9891906a6 0x2a244cc895507ca 0x1ec43d48771147a 0x22465d85011326) (w 0x21bc49680ff01ce 0x29a44c284170776 0x85c06c846b12de 0x23a4006814b000e)) (q (w 0x149e245834703ba 0x122c29384931335 0x30c08b87068a4f 0x1a6c5b9891905b6) (w 0x2664306895507ca 0x1e745448a330a62 0x315c3d487ad147a 0x2eac4cd84c70a02))) (q (q (w 0x75c50788e908b2 0x105c2938a31035a 0x29a44c285070a9a 0x24b44b789770776) (w 0x11ac07f81010916 0x36407380890296 0x1c174820b042e 0x29aa07fc3c7068e)) (q (w 0x33444cc410185ae 0xc9c1a089931336 0x6c418e84fd1b96 0x25040dc80070366) (w 0xd1c534898501fe 0x2594083414b86ce 0xde446e42179362 0x52c518802b0912)))) (q (q (q (w 0x52e07f8941068e 0x3fc4a080f9104d 0x23a415d89928917 0x1c3c0d881d709fa) (w 0x2504003848b017a 0x29a44c2867301fe 0x52c48c834705ae 0x52e4d88ad481ff)) (q (w 0x2f4a07fc9d301fd 0x1fc20b8769106e 0x21c41c380931aa6 0x200445082f906a6) (w 0x236458f894314fa 0x247c429800d03ba 0x124c4a2893b126e 0x1c07f868908b2))) (q (q (w 0x864556890905ae 0x238c20b448b868e 0x94c3ab452788d6 0x1c0c05e82e70b1b) (w 0xd4c43883290a4e 0x1ef40eb8adb11b2 0x2ab448482d70916 0x8642a386770372)) (q (w 0x141c3368937068e 0x3fc24989451276 0x11bc345448b800e 0xd1c0ec848a8a4f) (w 0x1ef40f0848a8b27 0x442245c3470b26 0x243a2c9c1a7082e 0x2c7c4b883e504a6))))) (q (q (q (q (w 0x25a446f88130a0e 0x151c33b84a502a6 0x78422c866d03ba 0x1c07f8689068e) (w 0x1a6e3548ae88d2f 0x1b4e1cf85d117c1 0x1e6c380804d191d 0x270c3b647078776)) (q (w 0x8d42de8315129a 0x1a6c36987070d4e 0x14448e842505ae 0xd4c43883670126) (w 0x82c4008393064e 0x87c2a3867701da 0x3fc3368027001a 0xeec0ee88eb1262))) (q (q (w 0xd1c0f089890a0e 0x25cc07c80070926 0x78422c84930d2e 0x1c6b780d9068e) (w 0x85c2c980ff0d12 0x3624583470056 0x3e607f87b9000d 0x110c0eecb9b0969)) (q (w 0x76422c863310e2 0x3fc344800703ae 0x1a5e0d38347043e 0x69c319893910e1) (w 0x2c4098b8c8e0f 0x136c33687071016 0x164c67b80d10d2e 0x11cc07c81a7082e)))) (q (q (q (w 0xd1c10c821f01fe 0x1a5a005c6c7000e 0x1dec37540f9882e 0xe7c2de88350dd2) (w 0x7d45388a330186 0x1f1c143865f05ce 0x1d9c4198761147a 0x204c40f8815103a)) (q (w 0xca407c8d6f0d16 0x243c45382d70d4a 0x141c4b883e512aa 0x237c22c8969163e) (w 0x6b40eb81d90cda 0x2c42e89230fce 0x19dc34483470372 0x1c245854701fe))) (q (q (w 0x124c4b9400b801a 0x380c0ae836481f3 0x18443538235062a 0x39439d87750fe2) (w 0x273458585310516 0xb5c28383bb0ece 0x228c06c869a82bb 0x30c1cf85bd042e)) (q (w 0x7d45388a33017a 0x5743ab87cd05ce 0x6e4174820b05ae 0x11cc1dd8677068e) (w 0xa2e003850701fe 0x18461a382191559 0x22d45448a7d1339 0x24740ae828b0f9a))))))) (q (q (q (q (q (q (w 0x262440083270c22 0x124c43a893111d6 0x76433684590c56 0xba410581ad03ae) (w 0x151c33b8689068e 0x3e607f800701f2 0x2c07c8c110fbd 0x122c1a38219001a)) (q (w 0xf74202844a8017 0x122426e85930e06 0x366be802d0056 0xb60d382af0969) (w 0x115a07cc2d70575 0x209c068807d0486 0x11bc062415d8912 0x14c4299868b01ca))) (q (q (w 0x1f3451e89cd102a 0x31633b850703ea 0x1a942378bbd186d 0x3144c489691226) (w 0x26c415085ff02de 0x68c4b2887104fa 0x6e4174820b02ba 0xf1c0038677068e)) (q (w 0x2b6a062c0ff0cda 0x75c01680c506e6 0xf5c1d381ad0366 0x87c2a3839d13da) (w 0x12242c783470432 0xf7421f88ac805b 0x3160038d7d0912 0x5764388adb0011)))) (q (q (q (w 0x20cc40a852709e1 0x76633b87cd147a 0x26244c181051225 0x11bc559410594e2) (w 0x26244b489831226 0x237c2378a5483eb 0x87e33b85c50c0a 0x22bc34587590201)) (q (w 0xd1c0dc8a0d122e 0x9f600380ff0cee 0x9f42e2821f11d5 0xd9c0ec810503ea) (w 0x1c0eb8adb06a6 0x3fc33683470372 0x41638180d1017a 0x11bc26386fd0d15))) (q (q (w 0x57408287e70fbe 0x52c06c80c51822 0x19b401683dd084a 0x163c6be800d0912) (w 0x151c10c800b0b2a 0x1c07f8677068e 0x2e1b882fe800f 0xd1c0d88851141d)) (q (w 0x8ac17a8aca801b 0x85c07380890122 0x1c9c1a380090056 0x142003c007001a) (w 0x49c003400d804e 0xb60298d2c800f 0x43a062cc6112e1 0xc5a082c059034a))))) (q (q (q (q (w 0x213a093c6650cc2 0x12d20a5c119022a 0x2cc08881dd0292 0x233a0a4c1a500b2) (w 0x19cc07c415d81fe 0x6be11981ae81f3 0x2c3c69d885f03d1 0x2bbc16682251a5e)) (q (w 0x264c2be81ff02ba 0xb0c38241d9919e 0x7fc4c9857d03b2 0x57417241d9919e) (w 0x2245a141dd919e 0x25ac0fac37110e2 0x2f6210bc1ff0b06 0x5dc36e421982ba))) (q (q (w 0x1724645899b14ae 0x154c4cc8d71066e 0xf0210fc3711326 0x13ca13eca5702ee) (w 0xa2e17d8177082a 0x211c22485f10a59 0x28f462389850516 0x18140cb85370fb6)) (q (w 0x87c13e899b1976 0xdc41e3896f0776 0x87407d89930aa6 0x22415181ed042a) (w 0xb3415f88e90596 0x7744678089138a 0x233c4e28088842b 0x292c2ff8c5e843f)))) (q (q (q (w 0x311c4cd87cd139a 0x28c213ec0fb1ace 0x7dc13e89850dea 0x264c474821f03da) (w 0x77446782cd057e 0x85610a89410546 0xf12046c4750119 0x11c4522421f94f6)) (q (w 0xa2e259839284fb 0xdcc4cd80ef1325 0xaee0d483928543 0xb9619481d11491) (w 0x256a17fc3491161 0x1534282434780da 0xaec3e78392874f 0xbfe17f88e88577))) (q (q (w 0xcb41c583671231 0x31f451843d7864e 0x115e66e8dba8897 0x2734245cda50a6d) (w 0x264c2a9899b0c0a 0x23a40ef82fc8927 0x209435783c50b66 0x252422589410926)) (q (w 0x261434c867101f6 0x266c4c9832d08ae 0x10c402383b085fb 0x57c5f8884f09a2) (w 0x1f743b88839050e 0x124c3c6848b0fc6 0x1a64302886f0aa6 0x1ebc3dd899b1326)))))) (q (q (q (q (q (w 0x2b8c4a04047925a 0x16cc47481df008e 0x2bc465483ef1992 0x261434c86af078a) (w 0x11e4cd899308ae 0x6e451584931281 0x209441887610202 0xbf445880c7008e)) (q (w 0xb5c1968457130a 0x19c407d88951232 0x25ba023c9931336 0x236437892d011a) (w 0x23a4046844b1281 0x115c4c2838d067a 0xd9c4ae88b10672 0x3ec44a8671008e))) (q (q (w 0x1aea023c9931336 0x31c07c898513a2 0xd341a088b11232 0x2502046c369082a) (w 0x2e1a17ec96f1976 0xd0418f838b02ce 0x29a44e889f682cf 0x246407c89851462)) (q (w 0x225445880c702ce 0xe2a0b3c8e903ee 0xa840b3834d1292 0x264c44a88e9011a) (w 0x7ec0fb80471332 0x32f417d408d83da 0xda4150838b02cf 0x11c4cc808d0696)))) (q (q (q (w 0x7dc0fd81ed112a 0x5740ee82150432 0x9f44b74047919e 0x1cc3d28918811b) (w 0xe2c1a9887106ce 0x234458894910ca 0x141c4a083a711d2 0x345ba81e88543)) (q (w 0x21c4399805d0882 0x364a4838b06e2 0xa84006808d1161 0x7ec1328d931332) (w 0x364c2899b03ee 0x23a452d82531049 0x141c19f83491232 0x266a150c3270ce6))) (q (q (w 0x584438444b811a 0xa8422588b08917 0xa8624582bb1336 0x3ec225c9db1615) (w 0xb5c34c86730a0e 0xe4c1b3891912de 0xbfa249c1ed1296 0x2504249808d074e)) (q (w 0x141c4cd81fb0542 0xd4c66a8136811b 0x256c18d881104b6 0x7417285bd07f6) (w 0xb5c283854d129a 0x1d7c37b87570ece 0x744080875d1386 0xd1a09bc0c70ce6))))) (q (q (q (q (w 0x127c09f813900d6 0x246c60a86bb0b42 0x27bc15d8439030a 0x4dc4a085950916) (w 0x1d5c3af8bbf0dee 0x31c0e886a50202 0xd0445888e91232 0x2344cc834d0696)) (q (w 0x2614339800d064e 0x7ec0f6886f125a 0x2b0c518400d9336 0x2254023800d0b12) (w 0x77410a821903ee 0x2eaa006c8cf02ba 0xf04006404782ce 0x4de0bb8a56811b))) (q (q (w 0x7ec0068091011a 0x136209fc8cf0432 0xaec046815d810a 0x8540068373027e) (w 0x36467821903f6 0x8d439887711539 0x125c624408d8c16 0xea09fcc67062e)) (q (w 0x105c3c9403b85ba 0x1d2c3e8801683bb 0x36ec41288311056 0x21f200bc3310cde) (w 0x274c4744215800e 0x18fc347421990fa 0xf9c474425b9756 0xa8434888e88543)))) (q (q (q (w 0xb9618588b68543 0xbfe4748c6b11b1 0x371a198c30b0431 0x3b431583c71a66) (w 0x23a419888b70f96 0xa8617f82190542 0x23a415089c911cd 0x310210cc21905ca)) (q (w 0xb9626382a18766 0xc341878215116d 0x2eb40ff42158432 0x27341a742ff83da) (w 0x28e051886c8663 0x26b21a3c59f12ad 0x69c4f543b39a76 0x59e0b3839287f7))) (q (q (w 0x7d60ff858303e9 0xaec04580e91361 0x124e0b480908873 0x28e31b80a30c69) (w 0x86410a830511a9 0x86650f84b4842b 0x44224bc4ab14a5 0x2cd2259c48f034e)) (q (w 0x26ec37344d183fa 0x149e1b686da89e3 0x2402308c1d10a31 0x11e444a463f801a) (w 0x2dbc44a469788f6 0x2e5c44a469b9a0e 0x3434d46e785c6 0x1bde2ae86108deb)))))))) (q (q (q (q (q (q (q (w 0x231237ec2ad154d 0x1c1e47b8705800e 0x1c9e2448d270ea5 0x22fa398c30511e1) (w 0x2214399c8f1000e 0x2c1239dc305061a 0x20543acc761147a 0x2a4086476d903e)) (q (w 0x339c22340a98216 0x20446e0895a8eeb 0x24023c9c32f0d4a 0xa2407241d983b2) (w 0xa2624a84e881cb 0x13aa24ac4c518ed 0x17443d742898512 0x126428144c58b7a))) (q (q (w 0xe9224cc7a713ce 0x22121cbc39711b6 0xc3c44543a5861e 0x1c187887889d3) (w 0x1e74182889c8f3b 0x1e9653b88a08f3b 0x141c33980fb1871 0x1f2c16b86a5114e)) (q (w 0xd2c10a47a58f4a 0x16cc2e286bd0f5b 0x1a445b984ec8f73 0x22ac3d288b51162) (w 0x14fa3d2c79d1162 0xa565a4824d052a 0x17523e7cd090a81 0xcf410a45d586da)))) (q (q (q (w 0x1f7e25b8b328fb7 0x2d423f1c2c70429 0x5b41c947e78b82 0x1eae3d58c868fe3) (w 0x4de1e0813709b1 0x140a2dbc5b7072d 0x3412281c7e10f46 0x278c10a480b94ee)) (q (w 0x2ae0ff80aa90a3 0x85242ec8c30429 0xd4c54248659aaa 0x1cda43ac17d0726) (w 0xd6454e48778682 0x35f41ed487d85ba 0x1e262648788916f 0x2d42461c56902a5))) (q (q (w 0x205e2b488c3102e 0x1aca286c50d0b51 0x16a62e48dff13f6 0x2b4104ca0f0411) (w 0x108e2238423010e 0x85246ac6511a7e 0xaac6c141df83be 0x23762838d6491b3)) (q (w 0x2a0246fc1a315cd 0x76c10a48e1935e 0x239e4e885ec83b7 0x19bc34c85cf0d69) (w 0x23ae5fc84fa91d3 0xd641c6833d1231 0x1d344d4490986a6 0xb44326490f9246))))) (q (q (q (q (w 0x245653c87e48c9b 0xe42448c8910429 0xf3219ec2c7067a 0x6321e8c3d119be) (w 0x1a2a0c6c70d0e5a 0xa0c31a4917928e 0xc3c4cd42838c7a 0x17a62f48214923f)) (q (w 0x7fc42f885b1a75 0x248e661888e90b7 0xb3a498c6791115 0x2e5a167c3f70bce) (w 0x7d21b4cb6f06d2 0x273c0ff448b8916 0xac45ec888503da 0x19b405e845d1116))) (q (q (w 0x179e2d9825d112a 0x19b407d876d0d15 0x105435d85b3064e 0x7444bd88930aba) (w 0x22541b4834b042a 0x10242f3493784ba 0x105435d8b9716de 0xda41a5821503a2)) (q (w 0x27e2204c25d112a 0x1a2c40a8a3d188e 0x24dc20485f90b56 0x2e5c5b7866d01f6) (w 0x1aec1b4834b042a 0x224c2ae8511082a 0x102612e889512f6 0x117423f83ad1341)))) (q (q (q (w 0x17e21d6c46b017a 0x2dbc5cb81ff1422 0x6a41c184da8bcf 0x101c25a84d5032e) (w 0x11ac1d680f90bce 0x25ec44985110812 0x2e5c5b780af1102 0x22541b4834b042a)) (q (w 0x65e20a86bb04ba 0x15a433680fb0ea1 0x221469d885f06d3 0x65c49143839116) (w 0xe320cbc4150d76 0xb3402343ad90e2 0xbfc17c404786e6 0x11f43458813139a))) (q (q (w 0x65c02388930aba 0x17fc1b9866b1262 0x1e7a023c88f1496 0x33ec38886ef18fe) (w 0x21e430182ad0502 0x29f465186350c7a 0x10b442088830b8a 0x21c41a74409832e)) (q (w 0x18f443685e78126 0x62a388c42d0416 0x213c3968c8719f6 0x62e216870d1782) (w 0x1c442e185b50bce 0x21044418bff0812 0x20743e38795139a 0x20cc5a7881b0f42)))))) (q (q (q (q (q (w 0x19ac23c868b1026 0x2bc440888f0ac6 0x24c40238899032e 0xb3443881668813) (w 0x131414387088b6b 0x5f439282d7129a 0xe341c98215064e 0x2d3c42088831662)) (q (w 0x5041e945c3832e 0x1bac4278701073e 0x1b34306860b178e 0x170c1a986a30d9e) (w 0x82c42088830a0e 0x5060cb8b4f0d4a 0x8944f986c503d1 0x10742be8ab51a5e))) (q (q (w 0x16d4049814103fe 0x224c166895510f2 0x28f43ca87c70812 0x205440e87671066) (w 0x11e42b1868b1026 0x65c447866b1262 0x220402388990d4a 0x5845774141815e)) (q (w 0x204c1a9833082c3 0x19ac498868b1b1a 0x223c204c47d0aba 0x220444c86a5032e) (w 0x22140b08893015e 0x8aa0b0c0470282 0x1740b081ff0b06 0x1760a088850596)))) (q (q (q (w 0x102444982cd02cd 0x1a9402e887112d6 0x65c44780471132 0x2ad2023c0af1102) (w 0x35b202ecac11572 0x5062a884c70d4a 0xe4c043808b0355 0x292c1b9859d1432)) (q (w 0x222c23e81411132 0x174449871f14fa 0x65c10b83ab0b1e 0x19b405788811262) (w 0x604251884e80bb 0x13843f6850d0b96 0x85431a8c870ef6 0x235c2ff84c110f2))) (q (q (w 0x220c52583c114fa 0x5860cb842d1082 0x22040b083831131 0x27d42b48479015e) (w 0x206c3d0881d0f8e 0x17444289311186 0x5860cb80470cda 0x2ac0b0875b1125)) (q (w 0x11e5cb804700ba 0x26fa02ec5c516f9 0x165c59740ab8556 0x224c0cb868f0f96) (w 0x58602388951392 0x22540b084ed1131 0x121c2cd4161808e 0x1a4434781610a22))))) (q (q (q (q (w 0x22620b3c047112a 0x65c4458cbb026e 0x223c2c588851126 0x11c44a868f02ce) (w 0x6ae3a6846282cf 0x6aa10bc4270da5 0x1a941c1c67305ae 0x1adc1dd84c71102)) (q (w 0x1644442846b1116 0x2264566888f0a0e 0x1a443478137127a 0x11c44a8167032e) (w 0x59e29d82f8826f 0xfaa1e0c3731496 0xff40c543eb8696 0x28f43e3865f0552))) (q (q (w 0x200c3b388330e96 0x1743fc88050ff6 0xfac10a82ab065e 0x1a9462086030c12) (w 0x1adc55d84c71102 0x1ee453e88791116 0x11ac43d88411106 0xe245c8888f0a8e)) (q (w 0x15fc442842d02c2 0x1a4434783c11132 0x225409b802f1126 0x1b1209bc197008e) (w 0x17dc1a582c70822 0x62e523821482c3 0x306a032cd6100c9 0x154448b42c78d42)))) (q (q (q (w 0x23da1a5c6750c0a 0xc143834389800e 0x11bc23e830d0783 0x9ce13982148813) (w 0x116229dc46f11ed 0x1166111822500be 0x7560e281d51769 0x23da278c4f1155d)) (q (w 0x8fc10a457f8502 0x27c64b8612847f 0x18d43d7884f0fde 0x16461858892813f) (w 0x1c427784050891 0x1a241818a36880b 0xd540b286ea8b2f 0x2ec3d884668b37))) (q (q (w 0x2ee1708117017e 0x1a9416b867315d1 0x32cc4c185070776 0x24fc23a87170f96) (w 0x265c449896d14ee 0x23fc00384ed1abe 0x9f412e40bf8b2e 0x265445784ed132e)) (q (w 0x1c05789c11126 0x1a2405f891912da 0x2a8a05fca2319fe 0x1c01e42e196a6) (w 0x11d605f8a2088cf 0x264c23a846711fd 0xd9c4c74467817e 0xd261a4821488eb))))))) (q (q (q (w 0x852162c2c50429 0x78c10a42c38586 0x75e0eb821483c7 0x852137c26f0429) (w 0x177410a44ed8bde 0xd4612a83508b2f 0x85213dc27b0429 0x9540f4427584ea)) (q (w 0x79e12a81e683d3 0x8522cec5f70429 0x1dc10a45b58bea 0x9e613c821480ef) (w 0x93213bc2770429 0x954169424d84aa 0x1ee12a807a85a7 0x8520f2c25503c9))) (w 0x1d410a42bf857e 0x170e12a85f880eb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,20937592543552548705730212672303054852),(2,103366375317664),(3,12282306713),(4,1327236),(5,100616455315609),(6,136351723749416),(7,2804112281281264459785),(11,2576175538829464432596203228962822),(13,802278237025131771430510755890),(14,2353017036080757964170407656497157),(15,139646433468477),(16,9187509983536232071320),(17,1026932878649893001),(18,846776793020416028),(20,125357748953229),(22,8560081978854747611269),(23,16712081510),(24,38387674926352966432956457),(25,10256632915856673923090),(27,13208400238713586335751),(28,7748752016770491319457928920629279),(29,3501389870579092293152167917558535875079487492),(30,131951596871792),(31,131953610137712),(35,1139511321240215576),(36,812120101421584147896101838865),(37,16711630906),(38,9740061028098951421956),(40,62870636635070970534658181),(46,111225344837136434384445481),(48,16980467885),(49,900803498022609028),(50,71335072866863924787675273),(55,136904768561248),(56,999917878492004448),(58,86321126219820),(59,112710479093804),(61,918813498284212269),(63,427415755685924351888863206407067406483460),(64,136903761928288),(65,1823983139865886726),(68,11879653534),(70,172883715313537646902699256969453604585517),(71,1139547057784029212),(72,11678236816),(74,14130669884555758592073),(76,136902687924320),(77,1059714456840302059865380298788),(78,102816619503718),(79,151402891160966929630037004290102297480351001773850285187143024646),(80,12986944728738600517649),(81,61146779990770796269376243384201756678),(82,1062181872851422762905601449992),(83,139104395534438),(84,65289373713508319360090244),(85,111225344864159682825396265),(87,139100771770537),(90,10256632915856673923093),(92,102261359853597),(93,2393542236974530723470984396062739),(95,136905305170032),(98,114857250531363011189645341),(102,163418362088262686699541282820),(107,11476967556),(112,103367511432038939214929939),(114,10846969271807239315490),(116,10604445847),(117,12215107735),(119,69826572460057),(124,4169428086949274820628),(125,119),(127,100616656593016),(128,11363716799399867949076),(129,14020097521899197571117),(130,7969754632302258954336),(132,4381495701185263034733794614706308),(143,106390158108042179981795401),(145,103366643785891),(147,11585001168741595570202),(154,7139687984254186017595323293343765),(155,139100503080984),(159,170161456581016519663373506318195396927538),(160,21103948896836493624015888573813940283),(162,11363865454475817140269),(164,534852967607932865474177671264),(165,2150123604822501389363800002658310),(169,113643491687329514818117705),(172,14093884496544901898271),(174,14966464609),(175,945881095376874730880709836831),(176,9335137997463848698029),(178,19608080549462806970989249523213377558),(179,1076488416798367846),(183,104466155389079),(191,703177749821822150881258446868),(196,9187559537975674339431),(197,125907236061228),(198,29015916919841163460083718),(199,1085497267938001065),(202,17114579131),(203,139098422247448),(204,314473344264638479902100349001),(206,88521223381088),(208,10805813344),(210,88520954880096),(211,10805780576),(212,10805715040),(213,2474746160557239895515883312300082),(215,1072085694880660881898079551523),(221,15237474508084322050083),(222,14647012054643261980678),(223,107598678076773038303813667),(225,257522661737771761182796259363),(229,14020088508101597700156),(234,2150185501823986034032126508285958),(235,92919806844972),(236,9150125554094718763048),(237,125905155678252),(238,84122707066976),(239,125905424130092),(241,125905155432492),(242,756695457980252205),(243,125355601207341),(244,1026911435622481965),(245,103366643867802),(250,905328540744228966),(252,92919941062758),(254,96218610196582),(255,100616656707686),(257,100616522457190),(258,100617059360870),(259,783718705347731559),(260,574459190847246546381508247655),(262,7727890246089855207347660639248421),(266,1409068),(267,19275915559573570128121376235560943661),(268,594277717746955584295387955296),(271,314474553190503135473606025261),(276,7416352317238737576038),(283,8032057055225158664964296860106758),(285,2150123606636259107719760406921220),(287,102816082649132),(289,936841641494454412),(290,1058441031329284259),(292,12819325072),(294,837765199679471661),(295,131403183644839),(296,106389641527147773028442129),(297,1860056472877809723),(301,1148554810351870112),(302,2039904),(306,1085470876571607136),(307,14094172729670302965847),(308,881448370989410184924271812644),(309,139100973129882),(310,16174686366),(311,130304812818476),(313,6936768498718703976492),(314,8707709976289287110700),(315,8707655929794820931628),(316,8707709976289286914092),(317,8707709976288884260908),(318,4686035998007800078361),(320,285879954698489965113258796356429416505147352338898950),(321,13577312604388730732591),(322,111225344855152483302187025),(323,945881095376874730880709836847),(324,12986944727089064575008),(325,995414827412619360),(326,14093884496544902397999),(327,130870278536229392593797158),(328,103366643630224),(330,8560127014301399793766),(331,105014837387408),(332,131957435752551),(333,1139531665762648205),(336,315814937471694683462694910787959357423696),(340,742796666782169733297973993489),(343,995403830282887304),(344,14564270176),(345,16174768285),(346,2535588435190407518493646237499412),(349,104465417224288),(351,11879653420),(352,2535603294400404433199147340464188),(353,132503030800428),(354,11879456812),(355,14093884494345543704638),(356,8892235962171398496401),(359,1085498367449604198),(361,8855234388183416438829),(368,940906973818353210165310226477),(369,16644374553),(370,2587155967768122846926396709174963056216301648),(375,2474741204868184493689532695633970),(382,74960780085759623610294369),(383,886420382720331309042683936869),(387,106390158035981836896362576),(388,812122821726079750340384202820),(396,12214853751),(408,124828601462210120983126117),(414,1085471976351703200),(417,1139513522344272025),(418,139104395681965),(419,74962256325244458479452262),(420,12684861484),(421,314473646680619381538012512344),(423,108205871442508969830916197),(424,1135011022429716525),(426,14610105065593773359110),(431,14462819345579271913478),(436,453124442237842974315735867465),(444,102816619552937),(449,2474746156023768071961023907151931),(452,92919000907830),(459,3911160153072286081028),(465,1459208065542299652),(466,109961364316232),(467,38388006922709197218455597),(468,16175112393),(470,103366375374992),(472,812122821726034709945124069384),(473,8892393618947567968358),(475,9150666052577034305639),(478,179226167279687),(479,3763460089245669244944),(480,84120760401960),(481,1116958684795838537),(482,14020088509751938736173),(484,4686035998007800348701),(485,63477776672428870512534530815850905687),(487,12550774937),(488,6653432566578965880628686281580614),(490,130855911088294),(491,6752301052481432911933),(496,15938450802129624555590),(498,1139543209426624665),(499,16711884896),(500,1824016129241743426),(501,2072749),(503,14020088508100255383581),(504,1917132),(506,3542139693309100163076),(507,132506789388390),(508,99135939067030405934293062),(509,1085488469965480032),(510,7221280614359363798183568682098724),(511,2329661120939609317623325224870723262881422703981092110380),(512,126941195970631135958433804),(514,72543740504133958936690784),(516,8120967257),(517,38388006895683750492110877),(518,1085497268340342886),(520,4888645092908910103338716476342445),(521,16980222140),(522,16980353120),(523,14563876960),(524,14832345184),(525,114912724066400),(526,1139543212647850086),(527,1121524407165583400),(528,37783101295542764218720297),(529,4706036548646205145038142409859169),(538,56826890396706565481745107193631588368),(539,139103053652064),(540,7010587003509804302432),(541,132505178579040),(542,132505178546272),(543,114912455172192),(545,132505178087520),(546,1080978823225868385),(547,941364485729419361),(548,1080978823225868432),(549,20273120547286420639640087409239408678),(555,38388006967746293205008422),(556,5030631861839736980818286116806759),(559,106390084249003342296588320),(560,54503702640835042062978554688285376516),(563,16107511920),(570,846779546565148775),(571,16980476091),(574,83571004678233),(575,109961364316249),(576,14832738400),(577,140202699120736),(578,122610378874976),(581,9372031467468386394281),(582,8892308039558390743136),(583,119310501748832),(584,136901479964774),(585,95668317380752),(586,14093884494345342296155),(587,106390084249003342497554457),(588,68623788893962735405804080137983565874),(590,15237560095721850101786),(594,38387859407304502142492745),(599,121510599204960),(600,121510061940832),(601,905307647674220640),(602,990910679237263456),(606,100616119722086),(607,1135028615823720545),(610,14499631789826468495405),(616,70125113921495876399997030),(617,12913288357382577635358),(618,999920078052524128),(619,17047478369),(620,14966571105),(621,17047478430),(622,120959769190533),(623,7727912532637671866965966688362585),(626,1022576860345975359570379997271),(628,10201538646),(630,132507057627180),(631,999920078052130912),(632,139100771655833),(633,999920077515260000),(634,8191345279406278180960),(635,1085493417432424617),(636,1720444882952609847),(637,1720444884026351671),(638,1085478022457639065),(639,108203546837467422681276486),(640,103367843486943064869093398),(641,13245226167368030019657),(642,4686036001857030864941),(646,15495773987504701005869),(649,8560190070743765426328),(652,13134568226422339960868),(655,124826276857169123924820030),(659,17114710203),(660,1148550411500191846),(663,131403519107230),(669,819721659145199670),(670,130857454583910),(671,130857454321766),(672,127556637737062),(673,1031433177661751398),(674,130855172620390),(684,900812292571865191),(690,103366643867818),(693,9150341748867803717656),(695,1026930674324283433),(696,1144045712696524903),(697,136904835899494),(698,128108474212454),(699,128108473950310),(700,1139547060871864440),(701,132506789159014),(702,132506788896870),(703,2341928588890643076951771811098432582899732447696594903046),(704,136904835407974),(705,128106594902118),(706,107599010140684363212816420),(710,1391682111631278139),(712,131951596797993),(713,84122572750944),(715,132507057872940),(716,140203907735654),(717,36173481399950742170327273072377849018314704158726),(718,139104127393836),(721,102816149774432),(722,1031434826929086567),(724,309519165813086324480763338793),(727,16040960204),(730,130307497500716),(731,309519165997589799513509896196),(735,76775645027645354099114086),(737,8855504637150434525229),(746,140200350539932),(747,1032479775680835256241600561188),(753,905323590928466056),(756,132507057823788),(758,129757741654118),(761,1139536612960870563),(765,9298240007368016109740),(775,13503521126143666995246),(776,13134568226422339960877),(777,13503584176538450182190),(778,132507192090726),(780,100067035111527),(781,132507191599206),(783,140203773485158),(785,140203772993638),(786,125907571605606),(787,1144046262788374702),(788,1071984266945257574),(790,3969826682704340257978078249500699758106001489),(792,37726371512884956802973384372658518878577282498566),(793,104465417052256),(799,136347495350312),(806,8892402629997261095057),(810,519972560624373217060128007931353023217730),(811,37178933551661625973080100),(813,309520072654889869058316320794),(814,139104396091436),(815,945881095376780154737839562781),(817,16711753830),(819,2474746160557239697332207651946531),(829,1031424931794329702),(834,756674562896945192),(838,136350717116471),(841,50779570405772536815624232),(842,139104060285024),(843,1116976276981882953),(845,16644489368),(849,14093884494344469831742),(856,314467903286725916983684456495),(857,1711436585126035516),(859,139100771770520),(866,139104395952301),(868,14020088509751603191853),(872,69956870547575367779617375823159656468),(880,2576165636820861038084578152734793),(881,22972247214591635689095172),(882,14499438098204019703812),(883,16644374680),(884,14647012050793696116740),(885,1783450743219552262),(886,15089733908562725355524),(887,1841997538375368710),(888,14056963984600561680472),(889,990906280720932960),(890,136349643374632),(891,107598862566733972559659053),(892,1751925545827958790),(893,3547421),(894,111225344855152483302219793),(896,3252489),(897,972870438513442961),(898,100615582302248),(900,1765436344710070278),(901,109963377180697),(903,1116981778298609784),(905,124825206662251983023669283),(906,128452353245149422426816524),(908,107598678076772488548261924),(909,3252503),(910,124826203092717423957598263),(912,3318043),(915,7416415362684980199526),(916,15827855906080555753498),(917,13903864545800483934175238),(919,15938536370522813063194),(920,109963377582152),(921,900804042945904680),(922,15532708014096953131058),(923,16980082784),(925,109959283539992),(926,107602810205998942274478116),(927,3547433),(929,8892402610752518905958),(930,3416365),(932,2535603292888877971567018068181004),(933,3547437),(935,15237474527328661594185),(937,100615582777446),(938,1022608594833284245516976848983),(940,8783315835436771034692483616636948),(944,3547445),(945,3383607),(946,3547447),(947,3383611),(948,3416379),(950,933441852454910701331879854100),(952,3547451),(954,596759038729728515754388160609),(955,19042721724462630468452358),(958,8892393603552794452064),(959,7140254967139149950700523096711237),(960,3252549),(963,1693419987123494985),(964,103367511445549738097106975),(968,3449161),(969,3501389877225516240667385718849260093448437764),(970,3514697),(971,2292174757820739162940198795452420),(972,132507191836774),(973,1783483732595408962),(974,92919202521116),(976,3481969),(977,3514711),(978,8412476491718071902236),(979,3383639),(981,19608405090301502389232587571900710934),(982,16980090924),(983,1769972933713297474),(985,136904567357542),(986,136351657033848),(987,972891882479943776),(990,109962035494984),(995,3514721),(996,92369849450536),(997,16711491686),(999,136904768274534),(1000,3449189),(1001,3121509),(1004,3023207),(1005,12685107244),(1006,3449191),(1007,16980517069),(1009,16174686252),(1010,1139543212245418086),(1011,911161652015335430038917554224),(1012,819750251279982646),(1013,89070643478552),(1014,111225344837137533896089645),(1016,122608298623135),(1017,14020097521899197399100),(1023,138549337817212),(1024,132503769112729),(1027,309521886412797387749083021362),(1028,1080961228892078239),(1029,136902688030745),(1030,13872514559910437724247),(1031,563009331008929812),(1032,777463219196379063835288641562),(1035,299617157098894249324888793136),(1036,102265856663610),(1040,104465886855320),(1041,6715335505642343530632),(1043,905316444572688532),(1044,7379454300749256532008),(1049,3383679),(1050,309054892253195811177102440716122681313377372537405444),(1057,138550680158332),(1059,1080978822957408400),(1060,309521886412797393247043813426),(1062,1085496715094859878),(1063,262470491963644309505084358662),(1064,616565474636986238624790151212),(1066,109962437656601),(1067,519972560441794387891505622361117085007878),(1068,7951650389209365051915210374381574),(1069,125906363687014),(1070,139100503146540),(1072,262473817026188621641226010630),(1073,1148520721598988440),(1074,1062975419295244332),(1075,1085496716101468262),(1076,842268249416818790),(1078,14811038588914364519153670),(1080,12819292304),(1081,1144053406190903422),(1082,115458909599135261342228513),(1083,16980074592),(1086,11585127268431583174698),(1091,30529029805961730265759748),(1092,842273747243368601),(1094,484581366410975943123347069784183116185604),(1096,1085493417767387180),(1105,262470491963644302907209203716),(1106,11879686302),(1108,163421989087109479419942584324),(1110,12282282128),(1115,8560262142083443753063),(1120,16980418656),(1121,113643491687329515422097481),(1123,12214804505),(1125,94019519832167),(1130,4888650044063829468212016043581537),(1132,2576175539736601690325920241786921),(1133,1463728159052103746),(1134,2576168112700939608848427089903666),(1135,972877586412806289),(1136,8744810659159710703764),(1137,21103948896836493291947468701408149563),(1138,104465886896230),(1139,9335169519912192245862),(1140,114852638899389978756218925),(1141,2576168112700939595334876609830962),(1145,905324140684189798),(1146,132503769112736),(1148,65289410674554309681774694),(1150,139103590490214),(1155,7416352313939464470624),(1156,6494033106508339208247),(1157,65289373781070560779034777),(1158,15369347237),(1159,20273120547284909334665504747204001817),(1160,9371918881323912249440),(1162,1139543212581232742),(1163,2576168113607707774050341183275096),(1164,12483231802),(1165,1139547061341757560),(1167,139654620758041),(1168,14610325770566240092206),(1170,1148550411768488096),(1171,2535603288959610947528625515470884),(1172,9150440845103311290470),(1177,12282339485),(1178,103366375350432),(1189,11678261344),(1191,8117540257923316506720),(1192,8892154895179149541478),(1193,8892402629993301352550),(1194,139100503220381),(1195,130857454600294),(1196,10604470301),(1197,2150123604822501335320604474130436),(1199,139099495530524),(1200,104464947347614),(1201,14966546529),(1202,11678261401),(1203,578498801301793609075912408209317337104388),(1205,104465886945382),(1210,16980476000),(1211,16643973223),(1212,16980517084),(1213,16980516960),(1214,132503030735001),(1215,72845750530552538885849184),(1216,1148518520562253926),(1223,7010609527556194762855),(1224,1117002665797935145),(1231,72542928577138602074185756),(1233,1071984266005733478),(1234,106389641527145573267013661),(1235,108203030288100962167349295),(1237,20771662187728113116753906963248128060),(1238,8892393618947433750630),(1241,1697925786243924028),(1242,14020088509751603200059),(1243,3449141),(1244,855787294904623264),(1246,1085471976418779296),(1248,102816619503773),(1249,3481957),(1251,103366643810457),(1252,16712081577),(1253,8892393618945487437969),(1254,3383655),(1256,1139547061073256568),(1257,2039961),(1258,3416445),(1259,8892362082203693588649),(1260,4612172457768638513172),(1262,104465886863513),(1263,855787295844180131),(1264,38387453524891685003911241),(1266,1085471975143628953),(1267,15237560108917600305202),(1268,7416352313939464454240),(1269,1085488469965537376),(1272,1085482421980717152),(1273,945856314463810666059197759590),(1274,3449209),(1278,2576175541247943418765349703090221),(1279,14020097521899532943420),(1280,16712007833),(1281,99139296414992465398530115),(1282,14093884498194169970750),(1283,1080995318114664551),(1284,125907571646627),(1285,500914421643819640010762882085025894088710),(1289,3137889),(1290,2576168112700718175857000131002448),(1291,1085498367650955433),(1293,1085498367919587497),(1295,594277717746996138682736648340),(1298,129757943210185),(1299,136904768561305),(1300,127558718398628),(1301,125907571646628),(1303,2353039321115683229208564346290188),(1304,136350314561656),(1305,13134550210374361751557),(1306,85838345315523856779345932),(1308,136902687924377),(1309,70126110045674207448203396),(1310,3416421),(1311,905319193217540233),(1312,102815948365981),(1317,17114710199),(1320,16712007881),(1323,17114259606),(1324,14020088509750529458235),(1325,14020097521898190503981),(1326,208915598770235),(1327,1711437685778554909),(1328,855787295105851545),(1329,623996742056111843916250382356),(1330,16979435613),(1332,1117018613012013176),(1335,100066833408040),(1337,139102986404013),(1338,12550856854),(1339,16711753897),(1340,15705350341),(1342,2072733),(1343,14020097521899197440029),(1344,1031445275444060308),(1346,14093884496543493054526),(1348,13134644787066249486381),(1354,8560149534498828394632),(1355,106389641527148872540069905),(1356,779215655409049736),(1357,1117018059966849061),(1358,94905362591999278646181930),(1359,139104396091596),(1361,14020097521899197530172),(1362,12215083159),(1364,13134644792563942072361),(1365,1044945627757355141),(1366,12550856870),(1371,208915598639163),(1372,1085496718383685828),(1374,15237690705058577702985),(1375,139649252048921),(1377,127558718136453),(1379,13909408048608418037820),(1380,309521886523486867637536489532),(1381,104464947290257),(1382,16712081637),(1383,125907571646617),(1388,125907840114851),(1394,139104060407981),(1395,7969813187894178947217),(1397,94906986175694842307764274),(1398,106389641527147772021833753),(1399,1085478023397187686),(1401,2454463750953957205017653802631204),(1402,8560226109437798195336),(1403,742798178566701107933872422941),(1404,16711753881),(1405,14966800539),(1406,11812470847),(1407,6369149558818104308601549350199346),(1408,13208440776058035019846),(1411,14020088513050473963580),(1412,9335119966570180608040),(1413,13208332683068834390054),(1416,2535588436701712380475322606780464),(1417,2535603292889062655211325952065584),(1418,314474552747727231760134938660),(1419,309517654655852345188011106340),(1420,139648178307193),(1422,104465886994601),(1423,4686036011203013943341),(1425,1144051208039677992),(1426,14056991010046750736446),(1427,14020088509750864994333),(1429,309521885859327508242703425577),(1432,139100973015209),(1435,16644489257),(1436,13872496541113680330839),(1438,972865490711134341),(1439,103367511445551387431854150),(1440,100066833662006),(1442,7140254967139149959708272107266117),(1445,8560262142083443261509),(1446,132503903215776),(1447,14093884494344469569567),(1448,111225344855152483302449200),(1449,1080989263283986477),(1457,851283146124476444),(1458,12215189625),(1460,972877585339023496),(1463,12215058553),(1465,977366891315003420),(1468,1139547061072363564),(1472,102264782921786),(1476,129661648049189520411271190),(1477,103365905424529),(1478,13872496542763753201752),(1482,7010586999660775391376),(1483,11275534457),(1484,314474553374925539114781876260),(1487,9335137999664684048585),(1490,9150666049826107293801),(1495,13208440776058035019814),(1499,8560194570494699405465),(1501,94904624722236330264117290),(1504,2576128492272046993798200480104454),(1505,1080973869852729385),(1506,14093884496544566927422),(1511,1080989268317118505),(1512,14093884491596093177915),(1513,14093884482798926413883),(1514,4169459613248996638765),(1515,128656552149046),(1521,1603340847884836905),(1524,1117023015084687404),(1525,16980517101),(1526,111225861386506195044180016),(1527,107598678099292685909925924),(1528,14093884496544566927454),(1529,14094316844858177626215),(1531,1044961021390069924),(1533,128656552034344),(1534,4259615216634763967248433248561690547450937350),(1535,14093884494345543311407),(1536,15237560108917600051250),(1542,14094316844858177667134),(1546,136355146989688),(1547,14056950457307058716694),(1554,12752183335),(1555,107598678076774687773073476),(1556,14462751817976563679278),(1557,107598678072269438676475945),(1558,11363757354887198122004),(1560,2535603292889062637183731960750121),(1561,107599010086637867270250537),(1562,2535603292889062664220725840838716),(1563,14093884496544365551703),(1565,309521885896220999688657412137),(1566,2535603292889062664220725840674864),(1567,2576175539736601717350269737992240),(1571,1603343596663906349),(1573,104466155389086),(1574,20771540473460427820876360792882413597),(1581,886400735498763035597200875593),(1584,14020088508101597437981),(1585,15237474524030059487254),(1587,11621998270470528188466),(1588,4847753417934376430721919024029721),(1589,2040009),(1590,851280388755390492),(1591,15237542081323072151622),(1592,292183169190877665041144479814),(1593,2535593389368157999788778764943420),(1594,16712081609),(1597,11437661439066603184166),(1598,1031434827398979717),(1602,4685981958111746457645),(1603,106389641527148872540430368),(1604,2292152470063664610789291982897156),(1605,2576175539736601708340871392886832),(1608,14020376746176210174060),(1609,13134568226422339960873),(1610,2535603292888878138225496202870864),(1611,812122821726039217393512292360),(1612,279805582334304714428468559919),(1613,14130777986341454839868),(1614,309521886228262383120697229360),(1616,72544367770009054574084263),(1617,111225861386506744732852297),(1620,14020088509751939129404),(1621,13577312601638340780073),(1622,38387564200845929960104009),(1623,132506990715081),(1624,7708197100478817945883887130083364),(1625,16711983273),(1626,132506722279588),(1627,8892362086603887812806),(1628,2150175607069896720337866078683142),(1629,4685981958111478079561),(1630,10805772439),(1634,37783433377474536360345636),(1637,14020088509750865256508),(1640,38388006967746293205008420),(1642,12752125985),(1643,14020088509751536091181),(1648,1080989268317249641),(1649,1139539913710534820),(1652,120960776175637),(1654,118779396900493377734230020),(1655,14647169694374115295238),(1656,125356540756068),(1657,108203214755541699262816303),(1658,972864940955304072),(1660,13909417057456940220476),(1661,106390158035981287140491293),(1664,314474553264303617621537292335),(1666,12215189529),(1667,16644489241),(1668,16712007879),(1670,13134644792563942072356),(1672,12987449133546267705432),(1674,13134644787066249257001),(1675,5756068766866727477272),(1676,314474553079809160784839671856),(1677,14093884482798926389303),(1678,761192459732680849),(1679,8560320671284265689221),(1681,871548175147294562115559874592),(1685,1067482317055295675),(1687,1044931881915957381),(1690,309519165960682791220285775897),(1691,12987512183940916576288),(1693,1638599),(1694,1085496718383685796),(1697,309521885785355860172880551948),(1698,14093884498192760496190),(1699,100065759010840),(1700,38387564223370526038818857),(1701,9298276037813899034733),(1703,93394131737694472273100836),(1705,972865490711093381),(1709,1117025214645706872),(1710,1117025214644813868),(1712,129757741424773),(1715,4685981958111746195501),(1716,8449581673792694198408),(1719,136345952133193),(1720,16913465461),(1721,7379454300748182659112),(1722,479138676269290048259153030805254326976518),(1723,136905037226185),(1724,163418362088262686699541340166),(1725,72542928694232192385818678),(1726,1630311),(1727,1139531665762648237),(1728,139104395821244),(1730,38388006967746293205008432),(1731,13208400242012188368963),(1732,1116985073611890761),(1733,89466672332403930195853320),(1734,314473646680619381538012463166),(1737,1139547061341356152),(1738,7969736621752241520773),(1740,13134604257418583777347),(1741,16980517052),(1742,9335119975916029444136),(1744,1031445275443667077),(1745,74961850415803443956621432),(1747,103367511427536988922372166),(1751,13208620927740382339173),(1752,900812292034994279),(1753,108203214796076295335501894),(1754,8892402627796157202577),(1757,14020097521898996146236),(1758,16980459708),(1760,94905362591999278646140963),(1764,139103792046285),(1765,140200283398310),(1767,12483739699),(1772,309519165702428374188352053273),(1773,102262970998904),(1774,16913301621),(1775,8892375604549595537584),(1776,104465886912675),(1777,14056905430107817541668),(1779,20771662187728113116767417761861697565),(1781,107599010176718108034105380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2435190 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8522eec2550bf9 0x9c410a45e18bc2 0x91e123821484e3 0x85203ec25500f9) (w 0x8f410a42b7856e 0x9061208214847b 0x28ea039c0730429 0x2a6410a45e784aa)) (q (w 0x17d657282148bdf 0x8522fbc8890429 0x229410a45f98d8a 0x1b164dc82148bfb) (w 0x852367c90d0429 0x2cc410a46d3926a 0x1c3656c82148e0f 0x852388c9df0429))) (q (q (w 0xb2410a47179482 0x1c7e5fb82148593 0x8522f9c5f30429 0x95412747258fd2) (w 0x13de27b8214849f 0x852396c9d70429 0x29cc10a4245848a 0x17ee12a85fa8e9b)) (q (w 0x8523a8c9530429 0x18410a43438686 0x1d6e434821480c3 0x852091c1230429) (w 0x95440443cf879e 0xd161a282148ef7 0x8523cfc9330429 0x358410a47b990e6)))) (q (q (q (w 0x168e2d182148fd3 0x8523f7cd7f0429 0x9540a444118822 0x95612a82948293) (w 0x852016c02d0429 0xcf410a42959212 0xfae1f58214867b 0x8520b0c1610429)) (q (w 0x345c44b406580ca 0x20262c48d3c842b 0x3242fc4671199 0x2112434c30f1392) (w 0x21ce420884b000e 0xc2c444c9d31131 0x295c65e825a914b 0x1a3c4b2892484b7))) (q (q (w 0x2336525825b0c3a 0x232246bc9d310f5 0xc0c46b49099392 0x235c46688b891af) (w 0x82411548cd9392 0x8ae18088cc8413 0x21fa466c30b1199 0x274c466822b04b6)) (q (w 0x90612085b08457 0x316a12dc43b0f6d 0x4dc43f47b78ab6 0xe3c4be89c6919b) (w 0x271c168824891af 0x272455f48d791ae 0x8ae4e9822b1132 0xc2c44b81371a8d))))) (q (q (q (q (w 0x272443d490d93a6 0x2342491c90d13a6 0xe0a492c90d1392 0x131c352867d0a0e) (w 0x1adc48c84710776 0x1a2445f83031172 0x2724462802f13a6 0x2434491892518ea)) (q (w 0x2b3446443838456 0x2436185888e8d6f 0x272435b89d3159a 0xe0e34883e70706) (w 0x274c44289c910a9 0x272468243e798ea 0xc2c56689088d6f 0xe9c3cf86b690ab))) (q (q (w 0xe0c11588550a0e 0x23121d3c02f07ce 0xe0c4e4889b04fa 0xc2c1d3825d0456) (w 0xe9e263874e84fb 0x223a14ac7e30529 0xa5419d8b2b159a 0x12c1598879042a)) (q (w 0x1a2404a8d451a36 0x21ec26386990d56 0xe0c12e83e71392 0x8ac4e9827d1116) (w 0x20944198874842b 0x1e7c43c8a7f0816 0x19bc28385050fc6 0x85443f8acd111e)))) (q (q (q (w 0x21ec34c802f0ab6 0x8ac26383831392 0x9f4445825d08da 0x92017c3e713a6) (w 0xb546e7821596c6 0x162428982ba8457 0x185453c427d859a 0x10ec6ef42958a46)) (q (w 0xe0e017891e8567 0x17da0c5c1db0315 0x157c45f43e7897a 0x148e28b82690877) (w 0x170458387d304d1 0x160415046b78cde 0x10b465d84c71a76 0x229c34c85c10abe))) (q (q (w 0x29dc45088ab01f6 0xa86659802f115e 0x21e42838c69114d 0x274c3e585270982) (w 0x227c15088b5032a 0xbc457855f0f4a 0x29dc4508cb31156 0x149c14c8862832b)) (q (w 0x1f6465142a1805e 0xd9c15088b5069e 0x65444e80ff0922 0x227c45586890b82) (w 0x32cc01788af0f4a 0x267a07fca771142 0x175445a4195805e 0x22cc1a087cb032a)))))) (q (q (q (q (q (w 0x1e9444f8a7701fe 0x974659802f115e 0x342422785be81ff 0x226c1858878832b) (w 0x2dcc34840ff81fe 0xc207fc0ff0d12 0xbc0ca42a18cde 0xe320cac7b30ae6)) (q (w 0x21744b2836f056e 0x1e7444d42b78f5a 0x3fe07f88b1061a 0xaea1a7c1a70bed) (w 0x17fc30d86cd06a6 0x2ffa227c6750d32 0x11e41e945278cea 0x1bc436443d3885a))) (q (q (w 0x19dc33485cf0a96 0x17562b181528b7f 0x1cda18fc7db063d 0xccc4da46c98f5a) (w 0xcce1998a588d9b 0x1fba3cec56d16a1 0x68407f4437886e 0xaac0e38af68343)) (q (w 0x1e96214863a8f3f 0xc223d9c8a51335 0xc343d947d988da 0xaac2e4879c8f67) (w 0x13ac0ad872a8f3b 0x8f40db4855992a 0x106407f41b78402 0x234c0038904847b)))) (q (q (q (w 0x266c20ccb190f66 0x247243ac25d10c7 0x32cc4314879815e 0x234a44dc7b311a6) (w 0x227648287b312aa 0x21e23dcc7ad0f71 0x1f2c017885f01f2 0x1ecc20c800d11a6)) (q (w 0x1ee444d8989120a 0x106644e80ff018e 0x241420c80071131 0x3fa20cc7b311a6) (w 0x318448e87b99382 0xe0c42f8671078a 0x241446980071132 0x10644ce88750f66))) (q (q (w 0x26246bb885090f3 0x1a7c52e8b070b66 0x217c00f89c1123a 0x234c00388990706) (w 0x10644ce87b3120a 0x2c8a428c87910c6 0x3fa43cc8630f66 0x27543e18851092e)) (q (w 0x10644ce878f0f22 0x21e44a2842d08f6 0x1c44c838310be 0x21d43d9890511a6) (w 0x37642e385b6892f 0x305c42845b79a6a 0x11407885b701fe 0xeec63983b10612))))) (q (q (q (q (w 0x7c33880fb12e6 0x10b423d8419133a 0xe0c42f8879128a 0x241446980071132) (w 0x124424b88750f66 0x218c48287b311a6 0x11653e80fe803f 0x1c5c07f4309866a)) (q (w 0x106614e82268707 0x3fa24bc305003d 0x34407f45b78692 0x127c255845d01a3) (w 0x266c18188888e2f 0x213a00fc01f092e 0x58c0514497884e 0xafc3d683948f1f))) (q (q (w 0xc8e55283228f67 0xa02428ccbb12e1 0x1d7441987c70f42 0x250a431c7570ebe) (w 0x1a4c45f485190a2 0x95c26586308d27 0x6760ce80fe84af 0x4021f4c3e90e81)) (q (w 0x1c48146318ec2 0xa34490474191a2 0x21e623788e290eb 0x62a444c26d0c65) (w 0x15a4378418b8756 0xc82378c669078a 0xbc42f48998492 0x2c1a44ec8cf1137)))) (q (q (q (w 0x227e4ea885f0672 0x246a15cc2b90715 0xa8c66a48a1805e 0x2044118814a914b) (w 0x16f428b414b862a 0x21a468348a78a12 0x22ae0d3839490d3 0xb7c11981ef0ccd)) (q (w 0xbec10284928ccf 0x8d4451449385f2 0xc2c43448af8466 0x192a434c02f0dce) (w 0x4641f448b18c36 0x8e618a83170472 0x11fa1d7c3af10c9 0xc3439943e981da))) (q (q (w 0xfa439d4733860a 0x21966a987528e77 0xc1447d48b3897a 0x1936220864c916b) (w 0x1f8c53082c910e1 0xc1448142c98692 0x156c6d8893e8693 0x159c4c2455b8416)) (q (w 0x159e5e7802f1282 0x159c469c02f1ab5 0xa544ab48e3861a 0x151c017899111c6) (w 0x264a14ac30d0ace 0x6542b6c9410ada 0xc342b382950ab6 0xa563678624832b))))))) (q (q (q (q (q (q (w 0x156e0ca854714a1 0x2094695883304cd 0x12fc3568c15067e 0x1a64355849f081e) (w 0x18a412a42678b66 0x246c1f88615081a 0x1f7c1a083011202 0x156c2a38d930f5a)) (q (w 0x239c4c24255861a 0xc3412a89930ac2 0x365212ac55b032a 0x139c518870f02fa) (w 0x17fc31789010c52 0x20cc3e38c370602 0xcdc5518825105e 0x15ac24487170ce2))) (q (q (w 0x1a641058be90616 0x16cc31282551332 0xeac4b784c70bda 0x264c2b089850a8e) (w 0x7c2ad830d032a 0x15ae6ad85ec897f 0x82c314c2e31129 0x238e2ad86ad861a)) (q (w 0xc042ff87431201 0x1abc4128833186e 0x173c3378699066e 0x6541648b368d5f) (w 0x19343a942c98ab6 0xc042ff89010c9b 0x29fc4128833186e 0x1a642a382c901fe)))) (q (q (q (w 0x357400f896f11c6 0x65444889850cde 0xc3412a8999097e 0x200448042c98ab6) (w 0x156c47184bf0602 0x13740044743861a 0x1c9c1a8864d04ce 0xc042ff89010e86)) (q (w 0x1c3c4128833186e 0x15ac4c286af14b6 0x19c425f86990a8e 0x654471896f066e) (w 0x9544cc82c9003e 0x244212ac55b061a 0xac43a98085087e 0x2cdc12a81a7032a))) (q (q (w 0x156c10586290ab6 0x356c6574255861a 0xb266be83de84cf 0x15544c282671325) (w 0x6542ad82550a9e 0x110c3294195861a 0x44212ac871070a 0x3fa0d2c05b034a)) (q (w 0x123c0d2415582aa 0x28c402a8b68834b 0xf7e3ba864884cf 0x6fc389820f04bd) (w 0x724285823305be 0xb7e0638044841f 0x22d225fc30f111d 0xc144c2455b800e))))) (q (q (q (q (w 0xb34455462993a6 0x1c31488fa8c93 0x19364e989848c53 0x3ec34f82d71801) (w 0x5dc08746538ce2 0x1c4e30c82768d5f 0xea40ca89910a51 0x12240d18d528a53)) (q (w 0x79459b86e71302 0x2fa431281950416 0x15b44c985550bda 0x122437341e58a52) (w 0x2cda393c20b1502 0x2f440789191b96 0x26640dc85b30e4e 0x6c429f861f0bf6))) (q (q (w 0x6542a3862503ca 0x15542f68be913a2 0x656294856d1326 0x6c606580c31145) (w 0x24aa0f2c4b70fdd 0x224a294c92d005e 0x21aa2b6c895005e 0x24fa2fdc86f005e)) (q (w 0x16c2393c941005e 0xbc05f47438bbe 0x159e2b78566817f 0x10322b7c4671749) (w 0xbc6ae440d8bb6 0x144e00385128eeb 0x1cb23f7c02f1b25 0x1a1c070472d8586)))) (q (q (q (w 0x21ae166877c81c3 0x582405c80b1a0d 0x76c0db416187da 0x1bde2e286f6836f) (w 0x2aa245c3730915 0x158402e40ab8ac2 0x1f9e2af87e680bb 0x17523cfc3350f3d)) (q (w 0x15a41e945d58cd6 0x15a634187b687a7 0x27f204dc66f0135 0x19e437047b78cf2) (w 0x1db6339876c8dc3 0x2ea40bc669102d 0x19e443c40bb81b6 0x19e62aa88d881b7))) (q (q (w 0x379a13ec00704f9 0x19a416048798cd2 0x19a61748d068583 0xad2455c66b1355) (w 0xfb420842b58ce6 0x1046341849887db 0x5020eac1d103a9 0x19d448b41418cfa)) (q (w 0x66623981988933 0x4fa046c6a70119 0x19f446e413f8d3a 0x18b6317862c8d07) (w 0x166a01dc32f0075 0xcbc0a5459b8d0e 0xdf61be801e8297 0x7a317c6d7003d)))))) (q (q (q (q (q (w 0x185c00f45998b32 0x187630e801e8c2f 0x7a1b9c373003d 0x188c00f436d86da) (w 0xe061c0801e8c47 0x7a1bac375003d 0xdfc00f437786ee 0x1886310801e86ff)) (q (w 0x7a30fc61f003d 0x1b7c00f44838906 0x1a7636d801e8d0f 0x7a353c6dd003d) (w 0x1b1c26d401f8db2 0x189e363862689b7 0x135a2b8c6c70ae1 0x50c07f44d78d8e))) (q (q (w 0x48609080fe8287 0x3fa0a3c14701fd 0x1dc07f44b98972 0xd361a680fe80ef) (w 0x3fa19fc33f01fd 0x66c07f44bb8976 0x67e0cf80fe8337 0x3fa06ac0d501fd)) (q (w 0x1d407f40cf819e 0x5360a680fe80eb 0x3fa039c07301fd 0x54407f41918322) (w 0x3fe0a780fe82a3 0x1e2092c1290249 0x4a403e40798252 0x4a6094835080fb)))) (q (q (q (w 0x27a0a7c4711711 0x1874048409f8506 0x11c630b864e86a3 0x5ea363c61d0d39) (w 0x87a1bdc37b0242 0x33c088421f86b2 0x3c40a740cf80aa 0x53e26c801e81e3)) (q (w 0x1b5e2ff84c1003d 0x60e0c184c90f55 0x60a264c37d0d0d 0x1e3c5e240dd81ba) (w 0x20cc3d089a717e2 0x1814412882d139a 0x34411e845c8307 0x1b6e1be869c8db3))) (q (q (w 0x2236ec5ff0c0a 0x441e946df81aa 0x32bc1ef40118032 0x1dfc43043d387ee) (w 0x1e3e2bd8db48eff 0x309a3d5c4d912f5 0x1316384884f098a 0xd0446b88690ad9)) (q (w 0xe5245ac62b1232 0xca445a48d78336 0x23ea45ac2d505ce 0xb3446b48d9800e) (w 0x238e20e8dbc91bb 0x22e41878801008d 0x4ac6ba48e391c6 0x1aec117849f0636))))) (q (q (q (q (w 0x1f7c5fd85db081a 0x29c43986a512f6 0xb5c08082871802 0xd0405c830f0d4a) (w 0x28f43e388a711c6 0x20743b388330ec2 0xc14409881f102a 0x3ec2b185d503a2)) (q (w 0x25ec23c83090cda 0x156c44740a7808a 0x156e20e8915061e 0xfdc6e4861507bd) (w 0xf7e4bd89150bca 0x156e1ef855b1191 0x22142edc0070e61 0x156c05388bf061e))) (q (q (w 0x5841f840a7861a 0x29e053834500c2 0x2920b0c6e51851 0x96444684c50086) (w 0x46443085190ba2 0x229c1188117022a 0x270c43e88111b82 0x1d5c3af875d0ece)) (q (w 0x582021c3590d4a 0x370436a82350462 0x1a943b3883310fa 0x10bc27140a586b2) (w 0x204401d812b0262 0x192a01dc3590d4a 0x20dc36a85ff1142 0x2943df803b0ed2)))) (q (q (q (w 0x25ec31584c708da 0xc9c017886f125a 0xb344b783590d4a 0x30c06588cf0afa) (w 0x25ec02182e70602 0xbc437892d01f6 0x7441a683270ce6 0xd0448c82d70f5a)) (q (w 0x219c60a403b8fde 0x2a449482f50fbe 0x2960178d3b1166 0x1134054c8a10d75) (w 0xbd6102824c84b3 0x82c05e82590149 0x18ac0ec830b112a 0x26144a0803b1202))) (q (q (w 0xd16053802f07be 0x1c3c1018aff11c9 0x1d5c3b38259014a 0x79c44a834505ce) (w 0x24040ec820b0616 0x19cc4a0862b0076 0x26143d681d1064e 0xb5c35283df005e)) (q (w 0x29c3f783411232 0x10742bc80a88077 0xec2b388cf005e 0xee1ef802f014e) (w 0x12a4036839f0e29 0x6d429f40a58ba2 0x15ec1f88615081a 0xfc2053c03b096e)))))))) (q (q (q (q (q (q (q (w 0xd04053824d081a 0x29e25b8d9b0f5a 0x1ae405382bd1161 0x29e6cd803b0af6) (w 0x17ac3cc40a98d76 0x2a7c35d40a98152 0x15ec05380a9173e 0x1eac00f403b8076)) (q (w 0xec2cc869d06ee 0x2a601782e2814f 0x1b9a0dac3730d39 0xdcc35341d9805e) (w 0x110c2b8865083cf 0x966438836f070a 0x1d4a1a2c41700e1 0x234c34c89851656))) (q (q (w 0xb4432283450906 0x127c31988890fc6 0x69c4bd802f1332 0x136a1b7c801064e) (w 0xd141b7837306e2 0x24041b788710886 0x76418081a7005e 0xb021a2c02f119e)) (q (w 0x1c21b7c6750d32 0x21c41b8844309b6 0xd121c2c1a706e6 0x5cc03843df861a) (w 0x22240948645064a 0xe142cb85ad0c66 0x200411e841717f6 0xd140d383df16ca)))) (q (q (q (w 0x5ce207897b03b2 0x2e6444741d9800e 0x1764426830f112e 0x6e4132832704de) (w 0xbc006897b03b2 0x22da1a2c1730416 0xa2c1c9827d0962 0x162413282cd04b2)) (q (w 0xd142ee85210cf6 0x9bc166840f12f6 0x1a1a145c17304ca 0xe4c15d84850c3a) (w 0xb3414582bb86e6 0xb3421c428b82e6 0xf7e1878896868b 0x34112854706de))) (q (q (w 0x1036166820b005e 0x1ef43ff855706dd 0x5340948270883b 0x1072028c2cd00a2) (w 0xbc006840d03ee 0xaec193849f0416 0xd9c028848b059a 0x110c038846b12f6)) (q (w 0xa2c1a2838710e2 0x1460b9826503b2 0x5362be81ff0449 0x1420fbcb2513fd) (w 0xd141b8814d09b6 0x7640b982cd0576 0x26cc34540518516 0x9c6094823c83b3))))) (q (q (q (q (w 0x1a6a145c57d142d 0x7f40488175167a 0x268c1c980091a5e 0x19142588443095e) (w 0x15f4028802f0516 0x116c4bf41fd82e6 0xa2e247805f13d2 0xaee2ca843d142d)) (q (w 0x261447487d31511 0x9c21a2c9991282 0x18cc32884430492 0x165c4bd82cd0c92) (w 0x7dc1a4427182e6 0x2441ba867d068a 0x1c40a484c102f2 0x2420fbc353034e))) (q (q (w 0x7da1b8c37706ea 0x19243198327082e 0x5cc24f897b005e 0x9c4321864100a2) (w 0x176415d81fd0b2e 0xbc028869b02e6 0x2f5a028c40f07e2 0x1641b84173860a)) (q (w 0x7de14f85710412 0x1420b9c1731829 0x1a72028c40f0b5e 0x110c12141fd8702) (w 0x90e094807d0492 0x522138c49d0ca9 0x18cc09482490886 0xa7e00588888293)))) (q (q (q (w 0x18ba1bac30d11a1 0x144038864f09b6 0x1036003834880e3 0x103e4bd802f1332) (w 0xa636c802902a9 0x259220ec33f0715 0x1c1ef443989a2 0xc7611f831c88b7)) (q (w 0xe4a22dc45b0691 0x68c249448586e6 0x124e2cc869c8917 0x1a741c9862305a5) (w 0x274c4cc42d38926 0x12c61688392895f 0x2502262c00706e9 0x33842b789850abe))) (q (q (w 0x256c354881089a3 0x109c05245219146 0x156e1b88492814b 0x1a9a183c46f060d) (w 0xe4c2d6c0890906 0x69c02c83710b5f 0xdee073837a8bbb 0x286c32485b31921)) (q (w 0x9d401380788bcb 0xdfc18e402784f2 0x17ae12782f8863b 0xbea1c0c38105f1) (w 0xb2c1b8464186fa 0x19560cf80908c87 0x6440cf85fd0759 0x67c1ca43ad8da6)))))) (q (q (q (q (q (w 0xa4409080908cf7 0x12e403b81548523 0x188e311869c80ef 0x12d2317c62f09e5) (w 0x9b45c5407180e2 0x1ae64e9888e8d53 0xc3418288d91191 0x1b56187888f0da7)) (q (w 0xbdc26c821d0fe1 0x37c47d837303ce 0x138a06fc96901b2 0x79c2608c630f7e) (w 0x1a3c06f830311f6 0x23243e589691976 0x260c185842d08f6 0x24ea06fc185005e))) (q (q (w 0xd344ba80df18d6 0x261435d849f0d7a 0x37e4c289d3111e 0x37e06f84bf0da6) (w 0x6d210ec36d0d4d 0x11ee31c82f78bfe 0x2434464830d0c99 0xdb434e44bf9192)) (q (w 0x1c5612e89848da7 0x1d7e3268303111d 0x6d426c808b140d 0x121c49d8cbb03ce) (w 0x25a43af88fb0d22 0xbc05f87cb0e2a 0x1b5425f80df130a 0xd4c5e881f481bf)))) (q (q (q (w 0x48c03a80088e2b 0x344014475f82aa 0x13d2014c23d082e 0x4440a883d915f6) (w 0x105c06886d90052 0xddc2fe4769847a 0x1e660cd8395071e 0x18a444747ab8b6e)) (q (w 0x18a647d8cf10606 0x26123dec5b7075a 0x16dc1d647d38daa 0xcdc6ee82e0875b) (w 0x16ba170c0df130e 0x1fc60d085af86e6 0x1ffe1c989dd04d9 0x2c4a320cabd0c81))) (q (q (w 0xcfc15189130d3e 0xcdc6ee80050726 0x18a406f89870f7a 0x6440748b94800b) (w 0x151c2168005033e 0x29dc5a9868f1276 0x37c4c3802f017e 0x18a400383730f7a)) (q (w 0x12fc3f88628800b 0xa8c57e8bc481d3 0x154c4128c8b1066 0x24ec3e58b5305c2) (w 0x261453b802f017e 0x3a434c86d50342 0x261c3de83371bba 0x2612074c4bf01be))))) (q (q (q (q (w 0x3a425f86d5000a 0x223c07780be800b 0x1436a8007130a 0x1631484bf01d2) (w 0x3a62cb84ed07e1 0x222409480e714e9 0x14426a42e19002 0x13b624180ea89ab)) (q (w 0xbe2314c4c103cd 0x2c744a547bd86fa 0x120c0f347f186e6 0x21363f885ae9023) (w 0xfea0a4c4170291 0xd9c444428b8516 0x105c09488679216 0x1f4e12e87d29113))) (q (q (w 0x2542446c7db1225 0x252a453c1ff0016 0xd9c3ed86c506f2 0x22c60be845e86f3) (w 0x1b1a2adc78f0ab5 0x2794048837f86fe 0x1932363c36d1596 0xccc446464d8daa)) (q (w 0x1f0415f89d5071a 0x34d4576837316a6 0x614181893b11f6 0x2fc326888f14ee) (w 0x377436a8985005e 0x143e984ab0672 0x1625f80df130e 0x261405f80ef0d71)))) (q (q (q (w 0x1f4c25f80050daa 0x159c21d885e800b 0x65c44b40bf800a 0x84e612821281bf) (w 0x7f6048862103f9 0x1b6c1be85eb0649 0xdf62bd853e864b 0x2c2221dc9590649)) (q (w 0x1d4221bc6bd086e 0x7ec1c044bf8b32 0x1ec43ac87a883f7 0x14fe06888268703) (w 0x17ae2ae85c103b1 0x10f621e84d50ef9 0x228a26ac0eb120d 0x20442fe462183e2))) (q (q (w 0x100c1ec80228c9b 0x34436c84b50b26 0xf6611e81a1082e 0x1ae612e84038dce) (w 0x121236ac25d0d19 0x1b54480864d8c9a 0x1b5612e8895034e 0x1b520bdc48302f5)) (q (w 0xb4a36ac25d05c6 0x1dec21d46db86e2 0xe4c1c782e10252 0x240421dc1a706e6) (w 0x97435c88950d1a 0x1ae612e82e30daa 0x1ae236ac43f0de5 0x1a72379c2e916ca))))))) (q (q (q (q (q (q (w 0xc3435c47598c3e 0x6842db83908efb 0x1e3e30e81b48723 0x22e443d81a70c99) (w 0x1ea64ee85fc8c9b 0x1936379877d0c99 0x1df445c843b07b1 0x1ae45cb864d0de6)) (q (w 0x1bce38e87cc8c9b 0x193435c868905c5 0x193612e889485c7 0x258235cc961034e) (w 0x2b9a3bec3730fe2 0x1f4e0d487b1882e 0x120c3be83710c9a 0x120c17186b905c6))) (q (q (w 0x1ae612e8d068c9b 0xeec0d5464d8c9a 0x19343f884848357 0x193617184830112) (w 0x97400687b11129 0xdc40d482e30416 0x82c12e800d1a0e 0x1934353477d85c6)) (q (w 0x1ec434d464d8efa 0x21fa0d4c1a90d12 0x6a4326477d860a 0x6a61b882e306e6) (w 0x1a6a3d8c2bf0b45 0x1a242d68393034e 0x19360d4864d05c6 0x19343f885ad0909)))) (q (q (q (w 0xe420d4c2e30352 0x105c20242e3857e 0x142ae856e8723 0x16ac2e1456f8d12) (w 0x6a2209c6bd0826 0xc2c46745ab8e6e 0x170e12e87b48b5b 0x2b4087464d86e6)) (q (w 0x105c20a84b501d6 0xe1c32688c7032e 0x16ac1b9837706e2 0x2d942e140eb8352) (w 0x105c20a84b48b57 0x121414980910162 0x79c24181b5034e 0x1a440408ca08163))) (q (q (w 0xbe4373897b0d1e 0x16ac0da80eb0162 0x2b9c22440818352 0x101c277848309aa) (w 0x105c4ba8415096a 0x25ec0cb8007034e 0x1ae2058c0810352 0x3ae05880810b5e)) (q (w 0x2c407587f10d71 0x28fc05940818102 0xbc47f40b18122 0x1dc60a40eb9202) (w 0x136430b801e832f 0x367435f401f8af2 0x1b5c31a41a98d7a 0x1b8a149c42d190e))))) (q (q (q (q (w 0x7b41794407934a 0x1a2c32b8ac68b57 0x2a5410445af8cd6 0x15e422384708b87) (w 0x41a238c6bb096e 0x31320b5c17502d6 0x25044cc842d0cde 0x1936315800509a2)) (q (w 0x19ac2a5867715e5 0xcec25581d88d73 0x102435c46bd8b9e 0x1b5e2e281d10d7f) (w 0x986130812f0635 0xc6e03684270801 0xe4a200c66b0d79 0x1af616685950b86))) (q (q (w 0xd341c7864311ad 0x66c29f46438336 0xdfe1bf81288fe3 0x204630e84d90d0d) (w 0x1af42e182090326 0x17c00382cd0b2a 0x2f42f146bd8102 0xb543eb876105ce)) (q (w 0x19cc0e88335188e 0x28e448087f100be 0x82c35e885f000e 0x1c46f45e3800a) (w 0x217c36b85e2911b 0x14040820b0d7a 0x16ae06c85aa8bc7 0x217a35ec3730ffd)))) (q (q (q (w 0x2be448047ff861a 0x22de4e988ce911f 0x259425889dd0121 0x1e3e3c784b186e6) (w 0xc040758af91326 0x2be446748c7913a 0x6d42ff8bd49193 0x23241558301111e)) (q (w 0x1e3c537488f918e 0x142f1888f10be 0x12c41bf8800918f 0x231c186888e86ff) (w 0x223c36b80050bc6 0x12c62f18081000a 0x178e1bb86a906e1 0xcfc54486f31231))) (q (q (w 0x141c32188d71332 0x11c2354c67301f6 0xb3404087031142 0x228c4578bba8de7) (w 0x104410b81c305d6 0x11ac4b783bb1616 0x2f406580c30de6 0x1d9c4e68761116a)) (q (w 0x12c428387cd0fae 0x1aa419a854d03a2 0x19cc04082d5059a 0x21400f46f3800a) (w 0x1c642d984710d76 0x12c41f280b90de6 0x20416686a903a2 0x246200fc0050ce6)))))) (q (q (q (q (q (w 0x20ac35a869f0d8e 0x173c54484ab0fa2 0x1aa419a801f1332 0x226c42f863f059a) (w 0x1c9c29485fb113a 0x1433984b10102 0x11c60c488ce803f 0x1f9c4cc46c78c86)) (q (w 0xa8c3f346f39282 0x1ff44a089990d52 0x1aa64e98c470fa2 0x10723f3c9d30c7d) (w 0x1aa43f3441d86da 0x12c404086c7116e 0x2502354c0050c56 0x70c43046c78786))) (q (q (w 0x25bc1dd87d90822 0x152428380810d8e 0xdc2588941000a 0x142a48507139a) (w 0x143406187e713a6 0x13c405c8dcf01f2 0x1f3433980fb000e 0x311c3e887d50f2a)) (q (w 0x11c400f86a9000a 0x12bc00f862b0962 0x1f4441586a918c2 0x204002801f188e) (w 0x6260178188803f 0x264c180878f1201 0x24043fe847a8387 0xaac180842d0fa2)))) (q (q (q (w 0x70c4a085c5188e 0x82c25880810312 0x7e002801f0a9e 0xd34321880114dd) (w 0xd4434e418990be 0x208a1a8c9e51596 0xddc1b8838700b2 0x1f7c0038d8106a2)) (q (w 0x1d8417380bd06a3 0x19ac28385170fae 0x152c0c4833503a2 0xf946e78005003e) (w 0xd420c4c00710be 0x6242d986bb08aa 0x1e3c45c418990be 0x7c42f83050312))) (q (q (w 0x20436b801f061a 0x240a0c4c01f000a 0xcfc18288ed0b7e 0xd4623c800711ba) (w 0xd4418284011205 0x19dc2a585db08f2 0xcdc2d74351800e 0x234423c81d10b9e)) (q (w 0x152c42f8351117e 0x1ae21a8c30d0cee 0x1b5c1a844558b9e 0x204002801f0312) (w 0x25f41c7401f8962 0x18fa0c4c5e3071a 0x18ac017856d0606 0x11c653b86f486a3))))) (q (q (q (q (w 0xddc1b880890cf5 0xd343f784130d3a 0x12c6385888488f7 0x2c2c6d982170c41) (w 0x30c44583bb0822 0xb5417383030196 0x1d8419a81d10ce6 0x1f344e680370fae)) (q (w 0x152407d8507188e 0xb6416d88a28823 0xb9c6d98217167e 0x23dc16f801d0776) (w 0x19cc258841110fe 0x1d843d3833503a2 0x1f344e680370fae 0x280c2a480fb0a0e))) (q (q (w 0x7662387d50f2a 0x85e06380f90171 0x11ac00e8137015e 0xd4442f86f50d22) (w 0x204002847108f6 0x5b4297401d803e 0x1b4c353838f071a 0x25c2057c36d067e)) (q (w 0x250c07a842d0762 0x246452e80f9112e 0x1f443ca882b015e 0x226c2e28c470faa) (w 0xbfa07ac4710dea 0x24644218aad0dba 0x318444b80c701f2 0x1f343e889cd1056)))) (q (q (q (w 0x1bd444d8549188e 0x7c040801d01ea 0x341200ec00501f6 0xd0410b40f5836a) (w 0x21ec07a8413069a 0x2274467802f003e 0x263a07ac005003a 0x341407cc36d067e)) (q (w 0x23446308a5d1232 0x311c3e8882b01ea 0x7443d889d0b8a 0x76002801f0102) (w 0x3d6180830b1199 0x164210bc01d003e 0x2bc48c42d9805e 0xc2c44b8a5d05b7))) (q (q (w 0x171462387d11056 0x225a16fc6ad05b2 0x1f44415830b18c2 0xb7c35682d9188e) (w 0x204002801d042e 0x4dc3be401d803e 0x7400f8217861e 0x744204845485bf)) (q (w 0x1400e82df07be 0xdc200ec01f0102 0x7e1c68395033e 0xb7e28687dd1b65) (w 0x104c0a7c377029d 0x2040cd834d071e 0x24217fc01d014e 0x188c35389650d5e))))))))) (q (q (q (q (q (q (q (q (w 0xd4602f888d06e2 0x11ac34888cf0d8e 0xd421d8c01d0102 0x8842a043518912) (w 0xe4c0bb810f0436 0x188c35389650122 0xd444468d3b06e2 0x88606988228437)) (q (w 0x68c02c84511045 0x22a2208c37706e2 0x32c119823100d2 0x384173825f04c6) (w 0x20143d387610e96 0x55c15186390ff2 0x24426085ff0726 0x2b2c353869d12ca))) (q (q (w 0x86c4b784110c46 0xd444a084d1085a 0x2043e5892d10de 0x7405381d10ce6) (w 0xb5c19a80050b8a 0x1c3e5890105d2 0x29c42f83b1116e 0x14ba0abc2ff003a)) (q (w 0x271c369838f0ef6 0x24641b684f10682 0x55e00e80a702ae 0x18fc0ab83031129) (w 0xdcc0b381b48437 0x21ec34783031172 0x740ab821b0f96 0xb340a7839282af)))) (q (q (q (w 0x53e00e80810b32 0x1bbc08d8357024d 0x184c28587f7019a 0x18445f785170742) (w 0xa9415687670fa2 0x327461a88251056 0x21bc496869f14ba 0x173c6a782e701da)) (q (w 0xb5419b81d10ce6 0x48424f81508237 0xe2c15180891622 0x46c48c836d067e) (w 0x2504268885f085a 0x66c068853f029e 0x18fc339801d0102 0x266419b80050b9e))) (q (q (w 0x743e581570dea 0x117c14488868237 0x198c45f8523085a 0x30407980c901ee) (w 0x1f443e389d310f6 0x2974407882b105e 0x23442e280af1232 0x46c42288cf113a)) (q (w 0x744339801d0102 0x10e2057c157000a 0x3064138cf50112 0x32602f85830912) (w 0xd540c380690275 0x2504052852112b6 0x8cc11a86e90192 0x1d9c37d874b04c2))))) (q (q (q (q (w 0x30c4128831105a 0x276435a80bd0196 0xcd40e886730d3e 0x12ac2e7886f125a) (w 0x142c00140f385aa 0x145c15286350007 0x1344326842d17de 0x32c06180c91282)) (q (w 0x1f443d082e7017a 0x20c4415882d0ec2 0xdb4249885f18c2 0x173c16a80f31232) (w 0x24b443789990c7e 0x744339801d0102 0x743e58335000a 0x1f2c0ab80af0dea))) (q (q (w 0x44c19240f3803a 0xc0c09c89191172 0x61406386fb13b2 0x12ac630887b1062) (w 0x227446889d30b8a 0x2bc19a80f3119e 0x140e8808102ae 0x16640da8b36815f)) (q (w 0x2dc24e40f3803a 0x33425084c301ef 0x142c00a879712de 0x1d2458988250a12) (w 0x158452e8a631876 0x1a7c07989930556 0x74433980810622 0x21bc49680ed015e)))) (q (q (q (w 0x266419b80050b9e 0x93c2644015808a 0x1ef42b280f389b2 0x124c1c5877b166e) (w 0x5448c836d067e 0x2bc105801d0102 0x225a00ac9d30336 0x6d443f411b8616)) (q (w 0x30f418583010bfe 0xaac2b0811b0d3e 0x19cc19482d90b8a 0x2bc02280150d5a) (w 0xb4a00ac2db000a 0x79c311896502ba 0x82c0408b3706e6 0x82c373801d015e))) (q (q (w 0x4ee4e98121815e 0x3d20a7c30b0ad9 0x221207ac0af0276 0x12ac588842d0cc6) (w 0xaac2b0830b112e 0x3d44e982d90b8a 0x2bc00a83350242 0x7404080050ce6)) (q (w 0x2be1498406802b 0x4cc38482a504c5 0x142c37280af0302 0x1cf437b85170dfa) (w 0x1f1c3d080cb0186 0x206c3b6874b147a 0x21cc40f8815103a 0x171420483050d16)))))) (q (q (q (q (q (w 0x3ec335808110be 0xcd42b7800503a2 0x7405380ed061a 0x5410b8045002a) (w 0xcdc46e88d0815f 0xb4436d40f5864e 0x173c2d74121859a 0x1ccc1b985630692)) (q (w 0x3d4090855b0726 0x66c0e880fb0b32 0x13141a440f58812 0x4ce19b8ac88243) (w 0x217c2e286570242 0x20420480f50ade 0x74407d8015003a 0x25aa07ac0af000a))) (q (q (w 0x2e5c09dc69b06e6 0x54344801d01ea 0x21ea07ac015061a 0x1b4c09481890276) (w 0x48444b413b8b32 0x102409d856f0802 0x740408005061e 0x2bc07d80150d12)) (q (w 0x5600a830d01ea 0xae41c582cb0521 0x195200ec36d067e 0x160c06040af8322) (w 0xbc4ca40c180be 0xafc46b40f59332 0x1f8c2ad413b8b6e 0x541f541578b32)))) (q (q (q (w 0x141c17b853082bb 0x3c464b41678776 0x240c0b387e10f2a 0x250c235842d0606) (w 0x29dc348854912e2 0x3d407d88d10f96 0xc2c4cc89d3112e 0x2044cc89d3112e)) (q (w 0x482078c00502ba 0x242090c0f102ba 0x59e0c8819f03f6 0x3c40ae812107bd) (w 0x48618e896481e3 0x160c5db415d8d8a 0x7c15f887a83f7 0x86e00a85b70f32))) (q (q (w 0x170c116826f097d 0x88c2d5810e845b 0xe4c1a9837100b2 0xe7c67782368467) (w 0x145428b8117022a 0x1d9c3e88317062a 0x1ad409f88251056 0x1a7c19c80fb0cde)) (q (w 0x141c337871c827f 0x4f40338276846f 0x714111895b0c32 0x25ba033c2e70372) (w 0x2f4088846b05de 0x1d5c3e68a3300ce 0x16ec2e682370e46 0x141c393813f0b66))))) (q (q (q (q (w 0x8b42a3857d0b2a 0xd4c1b8809300b2 0x3ec255866f0726 0x1f8c2fd85290672) (w 0x246434f82d50312 0xe1c4084067879e 0x62403389650326 0x217c44e863f001a)) (q (w 0x75c38740679136 0x13440fd80c9027b 0xafc31580050a92 0x4f4119413f802a) (w 0x34da0e2c2bf104e 0x14cc34383b90c5a 0x88c0f6829d0a6a 0x19bc2838d0d0372))) (q (q (w 0x75c2c1843883af 0x5f40d1896506e2 0xafc02f8489038a 0x24c08a886c838b) (w 0x4561a98371062e 0xe4c343817d1a6d 0xa0c31a85ff022a 0x7144a086f3085a)) (q (w 0x1aac437863f027e 0x20944e687670ec6 0x20b43d0882b0fa2 0x1704359882f0f8e) (w 0xafc04084ab000a 0x274c078869f002a 0x145c0658002822b 0x170433789d917de)))) (q (q (q (w 0xe2e089d90186 0xce407d82d70229 0x1f6c0ae411581e2 0x5408a891906da) (w 0x2040028067116e 0x21b2033c0f1002a 0xa0c58884eb02b6 0x1e843e3825109c2)) (q (w 0x20bc2358547085a 0x1a443478885105a 0x15b453b85c10d66 0x19c420887b112a) (w 0x1433780150672 0x3c4040821b0956 0x4560ab873280cf 0x4fe2a584090581))) (q (q (w 0x2e434f88ab022a 0xce407d84ab079e 0x19bc20485ea822b 0x4fc0ab415b81f6) (w 0x56c08a885e827f 0x20400284ab0672 0x221208ac0f1002a 0x3ec25588ab027e)) (q (w 0x1f6c1c6413f8672 0x4fc34f80b906da 0xce415f815b10be 0x12ac033811510f6) (w 0x5404080050436 0x543d5406781e2 0x4fe4e981c2822b 0x10b415380031869))))))) (q (q (q (q (q (q (w 0x366435589410c9a 0x1f4428b86611552 0x12ac19c86b31056 0x19bc2e081cd0102) (w 0x21bc002856101e2 0x30d4141800282af 0x55c1e383a30856 0x1bb41f387831232)) (q (w 0x1fec00a886f166e 0xad406180cb0bae 0x6fc2c28aa91b32 0x20ac3e885170cc2) (w 0x20425583390d66 0x3c433785c1039a 0x4fc4e980050ac2 0xeb46a34003822a))) (q (q (w 0x121c3bf8884822b 0x222c5f78585037e 0x20ac06187d10d22 0x1acc15a87a30f8e) (w 0x45425583390136 0x22542b685610b82 0x3ec0e680031082 0x3c433780150102)) (q (w 0x32c2001c067000a 0x26e4ea8a3d0cde 0xa08ac7a90715 0x7a001c067061a) (w 0x7e2db83770bfa 0xe3c0c885fd0719 0x5400fc5b7003e 0x35606a8a3080cf)))) (q (q (q (w 0x341a09fc1430641 0xc3c44d800d1136 0x55e40588f08287 0x21b20aec5470d1d) (w 0x141c5058cf3012e 0x25c20f868e812f 0x1e8441289cd1bb2 0x12ac2e086b3105a)) (q (w 0x211453b8852812f 0x4640ae80968387 0x209407d865302fe 0x61437d8a350272) (w 0x20c4181863f018e 0x12ac19c85c10d66 0xc7c48c4097861e 0x55c1b981c3012e))) (q (q (w 0xc0c09c863f0226 0x376435988310df6 0x61425581430b82 0xc2c063830f0672) (w 0x54040800500ce 0x2562001c00301e2 0x29d40f5838b02d2 0x561b982bf0fb6)) (q (w 0x19e42f834d0fdd 0x2dc08e87210fe9 0xc5c35182350c1e 0x21f40af84fb050e) (w 0x8842f3408186b2 0x26f41b5824900b2 0x15f40408919067e 0x30b429f87271512))))) (q (q (q (q (w 0x1d9c41987610fa2 0x2094418882b0336 0x1407d8a5b0d36 0x217c44e82cd001a) (w 0x1a6444d863f05aa 0x19c07a83370006 0x1174011811080cf 0x1a6c20b80d104b6)) (q (w 0x19c0d0823d13d6 0x8e44d885f001a 0x3d2033c7ef1325 0x122447c4081808a) (w 0x362a04bc0d10336 0x9b4131800b001e 0x49c1a983930546 0xa1c00c80cd016e))) (q (q (w 0xb5c4078b4f041e 0x3ec400833f1232 0x20cc3b381d10ce6 0x20c439f874b104a) (w 0x1f44649819b01da 0xcdc0018a5b1056 0x324c1cf80050b9e 0x25c39385671866)) (q (w 0x264c2e785fb0a52 0x3ac41587d11a2a 0xcdc0018a5b0602 0x100c10586e7000a) (w 0x3e04080230416 0x3c00cc9d3029d 0x35f4555400f8046 0x8e2ca805f0bce)))) (q (q (q (w 0x1e4c098839f0635 0x1f343e88767062e 0x14283808d0e32 0x1e4a040c0030d4a) (w 0x2042e885bd18ce 0x153402188b50196 0x17ec29480230e4e 0xcd40e8867301f6)) (q (w 0x29c283897b001e 0xb3416b86a5000a 0x18fc1ac8993113a 0x2464006869b0006) (w 0x8e07a80670682 0xc28386730b19 0xd743754043800a 0x1ba4154823100fe))) (q (q (w 0x1d9c0dd874b04c2 0x7445f187cd0fae 0xc3528335000a 0x20606180cb05ae) (w 0x2361e386670dc5 0x23428d82530f99 0x32c06180810ba2 0x19cc07d80430202)) (q (w 0xc352850703a2 0x1f5a021c0050a9e 0x19cc5f180810c62 0x6aa040c00503a2) (w 0x1c9c6b7896f098e 0x1a9416b80230086 0x29c1a085071232 0xc4c9806712f6)))))) (q (q (q (q (q (w 0x19cc07d85fb0a52 0x8e07a800f000a 0x8c021c0191135 0x14e469182f28047) (w 0xee40be80d9084a 0x2aac110810d0592 0x7b404580bd073a 0x824616851d0bce)) (q (w 0x1f1c244805f09fa 0x1d8c4e687610fa2 0x20ac41783450a8e 0x12ac58a88251062) (w 0x74433980fb14be 0xb342e786ab066a 0x14283800305aa 0x2360a486488117))) (q (q (w 0x1bd416686ab0116 0x18fc006889d1326 0x1252045c00f0046 0x221c41a86e910ea) (w 0xc00285090a16 0x29442480cd9066 0x32c06180c90e4e 0x20b43b08c2d017a)) (q (w 0x14a452f88251062 0xcd433980fb0bf6 0xc00286990b9e 0x227416686ab011a) (w 0x8c31f82d51326 0x3434d808b001e 0x69c20b88668117 0xc0444a80eb07f6)))) (q (q (q (w 0x127c25589190616 0x17ec2948b2b0102 0x1a6400285cf066a 0x23610589930006) (w 0x169c036812f04e1 0x296419825f04c6 0x8440df8c2b02c1 0x131c61b828d014a)) (q (w 0x25bc4198003000a 0x14a461680cb0186 0xcd40e880fb0bf6 0x209425586990b9e) (w 0x1d8441587d10e96 0x143398a5f1062 0x2bd2052c003011a 0x159c02d8441073a))) (q (q (w 0x2c5c3a9851d0a8e 0x225407580a50cca 0x20ac3e8830b0602 0x19cc0018a5f0956) (w 0x142e7833503a2 0x4a2046c08d1326 0x29640082e106ce 0x22c04686ab166e)) (q (w 0x1b9c4c9800f0046 0x3e021808b0416 0x8e481834d0049 0x1c468834d11e9) (w 0xc1401140438336 0x229a011c85f0086 0x8c007404380be 0xd3425d86c08047))))) (q (q (q (q (w 0x22c43488968117 0x217c0e886bf0b66 0x22e00780050046 0x217c045886901bd) (w 0xec1ef408b8046 0x8c42f8003001e 0xd3440040238116 0x2361a687368117)) (q (w 0x8e007830d0045 0x2d9443289f30f91 0x1ccc2bd853f0912 0x20cc58f86990336) (w 0x20ac4fa85d5104a 0x19d4002833714b6 0x2bbc44240d98006 0x36443d887f01e3))) (q (q (w 0xc3c1828b1f10be 0x296c41589f50baa 0x19d40118005066e 0x7a206cc003001e) (w 0x7fc4f9814d1a5e 0x1a6c5cb82cd0afa 0xc3442f80d907b2 0x2c7c52d88251066)) (q (w 0x140118699066e 0xc00786750d12 0x240c02188d08047 0x152c2b1803b0e66) (w 0xc141868003000a 0x36612980b88087 0x204c1a48b6507ca 0x1024021868b0a0e)))) (q (q (q (w 0x1400186750cd6 0x20041a080d881eb 0x141c07a800711a2 0x10c3458813061a) (w 0x19d4002866b0812 0xec3a040438006 0xc1418680030086 0x10e02383de8077)) (q (w 0xc3c42f803b0d36 0x8c0078689061a 0x2edc01585e68077 0xae16680c100be) (w 0x140438d80b5101d 0x2841df86eb0eee 0x1e9c1e484c71a02 0x12ac41288330072))) (q (q (w 0x1a6452f882f0f8e 0xac38288b8816b 0x1a6a015c7330912 0x2d40158b9701e2) (w 0x102443984010a8e 0xc34455885f060a 0x1a6458f84ab061e 0x74419a803b0b9e)) (q (w 0x19d4002866b0d12 0xae00780030046 0x13ba01dc5a70f25 0x103446840b589b6) (w 0xc3442f897b0183 0x1942078c02b001e 0x4a4227863313e2 0x22e432482cd0afa)))))))) (q (q (q (q (q (q (w 0x217c4198305014a 0x2c7c52d830d104a 0x3c00180f10d56 0x8c19a80050056) (w 0x3c618780de814b 0x3d6052802b001e 0x2e5c132809d0251 0x2c7c186885f0d36)) (q (w 0xc05280f50d56 0x8c002800f0d12 0x131c5a2400f8056 0x67c124402392de) (w 0x13ea015c395071a 0xb741ac887d0076 0x8f44f5403b865e 0x378c35a409d8342))) (q (q (w 0x29633784ad073e 0x1bbc35084cb17e1 0x3d63c2878b0f5e 0x43646787f11129) (w 0x44e001800f01de 0x25e3738097166d 0x3c089820b0062 0xc600286730006)) (q (w 0x1a9448c833f0055 0x125407a83bd186e 0x20cc01b8b011b0e 0xa8c15287cd139a) (w 0x359c62384330856 0x321430285070a92 0x3c1e380050cc6 0xae001803101f6)))) (q (q (q (w 0xac404686911331 0x125412b402b8056 0x2fc44d386370c6a 0x181428385491a1a) (w 0x3c34c80050b8a 0x1f444128833139a 0x1a0441687a11056 0x3bc00140318006)) (q (w 0x82c04b4037801e 0x331433140978542 0x43207ac1d1066e 0x1404b800d1a0e) (w 0x3d4001800f0056 0x3c002802b0d32 0xbac42b402b8006 0x1f344e68833175e))) (q (q (w 0x311c219842b054a 0x3c0028c851ace 0xd0419040978006 0x43c48c8aa502ea) (w 0x20cc0c980d71a36 0x7e43ab80890452 0x34c38782e70bce 0x17c064896f017a)) (q (w 0x19cc00688950912 0xc16a800503a2 0xac19a80970b06 0x233c496886f0c7e) (w 0x135204bc63f0606 0x35e0d38907129e 0x105433482b101be 0x18fc4678999012e))))) (q (q (q (q (w 0x26dc3684097801a 0x128c39740f58ce6 0x97c5ff884f0626 0x1a432f807f17da) (w 0x20e43b0806b00da 0x28bc3b587fd0e8e 0x7242e280f50202 0x19cc07d85610556)) (q (w 0x1a940078335000a 0x1b600184c705ae 0x44e05e84bd0221 0x1224479896f00da) (w 0x24b443783011202 0x140018d670056 0x82c373800f0556 0x30c644805c80db))) (q (q (w 0x1fec0df8c930196 0x1d1c3a287d101ea 0xd042b2822f04be 0x26642e2806d1232) (w 0x3c2b082ab0392 0x240419a80050ce6 0xac43780970602 0x1a44b3405d878e)) (q (w 0x404517875d00d6 0x158415581c90b8a 0xcd40028673001e 0x6943a9406985ae) (w 0x2f406380df00db 0x21dc48c808100d2 0x1714180890100ba 0xac1e38005001e)))) (q (q (q (w 0x25c4cc886f125a 0xb540a280c880bb 0x2c1c41887610d36 0x3c002802b0676) (w 0x18fc00680030d32 0xc4034c05d119e 0xcec583886f125a 0x1a6400780050056)) (q (w 0xc631f805d0006 0x14540e982ad07e9 0x15246628d85186a 0x19bc2e286050a0e) (w 0x14583882b0fa2 0x2060018699001e 0xcec1e3803100d2 0x8ea018c05d0056))) (q (q (w 0x14641fe860900d6 0x2ac6a1825f1856 0xaac2b08017037e 0x1f443d080310392) (w 0x20c4415882d0e96 0x19bc34c833b160e 0xc496886f00ba 0xf1c002800f0b8a)) (q (w 0x3bc43d40178056 0x5e63580168057 0x41c029829b00f5 0x5440aa8aa51a3a) (w 0x233c44a819b01a2 0x266425d834d001a 0x2a14509811e8063 0x25bc236828080bb)))))) (q (q (q (q (q (w 0x1f4441987c70ffa 0x21bc49687cd0faa 0x1a044a0862b09a2 0x1192034c63f0006) (w 0x47c3df87a705da 0x131c340800f00ba 0x382035c46d0006 0x128c44381b10702)) (q (w 0x25bc263846d00d6 0xe7c1d086610a16 0x1a428c851717de 0x74418480370062) (w 0x24b400285c50ce6 0x266431584d110de 0x250400780030c7e 0xd340474031802e))) (q (q (w 0x1d5c41984f8806f 0xb9c05e8a1e80d3 0x13bc48c84c100d2 0x69c20b84f1096a) (w 0x105416a83090c56 0xc433981d10d36 0x14467863f001a 0x266400b800f0006)) (q (w 0x131c23687548063 0x3524134866112de 0x82c2cf81c90ce6 0x18f43fd8a3d0ff2) (w 0x134401882ab0006 0x5c4a0842d0c56 0x1a6002800f0b8a 0xc04480890b09b5)))) (q (q (q (w 0x37c0d3841709de 0xc410580170b5a 0xc4cc8069082a 0x1b9425080f68063) (w 0xe7c1d08bc10f5e 0x20cc3e888590a32 0x20ac61682a5055a 0x3274284850b104a)) (q (w 0x141416a8aa31a9e 0x19bc2e281d1066e 0x10b40018699000a 0x1344437892d001e) (w 0x3c00b89410c56 0x5ba034c0310c7e 0x9240298a310496 0x120448c81730e06))) (q (q (w 0xe8436c845d0076 0x77428c839d073e 0x1d9c41987d10b26 0x30b4412882b017a) (w 0xb5420b8d4f1546 0x171434d81d1066e 0x18ac268886f125a 0x1433780171282)) (q (w 0x18fc006800f0006 0xee0348031119e 0x3464034c5ff068d 0x5c31584d1066e) (w 0xec15582a10416 0xc40078003000a 0xee07788848063 0xc44e98017001e))))) (q (q (w 0x1f2c015406b8006 0x14035842d190a 0xc018800f13a6 0x1ae0ff87ce8057) (w 0xae018802b04b9 0x3bc466408f8602 0x225a04bc00f0006 0xc44e9809701de)) (q (w 0x9740478003001e 0x274c442408f8062 0xcdc0778c31085a 0xac2b08031002e) (w 0x23c34c80050cde 0xc412e800f0006 0x15c305002f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1867902),(2,1867876),(3,12282306713),(4,1327236),(5,100616455315609),(6,136351723749416),(7,15301738541),(8,99136381829425519143329797),(10,6899906535216369729565),(11,15301804077),(12,136897251639337),(13,802278237025131771430510755890),(14,842266049789280284),(15,8456077340),(16,9187509983536232071320),(17,58492969012677394587123937217348182085),(18,846776793020416028),(19,584369360696268334557657661469),(20,68916151262428047923216412),(21,15301271597),(22,8560081976654650449964),(23,2040049),(25,10256632915856673923090),(27,139104864895004),(28,7748752016770491319457928920629279),(29,7379382246453753421896),(30,131951596871792),(31,131953610137712),(33,824242303015002136),(34,2072604),(35,1139511321240215576),(36,812120101421584147896101838865),(37,16711630906),(38,9740061028098951421956),(40,132507057758304),(46,314473646385385896419793641534),(48,16980467756),(49,900803498022609028),(50,71335072866861174397935660),(51,1139547057784029296),(52,74962256280193066895007846),(53,1121523862846382182),(54,7416415360485621022816),(55,136904768561248),(56,596752388604518301436575203424),(57,79724055724060),(58,77524495597596),(59,7564011834921724510236),(60,918813498284212253),(61,918813498284212269),(62,918811848412078109),(63,427415755685924351888863206407067406483460),(64,68913383867975833355780141),(65,1823983139865886726),(68,11879653534),(69,1139543209158058012),(70,16979329052),(72,11678236816),(74,14130669884555758592073),(76,136902687924320),(77,126035128867289459990429732),(78,132504640815132),(79,18481798237422720902104126500256628110394409396221958640877574),(80,12986944728738600517649),(81,61146779990770796269376243384201756678),(82,20771662155537440301454946815128666141),(83,16980516966),(84,16174612505),(87,11678261276),(88,515043811359191457726523973772),(90,8117540257923249201248),(92,102261359853597),(93,292180448849430019954954149907),(95,1080989268317634665),(96,1134991227059380264),(98,114857250531363011189645341),(100,905316444102885478),(102,2531853254510849740815526284580747084923171566253762461700),(103,7969898751338826735644),(104,10268876828),(106,1116981778029936668),(107,66498889977568039137386592),(108,124828453636026813370875933),(109,314473344264642985150927847483),(110,2393604136999473750432937675055129),(114,10846969271807239315490),(116,16175177772),(117,100063612108854),(119,69826572460057),(120,83571206201440),(121,463044889358518253313327898669),(122,1042379669217645921210976206868),(124,6899906534666614399004),(125,119),(127,6936696432327499284508),(128,11363716799399867949076),(129,14020097521899197571117),(130,7969754632302258954336),(132,4381495701185263034733794614706308),(134,9150490350058421321752),(137,7969817682696102264853),(138,7010609525355627880492),(141,138548666662953),(143,106390158108042179981795401),(144,6936818033366064414764),(145,103366643703852),(146,12483518493),(148,1135011022428807197),(153,309521886523486867637536489517),(154,7139687984254186017595323293343765),(155,139100503080984),(157,92919000563740),(158,74959636558781983816089644),(159,57430913249733200202276892),(160,2576165636216287402776824765931579),(163,121506437898268),(165,3501383071578177821898116451357111458084290566),(166,8892154899028178665574),(168,8117414157133414563868),(169,113643491687329514818117705),(170,8117414157133011845148),(172,14093884496544901898271),(173,37783396483985289161441340),(175,945881095376874730880709836831),(178,19608080549462806970989249523213377558),(179,824251651346907164),(181,860274950271041672),(183,104466155389079),(185,136355146989750),(189,57429880105955486069669984),(193,4248464844035498660633657783203833837737279494),(196,132503768866942),(197,125907571597356),(198,29015916919841163460083718),(199,1085497267938001065),(200,10805829660),(202,1117018609723187241),(203,614088988582692501183770492956),(204,38387859407304501941166153),(205,10805780508),(206,88520954478620),(207,10805714972),(208,10805313564),(210,905307647674294368),(211,10805780576),(212,1139514071092396072),(215,1072085694880660881898079551523),(218,15973408894),(219,1031424931727171628),(222,14647012054643261980678),(229,14020088508101597700156),(234,262473816140623294619778695174),(236,2535600817613557674722533804015676),(237,125905155678252),(239,125905424130092),(241,125905155432492),(242,139101979770924),(243,14899667070),(250,905328540744228966),(251,4848075321335879802928595576496231),(252,92919941062758),(253,7416383844085396611174),(254,1058446528350388350),(257,100616522457190),(258,100617059360870),(259,783718705347731559),(262,7727890246089855207347660639248421),(265,732917933985353549356053331976),(266,842273193393045532),(267,16979787897),(268,594277717746955584295387955296),(270,14899699838),(271,314474553190503135473404665901),(272,6715335505642343432325),(276,7416352317238737576038),(277,100063074738204),(284,28683330122368432716989370272080975888956438888477),(286,14831845404),(287,102816082649132),(288,1071986469458272300),(289,343044672987763501129681278640623561580573),(290,1058437182904361004),(291,129205167022124),(292,12819325072),(294,837765199679471661),(296,106389641527147773028442129),(297,1860056472877809723),(298,72846488539924328279892064),(300,4888640140543183175305532942377056),(301,1085486271210717280),(302,2039904),(306,1085470876571607136),(307,614083548896218668159531647096),(309,139100973129882),(310,16174686366),(311,130304812818476),(313,6936768498718703976492),(314,8707709976289287110700),(315,8707655929794820931628),(316,8707709976289286914092),(317,8707709976288884260908),(318,72846230141391558111731808),(320,285879954698489965113258796356429416505147352338898950),(321,13577312604388730732591),(322,111225344855152483302187025),(323,945881095376874730880709836847),(325,8892235959972576567392),(327,130870278536229392593797158),(330,125907571097644),(331,105014837387408),(332,131957435752551),(335,8892186428073659539552),(343,995403830282887304),(344,14564270176),(345,8892375604549393973344),(347,139100503089196),(349,1085498365570261088),(351,11879653420),(352,309521886523486862689130184764),(353,132503030800428),(354,11879456812),(355,14093884494345543704638),(359,1085498367449604198),(367,292188005373825520915016278061),(369,855776844375752732),(370,2587155967768122846926396709174963056216301648),(378,56221802890618590693474349),(382,74960780085759623610294369),(387,106390158144070977000759376),(388,16979042349),(396,12214853751),(401,846779546498056343),(408,124828601462210120983126117),(409,14020088509750529450013),(414,1085471976351596588),(415,12685107228),(417,1139513522344108076),(420,138550679928953),(421,314473646680619381538012512344),(423,842273745900666924),(426,14610105065593773359110),(431,14462819345579271913478),(436,453124442237842974315735867465),(438,12819325054),(439,38388007003775639376035900),(440,12818972798),(441,12819292286),(442,138549740404857),(443,12819095678),(444,842273746974408748),(445,67102282895142189979082780),(446,1085498365570236518),(447,76171218790608018914779165),(449,102815276302364),(450,8892303526063158534240),(452,92919000907830),(456,72543740432054374196445280),(459,3911160153072286081028),(466,109961364316232),(467,124826276812129278353924169),(468,16175112393),(470,12281282588),(471,1062975419630788652),(473,8892393618947567968358),(475,9150666052577034305639),(479,3763460089245669244944),(480,84120760401960),(481,1116958684795838537),(482,14020088509751938736173),(484,4686035998007800348701),(485,63477776672428870512534530815850905687),(487,12550610988),(488,6653432566578965880628686281580614),(489,72846562344935913354477665),(490,130855911088294),(491,6752301052481432911933),(495,138548666663033),(496,15938450802129624555590),(498,1139543209426624665),(499,842273745900716076),(500,109959283679257),(501,2072620),(502,596758433713294777492495007788),(503,14020088508100255383581),(504,1917132),(507,132506789388390),(508,99135939067030405934293062),(511,2329661120939609317623325224870723262881422703981092110380),(514,72543740504133958936690784),(516,8120967257),(517,38388006895683750492110877),(518,1135000025098584185),(519,1085460429197508704),(522,16980353120),(523,14563876960),(524,72241877803954047448023176),(525,114912724066400),(526,842269898079977500),(528,37783101295542764218720297),(529,4706036548646205145038142409859169),(538,56826890396706565481745107193631588368),(539,9334899270392398315560),(541,623977094354874156618973814813),(542,72845971959038167060127840),(543,114912455172192),(545,132505178087520),(546,1080978823225868385),(547,941364485729419361),(548,1080978823225868432),(549,20273120547286420639640087409239408678),(555,38388006967746293205008422),(556,5030631861839736980818286116806759),(557,138549807513721),(560,54503702640835042062978554688285376516),(563,16107511920),(570,846779546565148775),(571,16980476091),(574,83571004678233),(575,109961364316249),(576,14832738400),(577,122606217838688),(578,100617126412414),(581,855784545320116326),(582,8892308039558390743136),(583,119310501748832),(584,136901479964774),(585,132503902863462),(587,17614238560735380040744109782501294086),(588,314473646680619379888812179544),(594,38387859407304502142492745),(599,138548733771896),(601,905307647674220640),(602,990910679237263456),(604,14832738332),(605,16980353052),(616,1117024664285675625),(617,12913288357382577635358),(619,14966317153),(620,14966571105),(621,14966571135),(622,120959769190533),(623,7727912532637671866965966688362585),(626,1022576860345975359570379997271),(628,10201538646),(630,1004402782596218976),(631,999920078052130912),(632,139100771655833),(633,999920077515260000),(634,8191345279406278180960),(635,1085493417432391724),(637,1720444884026351671),(639,108203546837467422681276486),(640,103367843486943064869093398),(641,13245226167368030019657),(642,4686036001857030864941),(646,15495773987504701005869),(649,1044945076995088553),(655,124826276857169123924820030),(659,14093884495994810753071),(660,8053981251),(669,819721659145199670),(670,130857454583910),(673,1031433177661751398),(674,130855172620390),(684,900812292571865191),(691,125357748199465),(692,108202919603130170765549609),(693,9150670553977705136230),(694,83570937692184),(695,131956697145449),(696,1076488965479981159),(697,136904835899494),(698,128108474212454),(699,128108473950310),(700,1139547060871864440),(702,132506788896870),(703,2341928588890643076951771811098432582899732447696594903046),(704,136904835407974),(705,128106594902118),(713,84122572750944),(715,132507057872940),(716,132507191197798),(717,4415679593490701402746927489742404079704997894),(718,139104127393836),(721,102816149143596),(722,1031434826929086567),(724,309519165813086324480763338793),(725,93697912912762799110152242),(730,130307497500716),(731,12683935772),(746,13872496543862459473993),(750,761192458860085344),(752,130307900350508),(754,63143218449827566648570283479186440288),(755,70126110045672555966136365),(756,132507057823788),(758,129757741654118),(759,761199607430578220),(761,1139536612960788524),(762,139104060407852),(763,842273746370895916),(764,139104395952172),(766,11879563308),(778,132507192090726),(779,132507192090750),(780,100067035111527),(781,132507191599206),(782,132507191599230),(783,131407411134566),(786,125907571605606),(787,1080995317913337983),(788,12281954399),(791,72241435226220261983371360),(793,104465417052256),(799,136347495350312),(800,1022594996483866932142093819977),(801,1139503624725970972),(804,1085470875631951968),(811,37178933551661625973080100),(813,309520072654889869058316320794),(814,139104396091436),(817,16711753830),(828,314474553190503135473471692841),(833,314473646496138424504342528050),(834,756674562896945192),(835,130856783429758),(838,136350717116471),(841,60452489658759507140681768),(842,139104060285024),(843,1116976276981882953),(845,16644489368),(851,14899724414),(856,314467903286725916983684456495),(857,1711436585126035516),(859,309521886228262393015429308452),(862,1085468126248902782),(863,4464598511229095125028),(866,855787294636113964),(868,16979329068),(870,14020088509751603191837),(871,15369281580),(873,15973441662),(874,990902429208944736),(876,972885281919991836),(877,6198826663880082374701),(879,10872856604),(880,314473344264683517547909931081),(882,14499438098204019703812),(883,16644374680),(884,14647012050793696116740),(885,1783450743219552262),(886,15089733908562725355524),(888,309521584181328967794074017837),(890,136349643374632),(891,13134626778165298102317),(892,1751925545827958790),(893,3547421),(894,111225344855152483302219793),(896,3252489),(898,100615582302248),(899,139100972982316),(900,1765436344710070278),(902,125907840032812),(903,1116981778298609784),(904,855787295844098092),(905,584362711161498060632718368812),(906,945846945583946652945073709115),(907,7969876229490519842909),(909,3252503),(911,1044961021389996076),(914,819748051987382316),(915,109959216758856),(916,15827855906080555753498),(917,13903864545800483934175238),(918,1085493418237698092),(920,109963377582152),(921,109961431425096),(922,15532708014096953131058),(925,109959283679304),(927,3547433),(929,1139541563380900010),(932,2535603292888877971567018068181004),(933,3547437),(934,139102986403884),(935,15237474527328661594185),(936,8892402629993032368172),(937,100615582777446),(940,129205367980134),(941,842266049990410284),(943,66497856896837420581224476),(944,3547445),(946,3547447),(947,3383611),(948,68915708531563079639236636),(950,113945243463828611589767188),(952,3547451),(954,132507056930860),(955,19042721724462630468452358),(957,1080961228623568941),(958,100065759666200),(960,3252549),(963,1693419987123494985),(964,103367511445549738097106975),(967,132503433322622),(968,3449161),(970,3514697),(973,1783483732595408962),(974,111225787599524400567001129),(975,11068555393317841739805),(976,3481969),(977,3514711),(978,111225344864159681215012912),(979,3383639),(982,16980090924),(983,1769972933713297474),(984,102815679381548),(985,139099563622444),(986,136351657033848),(987,314474553374916524219818278957),(988,102816619503644),(990,102816619479166),(995,3514721),(996,92369849450536),(997,16711491686),(1000,3449189),(1001,819748051182821472),(1004,99136086636484344456749124),(1005,12685107244),(1007,16980517069),(1009,16174686252),(1010,1139543212245418086),(1012,129757741097004),(1013,89070643478552),(1014,111225344837137533896089645),(1016,110512261242908),(1017,14020097521899197399100),(1023,16107118704),(1024,132503769112729),(1027,309521886412797387749083021362),(1028,1085496718181867684),(1029,13490372633),(1030,13872514559910437724247),(1031,563009331008929812),(1035,309521584181328978790801023024),(1036,102265856663610),(1040,104465886855320),(1044,7379454300749256532008),(1049,3383679),(1057,138550680158332),(1059,1080978822957408400),(1062,100616656371808),(1063,262470491963644309505084358662),(1064,76169705905376451808256097),(1066,263409090428369661284554253295425851805203632515842054),(1069,125906363687014),(1070,139100503146540),(1071,16107044904),(1073,3445638016223782219740277501017369583026413574),(1074,7969817686545534066790),(1076,16174481433),(1077,1085497266058633312),(1080,12819292304),(1081,29689498501127),(1084,2535603294400404379152103252656157),(1086,11585127268431583174698),(1091,30529029805961730265759748),(1092,343044672906628909141491864050386042462237),(1094,118758598451345),(1096,1085493417767387180),(1100,846779545692618896),(1101,16711024680),(1102,92367030714408),(1103,126039371694997502456823837),(1106,12751085601),(1108,163421989087109479419942584324),(1109,2535603294400404365641304639086652),(1110,12282282128),(1112,106391412540682387491233865),(1113,972878135094714470),(1120,16980418656),(1121,113643491687329515422097481),(1125,94019519832167),(1129,132507057823864),(1130,4888650044063829468212016043581537),(1131,103365905424412),(1133,1463728159052103746),(1136,8744810659159710703764),(1141,2576168112700939595334876609830962),(1145,905324140684189798),(1150,139103590490214),(1157,65289373781070560779034777),(1159,20273120547284909334665504747204001817),(1164,12483231802),(1171,2535603288959610947528625515470884),(1172,9150440845103311290470),(1199,139099495530524),(1201,14966546529),(1202,11678261401),(1205,104465886945382),(1210,16980476000),(1211,16643973223),(1212,16980517084),(1213,16980516960),(1223,7010609527556194762855),(1224,1117002665797935145),(1234,106389641527145573267013661),(1238,8892393618947433750630),(1253,8892393618945487437969),(1254,3383655),(1256,1139547061073256568),(1257,2039961),(1258,3416445),(1264,38387453524891685003911241),(1266,1085471975143628953),(1267,15237560108917600305202),(1268,7416352313939464454240),(1273,945856314463810666059197759590),(1274,3449209),(1280,16712007833),(1281,99139296414992465398530115),(1282,14093884498194169970750),(1284,125907571646627),(1290,2576168112700718175857000131002448),(1295,594277717746996138682736648340),(1298,129757943210185),(1299,136904768561305),(1300,127558718398628),(1301,125907571646628),(1304,136350314561656),(1310,3416421),(1311,905319193217540233),(1326,208915598770235),(1327,1711437685778554909),(1329,623996742056111843916250382356),(1330,16979435613),(1332,1117018613012013176),(1338,12550856854),(1339,16711753897),(1340,15705350341),(1344,1031445275444060308),(1346,14093884496543493054526),(1355,106389641527148872540069905),(1357,1117018059966849061),(1358,94905362591999278646181930),(1361,14020097521899197530172),(1366,12550856870),(1371,208915598639163),(1372,1085496718383685828),(1377,127558718136453),(1380,309521886523486867637536489532),(1381,104464947290257),(1383,125907571646617),(1397,94906986175694842307764274),(1398,106389641527147772021833753),(1399,1085478023397187686),(1405,14966800539),(1411,14020088513050473963580),(1417,2535603292889062655211325952065584),(1423,4686036011203013943341),(1427,14020088509750864994333),(1435,16644489257),(1436,13872496541113680330839),(1439,103367511445551387431854150),(1440,100066833662006),(1445,8560262142083443261509),(1446,132503903215776),(1447,14093884494344469569567),(1448,111225344855152483302449200),(1458,12215189625),(1463,12215058553),(1468,1139547061072363564),(1472,102264782921786),(1478,13872496542763753201752),(1483,11275534457),(1495,13208440776058035019814),(1504,2576128492272046993798200480104454),(1505,1080973869852729385),(1506,14093884496544566927422),(1513,14093884482798926413883),(1524,1117023015084687404),(1525,16980517101),(1527,107598678099292685909925924),(1528,14093884496544566927454),(1529,14094316844858177626215),(1533,128656552034344),(1534,4259615216634763967248433248561690547450937350),(1535,14093884494345543311407),(1536,15237560108917600051250),(1542,14094316844858177667134),(1546,136355146989688),(1558,11363757354887198122004),(1560,2535603292889062637183731960750121),(1562,2535603292889062664220725840838716),(1563,14093884496544365551703),(1567,2576175539736601717350269737992240),(1573,104466155389086),(1584,14020088508101597437981),(1585,15237474524030059487254),(1587,11621998270470528188466),(1590,851280388755390492),(1591,15237542081323072151622),(1592,292183169190877665041144479814),(1593,2535593389368157999788778764943420),(1597,11437661439066603184166),(1598,1031434827398979717),(1603,106389641527148872540430368),(1610,2535603292888878138225496202870864),(1611,812122821726039217393512292360),(1612,279805582334304714428468559919),(1613,14130777986341454839868),(1620,14020088509751939129404),(1621,13577312601638340780073),(1622,38387564200845929960104009),(1623,132506990715081),(1625,16711983273),(1626,132506722279588),(1627,8892362086603887812806),(1628,2150175607069896720337866078683142),(1629,4685981958111478079561),(1637,14020088509750865256508),(1640,38388006967746293205008420),(1642,12752125985),(1643,14020088509751536091181),(1649,1139539913710534820),(1652,120960776175637),(1654,118779396900493377734230020),(1657,108203214755541699262816303),(1660,13909417057456940220476),(1661,106390158035981287140491293),(1666,12215189529),(1668,16712007879),(1672,12987449133546267705432),(1677,14093884482798926389303),(1678,761192459732680849),(1679,8560320671284265689221),(1690,309519165960682791220285775897),(1693,1638599),(1698,14093884498192760496190),(1701,9298276037813899034733),(1703,93394131737694472273100836),(1716,8449581673792694198408),(1719,136345952133193),(1720,16913465461),(1721,7379454300748182659112),(1724,163418362088262686699541340166),(1725,72542928694232192385818678),(1726,1630311),(1730,38388006967746293205008432),(1731,13208400242012188368963),(1732,1116985073611890761),(1734,314473646680619381538012463166),(1740,13134604257418583777347),(1744,1031445275443667077),(1745,74961850415803443956621432),(1747,103367511427536988922372166),(1751,13208620927740382339173),(1752,900812292034994279),(1753,108203214796076295335501894),(1757,14020097521898996146236),(1767,12483739699),(1772,309519165702428374188352053273),(1773,102262970998904),(1776,104465886912675),(1781,107599010176718108034105380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2435190 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2406480bd0ed9 0x14ec45c89030d16 0xc60e886bf0cd6 0x1bf42318789077d) (w 0x20cc3d08609150a 0x204c40d84990f4e 0x131c2378b390cae 0x18ac2b786750cd6)) (q (w 0x171400181d10d7e 0x23e0028017001e 0x11a018c7050061 0x23dc4b88047861e) (w 0x142e2808f0062 0x5c315856f0cea 0xc6015800f0006 0x22fc4788007008d))) (q (q (w 0x5c01580311286 0xc418680168063 0xac406b8b6e8063 0x11e45c8903082a) (w 0x136c047c77b0725 0x105436a84ef10e2 0x105c00381a711a2 0x3c4007862b0006)) (q (w 0x3c2023c017008e 0x11c45f88f1000e 0xc3401880170056 0x33ec4274031802e) (w 0x2f0464381590e56 0xac187842d10e6 0x2fbc37e8283073e 0x1f1c3d08d990dee)))) (q (q (q (w 0x207440d8833147a 0x10b432b8813102a 0x19ac2e284790baa 0x19d40e8862b0ade) (w 0x140078003002e 0x211c674876c808f 0x12d41c487d30f0e 0x22e44818309082a)) (q (w 0xf1c315856f0b8a 0x5c0e88417034e 0x11c0158005001e 0x242c20a80b4812f) (w 0x105c04b800711a2 0x11c00183c7034e 0xc3400b804701e2 0x12018c031002e))) (q (q (w 0xc400b8003163e 0xcec255815a808f 0x14007873b0fe2 0x140998031002e) (w 0x1a6400780170cea 0x37aa04bc0030062 0x2c4c0dc84251696 0x179c0fc82a30452)) (q (w 0x20ac2c187d10012 0xcec0698b070102 0x171402f87f113d2 0x18ac2b780050cd6) (w 0xc434c800f002e 0x25c20b81a70006 0x102405e806c8103 0x2d943328ac9185a))))) (q (q (q (q (w 0x2c7c28283371a9e 0x1714399808103a2 0x18ac2b78675000a 0xc434c800f002e) (w 0x7d4198406d8006 0x14583869b104a 0x1a6400780170d12 0xc419b80030062)) (q (w 0x2e5c00b83a5008e 0x23da023c06d002e 0x5c02384730056 0xf1c00b847f000e) (w 0x19d40028133008e 0xc434c800f002e 0x1edc462400f8006 0x5c002800f066e))) (q (q (w 0xc3402380030062 0xa5c013400f802e 0x4ec38387b30346 0x5e2fc83e507da) (w 0x5a015c1f90bdd 0x5e3f187ad0cba 0x25ec018c3df1331 0x25ec44d88d1081e)) (q (w 0x9bc12a404790be 0xb0c2be896b029a 0x94c409406d84ca 0x1b4283888b0f0e) (w 0x221434d87b11102 0x19bc44d800f061e 0x11c001885f000a 0x275419c8aa280db)))) (q (q (q (w 0x17fc26086cb106e 0x21ac15d843d0b66 0x19d4036809d0562 0x11c34c80050cde) (w 0x217c00782c30006 0x20630a875080db 0x1b644d806d0de9 0x13ba040c5970101)) (q (w 0x204c24f8833181a 0xe2423987870582 0xc6420b869911e2 0xe4c1a98649064e) (w 0x1c00182c3034e 0xc14002854b001e 0x20412d8172812f 0x69c0038097001e))) (q (q (w 0x69c1454097882e 0x1a6433789e6813b 0x1428382dd0006 0x13bc0bc84da8157) (w 0x8e205ac4170006 0xb740f981f118ce 0x1ad42dd85cd0896 0x2ac41280b5093e)) (q (w 0x1a64337850712de 0xc9c00180070632 0x69c1c983530c92 0xb7404e80970586) (w 0x3c09d83cf0172 0x20460a40ab800a 0x14a431f87270156 0x69c12d809d012e)))))) (q (q (q (q (q (w 0x11c44d806d082e 0xa2023c00f10be 0x2a443d4029833a 0xa2036c04710be) (w 0x18ca014c00f0b6e 0x1f8c5b28081870a 0x11c44e885f001e 0x2b22023c06d082e)) (q (w 0xde4440832d08fe 0x1a64007869b061e 0x19d43448047000a 0x974006406d8006) (w 0x1e840af80a2812f 0xd413f87671066 0x115c6c28825105a 0xcb452e85490c0a))) (q (q (w 0x168c0258dcf0f96 0xafc04b83190d36 0xc00285c100da 0x3c4036c047001e) (w 0x25c3648842813b 0x1b6007806d013a 0x3c0d387b30819 0x2b242398388813b)) (q (w 0xc6419c83050e66 0x2740018699000e 0x11c03680050052 0x1b143e982488153) (w 0x3c0d380070fb6 0x145c06588868157 0x4640ea8a63014a 0x2ffc32d82c7022e)))) (q (q (q (w 0x2ac48c835910fa 0x20ac3b388330fa2 0x1a6419c8dbb104a 0x25044cc82d50cde) (w 0x352c496886f0c7e 0xa418c87b30152 0xc00281a7000e 0x1b44e984d1001e)) (q (w 0x1a6a036c0470c56 0x1b404c800f06f2 0x1b404c869a8153 0x28c302896a8157) (w 0x1e84293815f0e2a 0x209441687671066 0x220419682d714ba 0x2a4055830f1082))) (q (q (w 0x19d42ae80f10b82 0x1b40238003000a 0x1b244cc40a9801e 0x2254006880a8157) (w 0x26603680990152 0x27340fd8daf08b1 0x2c1c18288250e4a 0x3c15f862b0672)) (q (w 0xc34c8005000e 0x2763f889d3013a 0xac2f781ed08ad 0x274055870f0672) (w 0x140d387f113d2 0x17c4e9800f0006 0xae023806d0132 0x2e5a02fc7ad086d))))) (q (q (q (q (w 0xc0c45c406d8056 0xac43d806d012e 0x2d943c3870480db 0x22fc014889f102a) (w 0x17c46886990c56 0x274c4678003001e 0x11c002802b00da 0x40408b81d48053)) (q (w 0x2f432d8a9d00e6 0xb140d283530162 0xbe42a283d5010e 0x1f2410187530016) (w 0x17fc302860310ca 0x1e840af85270146 0x20b43b388330ec2 0xb5c52e88251062))) (q (q (w 0x2d942fb88bb065a 0x19bc42288bd0052 0x3c02f88d10b82 0xc33a81a7082e) (w 0x1b44e988cf0aba 0xa602380050056 0xa4105825d0dcd 0x11e0918a308057)) (q (w 0xa202fc30101d5 0x24c375406d861a 0x1d4c3748bff02be 0x17dc06580c31232) (w 0x2cdc3b3883301ea 0x209441586650a16 0x33442e08dbb0d6e 0x21bc4968a9b000a)))) (q (q (q (w 0x3c19c80fb13a6 0xcf204bc0030d32 0x173405240998492 0x69c04b805e813b) (w 0xac4e9806d0156 0x1f8c0408029001e 0x1b405580971326 0x69c20b8029001e)) (q (w 0x1da2014c02b13a6 0x8f42db80d10ebe 0x3c01581a70052 0xd6c3068a048053) (w 0xafc0fd402b8cea 0x1c42e88d080bf 0x1ecc1a4406d834e 0x186c1be408196ca))) (q (q (w 0x1d40234097840a 0xc14439404782aa 0x296257889680eb 0x2a648089d310fd) (w 0x274c42040ab8602 0xc3405540b190de 0x2d609d88ce8157 0xb9206bc00f13a6)) (q (w 0x2214445842d0abe 0x160433185c11a12 0x35c44a856d10f6 0xa400280a50d32) (w 0x35e00180ab0632 0x2ac182813b1171 0x1df406b80ab801e 0x16dc3a640d781ae))))))) (q (q (q (q (q (q (w 0x35c06fc4bb001e 0x38600783ac81af 0xc0405a40d781ae 0x2ac4e9800f0152) (w 0x2d626386828157 0x19bc2b682d51116 0xa40018699000a 0x2ac44b887f16de)) (q (w 0x2ae07080df01ae 0x24411f813f04f1 0x6440cf85fd0492 0xc2c05540918b6e) (w 0x1cc0a3889881af 0x65c2cb824704f2 0x11e3f185b7008e 0x35402387750121))) (q (q (w 0xc0c05540478706 0x24407780248123 0x2ac00185b70052 0xc3c0554091801e) (w 0xa4342800281ab 0x151c03580be81bf 0x226a035c663005e 0xa4006800301de)) (q (w 0x35c05580d50122 0x22fc3e589408123 0x2fe18288ee8157 0x243a06ac30d1179) (w 0xe6c1cc892f0d32 0x3ec44180030052 0x23bc16a80050ce6 0x15bc57783a481af)))) (q (q (q (w 0xce443c88ab0a96 0x24400286990956 0xa420480030cea 0xc3c02186890dce) (w 0x1c9402f404396de 0x3842bf88f081c3 0x116207ac84b0122 0x3de5d781ed0e4a)) (q (w 0x22ac2a580e10e65 0x1a64255833910f2 0x19d4048800f000a 0x2d9401484090006) (w 0x20cc07a40e1860a 0x1e8440e87c71026 0x5c2b7868b1036 0x143358029001e))) (q (q (w 0x273407b80030cea 0x15bc42f868b1026 0xafc0708903002e 0x3c2048b65060a) (w 0x19d4002866b0d12 0xc3402180290006 0xa42638434802f 0x3d654b80e18006)) (q (w 0x38207bc46f0281 0x2d3c382846f0142 0x20cc3e380df050e 0x209441787670f4e) (w 0x19d42558a5f1156 0x1a94014830d000e 0x2e416b832b0006 0x14048800f07ce))))) (q (q (q (q (w 0x1e8414080f48143 0x206c3d388330f8e 0xd6c1ae8813103a 0x11bc26380db1672) (w 0x29c2b7885f118a 0x2e443980a111a2 0x24400783e7061a 0xc33a80050cd6)) (q (w 0x1c17480ed0052 0x1c12050c043002e 0x297c1ba40db861a 0x11bc345881513aa) (w 0x19d4335809101b6 0x152c00380290006 0x3c05082b7000a 0x2fc00bc0170086))) (q (q (w 0x220c00380d48087 0x5e00b8043061e 0x2214021c11f1115 0xa44e9889b0cc6) (w 0x11b41e540a18006 0x1c3c064894112de 0xafc01487db0eb6 0x2fe0018017001e)) (q (w 0x2fc05c8d1b12dd 0xc0c0508895119e 0x20bc41987c70602 0x1a642558a5f104a) (w 0xc00b80910052 0x347401340a1800a 0x2de460a82470646 0x79418188950e1e)))) (q (q (q (w 0x233c4cc82bf0eb6 0x3c3ed80a10122 0x1f2c0d44027802e 0x225a05fc00f0fb6) (w 0x9c4e980bf0606 0x4f402f40278142 0x17e00b800f0192 0x174236812d190d)) (q (w 0x1f1c18b805f0156 0x346c41f883d0ee2 0xc0c44a896f098e 0x233c4cc87ad00ce) (w 0x28416a8029001e 0x2e41ac832b0d4a 0x5c0028091004e 0x1f2c43d40278006))) (q (q (w 0x9e01389d30606 0x9a02fc70f04cd 0x3c1f540278602 0x2a407780ea8143) (w 0xc01480270153 0xce44034027802e 0xa44cc86990956 0x19cc00183190122)) (q (w 0xb5400280270a0e 0x1c4402f40ab802e 0x3c3d6888d0492 0x23aa02fc0170912) (w 0x24402f80b90d4a 0x1428386730632 0x19c30288cf05aa 0x9c00780ab0f5a)))))) (q (q (q (q (q (w 0x5c18188950006 0x2ac3d6806705fa 0x5c0018029001e 0x60a02fc301004e) (w 0x2c434c8a5f0b82 0x2440078303014a 0xc0148507002e 0x2ae002889b0a92)) (q (w 0x3c2ce84b70be9 0x2fe03083f10163 0x17c180800f0156 0x5c01480a9004e) (w 0xce46ec40278006 0x17e0488029000a 0x2344058806117f5 0x198c43d88bf00be))) (q (q (w 0x274c44d800f0922 0x214202fc017001a 0xa400188d114ee 0xe405140619136) (w 0x137c41987a10f8e 0x20b4417803504fe 0x361422b85c1104a 0x1a64255833914be)) (q (w 0x18142a480a100c2 0x14006889b00be 0xc07d80910052 0xc2c01ac017001e) (w 0x259202fc0270073 0x12244798111012e 0x20c43b082e7017a 0x19cc16b802914be)))) (q (q (q (w 0x2441f380b90656 0x3c0018035039a 0x3341294061800a 0x1844a08567013a) (w 0x1a9443780fb1326 0xb9c06180cb104a 0xa452f88310ec2 0x2e4195867305ae)) (q (w 0x73402f889507ce 0x9c0488005006a 0x18600b800f0006 0x170428582851151) (w 0x30c03085610d6e 0xa1c5a782e70196 0x1d9c41987610f42 0x297c4128831105a))) (q (q (w 0x73433980fb0052 0xcac352886f006a 0x22541f380b905ae 0x9c002809100be) (w 0x18600b800f0006 0x21942bc824112c9 0x17fc1a9892909ba 0x2e43528c3717a6)) (q (w 0x25bc002809107ce 0x12245bc80030052 0xb9a04bc00f002e 0x25c41f87610226) (w 0x734339848911e6 0x2e416b832b006a 0x3c002809107ce 0x2444318002812f))))) (q (q (q (q (w 0x30da04ec02908da 0xc352802900d2 0x47a034c01712de 0x1a441e87c7026a) (w 0x2504236809d05ce 0x25bc2b084c7012e 0x26643d68067014e 0x2e419582d700c2)) (q (w 0x21bc02f889507ce 0x19cc07d80910052 0x9c01a81cd0416 0x1400b800f0006) (w 0x26c3e0804280c3 0x221405285c10956 0x244014805f0ada 0x274c0028035039a))) (q (q (w 0x9c030806b0cc6 0x3c05f8003002e 0xf7407e82fa8087 0xa40be84e7084a) (w 0x17dc06c40618912 0x131c1e4835300c2 0x141c339896f1afa 0xce4493839d104a)) (q (w 0x140e684ab0d32 0x24452f882f0f8e 0xd418588950052 0x10c00b800f0006) (w 0x8c4a04061804e 0x20bc3d387c700c2 0xce452f8927104a 0x24401486990956)))) (q (q (q (w 0x9c01a81cd01f6 0x10c00280170006 0xb5c05a896e8047 0x2441a180b90d4a) (w 0x19c01480050ce6 0xc00780170f5a 0xa402f88948053 0x9c00b80231332)) (q (w 0xce466840238086 0x244002856d014a 0x73402f8003002e 0x10c0028027006a) (w 0xe050802313a6 0x274c441803901ad 0x2fc0018017125a 0x162888003801e))) (q (q (w 0x3e2e4833b1545 0x1d7c57d8a1f09e9 0x3442db823d02a2 0xa00bc1a7082e) (w 0x7e42a140238d9e 0x15dc56180091a76 0x8f2013c003159e 0xeca014c49f0666)) (q (w 0xd600188910bd2 0x91401cc6270a89 0x17e48585fc8087 0xa030c9cb0005) (w 0x163c00140698b16 0x2461d5800280d7 0xa04bc5890005 0x14ac001409b8a5a)))))))) (q (q (q (q (q (q (q (w 0x2862928002813b 0xa051c3b50005 0x16d400140a58be2 0x2a62c38002814f) (w 0xa055c1e10005 0x178400140b18bbe 0x2e62ec8002816b 0xa05fca250005)) (q (w 0x1f9400140c99966 0x35663e8002819b 0xa06bc9d10005 0x1c3400140d99452) (w 0x38647e800281bf 0xa075ca790005 0x338c00140f58be6 0x41e657800281fb))) (q (q (w 0xa089ccb70005 0x3684001411d9ad2 0x49e6d180028247 0xa010c0210005) (w 0x1cb4001412d89ee 0x4ce00283fe8263 0xa09ac9ad0005 0xfdc001413d8ae6)) (q (w 0x5065408002827f 0xa0a1c6250005 0x1400d41458aea 0x51e55c80028037) (w 0xa0a4c5a50005 0x28ac001414d9a3e 0x55665a8002829f 0xe5a0abc3a90005)))) (q (q (q (w 0x17b40014159800a 0x576504800282b7 0xa0b0ca690005 0x76c001416991c2) (w 0x5d638f800282e7 0xa0bec2cf0005 0x141e8417f8fd2 0x60e5f48002800b)) (q (w 0xa0c8c8d30005 0x78c001419783be 0x1960328002833b 0xa0cfc1b70005) (w 0x62c00141a584fa 0x6a615980028317 0xa0d5cacf0005 0x202400141b190b6))) (q (q (w 0x63e0c78002836f 0xa0dcc2950005 0x1d0c0014195832a 0x6fe2b580028377) (w 0xa0e1c3af0005 0xf4c00141c59182 0x6760ce80088007 0x1dda0e4cbc31051)) (q (w 0x1d942d541cd8622 0x2f0c0e4885e83a3 0x1a6c0138b648393 0x8f40a0801683a7) (w 0x233a00bc41701a2 0x1a6c0e98b37004e 0xfa434b8884804f 0x27405a83f083ab))))) (q (q (q (q (w 0x25e04b846683af 0xfc2055c0ab0011 0x35c0ad40b18162 0x3d607a800883b7) (w 0x10a058c0a50161 0x10e004819f0406 0x29e05380b517f5 0x1664074817d0005)) (q (w 0x1a6c0d886e68007 0x2d409e868e816b 0x5f652f83ac816b 0xc343e481730085) (w 0x1c0ad817f1a76 0x10e01380b5006a 0x1c021830d014d 0x33e2021c027016a))) (q (q (w 0x72442f868b0b92 0x34ec399813508e6 0x231419b867502b6 0x29e05a8007061a) (w 0x102426384e51019 0x1c18688c50d32 0x11cc399415b816a 0x27cc2a381450d16)) (q (w 0x105c0d388650f92 0x20ac41989f502b6 0x29c2d98aa3104a 0x10c19b830d118a) (w 0x19d405a80070d32 0x1c2021c0271ae2 0xdd2038c44305a2 0x2d401380070086)))) (q (q (q (w 0x50c4f9819c8087 0x12ac08f8941028a 0x20bc1d688330f8e 0x19fc34c817d104a) (w 0x9c01a899312de 0xe2053c0431332 0x80c0b982451a76 0x1d4c51880870316)) (q (w 0x29c20b81a710ca 0x10c05a8027006a 0x16cc64d8c36806b 0x34ec29e81350bfe) (w 0x1a644b7813f037e 0x51447983e28073 0x250404880a78912 0x264c6188425085a))) (q (q (w 0x65434c80b50072 0x2140384039801a 0x2dc0978d7880e3 0xaac32d880f0e92) (w 0xb5c03889930b92 0xd4c1b381ad1232 0x21943a989291462 0x71c01c8417034e)) (q (w 0x19c434c8035066e 0x21bc4968999001a 0x9c05a80ed0086 0x258c30f8686806b) (w 0x16dc0a8807717f6 0x21e424f80d10336 0x102445d869f0582 0x2d41f380fb061a)))))) (q (q (q (q (q (w 0x6e400181b10392 0xcb440c400386e6 0x2d41f381b10006 0x24a40c1817e8007) (w 0x9c01a83730006 0xe61ba89988007 0xe01381b10006 0x29d407380f302dd)) (q (w 0x10e1b980b50f7a 0x37843e4848b10c9 0x1bc439984890286 0xc3445d88c508de) (w 0x3ec05a81b10ffe 0x10b40538940816f 0x1a7c0518c31084a 0x264c48c8929032a))) (q (q (w 0x2d419b80b7001a 0x10c6b883730926 0xe401a80270006 0x17a001c0270362) (w 0x10ec05a81b10372 0x1d641c980eb0db2 0xdcc0018417034e 0x9c0d88035016a)) (q (w 0xa01ac3eb0007 0x2c435d403981c2 0x1b8446240438006 0x1ffc336830d0e66) (w 0x10c22980cd093e 0x2d40e981b10006 0x21436d40398072 0xd40f384d902da)))) (q (q (q (w 0x74c01c805f8362 0x16c417a85448073 0xc01c81c4810b 0x1b0c22688b28073) (w 0x2d41b383411252 0xe4001802701ae 0xd4c6f08084814f 0x285402e809d0bfe)) (q (w 0x10c24f84530af2 0x131c05389190d4a 0x10b44b7846d01f6 0x34ec06b81351326) (w 0x9c0ed8941006a 0x9c02f80390006 0xc01c80d712ea 0xc09e8a008007))) (q (q (w 0x17240ec4003816a 0x264038833c804f 0x18cc0a68242806b 0xe616681a90c92) (w 0x5ea021c0a50d29 0x1762fe812501ce 0x17e035819701b1 0x1ae0ae80ab029d)) (q (w 0x2164b182990641 0x1b9a04cc191020d 0x8c0eb40a580d6 0x16dc04880d100ee) (w 0x51c0b440238336 0x24424480d1020e 0x6ac5b240778152 0x28fc10088ac814f))))) (q (q (q (q (w 0x44400480e700b6 0x122406880cf0216 0x9b2054c19b014e 0xd9c26b838b06f6) (w 0xdd2055c1890336 0x2a405240b18292 0x8e01180a48153 0x1cfc020c0410425)) (q (w 0x240441883dd06e6 0x108418086b3084a 0x71c33c82ab0b92 0x1c5c6be8993032a) (w 0x12240488077021a 0x8c001833701da 0x29405489990ce2 0x62c36f845c8047))) (q (q (w 0x1de04882b1047a 0x233a054c06b172d 0x7f41f8406b80d6 0x12d4241841b087e) (w 0x2404158823d09de 0x55c4c986790602 0x19c403b833700d6 0x8c0d080a91332)) (q (w 0x8f40a0406b8006 0x8c035848f01a2 0x57402b80088047 0x121c0108009823a) (w 0x8c02bcd7d0043 0x8e01189d30006 0x9e0018551004d 0xb3406a830f0fd5)))) (q (q (q (w 0x17c19d802708ce 0x8c255897708fa 0x1bd4001815d0ce2 0x9e01886e70416) (w 0x10941834031814e 0x20bc2a387c707b6 0x11bc2558a5f06de 0xdfc074405f8672)) (q (w 0x151c2a880bf10be 0x312a035c0030046 0x29d455680e71196 0x1ac43c869f1176) (w 0x244244805f06e6 0x23142378d7d12ee 0x9c01880070672 0xc618680030046))) (q (q (w 0x2cdc02fc1ab119d 0x191466a84e680d7 0x264c0838113084a 0xd4c41987c717e2) (w 0x131c1e48825105e 0x19c425586990fe6 0x263a03bc0030672 0x2a600183730fb6)) (q (w 0x2740e181731461 0xf7204ec1830122 0x20c4212873f0082 0x71c63082ab0b52) (w 0xdcc04c8993013a 0x12240ca806b00ee 0x17c19c84ab0122 0x9c011803112de))))))) (q (q (q (q (q (q (w 0x9a018c0031afa 0xc01889990162 0x9c02b8002804f 0x22013c02713a6) (w 0x35f437380270562 0x55c3ff40098006 0x62c18687c88063 0x732020c0030292)) (q (w 0x2fc45e2812902c6 0xab415288330716 0x30fc42288250546 0xcec2e48679001e) (w 0x15402d88710082 0x1a6401381a70046 0x52401885510c0a 0x3e00180a705d2))) (q (q (w 0x10419d85c91869 0x12cc1ee80d3084a 0x8c0488d7d001e 0x181434c8027091e) (w 0x3e00180310aa2 0x233c4c986790139 0xce4001814902ae 0x19c40048023001e)) (q (w 0x12142fb805c801f 0x69c020c3730876 0x8c0a480a700ab 0x2cda02bc003004e) (w 0x9c0a488cf00aa 0x8c004800f00ae 0x1c020400f8006 0x2c40044023834e)))) (q (q (q (w 0x26001800f1332 0x9c004806900dd 0xc0c185863e8013 0x714004400f912a) (w 0x34425d845c804f 0x15605380a48083 0xc003834108e9 0x1c1407b88ba80af)) (q (w 0x15c1868003000e 0x29402a80090cda 0x64c047405b8062 0x1761b981e709b2) (w 0x18ac02d805f87d6 0x2402a80070062 0x5243464031814a 0xc44808003014a))) (q (q (w 0x35c0bf80f480ab 0x464394405b8122 0xd741ad884f0946 0x18ec2dc84330296) (w 0x16c155879f0c6e 0x20ec3b8874b0f42 0x1a9461b883f107a 0x25bc48c84c705ae)) (q (w 0x244244804100ae 0x24b443780a50012 0x181402a800d0aaa 0xc01881571326) (w 0x154003815700be 0x2601380a50012 0x35f40348a270041 0x89a004c0030012))))) (q (q (q (q (w 0x9d4039861900c6 0x4b40cb827b0146 0xb3400485b701d2 0xcdc61a40218006) (w 0xeec00240278b92 0x213c47b8781085e 0x57c0158cd70f36 0x27543ca84a1094e)) (q (w 0x20741b787671066 0x54c1938813102a 0x9410a88ed18da 0xc142ab88ef1096) (w 0x241a487330812 0x96001822b0cfa 0x25c012816102a9 0x9634d8d7108ce))) (q (q (w 0x54407f84b900f5 0xb2c0b5817100a6 0x34446b838f0112 0x1cca015c13b0336) (w 0x2434c8027085a 0xd2400185510c0a 0x266410f89008063 0xac19f80311232)) (q (w 0x1a6c6b880250276 0x155c0a940258006 0x297c415873313ea 0xd24001867d0012) (w 0xf2417685008057 0x20943d3846d0776 0x26644b7800314be 0xac48080091282)))) (q (q (q (w 0x96012869b1ae2 0x9601287b516ca 0xb343ef8423031d 0x24233809717d6) (w 0xc146bd402b8006 0xc015862b0012 0xc004802b05fa 0x1ed40128b650063)) (q (w 0x13a2012c0250062 0x3433683a5094a 0x2401280070416 0x5cc05040318006) (w 0x14e01886e68083 0xce41b7830d1ae5 0x15600185590956 0x1544a184a512e1))) (q (q (w 0xc0048d71075a 0x9e43b88aea80ab 0xb5c6a28073107e 0xe2c48c835310e2) (w 0x66c2db804707ae 0x3a43f1869912de 0x61c0c08496808f 0xce42058c7118e6)) (q (w 0x183430580470956 0x35bc1dd84c713c2 0x25044c9896f1b12 0x154437892d1332) (w 0xc0048d710cfa 0x1560048732808f 0x36a02bc33f0155 0x154001805b894a)))))) (q (q (q (q (q (w 0x1a61d3800280bf 0x1244278095169d 0xeec33e80690f1a 0x2784305860d098e) (w 0x109c64a40698006 0x1a2035c5d3094e 0x19f419b83bb18e6 0xc34c84c700d6)) (q (w 0x102c0c0836280d3 0x1a448c80570792 0x182c03587af0ee6 0x131c4f08c730c1a) (w 0xcdc6c48d6f0776 0x18fc4c9896f0d32 0x21bc49689991282 0x14c6b8804700be))) (q (q (w 0x94174867d0012 0x1a4a023c0030062 0xbf40018009061a 0xc0188009008e) (w 0x11e00483a48063 0xc336805b00a9 0x9340d980fc80af 0x2b404381a3055e)) (q (w 0x2c136864f088e 0x1c00481bb1196 0xc3ef897917d6 0x16e3a780028017) (w 0xc0f7850f035d 0x1b941ae870880bf 0xb5c06580c300fe 0x1964281856880d3)))) (q (q (q (w 0x12402f80690202 0x1d843b8805b0f1a 0x1ac400585ff07c2 0x15e448c81c705ae) (w 0x25e404583410f5a 0xeec263899300ce 0x25bc6b78d891976 0x21bc49689410c7e)) (q (w 0x24029800700ae 0xc018802505d2 0x960158b648017 0x111a018c30f10f5) (w 0x65c098806102ea 0x2e5c0748009012e 0x144c0574049807a 0x2404b82cd0726))) (q (q (w 0xf40058373172e 0x130468840538d36 0x16cc0f387c7031e 0xc340ec881d0062) (w 0xcd433b84ab0d16 0xe942ab83df0006 0x12434d8053007a 0x19b4005800903aa)) (q (w 0x185c0fb40318006 0x25c166839311aa 0x259201ec0030012 0xb3401e88d50c3a) (w 0xf60018009012e 0xfc005803116ca 0x1263c787fe807f 0xc60058031007e))))) (q (q (q (q (w 0xc44c988691129 0x1e3c01e87b4807f 0x2c0188993007e 0xc201ec2170063) (w 0x2c01e8049004a 0xc401587b4804b 0xc2c09b402b804a 0xac006878f007b)) (q (w 0x2c01880251326 0x88c30c8272804b 0x1b141b8805900e6 0xafc0cb819b0b6e) (w 0xa8c20e402b8006 0x134c6798c988063 0x19840c087bb109e 0x94427584e10f5e))) (q (q (w 0x72c6548ccb10f2 0x154422d83390956 0x275440989cd085a 0x1e5450187c7102a) (w 0x19dc33688c3103a 0x205a01fc00308f2 0x172437888ed0062 0x66c0158349060a)) (q (w 0x15423c8075007e 0x3b433b80090416 0x2c34d8b650006 0x229431e4031804a) (w 0x11e42a883f9134a 0x20743e38795085a 0xfe001881b0f42 0x1bfc4d281810df1)))) (q (q (q (w 0x12659f804d02b2 0x1c0437c80e30b35 0xc2029c04d0dfe 0xfc0024057842e) (w 0x11e42a888f70776 0xc40e8795085a 0xfc59f88da80b7 0x1e9c47b83bb00b6)) (q (w 0x20743ca8a031026 0x2433b866d1186 0x40201fc00308f2 0x1d84008805b839e) (w 0x230c40e8795103e 0x4600186770cda 0xeec3ec8049192d 0x1e543d3847911ee))) (q (q (w 0x204c03a881d0f8e 0x1e843f6820b01da 0x14342a8842d1036 0x19dc33688c313ea) (w 0xc02a88ed0022 0x143401f83710126 0x230c4fa830511da 0x15c32184f100aa)) (q (w 0xfac01286770cda 0x2d94001800b0062 0x4400380468023 0x16dc0b3838a8063) (w 0x220201fc373057e 0xfc18788970de2 0x2c33b87b90062 0x24008800703aa))))))))) (q (q (q (q (q (q (q (w 0x2e02018c003004a 0x116c6308015164e 0x2e3440a89d50062 0x2c004800703aa) (w 0xc3368011004a 0x452018cb97002b 0xa01fc19b0b6e 0x1bc445d404781f2)) (q (w 0xfc0238375061a 0xdcc33b805508f2 0x2c9c40c40498006 0x230c40a89d506ea) (w 0x31202bc0030cee 0x275402b80a90c82 0x11e44618813102a 0x54018804900aa))) (q (q (w 0x9433b800b0cda 0x5610b80030022 0x1e8464388a50c75 0x230c40e881b0f8e) (w 0x19b402a8479085a 0x6d426085ff002a 0x154400883730d4e 0xc012800b0cee)) (q (w 0x56185800c8023 0x11da007c011001d 0x66c00e403181ae 0x1f6c090838e803b) (w 0x34015404986da 0xdcc01f402b919e 0x11a2015c02b166e 0x213c65c83bb01c6)))) (q (q (q (w 0x215425084a712de 0xc076892d10de 0x181c30082ad0786 0x9c58987a70f8e) (w 0xf1434f8825105e 0x233c31f801d1232 0x2504216855301f6 0x172419b8d710012)) (q (w 0x7600189990056 0x2cdc61880471bb5 0xac19b801d0416 0x244a0842d0aa6) (w 0x7600189991ae2 0x171c37f82830df1 0x36cc0098159009a 0xeec64b87d90986))) (q (q (w 0x1384128818112de 0x154c07d886f09d6 0xc25580ed085a 0x1e443d087c70786) (w 0x20ac416882f139a 0x2464593802b904a 0x35c400489410092 0x40201fc01d1332)) (q (w 0xc5c08b812b037a 0x20c375877906ca 0x32ac27582510302 0x1d9c3b087a10f8e) (w 0x2094418882d105e 0x246416b8b270d3e 0x2cdc1808d6f0152 0x24b4437803f0416))))) (q (q (q (q (w 0x35c40048941085a 0x266400e84ab0672 0x1084015403f8006 0x74255803f18c2) (w 0x10b42a9800b1332 0x9400480111282 0x201200ec003001e 0x181c3f681f3051e)) (q (w 0x1be41aa82a50462 0x60402686ff0e02 0x56425489a504a2 0x325c3ec8b3f0026) (w 0xb7c21687950f46 0xae00185530776 0xfe37e8a6504a1 0x12625184a9109d))) (q (q (w 0x52a026c01112dd 0x18d433082eb0b96 0x1f8416f85310a6e 0x15600188030ede) (w 0x128c2548181109d 0x1a1c26084e1190e 0x1fb416f80550bfe 0xc2a9842d1006)) (q (w 0x15e071816480ab 0xfcc222807d0165 0x15c02484e11972 0x22402c81a30442) (w 0x1541a9837706e2 0xac40187ed007e 0x3b4216862b0012 0x154c1dd82df08da)))) (q (q (q (w 0x14a015c00307d6 0x4c0ac85cb0dfa 0x2cfc64b87d90fda 0x1f143d387910f42) (w 0x21bc01587bf0f86 0xdc076842d125a 0x11b431f800d119e 0x25042a983bb05be)) (q (w 0xc448c83eb0012 0x3c07d804d0006 0x94018891905ae 0x4e008801d0016) (w 0x2402015c0cb00b5 0x4c105830100ba 0x44007801d07d6 0x2e00580250c56))) (q (q (w 0x4ec17188710041 0x3e0988443012e 0x952008c5ff0bc9 0x99400182590172) (w 0xe2009c009034a 0x2fca00ec97b012e 0x109441284f51066 0x172419b80271546)) (q (w 0x8600186050d32 0x15c2012c3c109d1 0x28c0db80630832 0x65c32584430006) (w 0x2404b812d0262 0x2e5c3f180e90016 0xda41d2403190be 0x1a6c001800908fe)))))) (q (q (q (q (q (w 0x1a6a018c0250062 0x2e5c00580970026 0x2754081401390be 0x11fc3388b8d102a) (w 0xc00980310012 0x1c4a009c00b01e2 0x6a4221822500f2 0x3c0038197005a)) (q (w 0x1f8c07480970262 0x369c099400f8006 0x27344ea832d156e 0x204c40a88bb0f4e) (w 0x1a6420b868b006a 0x22f42ac81a70cee 0x3c45f83bb08e6 0x2344001800910be))) (q (q (w 0x1b24336885f001e 0x11840008032805b 0xc1447883bb18c6 0x1e04380871b0036) (w 0x32a41f78dcf0f36 0x361c19385b70fb6 0x1d844ea87950d8a 0xd4c26684cf139a)) (q (w 0x204c40f8815103a 0x245c68d8d0696 0x154430280ed0cee 0x600180070d32) (w 0x400dc4730e75 0xda445c40018012 0x318c018c53705e2 0x2e346c68813139a)))) (q (q (q (w 0x445f84730776 0x181433b80090d32 0x202000c0030aa2 0x19b4016800100da) (w 0x445024001834e 0x204c40a883313aa 0xb3431983530cee 0x155c39940118006)) (q (w 0xc33b80090d16 0x2404b80110036 0x81c04d40118cda 0xaf4323839d053e) (w 0x110c24683cd10e2 0x130427784f3084a 0x16cc18288b90332 0x127c4ea87951546))) (q (q (w 0x1a2c1b78815103a 0x156445f84730776 0x19dc00483370022 0x217c3368001034e) (w 0x217c4bd80c10006 0xa8c3d287ae8003 0xbc407283930e72 0x36cc29b850f06a6)) (q (w 0x32b463184ff0a3e 0x1e846c387310776 0x2e34409881b139a 0x18140d386770012) (w 0xc33680070aa2 0x4423987308023 0x460008009000e 0x273463180310a3d))))) (q (q (q (q (w 0x11cc1dd8b8d1026 0x154400888bf0cda 0x9400980010c0a 0xc33b800b0012) (w 0x105c0384001861a 0x18ba008c63310e2 0x110c0c7865100a2 0x2e5a009c2cd06e2)) (q (w 0x2c000869b109a 0x963e983708037 0xe4c04484830721 0x18ac00481a71596) (w 0x119c0098b4c805b 0x2d94009c1a7012e 0x400d8025005a 0x862012cb650016))) (q (q (w 0xb620b80d1047a 0x2435e86ab0046 0x7141ba4031834e 0x6c01280070062) (w 0x2252000c00b0002 0x5634d8001002a 0x6e00183370cf1 0x5e40bb89e50211)) (q (w 0x13bc25a84db0886 0x960d380091326 0x18ac2a98021002d 0x34411e8123004a) (w 0x69c0048941082e 0xc0468d711332 0x264c00787b4802f 0x3c00e868c801f)))) (q (q (q (w 0x5400b89011326 0x88a007c00b0002 0x164082883f03a2 0x1b141a98249178a) (w 0x65c15f81a70fb6 0x31ec082401d8006 0x37c11c807903e6 0x48c0938277035a)) (q (w 0xa41f7822f0b66 0x275443e8ca91546 0x20fc41b87650ee2 0x7448c835909f6) (w 0x1a64302892d082e 0x65c15f86c91332 0xb5407d8003119e 0x1b244cc83391ae2))) (q (q (w 0x7600b8901166e 0x4e428780cb19d9 0x16845fe849b0e6a 0x8424f8481182a) (w 0xcd416a892d082e 0x1b2c41886fb1056 0xd7c1b080fb0c0a 0x40c4128833178a)) (q (w 0x634001886f0d32 0x20cc1528bc506c2 0x209461f84310852 0x19c408185c9004e) (w 0x1814076886f0d32 0x8600183350aa6 0x10543e984490969 0x10c0d38009082e))))))) (q (q (q (q (q (w 0x844cc862b119e 0x240400b800f003a 0x244a08015034e 0x2404180800b0002) (w 0x1f8c008400f8002 0x200400b8889034e 0x4004899312f6 0x3c003800b034e)) (q (w 0x1045184011802a 0x164c0c18065009e 0x834407401d8012 0x1042d986cd187e) (w 0xeec00e80bd0e1e 0x2464196801712de 0x1b241a789991ae2 0x344c880fb1282))) (q (q (w 0x1c31583b70c0a 0x6a003c0030012 0x1c0e289991ae2 0x54007800d0022) (w 0x1ed2003c0010016 0x24016400d8026 0x13b4202400f834e 0x233c2ee87d3021e)) (q (w 0x24040d384170602 0x2c004800d0c56 0x600a80070002 0x1af40e28023001d) (w 0x1c00a81a70002 0x2401d40018016 0x32ec077888a800f 0xc2c44d4007800e)))) (q (q (q (w 0x4005c02f1126 0x2003c003000e 0x44e9800704ba 0x226c3448018800f) (w 0x21410e400d8002 0x1c017836d0da6 0x7a007c0030002 0xc2c4424011800e)) (q (w 0x341443d40138f3a 0x541808b40802b 0x406489d3002b 0xe4c458809e802f) (w 0xa8c06e8c7305be 0x23142168b510776 0x36c443d88bf108a 0xdcc19b85c90012))) (q (q (w 0x2094600869108d6 0x1e4407d82d70d3e 0x1f1c41687a11056 0x11c02583c5105e) (w 0x4400380170192 0xc0008671001a 0x20b43d080090026 0x324023804b078a)) (q (w 0x340088007002e 0x44e980010ce2 0x3244af88d0801b 0x11408d40138002) (w 0x44e9800d0026 0x12143bd8820801b 0x1c064802f06e6 0x344e981a10022))))) (q (q (q (w 0x3244e980150002 0x1f6c007400d8002 0x2754593804a801f 0x2bb42e487c1001e) (w 0x21ec45f81851a6a 0xce425586710192 0x24000800d0016 0xeec3148c70801f)) (q (w 0xc2c442888b085a 0x3ec004800b001e 0x1a44235800d0956 0xc0008007002e) (w 0x14c2005c00113a6 0xc1dd86590a06 0x1425484e2801f 0x1e0c637878d0f7e))) (q (q (w 0xac08081c10dda 0x61406380bb001e 0x12c3b089d310f6 0x258c2ff826b07c2) (w 0xeec0f381b50982 0x22f446283eb085a 0x226c46888bf108a 0x3406480fb0012)) (q (w 0x1a3c2a383730016 0x1c00b869108d6 0x46a001c0030002 0xc00b800b007a) (w 0x412e800113a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h28 h64 h73 h90 h96 h105 h107 h109 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2435190 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,Z1931,Z2807⟩,⟨⟨(R u7 Z316 7),Z3944,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1137 7),(R u106 Z2260 106),(R u57 Z3012 57)⟩,⟨⟨Z581,Z4047,Z581,Z581⟩,(R u28 (R u26 Z1396 26) 28),(R Z2485 u128 128),Z3353⟩,⟨⟨Z762,Z4153,Z762,Z762⟩,Z1597,Z2682,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1015,(R u101 (R u71 Z1999 71) 101),Z2847⟩,⟨⟨(R u7 Z343 7),Z3968,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1177,Z2332,(R u57 Z3116 57)⟩,⟨⟨Z628,Z4081,Z628,Z628⟩,(R Z1497 u125 125),Z2586,Z3447⟩,⟨(R u96 Z800 96),Z1728,Z2700,Z3674⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,Z1053,Z2056,Z2897⟩,⟨⟨(R u26 Z443 26),Z3988,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1220,Z2382,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z679,Z4111,Z679,Z679⟩,(R u96 Z1530 96),(R (R Z2644 u113 113) u123 123),Z3524⟩,⟨(R u26 Z869 26),Z1791,Z2764,Z3759⟩⟩,⟨⟨⟨Z188,Z3925,Z188,Z188⟩,Z1101,Z2187,(R u57 Z2923 57)⟩,⟨⟨Z509,Z4010,Z509,Z509⟩,(R u57 Z1254 57),(R Z2456 u64 64),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z722 7),Z4129,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1572,Z2660,Z3570⟩,⟨Z906,Z1868,Z2786,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u101 Z1936 101),Z2815⟩,⟨⟨(R u71 Z322 71),Z3950,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1146 7),(R u106 Z2264 106),Z3052⟩,⟨⟨Z594,Z4053,Z594,Z594⟩,(R u28 Z1404 28),(R u57 Z2493 57),Z3384⟩,⟨⟨Z776,Z4157,Z776,Z776⟩,(R u96 Z1646 96),Z2686,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1020 u92 92),Z2023,Z2858⟩,⟨⟨(R u71 Z365 71),Z3973,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1194,Z2344,(R u57 Z3124 57)⟩,⟨⟨Z652,Z4093,Z652,Z652⟩,(R u26 Z1505 26),(R (R Z2591 u113 113) u122 122),Z3463⟩,⟨(R u96 Z804 96),Z1750,Z2722,Z3718⟩⟩,⟨⟨⟨Z160,Z3902,Z160,Z160⟩,Z1064,Z2060,(R Z2906 u128 128)⟩,⟨⟨(R u26 Z454 26),Z3993,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1224,Z2389,Z3231⟩,⟨⟨Z696,(R Z4117 u107 107),Z696,Z696⟩,(R u96 Z1540 96),Z2648,Z3531⟩,⟨Z877,Z1819,Z2768,Z3763⟩⟩,⟨⟨⟨Z261,Z3930,Z261,Z261⟩,Z1111,Z2195,(R u57 Z2947 57)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4014,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1341,(R Z2460 u64 64),Z3322⟩,⟨⟨(R u71 Z736 71),(R Z4141 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u96 Z1581 96),Z2664,Z3591⟩,⟨(R Z915 u90 90),(R u37 (R Z1888 u5 5) 37),Z2792,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u28 Z988 28),(R u101 Z1940 101),Z2830⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3955,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1158 71),Z2269,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z598 u92 92),Z4058,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1447,Z2541,Z3390⟩,⟨⟨(R u96 Z787 96),Z4161,(R u96 Z787 96),(R u96 Z787 96)⟩,(R (R u96 Z1656 96) u128 128),Z2690,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1025,Z2030,Z2869⟩,⟨⟨(R u71 Z370 71),Z3977,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1203 u32 32),(R u106 Z2367 106),(R Z3181 u64 64)⟩,⟨⟨Z659,Z4101,Z659,Z659⟩,Z1509,Z2615,Z3479⟩,⟨(R u65 Z840 65),(R u106 Z1755 106),(R (R Z2748 u113 113) u125 125),Z3724⟩⟩,⟨⟨⟨Z179,Z3908,Z179,Z179⟩,(R Z1073 u69 69),(R u106 (R u105 Z2147 105) 106),(R Z2910 u128 128)⟩,⟨⟨(R u106 Z479 106),Z3997,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u96 Z1228 96),Z2404,(R Z3235 u64 64)⟩,⟨⟨Z701,Z4121,Z701,Z701⟩,(R Z1551 u90 90),Z2652,Z3546⟩,⟨(R u26 Z882 26),Z1843,Z2772,Z3778⟩⟩,⟨⟨⟨Z285,Z3934,Z285,Z285⟩,Z1122,Z2230,(R u57 (R u26 Z2953 26) 57)⟩,⟨⟨(R u28 Z554 28),Z4038,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1358,Z2468,Z3331⟩,⟨⟨(R u71 Z745 71),(R Z4145 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u96 Z1585 96),Z2674,Z3596⟩,⟨Z932,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2796,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1000,(R u37 (R u7 Z1973 7) 37),Z2837⟩,⟨⟨(R u7 Z338 7),Z3959,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1171 71),(R u37 Z2290 37),(R u57 Z3106 57)⟩,⟨⟨Z609,Z4062,Z609,Z609⟩,Z1471,Z2564,Z3412⟩,⟨⟨Z795,Z4165,Z795,Z795⟩,(R u37 (R u1 Z1672 1) 37),Z2694,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),Z2049,Z2882⟩,⟨⟨(R u1 Z398 1),Z3982,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u96 Z1213 96),(R u106 Z2373 106),Z3204⟩,⟨⟨Z675,Z4107,Z675,Z675⟩,(R u26 Z1519 26),Z2620,Z3500⟩,⟨Z864,Z1765,Z2757,Z3741⟩⟩,⟨⟨⟨Z184,Z3919,Z184,Z184⟩,Z1080,(R u106 Z2156 106),(R u57 Z2916 57)⟩,⟨⟨Z493,Z4005,Z493,Z493⟩,(R u57 (R u26 Z1244 26) 57),(R (R Z2430 u107 107) u109 109),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z713 7),Z4125,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1566,Z2656,Z3564⟩,⟨Z894,Z1857,Z2780,Z3784⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3939,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1126,Z2240,(R u57 Z3002 57)⟩,⟨⟨Z573,Z4043,Z573,Z573⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2479,Z3338⟩,⟨⟨(R u71 Z751 71),Z4149,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1590,Z2678,Z3611⟩,⟨Z947,(R u37 Z1908 37),Z2802,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3831,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,(R u101 Z1932 101),Z2808⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3946,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1139 7),(R u106 Z2261 106),(R u57 Z3013 57)⟩,⟨⟨Z583,Z4048,Z583,Z583⟩,(R u28 (R u26 Z1397 26) 28),(R Z2486 u128 128),Z3359⟩,⟨⟨Z765,Z4154,Z765,Z765⟩,Z1598,Z2683,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1017 u92 92),(R u101 (R u71 Z2000 71) 101),Z2850⟩,⟨⟨(R u7 Z344 7),Z3969,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1182,Z2333,(R u57 Z3117 57)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R Z4087 u107 107),(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,(R (R Z1498 u89 89) u125 125),(R (R Z2588 u113 113) u122 122),Z3451⟩,⟨(R u96 Z801 96),(R Z1734 u42 42),(R u37 Z2703 37),Z3675⟩⟩,⟨⟨⟨Z154,Z3896,Z154,Z154⟩,Z1054,Z2057,Z2898⟩,⟨⟨(R u26 Z446 26),Z3989,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1221,Z2383,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z680,Z4112,Z680,Z680⟩,Z1534,(R Z2645 u123 123),Z3525⟩,⟨Z871,(R (R Z1813 u97 97) u107 107),Z2765,Z3760⟩⟩,⟨⟨⟨Z189,Z3926,Z189,Z189⟩,Z1102,(R Z2191 u41 41),(R u57 Z2925 57)⟩,⟨⟨Z512,Z4011,Z512,Z512⟩,(R u28 (R u26 Z1299 26) 28),Z2457,Z3317⟩,⟨⟨(R u7 Z725 7),Z4130,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1574 u32 32),Z2661,Z3572⟩,⟨Z909,Z1870,Z2788,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3837,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z970,(R u101 Z1937 101),Z2817⟩,⟨⟨(R u71 Z330 71),(R Z3952 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),(R u106 Z2265 106),(R Z3073 u64 64)⟩,⟨⟨(R Z595 u92 92),Z4054,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u28 (R u26 Z1408 26) 28),(R u57 Z2497 57),Z3385⟩,⟨⟨(R Z779 u32 32),Z4158,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u96 (R Z1653 u92 92) 96),Z2687,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1021 u92 92),Z2025,Z2859⟩,⟨⟨(R u71 Z366 71),Z3974,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1195,Z2345,Z3158⟩,⟨⟨Z653,Z4095,Z653,Z653⟩,(R u26 Z1506 26),(R (R Z2592 u113 113) u122 122),Z3469⟩,⟨Z806,(R u106 Z1752 106),(R u101 Z2729 101),Z3719⟩⟩,⟨⟨⟨Z161,Z3905,Z161,Z161⟩,Z1067,Z2061,(R Z2907 u128 128)⟩,⟨⟨(R u26 Z457 26),Z3994,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u96 Z1225 96),Z2392,(R Z3232 u64 64)⟩,⟨⟨Z697,Z4118,Z697,Z697⟩,(R u96 Z1541 96),Z2649,Z3534⟩,⟨(R u26 Z878 26),Z1820,Z2769,Z3764⟩⟩,⟨⟨⟨Z264,Z3931,Z264,Z264⟩,Z1117,Z2223,(R u57 Z2948 57)⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4016,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R u28 Z1346 28),(R Z2461 u64 64),Z3325⟩,⟨⟨(R u71 Z739 71),(R Z4142 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u96 Z1582 96),Z2665,Z3593⟩,⟨(R Z916 u90 90),(R u101 Z1889 101),Z2793,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,Z993,(R u101 Z1941 101),Z2832⟩,⟨⟨Z334,Z3956,Z334,Z334⟩,(R u71 Z1165 71),(R Z2274 u107 107),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z599,Z4059,Z599,Z599⟩,Z1461,Z2560,Z3397⟩,⟨⟨(R u96 Z790 96),Z4162,(R u96 Z790 96),(R u96 Z790 96)⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2691,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1028,Z2031,Z2875⟩,⟨⟨Z386,Z3978,Z386,Z386⟩,(R Z1207 u32 32),(R u106 Z2368 106),(R Z3182 u64 64)⟩,⟨⟨Z663,Z4103,Z663,Z663⟩,Z1510,Z2616,Z3483⟩,⟨(R u65 Z843 65),(R u106 Z1756 106),Z2753,Z3733⟩⟩,⟨⟨⟨Z181,Z3915,Z181,Z181⟩,(R Z1075 u69 69),(R u106 (R u105 Z2148 105) 106),(R Z2911 u128 128)⟩,⟨⟨(R u106 Z481 106),Z3998,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1231,Z2408,(R Z3236 u64 64)⟩,⟨⟨Z702,Z4122,Z702,Z702⟩,Z1553,Z2653,Z3550⟩,⟨Z883,Z1844,Z2773,Z3780⟩⟩,⟨⟨⟨Z287,Z3936,Z287,Z287⟩,Z1123,Z2231,(R u57 (R u26 Z2955 26) 57)⟩,⟨⟨(R u28 Z558 28),Z4039,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1367,Z2472,Z3333⟩,⟨⟨(R u71 Z746 71),(R Z4146 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u96 Z1586 96),Z2675,Z3608⟩,⟨Z935,Z1905,Z2797,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1002,(R u37 (R u7 Z1974 7) 37),Z2839⟩,⟨⟨(R u7 Z339 7),Z3960,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1172 71),(R u37 Z2291 37),(R u57 Z3110 57)⟩,⟨⟨Z611,Z4063,Z611,Z611⟩,Z1472,Z2565,Z3425⟩,⟨⟨(R u96 Z796 96),Z4166,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u37 (R u1 Z1678 1) 37),Z2696,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1049 u5 5),Z2051,(R Z2884 u64 64)⟩,⟨⟨(R Z410 u41 41),Z3983,(R Z410 u41 41),(R Z410 u41 41)⟩,Z1215,(R u106 Z2374 106),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z676,Z4108,Z676,Z676⟩,Z1520,Z2627,Z3501⟩,⟨Z865,Z1773,Z2758,Z3752⟩⟩,⟨⟨⟨Z185,Z3920,Z185,Z185⟩,Z1086,(R u106 Z2161 106),(R u57 Z2919 57)⟩,⟨⟨Z497,Z4006,Z497,Z497⟩,(R u57 (R u26 Z1245 26) 57),(R (R Z2434 u107 107) u109 109),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4126,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1568,Z2657,Z3566⟩,⟨Z897,Z1865,Z2781,Z3786⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3940,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,Z2241,(R u57 Z3003 57)⟩,⟨⟨Z576,Z4044,Z576,Z576⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2482 u128 128),Z3339⟩,⟨⟨Z754,Z4150,Z754,Z754⟩,Z1591,Z2679,Z3613⟩,⟨Z948,(R u37 Z1911 37),Z2803,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,(R u101 Z1933 101),Z2811⟩,⟨⟨(R u71 Z320 71),Z3948,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1143 7),(R u106 Z2262 106),(R u57 Z3014 57)⟩,⟨⟨Z590,Z4049,Z590,Z590⟩,(R u28 (R u26 Z1398 26) 28),(R Z2487 u128 128),Z3372⟩,⟨⟨Z771,Z4155,Z771,Z771⟩,(R u96 Z1634 96),Z2684,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1018 u92 92),Z2011,Z2855⟩,⟨⟨Z360,Z3970,Z360,Z360⟩,Z1186,Z2339,(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z650 u69 69) u73 73) u109 109),Z4089,(R (R (R Z650 u69 69) u73 73) u109 109),(R (R (R Z650 u69 69) u73 73) u109 109)⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2589 u113 113) u122 122),Z3456⟩,⟨Z802,(R Z1737 u42 42),(R u37 Z2712 37),Z3691⟩⟩,⟨⟨⟨Z156,Z3899,Z156,Z156⟩,Z1056,Z2058,Z2901⟩,⟨⟨Z451,(R Z3991 u107 107),Z451,Z451⟩,(R u96 Z1222 96),Z2385,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z682,Z4113,Z682,Z682⟩,Z1535,(R (R Z2646 u113 113) u123 123),Z3528⟩,⟨(R u26 Z873 26),(R (R Z1817 u97 97) u107 107),Z2766,Z3761⟩⟩,⟨⟨⟨Z190,Z3928,Z190,Z190⟩,Z1105,(R Z2193 u41 41),(R u57 Z2927 57)⟩,⟨⟨Z514,Z4012,Z514,Z514⟩,(R u28 (R u26 Z1302 26) 28),(R Z2458 u64 64),Z3319⟩,⟨⟨Z728,Z4131,Z728,Z728⟩,(R Z1578 u32 32),Z2662,Z3579⟩,⟨(R Z911 u90 90),(R u37 Z1873 37),Z2790,Z3801⟩⟩⟩,⟨⟨⟨⟨Z35,Z3839,Z35,Z35⟩,Z971,(R u101 Z1938 101),Z2824⟩,⟨⟨(R u71 Z331 71),Z3953,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1149 7),Z2266,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z596 u92 92),Z4055,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u28 (R u26 Z1409 26) 28),(R u57 Z2499 57),Z3386⟩,⟨⟨(R Z783 u32 32),Z4159,(R Z783 u32 32),(R Z783 u32 32)⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2688,Z3652⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1022 u92 92),Z2028,Z2862⟩,⟨⟨(R u71 Z367 71),Z3975,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1198,Z2349,(R Z3179 u64 64)⟩,⟨⟨Z656,Z4097,Z656,Z656⟩,(R u26 Z1507 26),(R Z2593 u122 122),Z3472⟩,⟨Z811,(R u106 Z1753 106),(R u101 Z2736 101),Z3721⟩⟩,⟨⟨⟨Z162,Z3906,Z162,Z162⟩,(R Z1070 u69 69),(R u106 (R u105 Z2144 105) 106),Z2908⟩,⟨⟨(R Z462 u42 42),Z3995,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u96 Z1226 96),Z2394,(R Z3233 u64 64)⟩,⟨⟨Z698,Z4119,Z698,Z698⟩,(R u96 Z1542 96),Z2650,Z3543⟩,⟨(R u26 Z879 26),Z1839,Z2770,Z3775⟩⟩,⟨⟨⟨Z267,Z3932,Z267,Z267⟩,Z1119,Z2228,(R u57 (R u26 Z2950 26) 57)⟩,⟨⟨Z546,Z4034,Z546,Z546⟩,(R u28 Z1347 28),Z2462,Z3327⟩,⟨⟨(R u71 Z740 71),(R Z4143 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u96 Z1583 96),Z2666,Z3594⟩,⟨Z917,(R u101 Z1892 101),Z2794,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,Z997,(R u37 (R u7 Z1962 7) 37),Z2833⟩,⟨⟨(R u7 Z335 7),Z3957,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1167 71),(R u37 Z2278 37),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z602,Z4060,Z602,Z602⟩,Z1469,Z2562,Z3403⟩,⟨⟨Z791,Z4163,Z791,Z791⟩,(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2692,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,Z2033,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z389 1),Z3979,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1209,Z2369,Z3183⟩,⟨⟨Z665,Z4104,Z665,Z665⟩,(R u26 Z1517 26),Z2618,Z3486⟩,⟨(R u65 Z849 65),(R u106 Z1758 106),Z2754,Z3735⟩⟩,⟨⟨⟨Z182,Z3916,Z182,Z182⟩,Z1076,(R u106 (R u105 Z2150 105) 106),(R u57 Z2914 57)⟩,⟨⟨(R u106 Z484 106),Z4000,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u57 (R u26 Z1239 26) 57),Z2418,Z3237⟩,⟨⟨Z704,Z4123,Z704,Z704⟩,Z1564,Z2654,Z3551⟩,⟨(R u26 Z884 26),Z1850,Z2776,Z3782⟩⟩,⟨⟨⟨Z290,Z3937,Z290,Z290⟩,Z1124,Z2232,(R u57 Z3000 57)⟩,⟨⟨(R u28 Z560 28),Z4040,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1384,Z2474,Z3335⟩,⟨⟨(R u71 Z748 71),Z4147,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u96 Z1588 96),Z2676,Z3609⟩,⟨Z938,(R u37 Z1906 37),Z2798,Z3824⟩⟩⟩,⟨⟨⟨⟨Z61,Z3863,Z61,Z61⟩,Z1003,(R u101 (R u71 Z1988 71) 101),Z2841⟩,⟨⟨(R u7 Z340 7),Z3963,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1174 71),(R Z2299 u41 41),(R u57 Z3111 57)⟩,⟨⟨(R Z621 u5 5),Z4064,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1495 u89 89) u125 125),Z2566,Z3430⟩,⟨⟨Z797,Z4167,Z797,Z797⟩,Z1712,Z2698,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1050,Z2054,(R Z2885 u64 64)⟩,⟨⟨Z440,Z3985,Z440,Z440⟩,(R u96 Z1217 96),Z2375,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z677,Z4109,Z677,Z677⟩,(R u96 Z1528 96),(R (R Z2641 u113 113) u123 123),Z3505⟩,⟨(R u26 Z866 26),Z1787,Z2760,Z3756⟩⟩,⟨⟨⟨Z186,(R Z3923 u107 107),Z186,Z186⟩,Z1089,(R (R u106 Z2169 106) u122 122),(R u57 Z2920 57)⟩,⟨⟨Z500,Z4007,Z500,Z500⟩,(R u57 Z1248 57),Z2435,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z719 7),Z4127,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1569,Z2658,Z3568⟩,⟨Z902,Z1866,Z2783,Z3787⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3941,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,Z2242,(R u57 Z3010 57)⟩,⟨⟨Z577,Z4045,Z577,Z577⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2483,Z3341⟩,⟨⟨Z758,Z4151,Z758,Z758⟩,Z1592,Z2680,Z3620⟩,⟨Z950,(R u37 Z1912 37),Z2804,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,Z966,(R u101 Z1934 101),Z2813⟩,⟨⟨(R u71 Z321 71),Z3949,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),(R u106 Z2263 106),(R u57 Z3015 57)⟩,⟨⟨(R Z593 u92 92),Z4051,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u28 Z1402 28),(R u57 Z2490 57),Z3382⟩,⟨⟨Z773,Z4156,Z773,Z773⟩,(R u96 Z1635 96),Z2685,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1019,Z2022,Z2856⟩,⟨⟨(R u71 Z361 71),(R Z3972 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1189,Z2343,(R u57 Z3123 57)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4091,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,Z1500,(R Z2590 u113 113),Z3458⟩,⟨(R u96 Z803 96),(R u106 Z1749 106),(R u37 Z2716 37),Z3716⟩⟩,⟨⟨⟨Z159,Z3900,Z159,Z159⟩,Z1058,Z2059,Z2904⟩,⟨⟨(R u26 Z452 26),Z3992,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u96 Z1223 96),Z2388,Z3211⟩,⟨⟨Z687,(R Z4116 u107 107),Z687,Z687⟩,Z1536,Z2647,Z3530⟩,⟨(R u26 Z875 26),Z1818,Z2767,Z3762⟩⟩,⟨⟨⟨Z247,Z3929,Z247,Z247⟩,Z1106,(R Z2194 u41 41),(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨Z525,Z4013,Z525,Z525⟩,(R u26 Z1313 26),(R Z2459 u64 64),Z3321⟩,⟨⟨(R u71 Z733 71),(R Z4140 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u96 Z1580 96),Z2663,Z3589⟩,⟨(R Z912 u90 90),(R u37 Z1880 37),Z2791,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3840,(R u1 Z36 1),(R u1 Z36 1)⟩,Z977,(R u101 Z1939 101),Z2829⟩,⟨⟨(R u71 Z332 71),Z3954,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1151,Z2267,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z597 u92 92),(R Z4057 u107 107),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u28 (R u26 Z1410 26) 28),(R u57 Z2503 57),Z3388⟩,⟨⟨Z785,Z4160,Z785,Z785⟩,(R (R u96 (R Z1655 u92 92) 96) u128 128),Z2689,Z3653⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,Z1023,Z2029,Z2865⟩,⟨⟨(R u71 Z368 71),Z3976,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1201,(R u106 Z2366 106),(R Z3180 u64 64)⟩,⟨⟨Z657,Z4099,Z657,Z657⟩,Z1508,Z2594,Z3477⟩,⟨Z833,Z1754,(R u101 Z2742 101),Z3722⟩⟩,⟨⟨⟨Z178,Z3907,Z178,Z178⟩,(R Z1072 u69 69),(R u106 (R u105 Z2145 105) 106),(R Z2909 u128 128)⟩,⟨⟨Z477,Z3996,Z477,Z477⟩,Z1227,Z2401,(R Z3234 u64 64)⟩,⟨⟨Z699,Z4120,Z699,Z699⟩,Z1546,Z2651,Z3545⟩,⟨(R u26 Z881 26),Z1842,Z2771,Z3776⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3933,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1120,Z2229,(R u57 Z2951 57)⟩,⟨⟨(R u28 Z552 28),Z4036,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u28 Z1349 28),Z2465,Z3328⟩,⟨⟨(R u71 Z742 71),(R Z4144 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u96 Z1584 96),Z2667,Z3595⟩,⟨Z921,(R u101 Z1896 101),Z2795,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,Z999,(R u37 (R u7 Z1971 7) 37),Z2834⟩,⟨⟨(R u7 Z337 7),Z3958,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1169 71),(R u37 Z2285 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z605,Z4061,Z605,Z605⟩,Z1470,Z2563,Z3410⟩,⟨⟨(R u96 Z794 96),Z4164,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u37 (R u1 Z1666 1) 37),Z2693,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1038,Z2048,(R Z2881 u64 64)⟩,⟨⟨(R u1 Z392 1),Z3980,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u96 Z1210 96),(R u106 Z2372 106),(R Z3184 u64 64)⟩,⟨⟨Z673,(R Z4106 u107 107),Z673,Z673⟩,(R u26 Z1518 26),Z2619,Z3498⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1761 u97 97),Z2755,Z3739⟩⟩,⟨⟨⟨Z183,Z3917,Z183,Z183⟩,Z1077,(R u106 Z2154 106),(R u57 Z2915 57)⟩,⟨⟨(R (R Z487 u73 73) u90 90),Z4001,(R (R Z487 u73 73) u90 90),(R (R Z487 u73 73) u90 90)⟩,(R u57 (R u26 Z1242 26) 57),(R (R Z2429 u107 107) u109 109),Z3257⟩,⟨⟨Z705,Z4124,Z705,Z705⟩,Z1565,Z2655,Z3563⟩,⟨Z891,Z1856,Z2778,Z3783⟩⟩,⟨⟨⟨Z293,Z3938,Z293,Z293⟩,Z1125,Z2233,(R u57 Z3001 57)⟩,⟨⟨(R u28 Z562 28),(R Z4042 u107 107),(R u28 Z562 28),(R u28 Z562 28)⟩,(R (R Z1388 u89 89) u92 92),Z2476,Z3337⟩,⟨⟨(R u71 Z749 71),Z4148,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u96 Z1589 96),Z2677,Z3610⟩,⟨Z945,(R u37 Z1907 37),Z2799,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1009,(R u101 (R u71 Z1997 71) 101),Z2843⟩,⟨⟨(R u7 Z341 7),Z3964,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1175 71),Z2329,(R u57 Z3112 57)⟩,⟨⟨(R Z625 u5 5),Z4079,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1496 u89 89) u125 125),Z2567,Z3445⟩,⟨(R u96 Z798 96),Z1724,Z2699,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,Z2055,Z2892⟩,⟨⟨Z441,Z3987,Z441,Z441⟩,(R u96 Z1219 96),(R Z2379 u109 109),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z678,Z4110,Z678,Z678⟩,(R u96 Z1529 96),(R (R Z2642 u113 113) u123 123),Z3515⟩,⟨Z868,Z1788,Z2762,Z3758⟩⟩,⟨⟨⟨Z187,(R Z3924 u107 107),Z187,Z187⟩,Z1098,Z2175,(R u57 Z2922 57)⟩,⟨⟨Z503,(R Z4009 u107 107),Z503,Z503⟩,(R u57 Z1253 57),Z2440,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4128,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1571,Z2659,Z3569⟩,⟨Z903,Z1867,Z2784,Z3789⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3943,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),Z2243,(R u57 Z3011 57)⟩,⟨⟨Z579,Z4046,Z579,Z579⟩,(R (R Z1392 u92 92) u123 123),(R Z2484 u128 128),Z3351⟩,⟨⟨Z759,Z4152,Z759,Z759⟩,Z1594,Z2681,Z3632⟩,⟨Z952,(R u37 Z1913 37),Z2806,Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
