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
private def s2433226 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201194520) (lf 155653) (lf 155653)) (lf 1044928033423917192) (lf 53331750363153) (lf 1007667)) (node (node (lf 647185) (lf 139650191573046) (lf 647185) (lf 647185)) (lf 11879702701) (lf 1826911) (lf 3285391)) (node (node (lf 972865490711117960) (lf 138553766936676) (lf 972865490711117960) (lf 972865490711117960)) (lf 68723570860077) (lf 66528037642343) (lf 3342661)) (node (lf 15100813457) (lf 13758931077) (lf 68726792429613) (lf 3359091))) (node (node (node (lf 11074117765) (lf 10469687324) (lf 11074117765) (lf 11074117765)) (lf 129205167055019) (lf 14832836757) (lf 7986798679)) (node (node (lf 5436219409) (lf 15301640259) (lf 5436219409) (lf 5436219409)) (lf 450611) (lf 53332690018385) (lf 3260687)) (node (lf 51129505521685) (lf 1564735) (lf 132506789404901) (lf 3457357)) (node (lf 55528357404677) (lf 99135754527527676485877768) (lf 130307497500845) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 130304812884109) (lf 66526426882073) (lf 14020088513050675347516)) (node (node (lf 1946361877) (lf 704591) (lf 1946361877) (lf 1946361877)) (lf 105015642742935) (lf 107598678076773038304280644) (lf 3408169)) (node (lf 6375596059) (lf 17114325167) (lf 136905372803241) (lf 3408225)) (node (lf 56628540203047) (lf 1925327) (lf 140203907735783) (lf 11275395112))) (node (node (node (lf 7379454317793297612932) (lf 131952938975276) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819243183) (lf 12765696389844770185242) (lf 2089213)) (node (node (lf 100066162565254) (lf 15033172054) (lf 100066162565254) (lf 100066162565254)) (lf 34638576050203) (lf 108203214782563847118798918) (lf 3522869)) (node (lf 53328528777233) (lf 1450145) (lf 16040943787) (lf 3506535)) (node (lf 3288670247) (lf 15906480269) (lf 13577312604388730732592) (lf 15435874311)))) (node (node (node (node (lf 1335431) (lf 125354526933016) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 123709085524113) (lf 8121131109)) (node (node (lf 1433745) (lf 13893058618) (lf 1433745) (lf 1433745)) (lf 16174686383) (lf 53332690001951) (lf 3416479)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 8389107741) (lf 66527500754985) (lf 3342663)) (node (lf 11476983971) (lf 56630687899719) (lf 132507057873125) (lf 3252619))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430763) (lf 65427317907527) (lf 13872496543863466164312)) (node (node (lf 11879456909) (lf 16912449603) (lf 11879456909) (lf 11879456909)) (lf 3959873587) (lf 12986944728738600517664) (lf 3178773)) (node (lf 88521223397525) (lf 69823216705567) (lf 136905372803303) (lf 3424599)) (node (lf 125905692565667) (lf 128107132035269) (lf 9298226494919463764140) (lf 3539325))) (node (node (node (lf 84122371432581) (lf 136350717116456) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488486540) (lf 66526426767385) (lf 14020088509751603462204)) (node (node (lf 10537345173) (lf 15301640271) (lf 10537345173) (lf 10537345173)) (lf 12282282134) (lf 107598678076771388835266596) (lf 3391789)) (node (lf 10805829783) (lf 140200551866551) (lf 8855486620552901755048) (lf 3539297)) (node (lf 127004935774371) (lf 6241787981) (lf 8855513644349823500462) (lf 12482723847))) (node (node (node (lf 42334217805837) (lf 102266795671606) (lf 42334217805837) (lf 42334217805837)) (lf 12819226791) (lf 68725718605853) (lf 2089185)) (node (node (lf 2214797333) (lf 16643981398) (lf 2214797333) (lf 2214797333)) (lf 94905178115550791936065562) (lf 108203214782563297027211302) (lf 3211577)) (node (lf 88521357631641) (lf 811075) (lf 68727060930667) (lf 3211631)) (node (lf 3288670217) (lf 778319) (lf 16175177961) (lf 16643981319)))) (node (node (node (node (lf 4630618117) (lf 138548666662936) (lf 4630618117) (lf 4630618117)) (lf 10994736874783114616866) (lf 8855446076609906966672) (lf 958565)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 11879686289) (lf 105784551419033653416149022) (lf 3383707)) (node (node (lf 102815008792731) (lf 139654083887216) (lf 102815008792731) (lf 102815008792731)) (lf 16980091067) (lf 62129454227497) (lf 3457353)) (node (lf 55528088969251) (lf 113263121064070) (lf 139104127639725) (lf 3449251))) (node (node (node (lf 319495) (lf 94569274638376) (lf 319495) (lf 319495)) (lf 26941055131685) (lf 103367511432038939215052822) (lf 8389615723)) (node (node (lf 11879587985) (lf 13422477384) (lf 11879587985) (lf 11879587985)) (lf 499733) (lf 8302034753247350751392) (lf 3293467)) (node (lf 8117288054694580748428) (lf 11732696719070564040734) (lf 136904835915945) (lf 3359067)) (node (lf 125905692565637) (lf 7969930299079227113608) (lf 69826572574823) (lf 3441023))) (node (node (node (lf 110512261111941) (lf 102266124582956) (lf 110512261111941) (lf 110512261111941)) (lf 3288719399) (lf 16711885001) (lf 69826438225983)) (node (node (lf 1237015) (lf 16107044943) (lf 1237015) (lf 1237015)) (lf 991287) (lf 130307497435301) (lf 3178801)) (node (lf 14966579355) (lf 140200551833759) (lf 7449976939) (lf 3424613)) (node (lf 100617059360931) (lf 14027432133) (lf 62129856946225) (lf 1695751))) (node (node (node (lf 95118293082253) (lf 13893025846) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 68725718491165) (lf 2040049)) (node (node (lf 88520954929289) (lf 126458870415456) (lf 88520954929289) (lf 88520954929289)) (lf 855787295844155546) (lf 127558852591782) (lf 3522875)) (node (lf 15100813471) (lf 11953832472922519257092) (lf 68726792478765) (lf 3342703)) (node (lf 92919941079177) (lf 1827023) (lf 8892402629997261095088) (lf 17046757502)))) (node (node (node (node (lf 10000343173) (lf 100066027552796) (lf 10000343173) (lf 10000343173)) (lf 129204361732267) (lf 1810629) (lf 8121147447)) (node (node (lf 2214731785) (lf 139650460008506) (lf 2214731785) (lf 2214731785)) (lf 16174686377) (lf 139652943691934) (lf 3178765)) (node (lf 18143888236565) (lf 16980091053) (lf 66528037642313) (lf 3244363)) (node (lf 55528357437477) (lf 44535120437257) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 1368199) (lf 109962437656616) (lf 1368199) (lf 1368199)) (lf 130304007577771) (lf 66526963769431) (lf 8523833435)) (node (node (lf 1812111379) (lf 131954818023496) (lf 1812111379) (lf 1812111379)) (lf 4228309031) (lf 7181492323) (lf 3277089)) (node (lf 2214846487) (lf 17114325179) (lf 136904835899593) (lf 3277149)) (node (lf 1026915284316102788) (lf 8560262142083443753096) (lf 69826438291503) (lf 10200743943))) (node (node (node (lf 110512261243017) (lf 11543429164) (lf 110512261243017) (lf 110512261243017)) (lf 7449468971) (lf 136903761928345) (lf 14093884496544365527102)) (node (node (lf 47832447049751) (lf 16912449615) (lf 47832447049751) (lf 47832447049751)) (lf 991257) (lf 127558718357668) (lf 3391797)) (node (lf 1318945) (lf 1564849) (lf 7449960491) (lf 3359079)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 13577312605488510992464) (lf 1106006))) (node (node (node (lf 112711552966797) (lf 126456051843126) (lf 112711552966797) (lf 112711552966797)) (lf 62125695672337) (lf 16980353229) (lf 3162371)) (node (node (lf 7969714099905612644488) (lf 139653010145376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124077) (lf 62129454243941) (lf 3350935)) (node (lf 10805813393) (lf 15369576645) (lf 68727060930637) (lf 3457393)) (node (lf 128104984289445) (lf 62127843418185) (lf 1007735) (lf 100065759117336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13892780056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957384) (lf 62127843385361) (lf 811059)) (node (node (lf 647215) (lf 12482797626) (lf 647215) (lf 647215)) (lf 132503030849709) (lf 53332690034775) (lf 3293443)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 68723570860061) (lf 62129454243913) (lf 3211591)) (node (lf 1335331) (lf 15369543813) (lf 59930162339885) (lf 3391859))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (lf 129205167022243) (lf 14832672917) (lf 7986798647)) (node (node (lf 82209907429036952849055752) (lf 15435874371) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 483379) (lf 53332689952801) (lf 3293455)) (node (lf 85837127663781805736280084) (lf 34638576148511) (lf 136904835916005) (lf 3244369)) (node (lf 6778298373) (lf 99135754527527676485861384) (lf 139104127393965) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 125355600674856) (lf 40133852274697) (lf 40133852274697)) (lf 6936768500368374268044) (lf 66526963769417) (lf 14020088513050675216444)) (node (node (lf 1946329093) (lf 1695830) (lf 1946329093) (lf 1946329093)) (lf 104465886920854) (lf 107598678076773038304280612) (lf 3522857)) (node (lf 4228112407) (lf 17114325151) (lf 132506789159081) (lf 3440993)) (node (lf 88858040197222780681601030) (lf 15705161932) (lf 132507192058031) (lf 11543830572))) (node (node (node (lf 1155085) (lf 136350985551916) (lf 1155085) (lf 1155085)) (lf 11745452199) (lf 1810525) (lf 17114800353)) (node (node (lf 1253401) (lf 15301640278) (lf 1253401) (lf 1253401)) (lf 94905178124558541550665770) (lf 108203214782563847118798886) (lf 3359031)) (node (lf 53328528744465) (lf 104466222547104) (lf 130857723322538) (lf 3539303)) (node (lf 26940786647049) (lf 1695823) (lf 16175194349) (lf 15436144742)))) (node (node (node (node (lf 10872733828) (lf 126454038577176) (lf 10872733828) (lf 10872733828)) (lf 32438613270563) (lf 132505178546321) (lf 991349)) (node (node (lf 1433759) (lf 12482953274) (lf 1433759) (lf 1433759)) (lf 11879686313) (lf 69825498701855) (lf 3449251)) (node (node (lf 32437673615379) (lf 139653412798566) (lf 32437673615379) (lf 32437673615379)) (lf 68723570745373) (lf 57731273269289) (lf 3375433)) (node (lf 93469629776035) (lf 98530627489893313900199942) (lf 132507057873069) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 136349911810076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944578930204834) (lf 12618104422856315822150) (lf 16712016089)) (node (node (lf 10805715081) (lf 17046683715) (lf 10805715081) (lf 10805715081)) (lf 3959840803) (lf 12986944728738600452128) (lf 3227927)) (node (lf 88521223397517) (lf 69823216672815) (lf 132506789404873) (lf 3473751)) (node (lf 95119098552453) (lf 114912455598217) (lf 1957999) (lf 3359103))) (node (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (lf 8707709974640019669132) (lf 15101272265) (lf 16980484285)) (node (node (lf 10268876933) (lf 15302516836) (lf 10268876933) (lf 10268876933)) (lf 104465886920854) (lf 107598678076773038304034852) (lf 3440941)) (node (lf 12819112095) (lf 140200551866543) (lf 9150666052579047833768) (lf 3228003)) (node (lf 100617059377319) (lf 5167947789) (lf 9372026984762365821102) (lf 12483354682))) (node (node (node (lf 9887797112474236461060) (lf 12214362166) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452263) (lf 68725987057741) (lf 2072825)) (node (node (lf 2214797321) (lf 16912449622) (lf 2214797321) (lf 2214797321)) (lf 105015911211163) (lf 130857454854342) (lf 3359035)) (node (lf 10805829789) (lf 1613893) (lf 62129722712109) (lf 3244399)) (node (lf 7046832169) (lf 909391) (lf 16175177937) (lf 16644104312)))) (node (node (node (node (lf 4630683653) (lf 139648178307096) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318601250) (lf 1810649) (lf 8523817079)) (node (node (lf 2214731789) (lf 131953878499386) (lf 2214731789) (lf 2214731789)) (lf 16174686381) (lf 105785658223678075989245982) (lf 3178761)) (node (node (lf 10604478619) (lf 138555109113976) (lf 10604478619) (lf 10604478619)) (lf 103916399599773) (lf 66527500738633) (lf 3490121)) (node (lf 55528357404707) (lf 126457663250566) (lf 139104396091621) (lf 3473785))) (node (node (node (lf 581639) (lf 100066832859176) (lf 581639) (lf 581639)) (lf 90673421238059478307651620) (lf 12618104422856248573974) (lf 8389615707)) (node (node (lf 14027202705) (lf 123158724870216) (lf 14027202705) (lf 14027202705)) (lf 303125) (lf 6913040483) (lf 3326235)) (node (lf 8117414157133615939732) (lf 12819325111) (lf 128108608430249) (lf 3391835)) (node (lf 774711505958748292) (lf 8560226109437932765320) (lf 62129856897071) (lf 3473791))) (node (node (node (lf 92919001391241) (lf 109962706092076) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 14564270233) (lf 14093884496544902529118)) (node (node (lf 47830836387863) (lf 16107823216) (lf 47830836387863) (lf 47830836387863)) (lf 3691323417) (lf 129757943210180) (lf 3211569)) (node (lf 12819095703) (lf 9371806279240076607646) (lf 7315742819) (lf 3457381)) (node (lf 127005875298467) (lf 14832771277) (lf 62129856913489) (lf 1105999))) (node (node (node (lf 112710479126669) (lf 12214517814) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 12839366271999406604316) (lf 2040033)) (node (node (lf 119307817394327) (lf 131956428636256) (lf 119307817394327) (lf 119307817394327)) (lf 103366643761306) (lf 1071984270166769830) (lf 3211583)) (node (lf 88521223381137) (lf 11953940561512599404548) (lf 68727060930661) (lf 3375473)) (node (lf 128104447402149) (lf 1958095) (lf 974965) (lf 85772107743256)))) (node (node (node (node (lf 11074084997) (lf 102265050841116) (lf 11074084997) (lf 11074084997)) (lf 102815948431523) (lf 1810581) (lf 8523800679)) (node (node (lf 3288473609) (lf 13422362691) (lf 3288473609) (lf 3288473609)) (lf 132503030800529) (lf 1843297) (lf 3162383)) (node (lf 33537319477275) (lf 16980091037) (lf 66528037642281) (lf 3260747)) (node (lf 2751766533) (lf 99135754527527676485877828) (lf 132507057627309) (lf 3219847))) (node (node (node (lf 1630343) (lf 11274936360) (lf 1630343) (lf 1630343)) (lf 130304812884139) (lf 53332287348761) (lf 8523833403)) (node (node (lf 1812127763) (lf 136352864600136) (lf 1812127763) (lf 1812127763)) (lf 4228309015) (lf 6913024035) (lf 3162407)) (node (lf 4228128799) (lf 12819292335) (lf 136904835899561) (lf 3211615)) (node (lf 1368103) (lf 12175328519692063703106) (lf 110620845065368920025317422) (lf 10201653272))) (node (node (node (lf 6198790635083801870468) (lf 123156845821996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 1117015867454455960) (lf 14093884494345342271550)) (node (node (lf 84022336846697872777953286) (lf 16913129596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1405189058061467672) (lf 129757741613220) (lf 3424565)) (node (lf 53328528793629) (lf 1564833) (lf 109412288176133265261609002) (lf 3408231)) (node (lf 8486322024707295297670) (lf 13758931085) (lf 13577312605488510992432) (lf 15033171975))) (node (node (node (lf 918820095555379332) (lf 131953610063926) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695639569) (lf 14832738461) (lf 3195139)) (node (node (lf 972865490711134356) (lf 126459138850916) (lf 972865490711134356) (lf 972865490711134356)) (lf 4094124061) (lf 66527500755045) (lf 3547567)) (node (lf 10805780625) (lf 13490495621) (lf 68727060930605) (lf 3482023)) (node (lf 792726454291169416) (lf 62128917192781) (lf 974947) (lf 102264782405656))))) (node (node (node (node (node (lf 1106053) (lf 10201251864) (lf 1106053) (lf 1106053)) (lf 1044931881915941000) (lf 62128917192721) (lf 13651140118578578866226)) (node (node (lf 9961593105864873607174) (lf 109963645616186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702697) (lf 69825498701915) (lf 3326211)) (node (node (lf 32437673631771) (lf 131956831289446) (lf 32437673631771) (lf 32437673631771)) (lf 4094009373) (lf 62129454243881) (lf 3227975)) (node (lf 11208532131) (lf 1026932878649892996) (lf 68726792233005) (lf 3424627))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (lf 837765199746654370) (lf 120960776175764) (lf 7986667575)) (node (node (lf 9731940489) (lf 16107044931) (lf 9731940489) (lf 9731940489)) (lf 417827) (lf 53332555735073) (lf 3326223)) (node (lf 85837127663780156267462668) (lf 69823216705591) (lf 128108608659657) (lf 3359063)) (node (lf 95119098552483) (lf 128107132035271) (lf 8855504637150434525356) (lf 3473789))) (node (node (node (lf 40134926016521) (lf 126455112319016) (lf 40134926016521) (lf 40134926016521)) (lf 8707709976289488486564) (lf 53332287234073) (lf 14020088513050138345532)) (node (node (lf 10182728842672787832836) (lf 15033172047) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12752183462) (lf 107598382910851810972958756) (lf 3309867)) (node (lf 6375858207) (lf 105015911309487) (lf 136904835670185) (lf 3490145)) (node (lf 96218610196643) (lf 1679437) (lf 140203773485287) (lf 12214255623))) (node (node (node (lf 24740957921293) (lf 138550008840236) (lf 24740957921293) (lf 24740957921293)) (lf 12819226795) (lf 68725987057755) (lf 2089209)) (node (node (lf 2214797335) (lf 15435874390) (lf 2214797335) (lf 2214797335)) (lf 94905178124558541550665754) (lf 108203214755541699262988326) (lf 3506487)) (node (lf 10625473221738958618640) (lf 565315) (lf 1941613) (lf 3359083)) (node (lf 2751766537) (lf 663631) (lf 16175194345) (lf 16107044871)))) (node (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (lf 58827831877675) (lf 8855446076609906966728) (lf 8389566565)) (node (node (lf 1695919) (lf 123157785346106) (lf 1695919) (lf 1695919)) (lf 97318390276241) (lf 69825364451415) (lf 3482023)) (node (node (lf 10404368998033204142098) (lf 136355548954736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685107373) (lf 66528037642341) (lf 3408201)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 139104127639781) (lf 3408249))) (node (node (node (lf 73735) (lf 138548935098396) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 12618104422856315822102) (lf 16712007896)) (node (node (lf 11879456905) (lf 13422420040) (lf 11879456905) (lf 11879456905)) (lf 499763) (lf 12986944728738332016672) (lf 3326231)) (node (lf 121506572230797) (lf 69823216672799) (lf 132506789404841) (lf 3490135)) (node (lf 125905692598437) (lf 128106595131529) (lf 62129856929895) (lf 3383707))) (node (node (node (lf 92919001325701) (lf 139649252048936) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488437388) (lf 16711950553) (lf 139104060407996)) (node (node (lf 10537312389) (lf 15435874383) (lf 10537312389) (lf 10537312389)) (lf 450601) (lf 130307766132901) (lf 3457325)) (node (lf 10671579287) (lf 140200551866527) (lf 9150666052578913616040) (lf 3375461)) (node (lf 127005338443943) (lf 7315628109) (lf 1974385) (lf 13422362631))) (node (node (node (lf 86321394720901) (lf 109963377180726) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 53332555702301) (lf 2072817)) (node (node (lf 88520954929301) (lf 17046683734) (lf 88520954929301) (lf 88520954929301)) (lf 104466222637226) (lf 130857454854310) (lf 3391803)) (node (lf 10805829785) (lf 55530505183301) (lf 68726792478821) (lf 3285391)) (node (lf 89464347790445215167578120) (lf 1712335) (lf 16175177905) (lf 16912449543)))) (node (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (lf 96218878664867) (lf 1777861) (lf 8121147495)) (node (node (lf 3288473613) (lf 136351925076026) (lf 3288473613) (lf 3288473613)) (lf 132503030833297) (lf 139653010940110) (lf 3227913)) (node (node (lf 12483543195) (lf 139654620758136) (lf 12483543195) (lf 12483543195)) (lf 139100906021037) (lf 66527500738601) (lf 3162443)) (node (lf 6778298403) (lf 1646665) (lf 132507057823949) (lf 3506553))) (node (node (node (lf 1122439) (lf 102265856147496) (lf 1122439) (lf 1122439)) (lf 90673421238059478307602444) (lf 1777753) (lf 8389615675)) (node (node (lf 7674638256168252833928) (lf 125357748158536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363716799950563344404) (lf 7181475939) (lf 3522845)) (node (lf 8117414157133615939724) (lf 12819325103) (lf 132506789388489) (lf 3490139)) (node (lf 1026915284316102818) (lf 8560262138234951729288) (lf 69826572574767) (lf 3506559))) (node (node (node (lf 110511187435657) (lf 11543371820) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 16711884953) (lf 14093884496544902529086)) (node (node (lf 47832447000599) (lf 16643981391) (lf 47832447000599) (lf 47832447000599)) (lf 335897) (lf 129757943210148) (lf 3326257)) (node (lf 14966579351) (lf 12819341473) (lf 7315742763) (lf 3506533)) (node (lf 127005875364007) (lf 15906513101) (lf 62129856716849) (lf 1695879))) (node (node (node (lf 95118293049477) (lf 123157516910646) (lf 95118293049477) (lf 95118293049477)) (lf 62125695688745) (lf 15101305037) (lf 1974497)) (node (node (lf 119307280507017) (lf 136354475212896) (lf 119307280507017) (lf 119307280507017)) (lf 104466155389082) (lf 130857387475110) (lf 3277119)) (node (lf 10805813401) (lf 13758963909) (lf 62129722662989) (lf 3408241)) (node (lf 97318121824393) (lf 1712209) (lf 1007733) (lf 92369177608216)))) (node (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (lf 129204227498147) (lf 1613973) (lf 8523800663)) (node (node (lf 5435957257) (lf 704579) (lf 5435957257) (lf 5435957257)) (lf 16174686353) (lf 53332690051161) (lf 3211535)) (node (lf 51129505521691) (lf 139100905906333) (lf 62129453998121) (lf 3293515)) (node (lf 6778331173) (lf 99135164195684672269221896) (lf 139104127590605) (lf 3375485))) (node (node (node (lf 1122313) (lf 13892911144) (lf 1122313) (lf 1122313)) (lf 130303739125901) (lf 66526426882121) (lf 2072701)) (node (node (lf 1220629) (lf 138551887888456) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 106993846205060452603936802) (lf 3211559)) (node (lf 6375612447) (lf 12819292319) (lf 128108474212521) (lf 3318163)) (node (lf 56628003282983) (lf 1695949) (lf 110621361574202983892762670) (lf 10470088732))) (node (node (node (lf 7379382255801213173892) (lf 125355869110316) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702699) (lf 6241869851) (lf 17114718399)) (node (node (lf 100615985504407) (lf 17046683727) (lf 100615985504407) (lf 100615985504407)) (lf 1531963) (lf 1062977070777794724) (lf 3473717)) (node (lf 53328528793625) (lf 1548465) (lf 16040960235) (lf 3424615)) (node (lf 1384489) (lf 15906611405) (lf 13577312605488510795824) (lf 15033491552))) (node (node (node (lf 918828891648401540) (lf 136351656640566) (lf 918828891648401540) (lf 918828891648401540)) (lf 11215841098488869093392) (lf 16980353181) (lf 3227907)) (node (node (lf 972861642219094152) (lf 131956697071716) (lf 972861642219094152) (lf 972861642219094152)) (lf 8389107771) (lf 57731273498697) (lf 3178821)) (node (lf 123705863905425) (lf 125907571875973) (lf 62129722466349) (lf 3506545)) (node (lf 1044931881915957412) (lf 53331750395921) (lf 974899) (lf 10201096216))))) (node (node (node (node (node (lf 1335429) (lf 123155503644696) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 101553310987325458780586000) (lf 8389599349)) (node (node (lf 1302673) (lf 12482895930) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 69825498701911) (lf 3350935)) (node (node (lf 32437539397651) (lf 136354877866086) (lf 32437539397651) (lf 32437539397651)) (lf 8389107757) (lf 66527500755017) (lf 3293511)) (node (lf 11476967587) (lf 1630279) (lf 110016382146554406048989228) (lf 3506547))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (lf 1053937981860438178) (lf 52232775721031) (lf 2039929)) (node (node (lf 10805715085) (lf 16643981379) (lf 10805715085) (lf 10805715085)) (lf 417811) (lf 12986944728738600517712) (lf 3490065)) (node (lf 85837127663781805736230924) (lf 69823216705583) (lf 128108608659625) (lf 3408215)) (node (lf 125905424130211) (lf 128107668906183) (lf 9298240007368015970476) (lf 3506557))) (node (node (node (lf 79790579942186610048679940) (lf 131952670539816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8707655931444491223180) (lf 66526963769369) (lf 114852565098911132447113276)) (node (node (lf 86321931657349) (lf 15034081376) (lf 86321931657349) (lf 86321931657349)) (lf 12752183446) (lf 107598678058756990325784612) (lf 3326251)) (node (lf 10805829787) (lf 105015911309471) (lf 9150666052579048063176) (lf 3514795)) (node (lf 100616656707747) (lf 5436448837) (lf 9372026984762366017742) (lf 12214919222))) (node (node (node (lf 24740957888517) (lf 139649520484396) (lf 24740957888517) (lf 24740957888517)) (lf 16040452267) (lf 53332555816989) (lf 2089201)) (node (node (lf 1677910025) (lf 16107044950) (lf 1677910025) (lf 1677910025)) (lf 94905178124558541550600218) (lf 108203214782563847118569510) (lf 3522871)) (node (lf 10625756950164884619280) (lf 581699) (lf 62129722712165) (lf 3309933)) (node (lf 7046766629) (lf 647239) (lf 16175194289) (lf 16107233392)))) (node (node (node (node (lf 1409392645) (lf 136349643374616) (lf 1409392645) (lf 1409392645)) (lf 58827831861283) (lf 8855378520966094717072) (lf 1024117)) (node (node (lf 927837191354318982) (lf 125356808634426) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 69825364418591) (lf 3547567)) (node (node (lf 10404369013426501148690) (lf 138554572243056) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685107357) (lf 62129454227529) (lf 3424585)) (node (lf 2751766563) (lf 98531217821735768159698950) (lf 130307900350637) (lf 3424633))) (node (node (node (lf 188423) (lf 139648446742556) (lf 188423) (lf 188423)) (lf 1417261) (lf 12618104419557713690646) (lf 8523849851)) (node (node (lf 14026940553) (lf 13893173320) (lf 14026940553) (lf 14026940553)) (lf 499749) (lf 12986944727638820388896) (lf 3244315)) (node (lf 6936696433977169445004) (lf 11732412989545260630046) (lf 136904835915977) (lf 3539287)) (node (lf 125905424130181) (lf 8560262142083443769540) (lf 69826572574827) (lf 3408255))) (node (node (node (lf 110511187370117) (lf 100067101294636) (lf 110511187370117) (lf 110511187370117)) (lf 1433647) (lf 15101272217) (lf 2089087)) (node (node (lf 85772108734596) (lf 15436734566) (lf 85772108734596) (lf 85772108734596)) (lf 450585) (lf 128108474179749) (lf 3522861)) (node (lf 12819095707) (lf 140200551833775) (lf 1925227) (lf 3391845)) (node (lf 127005875314855) (lf 100344827939109294114897932) (lf 62129856946257) (lf 13422878792))) (node (node (node (lf 95117487743109) (lf 12214460470) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715651750) (lf 68725987057693) (lf 2072801)) (node (node (lf 119307280507029) (lf 125359358771296) (lf 119307280507029) (lf 119307280507029)) (lf 104466222637210) (lf 1071984270166769830) (lf 3440955)) (node (lf 123705863954585) (lf 55530236715013) (lf 59930565189677) (lf 3309935)) (node (lf 97318121824421) (lf 1695943) (lf 16175145169) (lf 17046683655)))) (node (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (lf 102816082665643) (lf 1777813) (lf 8121147479)) (node (node (lf 5435957261) (lf 138550948364346) (lf 5435957261) (lf 5435957261)) (lf 11879653521) (lf 123160269275294) (lf 3326217)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 12684992669) (lf 57731139051561) (lf 3195211)) (node (lf 3020234789) (lf 44535120453701) (lf 132507057823917) (lf 3539321))) (node (node (node (lf 1237127) (lf 11274838056) (lf 1237127) (lf 1237127)) (lf 97318390292621) (lf 53332287348809) (lf 8523833451)) (node (node (lf 1543675923) (lf 126457259802696) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 6778806307) (lf 3178785)) (node (lf 8117414157133615890572) (lf 12819325087) (lf 132506789388457) (lf 3539291)) (node (lf 1026915284114751620) (lf 8560262142083443769480) (lf 69826438324327) (lf 3539327))) (node (node (node (lf 110512261177481) (lf 13892943916) (lf 110512261177481) (lf 110512261177481)) (lf 4228243499) (lf 123709622395033) (lf 14093884496544902398014)) (node (node (lf 47832446984211) (lf 16644694136) (lf 47832446984211) (lf 47832446984211)) (lf 991273) (lf 1062977070777794724) (lf 3375413)) (node (lf 8191210140627843104918) (lf 1564861) (lf 7449960547) (lf 3539301)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 62129722499121) (lf 704519))) (node (node (node (lf 112710479093893) (lf 125356540198966) (lf 112710479093893) (lf 112710479093893)) (lf 62125695672361) (lf 15101304989) (lf 1144052860462170336)) (node (node (lf 720660063086346376) (lf 138553498501216) (lf 720660063086346376) (lf 720660063086346376)) (lf 1548349) (lf 1908841) (lf 3309887)) (node (lf 123705863938201) (lf 125907840344261) (lf 62129722662957) (lf 3441009)) (node (lf 128104984289447) (lf 53331750395977) (lf 958563) (lf 94568200896536)))) (node (node (node (node (lf 10000375941) (lf 13892812828) (lf 10000375941) (lf 10000375941)) (lf 129205167038635) (lf 14832836805) (lf 8523800631)) (node (node (lf 5436088337) (lf 15033172035) (lf 5436088337) (lf 5436088337)) (lf 8855234388183685070992) (lf 53332690051153) (lf 3244303)) (node (lf 15944730714125) (lf 1135011022429847708) (lf 66527500509225) (lf 3342667)) (node (lf 6778363941) (lf 99135754527523827993837576) (lf 139104127590573) (lf 3391869))) (node (node (node (lf 40133852209157) (lf 11274993704) (lf 40133852209157) (lf 40133852209157)) (lf 103915460010125) (lf 48934106505241) (lf 14020088513050675347548)) (node (node (lf 1946329107) (lf 139651399532616) (lf 1946329107) (lf 1946329107)) (lf 93696104730988573316399126) (lf 1876069) (lf 3309863)) (node (lf 2080595991) (lf 17114325175) (lf 136905372803273) (lf 3375457)) (node (lf 56628540153895) (lf 1925325) (lf 132507192090855) (lf 11274616839))) (node (node (node (lf 7379454313395251101828) (lf 126455380754476) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702695) (lf 6376087579) (lf 140203706269886)) (node (node (lf 86871620378758) (lf 17047347326) (lf 86871620378758) (lf 86871620378758)) (lf 34638710399003) (lf 1892455) (lf 3506485)) (node (lf 53328528777241) (lf 1548449) (lf 15906726059) (lf 3457383)) (node (lf 26940786663461) (lf 14832738445) (lf 13577312605488242360368) (lf 15301927012))) (node (node (node (lf 918828892453707908) (lf 138550679928886) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318524526761) (lf 1135030266232406172) (lf 3252619)) (node (node (lf 972865490711134344) (lf 136354743648356) (lf 972865490711134344) (lf 972865490711134344)) (lf 33539064438813) (lf 57731273498665) (lf 3227973)) (node (lf 15100813465) (lf 15369609413) (lf 68726792429645) (lf 3539313)) (node (lf 8560081976655523119240) (lf 62128917192777) (lf 1007715) (lf 109961363914776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x246628684fb1209 0x246447d850111f9 0x10e422388049233 0x238421e88b29237) (w 0x10e422188b0923b 0x120c254491d923a 0x16cc271491f88ce 0x10ec21749218382)) (q (w 0x2a491c62501aa 0x73c1014925830e 0xbac12449278a5a 0x1e6436849298626) (w 0x1e8436c492b8d36 0x1e843c646d98f1a 0x1a12497c79f125b 0x1902342c0030d0e))) (q (q (w 0x1a2c36d49318c6a 0x19f43c487189267 0x1d4a49ac0030776 0x24e636e89378ef6) (w 0xc33ec67f0cf9 0x19ec3cd869c8cff 0x1b8a49dc003010a 0x1eb43ac46e38f5a)) (q (w 0x1e7a49fc74d127b 0x24cc3d149418f42 0x1a243c186049287 0x25160c481da8f07) (w 0x12a24a3c0710169 0x1a1c352494988de 0x1a963848687810a 0x18124a5c0710499)))) (q (q (q (w 0x23a4a6c6910f02 0x1eb43ce494f82fa 0x1814321878112a3 0x254e2b286408f03) (w 0x1b82220c4411161 0x16741e146e18d1e 0x1ca63c8872892ab 0x11f432649578f62)) (q (w 0x25562c6895492b3 0x1a4634887250859 0x1ec24adc7910f1d 0x1eaa4aec75d0f22) (w 0x257e3a687ab8f5a 0x22ea4b0c4f70c59 0xe0c26d49638c16 0x259e29d84d492cb))) (q (q (w 0x258a373c68f0dcd 0x1e443ae49638cd6 0x25a63d587728ebb 0x1dd24b5c5db0ca6) (w 0x1e843a0496d9282 0x25c6254896f8f3e 0x1d124b9c4550c59 0x183c45e47458e8e)) (q (w 0x54c06f496392c6 0x1c5a4bac2c50592 0x2141dd869d0f36 0x25e62d985ad12ef) (w 0x1dca4bdc3250cad 0x1eac39f497d8f5a 0x80a4c0c65312ff 0x14f426949838532))))) (q (q (q (q (w 0x1f2c005498586f2 0x1d463c88750930f 0x13624c4c37909a5 0x263629e898b86f2) (w 0x18b23e1c7c30015 0xa64430498f8a72 0x1e4436549918516 0x26563f5800a9327)) (q (w 0x1b224c9c9930db5 0x11644c746c98f42 0x265e22c862c931f 0x18b24ccc58b0785) (w 0x267622c899b8a8a 0x8141018185036d 0x26863d0874e933f 0xa1404749a38eea))) (q (q (w 0x1d3e496874e934b 0x1b363d2877b0d99 0xeda347c68f0d69 0x80a35ac3ed07de) (w 0xb0a496c2850396 0x71c16449a78676 0x52e0a5808e9353 0x71c16149ab84c2)) (q (w 0x269e0e589a6935b 0x1ea4d7c337011d 0x26c6121824507c2 0x26ce1b1833f0ced) (w 0x26d625984fb098d 0x7fa4dbc1c703f5 0x7160d2827f038a 0x1e920ffc4510c59)))) (q (q (q (w 0x1b3432049b98ef6 0x61400546cd846a 0xb1a4ddc203040a 0x18d432149bd867e) (w 0x18bc2c08640937f 0x270e3c686289383 0x73c10046898d12 0x271e1a882c6938b)) (q (w 0x13524e4c59309a9 0xb4441949cb8b3e 0x273e0d38200939b 0x274614781ad0409) (w 0xb1a4e9c1cb011d 0x15140ff49d58666 0x1d664be875893af 0x25f610181850409))) (q (q (w 0x10924ecc7ab0f39 0x32407c49db86f2 0xd2416340f988a6 0x277e243865693bb) (w 0x222a4d7c335135d 0x6940fd49e18872 0xd2c1a6808e93c7 0x16442d183c293cb)) (q (w 0x11f44f4c64d13cf 0x27b61a282ec93d7 0x272a4f7c7170775 0x16c42ec49cb835a) (w 0x27b610b89ec93e3 0x23fa4f9c28b13c5 0x180432b49f5833a 0x18ec17149f78bfa)))))) (q (q (q (q (q (w 0x196c2fc865893f3 0x12cc30d84e28cb3 0x6ec0e789070cb7 0xe7c04e839a93f7) (w 0x15442ab84c093fb 0x9b413382ec8aaf 0x19024ffc55d0b96 0xa8c17e82b51286)) (q (w 0x280e31786409403 0x28161c985330721 0x130a503c4050bc1 0x282e3048a098966) (w 0x283614e8289011d 0x283e027837b0769 0x23a508c58909a5 0xde41d74287850e))) (q (q (w 0x25464a886ea9427 0x136250ac0dd011d 0x262a50bc1af0706 0x1e643544a198a4a) (w 0x31600180c50cf2 0x1aa629d81af0401 0x15cc314892f0c81 0x1db437a4a1b8a1a)) (q (w 0x1c0dc4a1d8d42 0xccc17741b5836a 0x1c963d687248373 0x1ac38a87990d31) (w 0x1c561fd84050776 0x287e17a814d0225 0x19024e0c60d1381 0x7f2510c4c30bfe)))) (q (q (q (w 0x14c44184a238a4e 0x12cc0cf819d10be 0x289627b84c10996 0x289e28e83ff0741) (w 0x130a4a7c16f129d 0x1d4c514c6470bfe 0x1b74345868d0f46 0xdf426c468b8db6)) (q (w 0x1b6e0a681148d1b 0x28ae13181890459 0x1ce41dd86810e35 0x1c6e1bf84da8d03) (w 0x7ea39cc1c70589 0x149c26a4a2d81e2 0x28c629e84d4945f 0xb12519c6151215))) (q (q (w 0x81c1714a358642 0x1c6638c83ba946f 0x12ba51cc6191101 0x148426a4a3b87fe) (w 0x28fe1ed84da947b 0x2906314874f1415 0x8a2521c1cf0589 0x54408a4a4584ba)) (q (w 0x24e649c82b4948f 0xe24524c4b309c1 0x293614c89269497 0x190234ec69d0109) (w 0x28ea527c60d0ae6 0x26e43a94a3b888a 0x26e60af84ae8ea7 0x24ae13e892b0109))))) (q (q (q (q (w 0x29461488281011d 0x26ba529c38909c9 0x15cc4814a5582f2 0x29660e3897494af) (w 0x190452dc96d0bc1 0x14ec52b891094bb 0x1641da4a578a82 0x130a52fc4590a8a)) (q (w 0x180c3238a618ea6 0x204a531c60d0c02 0xbf44df4a6585b2 0xb1c134814a94cf) (w 0x10041d0414b8592 0x29ae2cb84dc94d3 0xeea536c9d71099 0x11bc321471f8e3e))) (q (q (w 0x1092538c63514df 0x29d623e8a7388b6 0x1e7253bc3df00f5 0x18944764a79927a) (w 0x1c943854a7b9102 0x17062e084ea94fb 0x1dda34ac7890d29 0x80a3c7c78f0f22)) (q (w 0x2a060e78a7f80b2 0x73c276865d0589 0x185c28686289507 0x1bfe3c486fe950b) (w 0x19e63cc86790005 0x2a1e0388173026d 0x195a544c6170c51 0x120c2154a8b8c5e)))) (q (q (q (w 0xa8c17e82b4951b 0x2a4602b8202951f 0x86c0c54a938536 0x69410d8242952b) (w 0x2a660d784d4952f 0x134a54dc36b0771 0xffc2f04a9d8a6a 0x16042bd88fc953f)) (q (w 0x2a8e2fd84c29543 0x1e2a552c0530169 0xd440474aa78e4a 0xa5c4d24351869e) (w 0x20e428488b6934b 0x147c28388448a13 0x65c42145098a12 0xc3c40c4aa9833e))) (q (q (w 0xb4416b88329557 0xcf419d808e955b 0x2ac6068842c955f 0x1952519c6131465) (w 0x22da559c3210b56 0x274a55ac5010a32 0x274e16382c501ba 0x13ca344c6890f3d)) (q (w 0x135a3cfc3f307de 0xb643fc44d7835a 0x102c4a34ab785a2 0x2264243888a928f) (w 0x18644394ab9911a 0xe1c1d94abb8c2e 0x2afe192888c957b 0x28e2560c19d10b9))))))) (q (q (q (q (q (q (w 0x5e44a34a398c26 0xf4c2084ac38526 0x1a863b686a0958b 0x190a3b6ca1d0109) (w 0xc944884a1d8c5e 0x2b262d88890958f 0xd4e044808706a5 0x59434d87990d6d)) (q (w 0xe5c21546b7810a 0x12344bb4acb894e 0x6b41264acd891e 0x2b4608982ee959f) (w 0x2b4e18482fd1035 0x2b5630a85010c51 0x18fa56bc19d11f9 0x1640804ad9925e))) (q (q (w 0xb6416b87f495b7 0xf741ef824895bb 0x2b86175824295bf 0x1da2571c7ab0f15) (w 0xeec2dd87170f36 0xc33e86ae8e2f 0x87610e818a8cfb 0xbb2357c055128d)) (q (w 0xa0c04749478436 0x141c3144283852a 0x2b9e30184c295cb 0x1baa058c0b11355) (w 0x1bec37846eb8f5a 0x26ae3d482e50de3 0x25da574c4810cbd 0x17642f085af04f6)))) (q (q (q (w 0x145428d88fc95d7 0x2bbe02989f295db 0x2bc637687a10f5d 0xa579c04b03f5) (w 0x1db4197467b8cf6 0x176c0a2827b0edb 0x19542ed82750ca6 0x1a86350808495eb)) (q (w 0x138a57bc053155d 0x18257cc5b10966 0xfc424a4061806a 0x125e1f88496892b) (w 0x172a24cc3f10931 0xfcc2e345cb87e6 0x76e01c81da8b8f 0x17220ebc03903ad))) (q (q (w 0xe40ec45c987e6 0x2516131894483b3 0x37a070c03701c1 0xfb420640df806e) (w 0x10461f68410881b 0x172207c3ed081d 0xd402d405d806a 0x17e01a805e80b7)) (q (w 0x101a562c3ed1589 0xcc1c5440787ca 0xe36019838c8717 0x11a1c7c033071d) (w 0xd941b8402d805a 0xdc61b28372808f 0x124a1b9c3e90921 0xfac2de449187d2))))) (q (q (q (q (w 0x16ee1f585ba8927 0x36a25ec3690979 0xc40e140db805e 0x16f630489b48387) (w 0x282a4dac53713a1 0x114c50749d189f6 0x283e3078a669417 0x2a3a533c5431525)) (q (w 0x188c4904a8f8c1e 0x24863048a848c47 0x2802542c4391511 0x18445124a018c1e) (w 0x27fe1f989fe944b 0x1c5a345c60d0d15 0x183450d471787d6 0x1c561f287149437))) (q (q (w 0x172a544c4371595 0x178e32e855d0bc6 0x212001c6830005 0x1a6c042465d8d3e) (w 0x21635180848d07 0xeea051c6a70145 0x1c841e743bb8e3a 0x1a6e3998460879f)) (q (w 0x118234fc73508c1 0x1cc423046a38e6e 0x12f63a584bc88c3 0x18122adc7650ab5) (w 0x1e1c30246a78f0a 0x11863d684608c0b 0x1c422adc7ad0ab5 0x1dec3af47118ef6)))) (q (q (q (w 0x1c863bd87788e3b 0x1c4a1e7c77b079d 0x1d1c39647138e8e 0x28e3a380a28e5b) (w 0x1bb234fc7470d3d 0x1e8434d46ed8f42 0x1c3e3c8870e8d37 0x1b3a353c7910d4d)) (q (w 0x1bec36146cf8df6 0x1aee3cc86ba8d87 0x19ea341c7990d05 0x1e6c4f7467b8f36) (w 0x1c163c487048df7 0x12f2355c7890d55 0x1cf438344bd8f12 0x1ac639e86b08e0f))) (q (q (w 0x212001c73d0005 0x1cf41dd40858e7a 0x1a5e37c86968777 0x1aca356c6f90d59) (w 0x1be436346b38df2 0x1b5637c86d48d8f 0xe321c5c3670715 0xd9c1c7438d86ce)) (q (w 0xe2e1f3838a871f 0xe3a1c6c3e70719 0x1f54005438f87ce 0xe461f783908df3) (w 0x25121c9c3ef0725 0x9b42f147318072 0x1cce01d800a8bc7 0x281239ac7d30015)))))) (q (q (q (q (q (w 0x1f3c005473787de 0x1d1e3e0800a8e7b 0x2a3a5c7f10015 0x1f8c005475f8f7a) (w 0x1de63ec800a8ecb 0x2a3bdc7c70015 0x1f7400547858f76 0x1e263f3800a8f0f)) (q (w 0x28023c8c6071509 0x266412447998c6a 0x1e86011807a8f37 0xbc23d6c0e101ed) (w 0x1eee4d7808f0222 0x1ef64218573108d 0x1c7c34284b71299 0xa443dd47d3890a))) (q (q (w 0x2d2140c30d0502 0xa9c33f47d58096 0x102c05a42a5854a 0xd2417a47dd80aa) (w 0x10f422488048fe3 0x112422087fe8893 0xbac1ac82488883 0x10e44614449861a)) (q (w 0x21d422387f8928b 0x27be20480b49333 0x28064578443118d 0x200a4a2c945118d) (w 0xd8a223c8c7088e 0x3741634a058516 0xc341b18a51150b 0x71c0c54a938666)))) (q (q (q (w 0x90a565c21b034a 0x38257dc31300e2 0x21c14f4afd829a 0xf9c352838e95ff) (w 0x2c0e13b85e09603 0x24ea582c72d085d 0x45409a493b8412 0xc3628210960f)) (q (w 0x2c2e1fd89769613 0x2c36242848b12ed 0xe32587c70f0f61 0x1952588c65d0e0a) (w 0x277a589c61b0b62 0x255c21549df8c3a 0xc6c09b4b158ca6 0x13c413585ca962f))) (q (q (w 0x277c439426b89d6 0x2c6e31d8b129633 0x277a58ec52309a9 0x268c2ed4b1f8c76) (w 0x2c8e43883c29643 0xb14164815301bd 0x2c9e2ae85c8964b 0x1c32594c1990985)) (q (w 0x13fc2614b2b9342 0x16ac2754b2d8966 0x2b02598c387165f 0x13d44674ac1832e) (w 0x2cd62c6864c9667 0x23a259bc9690bb5 0x16c44b54b398c3a 0xddc54e496b8a0a))))) (q (q (q (q (w 0x2a76194865686ef 0x2cee2d785670bb5 0x2cf62b384b50985 0x2cfe2d8861b0ca5) (w 0x122c58044818902 0x2d0e35387b09683 0xf0a5a2c59f0c99 0x16d432a4b47907a)) (q (w 0x2d2e31d83271693 0x2a7631d848b1539 0x10413d84050145 0x28e1b4894c8083) (w 0x2d361f583e90ca5 0x2d3e09d813d0cad 0x2442020c1630081 0x23ca5a8c6610cda))) (q (q (w 0x12b25a9c66f0cda 0x12b25aac3e507d2 0xfac2ef4b578e8a 0x19bc47c4b5987ca) (w 0x5842574b5b8cc2 0x6460c884c296bb 0xcae196832b0d39 0x2d7e21680d1058d)) (q (w 0x168c5b0c8d30785 0x236c1e145998b32 0x2d9619f82c496c7 0x2aba5b3c7690925) (w 0x1c942174b699296 0x64625b819096d7 0x2db61f283eb0bb1 0x11ca09fc13f05c9)))) (q (q (q (w 0x16bc32a44738d02 0x1f6c44f89768d03 0x1f94452897696df 0x161c1dd876696e3) (w 0x1d9e19286548b0f 0x13b25b4cb6906c5 0x2dd62958b7383a6 0x1bec1958b4912ed)) (q (w 0x1c6425b867e9693 0x2de60dd82c496ef 0x2ca25bdc7690b75 0xa444a54b7d896a) (w 0x2dbe4628b6e9297 0x186c2ed81df09c5 0x16c45a04b7f8b62 0x1764253827504f6))) (q (q (w 0x1c843a28a270bc2 0x1e8c3d287a70e1e 0x2d061ff851d0c7e 0x176c20283fb12f1) (w 0xc5c41149798bc2 0x26042534b8190b6 0x15ec13b8a5c9303 0x434359871e9707)) (q (w 0x155617182e50aaa 0x2ca2359c2e50176 0x2cc43294b858b02 0x187439287ab0856) (w 0x19044b685d89663 0x18742438652970f 0x24dc3d286409713 0x2e365c285811717)))))))) (q (q (q (q (q (q (q (w 0x280c5c7c96d0bb5 0x1c845bf84c29723 0x2e4e4b485d896ff 0x16c430d8b958ca6) (w 0x1cb42154b978c5e 0x1cb42164b998ec2 0x2df2372c6e51737 0x75450a456f8ade)) (q (w 0x285655782c5058e 0x13840de86a50715 0x1c1438c46a589c6 0xa6c1434b7d8716) (w 0x98c0c48226850f 0x2e7635387a28537 0xbd4176830f0225 0x21a431a887e973f))) (q (q (w 0x272629b89c89743 0x2e8e0d481b10015 0x1d825d2cb371711 0x182c44a4ba78e5a) (w 0x19ac30788969753 0x32c4c34ba99752 0x2eb61c48b6a9757 0x13825cccb9909c1)) (q (w 0x16c44f887598eb2 0x2ec624384a6975f 0x177a5d9c5770bb5 0x177a5dac3ff0a3a) (w 0x1c942154bb78eb2 0x2cb25ddc73f1773 0x10542694b2d833a 0x2c2e2028b0a977b)))) (q (q (q (w 0xe6a5dfc6390ca5 0x18e44bb4bc186da 0x196431b8b0c9787 0x19325e2c5b11626) (w 0x196c447431d863a 0x6ec0e781ad1122 0x2f0a32dc203040a 0xe442784bc38c6e)) (q (w 0x2f265c4888a978f 0x2f2e44284371115 0x1ae341869900d5 0x13ac135855d1779) (w 0x2c4c2ff84e08d33 0x2f3e1ff84ac979b 0x2e225d3cba70861 0x16c431783a1161e))) (q (q (w 0x223444c843707fe 0x3fc3398665007a 0x11541c4866b112e 0x2c3e445888509ee) (w 0x1f2c587817b0295 0x1c745bf414b9112 0x194c3d787b31342 0x226455c85b10c5e)) (q (w 0x12cc2b986730cca 0x151429c8835111e 0x2ea444586210296 0x52e335889709ee) (w 0x2c3e5d4819d0985 0x2bd62d8862f15e9 0x2bd45bfc6651131 0x1d343a887ab0eee))))) (q (q (q (q (w 0x13dc3e48887161e 0x15cc2598545106a 0x225c3108539111e 0x2e4257ac2b70cd6) (w 0xdac2604b0f8b62 0x255c2184bd18762 0x2ae41c484371712 0x186c2d880d11116)) (q (w 0x126c332814b1132 0x19cc5e4888c8297 0x17fc56c862892af 0x2bd44454ad98bf6) (w 0x18b457ac52f1122 0x2f263388893086a 0x2f243398bcb1119 0x18742d88a4a9793))) (q (q (w 0x2f2e0ce84ca9497 0x292257cc4f915f1 0x292627c861b0b62 0x2214446814b1125) (w 0x52e316889315ea 0x52c57ac62f16fd 0x52e338866b112e 0x2bd63358af5112d)) (q (w 0x4ec235846515d5 0x2ae44ef8bcf094e 0x1c843a286651132 0x1e943d382550f56) (w 0x19045c38a5d0f3a 0x2ea43e48883110e 0xffc445866b112e 0x29402f4aeb911a)))) (q (q (q (w 0x10940808137003a 0x11bc40d80c902ea 0x25bc2534bd388c6 0x2f4e5e98bd58c7e) (w 0x2bac17b86651572 0x20d41ff857315ea 0x14c44498885111e 0x2244294852f0a46)) (q (w 0x19ac44b8ba90296 0x18b427b888d1792 0x140c1c483a08297 0x2f5e05b80da95eb) (w 0x140c1c485b3176d 0x52e22a814a97b3 0x15cc5258a791405 0x2c4c4ae84e69497))) (q (q (w 0x52e339814a92bb 0x297253cc9d91405 0x1725edc5730a1e 0x8144a584dd003a) (w 0x2f7629d828b035a 0x13ca5efc1bb09cd 0x57c4a444f38a62 0x90c2af822c9293)) (q (w 0x2f860d58075049a 0x2f8e1ff850313e1 0x21441458be1130d 0x190417b8ad3060e) (w 0x19ac44b862f1752 0x22141ff8af497c3 0x18b41028451007a 0x223c145853b035a)))))) (q (q (q (q (q (w 0x2f842bd857310a2 0x1ebc3da89410e26 0x73c44885b11712 0xb5441a81c70396) (w 0x222c0a587fb1792 0x19cc44686711126 0x225c33288990c5e 0x6b40fe4bc98cd6)) (q (w 0xe245d74be18a76 0x224444284b307fe 0x187427b85310a8a 0x2ebe33588970ae6) (w 0x52c3e58bc912e9 0x25c64b886428297 0x25da53eca7d073d 0x19025e4c5b50b5e))) (q (q (w 0x7fa5f2c5690c62 0x16cc2ef4be78a5e 0x17fc31f4be98a0a 0x296e52d864897d7) (w 0x2822072c0e50859 0x10ba504c573033a 0x9dc52d442f8712 0x2fbe2378a5a97db)) (q (w 0x2fc6244848312ed 0x1c9a5ddcbbb094d 0xf40804bf39282 0x2fde49e84e697eb) (w 0x2c542d886711125 0x199444c8ab90c5e 0x225c339888d086e 0x52c43486250cd6)))) (q (q (q (w 0x16c44ae4bf98712 0x2fee291862c92bb 0xbdc5e94bfd88aa 0x226455c862f15d6) (w 0x15cc21b85171752 0x224c1ff866b112e 0x1154447862d0a52 0x22441ca81dd17fa)) (q (w 0x19cc332888d17f2 0xc840ac836295d7 0x1fec575888a97a7 0xf34232871895d7) (w 0x190a5fcc6430c82 0x2ffe2328bfd8c66 0x30061b584630849 0x5d4601c0c901f5))) (q (q (w 0x301e29d862c980b 0x30260dd818d03f9 0x18cc5468bf30c85 0x1304595839a97e7) (w 0x222c5d78b7e9657 0x223c4b985411126 0x302e22a8c06975f 0x19cc4464baf975e)) (q (w 0x1fec5758835175e 0x22144ce87fa95d7 0x265c4424baf95d6 0x255a4cbc7fb15d6) (w 0x12cc271875d0f62 0x223c44881bf0b62 0x14fc29c852f1126 0x18bc30f899709ee))))) (q (q (q (q (w 0x52c434866b112e 0x2ebc41a8aeb110a 0x324212453f96fe 0x2c4c2d88b3692af) (w 0x2bae3a98a02932f 0x177259bc4f9132d 0x12960b184a51792 0x2dfe31885710c81)) (q (w 0x52c43482cf0a7d 0x14fe06e89c68297 0x12b24e3c3890855 0x222a04cc09d0132) (w 0x14842e04baf8c2e 0x303600683708b83 0x27604d809d0bc1 0x1f2607c1ad09a9))) (q (q (w 0x3046099812f07be 0x23a609c5971311 0x7c41d94c1582d6 0x30560bc8c14982f) (w 0x19ea60cc52109a5 0x10f44454c1b817e 0x52c4f08894983b 0x52c5d7889493c3)) (q (w 0x95412884e2975f 0x225460e8884983f 0x51432e4c1d8296 0x94c25784a90142) (w 0x4040a480fc9843 0x309606e80fe9847 0x71c4a78bab0201 0x253e44487cb0396)))) (q (q (q (w 0x21425d5c0ad0201 0x1d3c2614c278aee 0x30a64978a028e9f 0x19e633c86fd008d) (w 0x1bf62338485094d 0x20d40a582d71129 0x2ff62348bfc9857 0x30944d6804d130d)) (q (w 0xa14557808f01ba 0x30b644487cb052e 0x184c50d86751125 0x2264317814b112a) (w 0x270260ecc1d0cd2 0x12cc2b98c2f94c2 0x27cc448889310a2 0x261c2998543031a))) (q (q (w 0x253c065820303f6 0x2ea460e80590202 0x113c61686691132 0x164493494f82fe) (w 0x143444288911126 0x30b44a7851309f6 0x19bc44b8309089e 0xb6443487fb02fe)) (q (w 0x30ac0a5889505a2 0x18bc3338898929f 0x21a260ecba90c86 0x1644938c2d85a2) (w 0x30c614c814b112a 0x30c4619c2d90ff5 0x143444288911126 0x2254615851309f6))))))) (q (q (q (q (q (q (w 0x1e444454c318296 0x307461ac7a312b6 0x11bc0a588950612 0x30764a7888d1862) (w 0x224c2b98c350c91 0x11bc1848ba9183a 0x22544a7888d1862 0x19f40874c1d8296)) (q (w 0x4940ca81a30176 0x18c07b80bd056a 0xfd42168aa501a2 0x27dc253863902b6) (w 0x222c55c89df0952 0xa5c0bd80531132 0x220c1908aaf067e 0x2ea444487cb0f92))) (q (q (w 0x21a416c87fb13c2 0x22340a5889505a2 0x8d205dcc2b129e 0x17fc0318b890baa) (w 0x67c1fa84c3154a 0x224c42884a70aee 0x19b418c88991572 0x225c14b83630cc2)) (q (w 0x2ec4d086cf183a 0x1a3c3c687950e8a 0x1c943d587970dc2 0x27845d486290f16) (w 0x253c44682d90ff6 0x222c0a588951856 0x10ac2998abc821f 0x2214448836b00b2)))) (q (q (q (w 0xffc4e884cb07ea 0x224c0cf84a70aee 0x198433688511572 0x307444b83630632) (w 0x1e344d0878b0e4a 0x2ea431487950e8a 0x223416c87fb13c2 0x52c44a8c2b129e)) (q (w 0x2f415a467d9116 0x130c02c860301ee 0xffc0cf80dd110a 0x214404785770bc2) (w 0xa6414582851126 0x1f2c087867d04e2 0x1e4c39089a11112 0x1e343ca87450176))) (q (q (w 0x1eac3cb86e10d1e 0x2ea4314878b0e4a 0x21a416c87fb13c2 0x30ac4a7888d05a2) (w 0x2ae205dc14b112a 0x2ec0ac84a90cc2 0x1e543a28c1d112e 0x22344f08ba90c52)) (q (w 0x2ee0a58895129e 0x224444980591499 0x144c27d850d110a 0x1fec5d780bb021f) (w 0x225416882d910d2 0x151a05dcc2b0296 0x7f40fd867d80b2 0x12cc2d884e30376))))) (q (q (q (q (w 0x27cc0d58986949b 0x16c427181bb03f6 0xb2e06e82ca930f 0xa5c1428aaf011e) (w 0x52c16c8894957b 0x214418c864c9863 0x130c2b28577186b 0x2cf438c867f096e)) (q (w 0x1434314878d1342 0x2ea43e48883110e 0x22523e4c14b112a 0x2dda087c14b021e) (w 0x19b44494883896a 0x30c15987c916ef 0x118c60e8897017e 0x253c446846d08ce))) (q (q (w 0x290c57b81fa8f93 0x1f2e44487cb039e 0x224c3e58a4d1121 0xa2c330866d1132) (w 0x52c0c6819f10a2 0x30ac60e8897097e 0x225c2bb8b768f97 0x130c2b28c35183a)) (q (w 0x1f243e582b50c06 0x1e3449e86e11342 0x43c314878b0f2e 0x2ea4168886913c2) (w 0x2ec231814b112a 0x307444b894f111a 0x2ebc6158c310ff6 0x43e44489e88177)))) (q (q (q (w 0x129a3e4c3ff094d 0x30b444a47cb9572 0x1f2c44649e98296 0x1f2c231810e8f97) (w 0x1984336889307fe 0xc1442882f7111a 0x18a43ca8745110a 0x22545d488850a26)) (q (w 0x2ec60e88970296 0x253c44689e1175e 0x80c0e78890821f 0x52c44a84f709f6) (w 0x225c33088988f97 0x2ebc1458986949b 0x196c0e78ac8930f 0x12cc4c3465b8406))) (q (q (w 0x224c32d85331122 0x1e2c49e8a4d0cda 0x43c02c87cb0c52 0x2ea44f48baf13c2) (w 0x253c446814b112a 0x21441458c1d112e 0x2ee61580bb060a 0x30ca087c1cf0591)) (q (w 0x2ee0a588950176 0x15b6318856d0c81 0x28fa32dc2ff05c9 0x9a40c547cb87c2) (w 0xc0c417426584ca 0x235c4aa42699132 0x2e642ff8b1490a3 0xe2430e8437090e)))))) (q (q (q (q (q (w 0x253e298862c912f 0xf0a4aac0290015 0x14c42784987903e 0x1ccc27849e1839e) (w 0x29ba51fc1af034e 0x11644ba4a4d8c5e 0x73c278803b0722 0x1e624bac5310c5a)) (q (w 0x2b41004a6f8af6 0x2b9c15a4ab983fa 0x3ec00c80fe9593 0x2bde02f80fe95cf) (w 0x16c44f884a10ca5 0x1c843ce87ab09f2 0x114c21244a18f4a 0x13d25bbc0c9162b))) (q (q (w 0x37a1d3c4ed074e 0x17542ad4b99829a 0x15c102455b9616 0x2ebe02c82049753) (w 0x13e42714c1d8a8a 0xc9415f4c2b8966 0x2e6c3b04c2d8552 0x2e6e24385b11856)) (q (w 0x16c43ce893d1855 0x30d64a089c09863 0x30c261bc2cf10f5 0x30e631f8c318c36) (w 0x23ca61dc2cf10e5 0x19c44884c3d8ce2 0x186c57c4c3f8cca 0x15cc3178c3895f3)))) (q (q (q (w 0x18fc2eb84a69873 0x1ebc3da89410e8a 0x17542e88bd49883 0x18bc2438c411712) (w 0x12cc27c84c28ba3 0x1a7424586568bab 0x1752620c61f0656 0x2a3a621c60d0ae6)) (q (w 0xb3c43a4c458dc2 0x312633588f6988f 0x2412625c67111cd 0x19ac4874c4d8ce2) (w 0x30541b14c4f8ce2 0x2bac6214c51861e 0x2e42629c60d0ae6 0x2c7a62ac60d0ae6))) (q (q (w 0x15cc59b4c57864a 0xf542084b378c5e 0x316e0d7820498b3 0x19442554c5d80a2) (w 0x31864b48b8898bf 0x2e9627c85b11749 0xb1449e81bb1855 0x2cdc2ed83210ee6)) (q (w 0x186c2d8857309f2 0x23c0a681b8966f 0xb140e58c51052e 0x318e199830f058e) (w 0xeca632c57b1405 0x1912633c05106fa 0x80a322c6490bea 0x310a324c1fd0036))))) (q (q (q (q (w 0x1d82634c5731716 0x17fc2728b05960a 0x25bc3224c6b8c42 0x11140af846f095e) (w 0xe41644c6d87fe 0x1d642ec4037806e 0x208418b88588eb3 0xc1c0cf82b498df)) (q (w 0x206418b884e98e3 0x31d6167887e98e7 0x15dc0cf89390ba9 0x31de5ce86409273) (w 0x21b2302c72d0c09 0xb3c43c4c79859e 0x31f6317865298f7 0xb1263acc751021))) (q (q (w 0x10aa63fc2c902a6 0xdbc49a4c81890e 0x12cc5294c8386da 0x6943c24a5389fa) (w 0x10042564c858fee 0x13bc2f381fc990f 0x30d43d744ef839e 0x27664ec8b1a8bcf)) (q (w 0x30d628185b1112d 0x322616782d51065 0x31ee63d8c351875 0x213a645cc890a62) (w 0x15942bd8b1d035a 0x2f742f184ea991b 0x9c443b884f06c6 0x129428782f7060e)))) (q (q (q (w 0xe540718b951406 0x564307862f07fe 0x58c232815d1792 0x21bc435846b0f8a) (w 0x15cc6468876894b 0x3182252c4a5191b 0x5740b184a51792 0x21ac3e2886f0c5e)) (q (w 0x11bc40c846508d6 0xabc50144a5890e 0x1eac5978b8898c3 0x11142528bcf0e7e) (w 0x129624382cf0c5e 0x12b40ae81631791 0x1e9c3d587451712 0xe4424384a50f3a))) (q (q (w 0x322423584651876 0x18bc1ff8445072a 0x38c645866b18ea 0x21ac3e2886f0f8e) (w 0x121c61d44a5859e 0x11143d38745094e 0x183c317863f07fe 0x19ac63a82cf191a)) (q (w 0x30ea597cc8901c6 0x31ec59784a50c3a 0x2cbe0b18976894b 0x30ee16782d910f9) (w 0x30ec4eb84a518f1 0x14ec60744a59912 0x15cc2bd88b510a6 0x318c0a54c0f8aca))))))))) (q (q (q (q (q (q (q (q (w 0x252417e881d18f7 0x1ed44a087451406 0x183c3e788af0f5e 0x22dc0e784f29917) (w 0x322c5c485ab0b62 0x10ec2438391181e 0x275c458862f0f9e 0x67c2bb85d489e7)) (q (w 0x19ac45e47cf8c22 0x12944eb84f3181f 0x322e16a883889e7 0x212c3de8c611885) (w 0x17343a6879d0cd6 0x1ef630884bf05aa 0x16c43178b89107d 0x3236335884a98c3))) (q (q (w 0xb543de87ab18c2 0x318629c81fe8f7b 0x1ef616a87bd1086 0xb543de8be71089) (w 0x12b2279c4f31916 0x39630e848701ca 0xffc5a0848717a9 0xd1416247bd8c5e)) (q (w 0xccc16243458396 0x296450b87649683 0x129427b85030fc6 0xe42645c4f301c6) (w 0x73c2788c8f8076 0x13dc1ca84a51916 0xe4434c4c8b89e6 0x322c3e088450d33)))) (q (q (q (w 0xb541ca85cd0c9e 0x13dc31684f30a06 0x1f7c0e78bc69917 0x143c645884311f6) (w 0xe5425284f70a06 0x25c23efc2d509e6 0x183c0af846f0612 0x2a745978bce978f)) (q (w 0x1e743d387ab0e8a 0x16bc2da846b08ca 0x15cc5ca8bd51406 0x285c0a588fb05fa) (w 0x1d945e3882718c6 0x1874243862f0c1e 0x2394467890914b2 0x228c3f187e1119a))) (q (q (w 0x38c33583ff088a 0x15cc54c88e2965f 0x31ec4104a998aca 0x2a645c3830905fa) (w 0x2964317860f0ef2 0x30d446187d911d6 0x38c3358b2f0b62 0x268462147d987fe)) (q (w 0x27c45c38775055e 0x18442d8862f0ae6 0x1f3c4d189f09533 0x19ac47549a38aee) (w 0xffc61a88e31532 0x2cbe33589089533 0x58c5ab4c7b8ae6 0x2f6c501827d0f4e))))) (q (q (q (q (w 0x318c369814b05fa 0x209c2d785b50df6 0x2f1c5ca846b08ca 0x19ac484862f17aa) (w 0x228c1ff8445045e 0x187446788cd0fc6 0x1b4e30888e5090e 0x1d145e4815d179d)) (q (w 0x11945ed87a704f2 0xc1c4e08b9508d6 0xffc222862f17aa 0x1b4c42f8b2f0c22) (w 0x23ec30e848718f6 0x228c3f088cd11ca 0x12943ec853b1532 0x1b4e3ef82d509e6))) (q (q (w 0x12943698c8f13c1 0x31f2369c4f3072a 0x323423584651792 0x121c256815d02c6) (w 0x1efc41d883f0c3a 0xffc22287b1106e 0x1ca4072883e82bb 0x3961ff844502ba)) (q (w 0xbf40a58ab113a9 0x19ac42585731406 0x250441f861d090e 0x111439f87410e4a) (w 0x20fa0aec8430c22 0x39425387d9890e 0x3961ff844502ba 0x2fea0aecc35107d)))) (q (q (q (w 0x57442285230d32 0xb5436987c101ca 0x173432784f3072a 0xb6442440e5894a) (w 0x1b4e29384f089e7 0x2df23e0c4870859 0x26523efc487090a 0x278632481fd034a)) (q (w 0x80a54cc48711d1 0xb145578057052e 0x235c3f581cf0a66 0x27ec51a865896af) (w 0x225251ac93d0f56 0x1ec4329863b13aa 0x27ec5cd875d01a2 0x186c2d884f90376))) (q (q (w 0x252448949fb8876 0x252618b83191056 0x18ec1518b431711 0x12cc30881b9112a) (w 0x1cfc474843b1292 0x1d343e788631732 0x16c427c861b146a 0xb240718b57120e)) (q (w 0x2d5c48388e913f6 0xb2616c88bb1532 0x241a4a4c1ab15e5 0x27ee4748c35021e) (w 0x27ea51acb930cb1 0x17824fdc2c905b2 0xc6c390836304e2 0x1e6415a89130dba)))))) (q (q (q (q (q (w 0x5640af80e91056 0x20aa5bec2a305b2 0x3041b5891314ea 0xad426589c1017a) (w 0x1d0437089a11282 0x184416c80e30e92 0x15dc0cf850f072a 0x2a8a3a4c2f90546)) (q (w 0xc8436e8657126e 0x2f3c0748b7d056a 0x18ec15182f90e92 0xffc22286110936) (w 0x3a62bb819f0a1e 0x73c0748b411129 0xffc16c89a3120e 0x6e2074c2c90a1e))) (q (q (w 0x241a3a4c30d1732 0x225431d8b3f1486 0x23a2551c0e30e92 0x22545518321163e) (w 0x38c07488630e92 0x2652074c9fb05b2 0x29d452c8749819a 0x126c2e680e30cee)) (q (w 0x57c41583950fd6 0x2f3c07583a306d6 0x1ed438983ff0e8a 0x3a416c84450a1e) (w 0xb6454c82c90c9e 0x3ae14b8af281d3 0x1b4a164c2971751 0x30d448389fb839e)))) (q (q (q (w 0x23a43f588bb0722 0x319c62c84dc8723 0x265253ac53d06fa 0x38c1648a7514b2) (w 0x265253ac53d0fd6 0x29d454cc1a7035e 0x17341c88b570726 0x3a447f87eb0936)) (q (w 0xb6425282d509e6 0xa2c43140e581ca 0x3a617b830706c6 0xbf407483331129) (w 0xe4618b8b6881d3 0x2e7a252c43711d1 0x130a17ac2f5029a 0x103a53ac4b309fa))) (q (q (w 0x175c2ad440f87a2 0x175e46f83c28ab7 0x18441b781a3098d 0x14c07080fe9547) (w 0x1d4c3234af3810e 0xffc281839a96af 0x2df6169884c96d3 0x1d325c9cc2301c1)) (q (w 0x97c0ed4b9b929a 0x97e02686a9040a 0x27ba0ecc18903b1 0x1d43a546a980e2) (w 0x22524f7c313026e 0xec1c948958296 0x1cde01d87368727 0xf0a3d0c3db0f41))))) (q (q (q (q (w 0x22241e14bc791ae 0x16662c8859898f7 0x13ca60cc5931831 0x19cc61e44f385aa) (w 0x2c060198b0098fb 0xdda4a5c3171295 0x187c61643778b2a 0x317629e8c5c985b)) (q (w 0x15b2633c53d18cd 0xa344a4456d8c1a 0x2e163068b849293 0x29c25f4c27517d1) (w 0x2452c4a718606 0x28fe2938a3e94b3 0x1eea638c60f18e1 0x23445b847bb861e))) (q (q (w 0x2b662fb8ad896e3 0x282233cc3650cf1 0x183461c4a098a0a 0x31a63068c689873) (w 0x2daa3efc3e90fbd 0xfa45864c8b8c42 0x2e363068b8c961b 0x25aa566c3e91599)) (q (w 0x18845ec496b8c36 0x2fc61f48bf097b3 0x2c2a5edc60d17b5 0xfac5e44b0b87ca) (w 0x320e1b28c829793 0x25e25aacb551841 0xf942ad497996b2 0x2d265a68b488ab7)))) (q (q (q (w 0x2cb23e9c3e90fa5 0x183c5044b2d8c22 0x1f7e1b387de9413 0x12825eec31717b9) (w 0x187c5a444a18c36 0x28e05187d29693 0x2d8a3e9c05301ed 0x2a525b1c59b0b16)) (q (w 0x17dc2724a95834a 0x32462d084da9843 0x324e0cd818f0cfd 0x15fc64ac46b0c89) (w 0x166c2c58b22992f 0x5e403681369933 0x32762af82ec9937 0x191a64fc32105c5))) (q (q (w 0x18d43078a8f1286 0x328623d8b229287 0x1352651c47d10fd 0x199c4404ca58b12) (w 0x21f40648ab6994f 0x19c461d4ca98ce2 0xbb2655c1750ff2 0x21a4110c9af0442)) (q (w 0x2243e3887105fa 0xd8c1908b18995b 0x190c3ce87ab1633 0x183c2318289195a) (w 0x18bc33a88751956 0x328c65086671102 0x2ab414c8b188513 0x118c321879d0f56))))))) (q (q (q (q (q (q (w 0x19d443a8cab0c1e 0x21f433388810c5e 0x1eea58ccca30ce2 0x162c10f824900e2) (w 0xc1c434884f0526 0x32841448b1905fa 0xa2665187c710e2 0x1eee3078a1d194d)) (q (w 0x96e32b825b0ca5 0x2b7258cc95b0c51 0x21f414c8ca181ee 0x5340a783630ce2) (w 0xa2409b80170266 0x4cc11081149947 0x21c43e3808f0512 0x4dc03e8ca31646))) (q (q (w 0x28341b142218512 0x3282651c9af0222 0x328629a853700be 0x18a421a80fb1331) (w 0x21dc4e087a312b6 0x181c51c84f71942 0x19c4136887d0be2 0x283404783630cea)) (q (w 0xc0444087c710e2 0x20cc16b887c84db 0x53c1b182990ce2 0x328c43486db04da) (w 0xf5c336887f0cce 0x4cc110807707c2 0xa243e38871026e 0x6643664077909e)))) (q (q (q (w 0x31c2110c60d0b02 0x32a403b426d8546 0x17a42f2856280ef 0x2c8c3bd8aad12fa) (w 0xa741b1835305d6 0x29403981331936 0x1dc1448ca9026e 0x19c443e40738c9e)) (q (w 0x18a2039cca700e6 0x12742c3871709f6 0x195c1e684650aa2 0x1ebc32087bb0caa) (w 0x1bb4127895b0f3a 0x23c51c86ef0dd6 0x53c43a887d05ca 0x220433a86710642))) (q (q (w 0x21bc435866706c6 0x8bc2e687c710e2 0xa8c3078ba10526 0x21a4336887f05fa) (w 0x40c039813700e2 0x1de1448ca90266 0x1c409a8c991251 0xa243e38871135e)) (q (w 0xd8c03b80730526 0x2702039c0730526 0x5d455b4077925e 0x1ce338887d00e6) (w 0xbc2144c5b11641 0xce41764353866a 0xf5e1f0864c879b 0x154613d82751619))))) (q (q (q (q (w 0x323a022c04514d1 0x15cc265458788b2 0x23f428b88b88ddb 0x144428e88b48f77) (w 0x16841e147bb8f76 0x9242cd879a9253 0x9241ea840c8f37 0xd6c4d78071016a)) (q (w 0x86c00486710626 0x27aa4ccc00700c2 0x53c04749eb8626 0x1740e282f31473) (w 0xc4c4cc81a515f6 0x17610d8009000e 0x2bec17982651471 0x86c0048313034a))) (q (q (w 0x2403889ae838b 0x28e664784f49333 0x27fc51c4a698aba 0x2d251cc9e513ff) (w 0x28e41ea8089182a 0x6142a48a690786 0x924121879b099a 0xc4c02e81c500c2)) (q (w 0x266410d8009000e 0x1862c7892880bb 0xa020e2c62f13bd 0x174266c0090436) (w 0x6a42d0871a80bb 0xc4c02e89468e37 0x24141879a80bb 0xbb4179814f1332)))) (q (q (q (w 0x2a5a141c21b0626 0x86c18980090502 0x2eac04749299332 0x28e60a780b104c2) (w 0x27fc534c5490c59 0x5cc07d4ba188aa 0xccc57e8ba113ca 0x9241218061030a)) (q (w 0x266414189291472 0x32422a82ed05e6 0x86c004831300ba 0x27962268a6880bb) (w 0x924121818513fd 0x2cc04749ff8436 0x27fc05882610962 0xbcc0a780090932))) (q (q (w 0x92a4ffc21b05da 0x2792125c1a900c2 0xa0c23b866313fe 0x113417689990496) (w 0x176189821b00ba 0x2a5c1468265011d 0x26640a7805d034a 0xc4c00482ed05e6)) (q (w 0x106409b405d8436 0xe4c1d8841d883a 0x2b405981ff0a5e 0x99405880b3811e) (w 0xbcc0a780090486 0x114410d82ed1332 0xe4a132c31300ba 0x11361dc83b10a5e)))))) (q (q (q (q (q (w 0x114405882610165 0xe9427683928163 0x21142438b968167 0x20fc4258847109a) (w 0xb3443c42619082 0x27c459688fc874b 0x1ecc4d08721074a 0xe9631789df0f5e)) (q (w 0xe961d28c47100d 0x187c15084b31735 0x21cc47188e51886 0x183c31783a511ce) (w 0x22045be8812874b 0x121c2d88a348cc7 0x23dc48788eb1212 0x6341308663074a))) (q (q (w 0xc8457e80f90672 0x13dc4d786a90666 0x157405983b509ea 0x11341fa83d50786) (w 0x275c125828313d6 0x9242b28265030a 0x24179814f0162 0x86c1768999083a)) (q (w 0x3e6189805d08a2 0x12c2130c0af135d 0xb343fc43a588ee 0xccc4d78c8900aa) (w 0xc4c17689d701f2 0x107602e80090436 0x21140e2895f1885 0x210c4258847109a)))) (q (q (q (w 0xe9420e8841107e 0x3e413083210932 0x92c4eb8265031a 0xa0c179814f1332) (w 0x114410d831305da 0xce400489eb00ba 0x3e610d831305da 0x92e29785e309d9)) (q (w 0x924125835b01f1 0x2664004814f0162 0xbcc1768265030a 0x176189821b00ba) (w 0x2952058c2d7120d 0x15cc48940f98012 0x211a125c8ff121a 0xb4c407426195ae))) (q (q (w 0x2122132cab710fa 0x4dc0648265139a 0xccc1e6867708ee 0x86c02e84cd0f36) (w 0x27ac07c89290626 0x634261405d9332 0x3e612482430aca 0x251a132c5b118a9)) (q (w 0x2a5202ec31300ba 0xb3443e42838392 0x14441448b2c879b 0xf3655683cc883b) (w 0x2882226c1d30589 0x1b7449989370f46 0x178e0ce88fa899b 0x2432144c2890ba9))))) (q (q (q (q (w 0x323a331c84715da 0x69c4b346a983fe 0x1f3c27c8b208f37 0x17a40fe49298aee) (w 0x1bac64f82c4926f 0xb3459688710e9a 0x18d42b28937107a 0x236c17e82a31196)) (q (w 0x62411c8b330b2e 0x22241168229030e 0xfbc04683c107e6 0x11bc4c3422d840e) (w 0xef40bf8175118e 0x33437c42398782 0xfbc2754937826e 0x233c2f4895f87e6))) (q (q (w 0xb34438496791a6 0x273616888709333 0x28024f2c5e911a5 0x18a41b58435075e) (w 0xfb43a8895b0982 0xb6440149eb87de 0x261c49b823913ff 0x280c31f830908c6)) (q (w 0x186c27d89eb0f46 0x19c446f88d70c5e 0x12cc4f286670cea 0x165c11d88cb0c1a) (w 0xf041de821b047a 0x234c11688db0aca 0xc1c501422d92ce 0x22bc5008ae48477)))) (q (q (q (w 0x1e8c4ad898b047b 0x235c30d86070476 0x199c33a867111be 0x197a11dc5650bd2) (w 0x8ea49bc3f107e6 0x215c11385a9030e 0xef446d8967045a 0x236469808d0782)) (q (w 0x232113c52d0f3d 0x234a046c8d30cda 0x1644ff422d8cda 0x7f411e84d10766) (w 0x185430383ef07da 0xc1c50187a312b6 0x19d446b88df0c0e 0x159414c86710cce))) (q (q (w 0x16a429b8227119e 0x236c42b83c1077a 0x234a116c8d3045a 0x13bc438423b8ce2) (w 0x16411e82d1119e 0x200c30983ef040a 0x19b446d860705b2 0x13be33388df0cea)) (q (w 0x259e46781cf10e1 0x2796303823d05a2 0x1641d984d109dd 0x256c16c880313ca) (w 0xfb41838a030f46 0x17a42f6856507de 0x19b446d86070cea 0x16a433388df0c26)))))))) (q (q (q (q (q (q (q (w 0x215c1e083bd0cda 0x111c02c86b489a3 0x235a223c43513ca 0x234c116823b09a2) (w 0x4ac07c422d907a 0xd8c17884b309f6 0x27340e78333119e 0xbf41848c7b130e)) (q (w 0x199c46f8a0305ee 0x2342b283c1077a 0x2d8c306883d051e 0x8b42cb88cb0b32) (w 0x1e344a089a111a6 0x185430c8966811b 0x18a433a844681f3 0x21c40e788cf09f6))) (q (q (w 0x2d8c306808d05a2 0x8b42cb88cb0b32 0x234c2f4883d01f2 0x3e621e88c2811b) (w 0x18a433a80591401 0x268416c878d1006 0x7f4101818d13a2 0x13ec30a860d051e)) (q (w 0x15942f48227119e 0x23441e85971196 0x234c116859916c6 0x23433888d6811b) (w 0xa8c4a6408d91a6 0xb5440142278c76 0x235c16b808c845b 0x185c461408d8476)))) (q (q (q (w 0x277c5e984a8888f 0x8e41b144d1890e 0x18bc4ef832109a2 0xb5c46b42399186) (w 0x18bc156894c89df 0x261c18b8238855b 0x270450e885708de 0xef416c8803055a)) (q (w 0x25043a287ab0782 0x236c3c5878d0f2a 0x237c4638a01047a 0x12cc33386750cda) (w 0xa6446588cf0c2a 0x20f429b852d0a86 0x8e646b88d309de 0x17c427782991079))) (q (q (w 0xfb404688d30472 0x3e4457408d87e6 0x235c305808c81f3 0x19cc463408d8476) (w 0x8ee291895e8473 0x13dc11eca630569 0x15cc30784550c5a 0x115421242ad811a)) (q (w 0x144437680bd06d6 0x8ec465819d055a 0x230c5c485b1119e 0x1b843a882d51006) (w 0x1e743d487a30f56 0x237c237862f143a 0x19cc33288c708fe 0x19ac46d860f0612))))) (q (q (q (q (w 0x2341e083bd130e 0x22bc21b842c855b 0x233c3ce852f0e4a 0x2342b98c531406) (w 0x22ba2ccc4870c3a 0x8ec29c88cf186a 0x6742cc423b811a 0x18b4068823b1196)) (q (w 0xab433988c7180a 0x8ec31645998c1e 0x22bc21b87bc8477 0x4dc01e804f08c6) (w 0x1be406380750202 0x15cc59b88cf03a6 0xd8c138823b1196 0x5d41998b41118e))) (q (q (w 0xc1c44a88570ce6 0x183c2cc82f705fa 0xab4313808d0fa2 0xab633588da8477) (w 0x199446f423b8476 0x8b422a823b0b33 0x44a116c9991186 0x5d41b1423b822e)) (q (w 0x10140b084ac8b53 0x17b633088de8bd3 0x197a35ac57b0c81 0x31ec1f883f30672) (w 0x19121dec3c1077a 0x13ba1e0c57908e2 0xcfc32f422d845a 0x1ef62bc8c9489df)))) (q (q (q (w 0x20f40e785310f3d 0x149c27548d3845a 0x8b441e83ef07e6 0x1e7a4b3c8cf12bf) (w 0x261e116883d039e 0x13aa41ec22d1079 0x24aa4ccc8cf0a62 0x307c59f8b13028a)) (q (w 0x67c49e87ab0142 0x314c132879d170e 0x18bc501861b0b62 0x183c11687d107c6) (w 0x23427c84b30ae6 0xfbc1f98998845b 0x13e42604265907a 0x232c2b9860d0966))) (q (q (w 0x11441d7836b06f2 0x22bc3d785451342 0x16c44618c351712 0x20f41f783ed0c5e) (w 0x166411c808d04ca 0xc8416188708473 0x2c4c06881bb057a 0x24f43d58bad09ce)) (q (w 0x10f41c48ad50f16 0x1404309862f0c0e 0x2342d8823911ae 0xde460b8a1884cb) (w 0x149c3cf83ef07da 0x14cc07c43e3907a 0x8b443888cf130e 0x207c18482d11436)))))) (q (q (q (q (q (w 0xfb41f8844f074a 0x232c309862f107a 0x18f433b817f11ae 0x2342e682390c9e) (w 0x3e611c88d713fe 0x230c457826512cd 0x193c31e86770896 0x3e404685cd0472)) (q (w 0x233c13288c2845b 0x284a132c0f912be 0x20f41f783ed0a7a 0xe9413288ae874b) (w 0x251207cc0f9045a 0x237c11c88d70cd2 0x19a446f422d81f2 0x257c465426581f2))) (q (q (w 0x2b5431488cf0a1a 0x23411c88d70c0e 0x29c41de479f845a 0x8e446b8607103e) (w 0x99446380f911be 0x235a132c78d1282 0x237a3e8c23905b2 0xb9a1dec0f9077a)) (q (w 0x4cc19082070206 0x6b418b8a05048a 0x15942bd88570516 0x3240ba84631196) (w 0x200c3218a1b0c82 0xef431a87d105fa 0x8e446b8607107a 0x1e2c375822d011a)))) (q (q (q (w 0x8b6132878d1282 0xfcc30c84ef10e1 0x237c11c88d707e2 0x8b43cf40f981f2) (w 0x290c41e40f981f2 0x22bc63386f8845b 0xfbc1f688c30712 0x30ac27388cb107a)) (q (w 0x1e2c49e82c50376 0x233c2d885010e72 0x24dc46f883d045a 0x2812116c9cd011a) (w 0xccc4e6423982ea 0x1eac4638b1f1112 0x8b611683210f16 0x8b407c866f11b5))) (q (q (w 0x10145ae422d9186 0x236c11685ec84cb 0xe245b4422d81f2 0x233c1f188ca85cf) (w 0xef604685010a1a 0x235c156c0f90559 0x121c372422d845a 0xfb6298897287c7)) (q (w 0xef41f7c60b0c51 0xab446b822d08b6 0xfba1dec0e3086a 0x114c1f7c8af0a32) (w 0x8b421a83bd1006 0xef615688d7011a 0x248446583a507dd 0x234463822d0872))))) (q (q (q (q (w 0x230c1de82ad11ae 0x23607c88db0cde 0x234c43840f9888e 0x166430d861f119e) (w 0x23604680f911ae 0x3e648385411209 0x8b625483c90959 0x2ca2156c37d0015)) (q (w 0x130a1d2c5770a22 0x17cc1d243bd8a22 0x187443943a58bf6 0xe427843c98c3e) (w 0x2fec35481ff0d32 0x301c47d43ef8a46 0xb5430e883e87e3 0x2d0444a43f392ea))) (q (q (w 0x186c1f988e4888f 0x2f1a1f9c3c90c3a 0x278443144ef88f2 0x111e17e84468b33) (w 0x10922f6ca3f1445 0xfcc474461986d6 0xf0a1f9c6130c3a 0xe0421243c3811a)) (q (w 0x2b7c01281368703 0x130a34cc0790486 0x4ba372c19d0ae6 0xc1c48b46f9822a) (w 0x1884476479f90ce 0x23404747d19216 0x200e04689ae811f 0x274a40fc08d1419)))) (q (q (q (w 0x2341a8483d811a 0x215e0468aae86a3 0xa02438c08d1525 0x2345284281811a) (w 0xa1e04682869113 0x3052457c08d1429 0x23463148c3811a 0x232e0468abc918f)) (q (w 0x172467c08d18a1 0x2341c8405d811a 0x18604680608723 0x2692469c08d13cd) (w 0xdfc1e1408d811a 0x236e31088e691af 0x237e43d862511cd 0x24de5548ac11061))) (q (q (w 0x21324a2c4790785 0xb0a4afc3f305aa 0x19944af49678642 0x261e33288f892bf) (w 0x25d448549998ce6 0xfcc4af88ed0c42 0x199453d495f8cca 0x2f1a4afc3f312be)) (q (w 0x269643185a30b22 0x26be28f851b1171 0x2736483862111d1 0x2f1a4e9c37b0849) (w 0x2c924f0c5a10b1e 0x185c47349e583a6 0x17ec2f986e493cf 0x147c28a88b48dcb))))))) (q (q (q (q (q (q (w 0x27ae2d183c28a3f 0x13624ffc2fb1059 0x16741e14a0191ae 0x1932506c9890b1a) (w 0x143445a4a1391a6 0x144c45c4a158a32 0x239250aca1511fa 0x27364e686150c2e)) (q (w 0x111c41581cb1185 0x3a63f5830901d2 0x2d02223c58d09b5 0x222a463c8c70072) (w 0x2452511c8eb05fa 0x171427a4a339466 0x13d439b84ec946b 0xcfc52184f28e6f))) (q (q (w 0x257c16c89151876 0x198448943f387e6 0xfcc4e64a3981d2 0x187440243f392be) (w 0x1874472495f9026 0x23aa3e8c7d10c36 0x2ce448a4a518c3a 0x29a61e48a7a94ab)) (q (w 0x40253dcb8f0c81 0x1540474a9382e6 0x2a4e02a8a92952b 0xb1c0ea80dd011d) (w 0x2abe01b8351058a 0x273a55ec0490201 0xd4441e49cf838e 0x74c2784351806e)))) (q (q (q (w 0x2c0e98a349583 0x1fac1c1837f178e 0x167e2cf84da946b 0xa5614a81730d5d) (w 0x2652357c47d12ad 0x25264a4828d13c6 0x218c293819f11fd 0xd4402989491572)) (q (w 0x2caa4a4c18d039e 0xc3b7495787fe 0x16245e340038926 0x162c5e345958b2a) (w 0xfba4f1c8630b36 0x245a1f7c6650ce2 0x187442c4a5194a2 0x22bc0bd88710f3e))) (q (q (w 0xc1c0a58b410072 0xfcc4af8a6905fa 0x29a6332866b14a2 0x238c372857315d5) (w 0x2ae62f988ed107e 0x213437285731715 0x13dc55c861d1206 0x17e42f9862d129e)) (q (w 0x2b5e02a81009573 0x19ac52883ef1571 0x312a1f7c66514d2 0xfbe1f78c3f0c3a) (w 0x19941f7845512bd 0xfbe33287d107e6 0x257e488861d11cd 0x29460bd816d011d))))) (q (q (q (q (w 0x2e0a534c3ef14a9 0x2ae62fc85f3060e 0xe0c56fc1b109b5 0x3245498aae95cb) (w 0x40402a8aae95d7 0x1ea437082b5017a 0x20ac23783090c7e 0x79c575c56515d6)) (q (w 0x13dc28e88bb1312 0x203c2fc85fd0be6 0x2baa0f3c3f307de 0x149450c8989031a) (w 0x203c2fc85fd0be6 0x2a3a2fec3f307de 0xf408080bd03ca 0x1d142538429144e))) (q (q (w 0x1e8c3d386e10e1e 0x20ac2378a710f52 0x222444a8363062e 0x10dc55c886310e2) (w 0x79c2fe88bb07fe 0xb1c06e87eb0be6 0x203c312887d067e 0x2aba0f2c3f307de)) (q (w 0x149c54141e782f6 0x203c0f381e51092 0x243433488f507e6 0x21f433089130cce) (w 0x79653483ef0c4a 0x14fe3f5853f1111 0x136a2fec44d1329 0x17f40d8802b0482)))) (q (q (q (w 0x129c2148a27007a 0x1e8c3d3870f0e8a 0xc5c415846f14e2 0xcfc2f9853f06c6) (w 0x1fac438889507fe 0xb1a120c62510fa 0x90440740ef81de 0x147455c886307e6)) (q (w 0xb0a120c3ef07fe 0x5b4079808f03aa 0x27ec424442982f6 0x28d407784290482) (w 0x10d422988bb191e 0x189443e833f03ca 0xfcc40787eb11d2 0x199c486866911ea))) (q (q (w 0xfbc53486611226 0x4040248aae81df 0x79619f85fd0196 0x1e8c44a82fd0c81) (w 0x1b94431875110e2 0x1fac2fc85f31572 0x9061f983ef101e 0x3a44a48a610c81)) (q (w 0xffc28782411092 0x17cc0f284531176 0xfcc40785fb0bf2 0x189443e88ff121a) (w 0x21f40f383ef11d2 0xfcc40788e90c4a 0x23d4077824b07de 0x198448986670cd2)))))) (q (q (q (q (q (w 0x80a074c3ef14d2 0x2732077c1cf1196 0x8d2074c3ef01d2 0x232a0f2c57d00d2) (w 0x73c16141e7839e 0x185c30988ec8483 0xb5c07443ef81d2 0xc7623e831c87e7)) (q (w 0x185c41f81cf16c9 0xfbe1f983ef01d2 0xfce1cf89fd0059 0x273407483ef1575) (w 0x1aca074c0e90c4e 0x183c4b8413f827e 0x194a1f7c62f08de 0x2c42214c25b0e2e))) (q (q (w 0x1c1c35f453f87ce 0x17ce0b08c868afb 0x18a22fdc1430859 0x53c09746b38f16) (w 0xd454a46bf8df2 0x1c1e13182ec8dcb 0x10c24a4caa70859 0x10c2017c02f0066)) (q (w 0x5a409749718912 0xd9c640889c93fb 0x76613181d8946b 0x23a2530c2ed058a) (w 0x11544154a6988aa 0x2a561fb84a69507 0x1ec2553cbb90f15 0x5cc07b4ab99632)))) (q (q (q (w 0xe241cf4abb80a6 0x3dc0b4808e95d7 0x2aee02680c71576 0x141c1c48aa70c51) (w 0x181c304890095db 0x2c663a287949623 0x1af633d86bd0385 0x219a590cacd167d)) (q (w 0x23a594c9110f9e 0x6940fd827f051a 0xa36344864284ff 0x2622596c9411499) (w 0x14d41d74b338a6a 0x13fc5c24b3986f2 0xc845af4b5d8966 0x27f608889fc96bf))) (q (q (w 0x2ccc1bb85890785 0x16262928a0c86ef 0x2182506c48711c9 0x2d8e42c8853186a) (w 0x209c4148c351039 0x10dc1c48ba696fb 0x2d0c59f4b8b94a6 0x2e5e0908bce971f)) (q (w 0x2e6e1c484370855 0x14f44e782ad0769 0x26524e7c059055b 0xab447f4ba18196) (w 0x14f41da42ad8fd6 0x2eae02c8ba786f2 0x150c1438a0b1375 0x28fc4e249bb80b2))))) (q (q (q (q (w 0x18a24e2c1cf0a4e 0x2b8c59f4b199632 0x1a4439f4c158c52 0x138c2ff8b3e982f) (w 0x1e4a615c93d0f56 0x2dac3ce4c518e22 0x241c28588ba98c7 0x8c1c24c7b8a12)) (q (w 0x3206043807c8047 0x30aa0a7c14f0225 0x1c742734c2b8b62 0x13761be84dc990f) (w 0x3256307860b1225 0x1a1a64cc4431071 0x16ec38b877107fa 0x14e44c443fd9616))) (q (q (w 0x234e469831c8e2f 0xbca585c00f0189 0x19320a7c2ed029e 0x18445e549eb93d6) (w 0x121c21b87c89937 0x13142fb84ca993f 0x1ed43968b9a898b 0x18fc3a98bca8997)) (q (w 0x2f2e30785730a22 0x1dee0d581a50ef5 0x30b2494c5b11251 0x30d44364c2d81a2) (w 0x2082650c87b10e6 0x275c45e4b7d96fa 0x97e29d825e9947 0x2f32653c4df0725)))) (q (q (q (w 0x2f362d8893d0f56 0x25ca12fc00704bd 0x121432b4a5794ae 0x168c32646398c72) (w 0x180630082b49953 0xda41b284c91141 0x32ae0c287869143 0xa260cc85770511)) (q (w 0x3152656c57b161d 0x1382657c5b109f2 0x2122658c36706d2 0x2b52659c5070a16) (w 0x40265acb1315c6 0x6c0804cb780a6 0xa1c5d4808e9973 0x72c0fe4ba98a86))) (q (q (w 0xa1e2a182871752 0x2d665a6896916b1 0x2ea61b283690981 0x146e407851b0fe9) (w 0x13dc48c8a811429 0x8e1ed80229503 0x31ea1e6c1dd0799 0x5ec3e94c7b83ba)) (q (w 0x32ee22184a48fa7 0x294a609c5211825 0xcc29f4a538c42 0x250e17e89428a7f) (w 0x323a376c60d0dd9 0x2413f40b38166 0x2aee0028aba84ff 0x27ba4d1c4f91345)))))))))) (q (q (q (w 0x18845d649ef80ba 0x133630684cc975b 0x220a5c5c6211715 0x1884265488386d2) (w 0x2f3630d8bcc8997 0x2882615c61b1855 0xc241f74a218c1a 0xa2627f828887df)) (q (w 0x292a4aec61b12b9 0x11945f94a4b8a06 0xff61f583fc97e7 0x97a2cfc1a90b3d) (w 0x9dc144425f835e 0x292e3068a4a8513 0x272a2bec57d0715 0xc427249cb8a4e))) (w 0x121c26540338066 0x131c3a98642997b 0x32fe30684ff0966 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,20937592543552548705730212672303054852),(17,125357748953229),(22,9740061028098951421956),(23,12618104422856315822087),(25,13208400238713586335751),(27,1499271),(32,129661463554701342867070988),(34,812120101421584147896101838865),(35,1459208065542299652),(45,756688309946753156),(46,102815948365981),(47,900812294115631236),(48,15906676909),(53,1582216129874555527191914881269764),(57,1085470876504399926),(59,13909417057455933194285),(66,14942214005766452543494),(70,97318121750662),(71,95668115996806),(76,12986944728738331500553),(78,13577312604388730216457),(81,309054892253195811177102440716122681313377372537405444),(88,136354877718569),(89,130855911088294),(93,102261359853597),(98,163418362088262686699541282820),(109,10256632915856673923090),(111,10604445847),(112,12215107735),(114,69826572460057),(116,119),(117,761199607497760901),(119,70126220757662196755923078),(124,8597218659179732795494),(135,127005875314838),(159,28683330126454147512456834814838543505086860197911),(165,16711630906),(167,103366643761308),(174,50779570405772536815624232),(200,107598678076773038303813667),(218,125355869667493),(220,103366643867802),(225,10846928735012546469922),(226,14093884498192760496190),(235,819750800968704162),(236,126455314186407),(237,1035927981531652258),(242,742798178566701107933872422941),(243,8523220018103743357062),(255,16712007881),(270,1058441031329284259),(272,309521885785355860172880551948),(275,15237582626915737157691),(278,12986944728738331992096),(284,7010609519858673754265),(285,10604470301),(286,51177813426154451514315065467030765588),(288,1040435979809530006),(293,9298276037813899034733),(301,14093884496544902397999),(303,75264118804708954087825541),(304,1080989266169692197),(306,106389641527147773028442129),(308,9371783744745506840637),(309,9372026982013452738758),(310,11363757354887802101780),(319,6383334649110935617672),(320,6899879515820582477958),(321,1040434329870999715),(323,72845197047150690564292742),(324,38387674926352966432956457),(326,2535603294400404433199147340464188),(330,8892235962171398496401),(333,128654404575399),(338,1787965339372404740),(342,5030572432558413719957629421158500),(356,1044945625811288209),(357,855784545655709849),(371,812122821726079750340384202820),(378,104466155389079),(398,139104060022941),(405,118479416146543790589607942),(418,102816619552937),(424,1148518521636069520),(425,846779546028294298),(440,1459221259950268420),(441,12913153249393756520478),(443,16175112393),(448,990910679035838597),(453,179226167279687),(454,179227241021511),(455,179227241136199),(456,584363013392979985889118888070),(457,1884359),(466,13134617770966043172905),(467,1071983719471456422),(477,14942340130748496445506),(478,881448370989410184924271812644),(480,14020088508100255383581),(481,1917132),(484,12214853751),(486,16644489257),(487,128452353245149422426816524),(491,1139531665762648205),(497,93998668479510228809474070),(502,136904701190297),(503,38388006895683750492110877),(504,9187514495380249952356),(505,54503702640835042062978554688285376516),(510,18445188629502782599727253331441336326),(515,12396644407632368042000),(518,1080987069898653896),(519,1080978822957408400),(520,1080987069898653840),(526,38387564223370526038818857),(532,519972560624373217060128007931353023217730),(535,103367511472571335861411862),(544,109961364316249),(547,1139539913710534820),(548,8707723493135684427916),(550,127006345191587),(560,15237560095721850101786),(569,262472305979671133941301526556),(576,14094316844858177626215),(584,12913288357382577635358),(585,13503584176538450182190),(586,17047486687),(587,15034212510),(588,17047478430),(592,7727912532637671866965966688362585),(594,1116958684795838537),(606,14647192232167689969698),(610,13134568226422339960868),(613,14130669884555758592073),(614,93394131737694472273100836),(616,63477776672428870512534530815850905687),(619,8707908163811694452905),(622,8707908163812029923461),(631,1139547060871864440),(633,16644374553),(644,1035937876733272169),(653,9150341748867803717656),(655,1026930674324283433),(671,3763460089245669244944),(680,21103786607843360405955800021114101766),(682,234973840395912376422046390803157348393671558875545618),(683,107598678090285486655184964),(685,37726371512884956802973384372658518878577282498566),(694,1711436585059000380),(695,107598678072269438676475945),(702,162183737049159),(707,136903761911961),(708,139103724937417),(714,1117025214645706872),(716,74961960898083664354541612),(719,1139536612960870563),(724,855787295105851545),(733,13503521126143666995246),(734,13134626772667739963428),(736,1148550411634647238),(739,1144046262788374758),(740,1080995317913796782),(741,1144046262788374702),(744,2576175539736601658794677415632945),(746,107598678099293235598630948),(747,139653681873022),(753,1035953265466220581),(755,14130777986340447813677),(756,106389641527148872540069905),(758,1040457419816509606),(761,106389051217824415410790417),(765,103367511432038939214995487),(766,9150625496539746828408),(768,11363748355934951604244),(770,12655015938598263078962),(780,120960775782469),(785,108203030288100962167349295),(796,14093884494344469831742),(802,1711436585126035516),(804,1044931881915957381),(812,1720444884026638398),(813,777463219196379063835288641562),(814,14610172612439680614406),(817,9150666049826107293801),(828,22972247214591635689095172),(829,14499438098204019703812),(830,614090803631944185719062470793),(831,14647012050793696116740),(832,115457101795695841719967806),(833,14351918195407746891782),(834,15089733908562725355524),(835,15089787958356128956422),(836,14056963984600561680472),(837,765084727195193116863389728804),(838,1044961021121560709),(839,3547421),(840,15237542081323072151574),(842,3252489),(843,3350793),(844,507612242114560930430376452229),(845,15385134048311526514714),(846,14462598659850004201478),(847,15827855906080555753498),(848,14794640053176776130566),(849,15938536370522813063194),(850,32702415028987189600061777988242621852080230498310),(851,15532708014096953131058),(852,16712007879),(853,3252503),(854,3350807),(855,1139529466135158937),(856,3318043),(857,15200662117170553880664),(858,114852565098911132782395437),(859,193132549993065123368197554182),(861,3186983),(862,1338772745269375909803418336673796),(863,57733144700127760042066060),(865,3547433),(867,3350827),(868,3416365),(870,2535603292888877971567018068181004),(871,3547437),(873,1040457421292904614),(874,3350833),(876,3088693),(877,12483518615),(880,3547445),(881,3383607),(882,905319193217540233),(883,3547447),(885,3383611),(886,107599010140684363212816420),(888,3547451),(892,56826376431345803499569292),(893,14499618272979467206722),(894,106390158035981287140491293),(895,3252549),(898,3252551),(899,855787295844196519),(903,3449161),(904,3481929),(905,3514697),(906,2292174757820739162940198795452420),(907,136905037226185),(908,14610298737421724516418),(909,125907840114851),(910,3481959),(911,15053020595190753755202),(912,3481969),(914,3383639),(916,3449175),(918,3514711),(920,126456052408487),(921,13355991172),(922,10872717391),(923,130857387237542),(924,104465886945443),(926,109962035494984),(930,3514721),(931,92369849450536),(932,1116981778567045240),(933,139648849444990),(935,113945538629749841471488036),(936,3449189),(937,3121509),(940,2393604140929220610521119094079558),(942,3449191),(943,89070911914012),(946,126454709911654),(947,115457101795695841518247991),(950,193137688850243785514731831302),(956,10872717398),(957,819750251279982646),(960,309521886412797387749083021362),(961,15385134061507276718130),(962,89070643478552),(963,123156175028320),(964,131952268050544),(967,3088753),(968,13872514559910437724247),(972,563009331008929812),(973,1121526064956645539),(975,1144052855360962621),(976,108312365498509),(981,3383679),(982,6715335505642343530632),(989,1080989268317118505),(990,14020088508101597700156),(992,103367843581523604913446934),(993,94568872706092),(996,106389641527148872808988745),(997,125907840041101),(999,1603343596663906349),(1000,17047535735),(1001,761192459732680849),(1002,62870636635070970534658181),(1004,756674562896945192),(1006,72845197015620544632070284),(1007,38387305919409498479984711),(1016,1148520721598988442),(1025,105015910989958),(1039,132503030710406),(1054,7010586999660439797894),(1064,1139547061073256568),(1067,105015642554502),(1080,6899906537417675579526),(1089,250093812170447533423001124868),(1092,97318390186118),(1098,12483231802),(1099,38387453524891685003911241),(1104,13135108664975163940900),(1111,1040432129505362054),(1121,95668317429894),(1123,102816619503773),(1125,6752305561031614341254),(1127,7010605017908649369734),(1129,16979959965),(1131,15705350341),(1133,131949382205543),(1135,131953610121328),(1164,1080990369707925609),(1165,83571004678233),(1166,123158725075033),(1167,106389051204313617468227613),(1168,13872496541113680330839),(1169,12618009843414642122777),(1170,94019318235268),(1171,8892371075659052949640),(1172,4685981958111746195501),(1173,193133457167108237248782532614),(1174,1044935730609332360),(1175,3121529),(1176,14020088509751603200059),(1177,3449141),(1178,2150158270771006118228631549427716),(1179,125355869667365),(1180,287236245069096512786018967572),(1181,106179065807071620372715647736749119029252),(1182,3383655),(1183,2941285),(1184,3416445),(1185,4612172457768638513172),(1186,16980459741),(1187,855787295844180131),(1188,13909376508015984435222),(1189,1062944630822379665),(1190,15237560108917600305202),(1191,136904701575337),(1192,3121467),(1193,14020592917858611003452),(1194,108312969625734),(1195,157909795787513668235255293011930066239556),(1196,139104060145821),(1197,3449209),(1198,314473646385417427663358246950),(1199,139654083829872),(1200,16711876713),(1201,13422731336),(1202,129757741351045),(1203,100616455241791),(1204,3137905),(1205,314473646385435442063478226985),(1206,3121521),(1207,3121505),(1208,846786653761943454491970101270),(1209,16712007833),(1210,136904701305001),(1211,2150158270771006118235229424582662),(1212,500914421643819640010762882085025894088710),(1213,115457101795695840444506167),(1214,1044931881915932808),(1215,3137889),(1216,2576168112700718175857000131002448),(1217,1085495064887869576),(1218,129757741654185),(1219,136904231075936),(1220,129757943210185),(1221,127558718398628),(1222,125907571646628),(1223,136904567234713),(1224,97318121373740),(1225,2531629),(1226,136350314561656),(1227,314473646385435442613838135344),(1228,16711139424),(1229,136903694819497),(1230,136902687924377),(1231,70126110045674207448203396),(1232,3416421),(1233,4685981958111746457645),(1234,1139547061072363564),(1235,100617059377302),(1236,100616656674966),(1237,115154685603103580226994202),(1238,855784545857069206),(1239,1080973869852729385),(1240,465518653890705178656339263620),(1241,623996742056093830621481533600),(1242,1085493415888887944),(1243,6752301057431852834952),(1244,106389051208817216625811481),(1245,72845197114704684572156038),(1246,17114259606),(1247,14020088509750529458235),(1248,14020097521898190503981),(1249,15348236069760230293592),(1250,1040457420286271624),(1251,103367511472574634463518793),(1252,1139543212245196964),(1253,1139537714687090857),(1254,16644882551),(1255,567041827403446286853348728966),(1256,13134626775416653520932),(1257,990910678767403141),(1258,12550856854),(1259,16711753897),(1260,14056991003448674074683),(1261,1031445275444060308),(1262,140200283398294),(1263,14093884496543493054526),(1264,1117023015085121656),(1265,1117025214644813868),(1266,127005875265688),(1267,131949516480624),(1268,12483739706),(1269,1139539363350675629),(1270,846779546565206189),(1271,628940037776913478527738871934),(1272,111225861386506744800010320),(1273,779215655409049736),(1274,1117018059966849061),(1275,1720444882952634419),(1276,94905362591999278646181930),(1277,1040457421293019305),(1278,56826413320329801267052684),(1279,1134992876326330427),(1280,128658431582372),(1281,14020097521899197530172),(1282,855787294904623264),(1283,111225344855152483302244369),(1284,13134644792563942072361),(1285,1044945627757355141),(1286,1035897740129476703),(1287,208915598639163),(1288,1085496718383685828),(1289,139102986404013),(1290,1080989268317249641),(1291,127558718136453),(1292,127008962584740),(1293,309521886523486867637536489532),(1294,14020097521899197399100),(1295,855786744947376279),(1296,940942028867007175288410308644),(1297,138550948053053),(1298,107603585473683982331453508),(1299,812122821504678280811744927752),(1300,63145550647122476612680803369643114532),(1301,128655344099495),(1302,53198971810228306418278551),(1303,1062976521021759652),(1304,1062975419631083684),(1305,1144050660230021239),(1306,12618144968447705677891),(1307,94906986175694842307764274),(1308,9408956470916115529789),(1309,106389641527147772021833753),(1310,1085497268072390820),(1311,1040457419346722981),(1312,2454463750953957205017653802631204),(1313,127006345191593),(1314,1053944579265757355),(1315,14966800539),(1316,13208440776058035019846),(1317,314474553079777633937241219132),(1318,114852638899398225428971549),(1319,14020088513050473963580),(1320,95668317397126),(1321,13208332683068834390054),(1322,139654620708983),(1323,76775976785270118072426605),(1324,100616656674968),(1325,2535588436701712380475322606780464),(1326,2535603292889062655211325952065584),(1327,9187383881097264046233),(1328,8486358061202238005416),(1329,309517654655852345188011106340),(1330,139648178307193),(1331,1085478022457639057),(1332,119307280253014),(1333,8892375604548789969060),(1334,1144051208039677992),(1335,4612194957623893983252),(1336,14020088509750864994333),(1337,74961665948353913049776276),(1338,107598678076772488548261924),(1339,995381289220677764),(1340,14130777986341454839868),(1341,2535603292889062664220725840674864),(1342,103669226351078687398985736),(1343,8560194570494699421849),(1344,594280134381001623245652172905),(1345,977366891315003420),(1346,104465886863513),(1347,66497856833785376866992273),(1348,7140254967139149959708272107266117),(1349,14093884498194169839678),(1350,103367511445551387431854150),(1351,1387177408666566676),(1352,8560194570494699421841),(1353,7969898749689559416977),(1354,106389051217826615441072201),(1355,56826413396899792099238028),(1356,1117018613012013176),(1357,8560262142083443261509),(1358,14093884494344469569567),(1359,111225344855152483302449200),(1360,1080989263283986477),(1361,13134550210374361751557),(1362,62870636635070971071570060),(1363,13909376508015984435270),(1364,125355600224293),(1365,851283146124476444),(1366,12215189625),(1367,1148544910854660240),(1368,12618253054838561243223),(1369,14094388937636923261046),(1370,1035937873579090025),(1371,12215058553),(1372,14130750960895399886936),(1373,6420228132309881241733),(1374,7969714099905478402181),(1375,8264979084378001367095),(1376,1044962120432017571),(1377,8892235962171398430856),(1378,1080987070704001168),(1379,9372026914931900637239),(1380,7221300425027028199148617258532884),(1381,842273747243442339),(1382,2576128491667288936085706539925510),(1383,71335072812822378862420108),(1384,855787295844057244),(1385,102265051390013),(1386,13872496542763753201752),(1387,7969898751338826858641),(1388,37783396461468940426248280),(1389,7969898756287098986644),(1390,11275534457),(1391,1062975419295572101),(1392,472949921420412164803229081740),(1393,3137913),(1394,129757741424773),(1395,972865490711134341),(1396,140203706007647),(1397,812120101642945084477399400456),(1398,299617157098849205631429828681),(1399,6383334649110935576721),(1400,3137851),(1401,7969813187894178947217),(1402,812122821726039217393512292360),(1403,534850549461091679044652630148),(1404,13208440776058035019814),(1405,56523776100114064710279313),(1406,12215083159),(1407,8855234388183685071007),(1408,3763523139640452431888),(1409,111225344855152482161369129),(1410,13245293718063838445590),(1411,66497856892333821625868428),(1412,2150098839976533167854894152990724),(1413,163418362088262686699541340166),(1414,2576128492272046993798200480104454),(1415,2576175539736601708340871392886832),(1416,138553766912117),(1417,14093884496544566927422),(1418,990902432094691476),(1419,9335043381186522153100),(1420,13023946316472826789976),(1421,14093884491596093177915),(1422,1121526065091354788),(1423,14093884482798926413883),(1424,4259615216634763967252362663348849758540267526),(1425,128656552149046),(1426,12282282136),(1427,1080995318115123374),(1428,107603769972649918026539109),(1429,19275996696640531701773554442528407620),(1430,126035202730833545295003677),(1431,136904633712742),(1432,1022608598670229541841816715351),(1433,132506990715081),(1434,1139539913710731452),(1435,55313042283376089710239792),(1436,8892362086603887812806),(1437,111225861386506195044180016),(1438,107598678099292685909925924),(1439,14093884496544566927454),(1440,12550856870),(1441,14130755464495027208242),(1442,1139536614571606189),(1443,128656552034344),(1444,4259615216634763967248433248561690547450937350),(1445,14093884494345543311407),(1446,1720444884832141391),(1447,14093884496544901898271),(1448,16979574896),(1449,16979460192),(1450,8032705742153564118512365650313222),(1451,107901241636127014692552764),(1452,38387896309805346844172336),(1453,16979574880),(1454,13134644787066249257001),(1455,103369909616858211115786303),(1456,131957100478576),(1457,72542928649196196112113708),(1458,17114259622),(1459,14462814868371346866222),(1460,812122821726079750339444654148),(1461,15237542078024470020118),(1462,1657386792527921231),(1463,554629177676250378731163729936),(1464,594245072691046850945888796688),(1465,1071984270166646947),(1466,8892402627246401446051),(1467,990902432094724249),(1468,12752183335),(1469,14462751817976563679278),(1470,72544035579957352780800028),(1471,14020088509751536091181),(1472,1008910226822627356),(1473,2535603292889062637183731960750121),(1474,107599010100150317097525289),(1475,2535603292889062664220725840838716),(1476,14093884496544365551703),(1477,255046177048825342514161827862),(1478,309521885896220999688657412137),(1479,2576168112700939608848426888577074),(1480,2576175539736601717350269737992240),(1481,7969813179097481904264),(1482,2576168112700828914875934930878544),(1483,7139687984254186017595323293343765),(1484,10403119255),(1485,103367511472576284133613641),(1486,14056968488200189001778),(1487,104466155389086),(1488,1116981778298609784),(1489,125905692565638),(1490,2576168111189487141387865214869552),(1491,8449581673792694198408),(1492,13134604257418583777347),(1493,8449581673792694198425),(1494,15237474524030059487254),(1495,8560194570494699405465),(1496,106390158035981836896362576),(1497,111225344864159682825420845),(1498,111225344864155832655675433),(1499,2393604140929073032062179803185200),(1500,15237542081323072151622),(1501,292183169190877665041144479814),(1502,129757943210201),(1503,14093884494345342271579),(1504,812120101569158104334538973254),(1505,2576170576490284032236265043787782),(1506,4259615215139179625607818890244983145778774022),(1507,136355146989688),(1508,2576145827663652890332513010057222),(1509,37783433377473436244803625),(1510,124826276857169123924820030),(1511,106389641527148872540430368),(1512,484597983870541474002600122614133746868322),(1513,103365904687137),(1514,2535603292888878138225496202870864),(1515,10256632915856673923093),(1516,279805582334304714428468559919),(1517,309521886228262383120697229360),(1518,616565474636986240824618754200),(1519,108205022599515166275854406),(1520,9187509969790659010726),(1521,111225861386506744732852297),(1522,14020088509751939129404),(1523,16711999689),(1524,13577312601638340780073),(1525,14020088509751603519580),(1526,20771540473460427820853842794745536553),(1527,20771540473460427820876360792882413597),(1528,2150175607069896720337866078683142),(1529,2535593389368157999788778764943420),(1530,972865490711117833),(1531,124825944802264998270779430),(1532,65804493416524609682464924346641563708),(1533,136904701681880),(1534,14020088509750462349341),(1535,14020088509750865256508),(1536,118757188673605),(1537,972865490979594390),(1538,118757793144982),(1539,136904567357609),(1540,1044931881914916901),(1541,136904566972569),(1542,1459221259950268425),(1543,136902620446792),(1544,465517444485211665817465389188),(1545,1085494519158874285),(1546,21103969186674342085033905772875726936),(1547,13023932792477925957654),(1548,1139543212379906244),(1549,118779396900493377734230020),(1550,9187383869000824160409),(1551,108203214755541699262816303),(1552,108203214814089044510162982),(1553,972864940955304072),(1554,7969817686545936883848),(1555,6862963476685583589434),(1556,13909417057456940220476),(1557,124826276857169123925016614),(1558,11437661439066603184166),(1559,21104030021520729889866434026722926628),(1560,14056991003448674394150),(1561,102264782921786),(1562,4685981958111478079561),(1563,131953610063897),(1564,38388006967746293205270566),(1565,16644489241),(1566,136904230961248),(1567,16711139440),(1568,65139919988403118505392991128179048454),(1569,13134644792563942072356),(1570,1950127362087878676),(1571,123157516910617),(1572,136904231059552),(1573,16711024726),(1574,136904633614438),(1575,16711123056),(1576,3088713),(1577,38388006967746293205008420),(1578,314474553079809160784839671856),(1579,14093884482798926389303),(1580,1080994217730908304),(1581,8560320671284265549957),(1582,1031434827398979717),(1583,871548175147294562115559874592),(1584,16711983305),(1585,14056950457307058716694),(1586,114852638899398226502713389),(1587,8449545644995675234437),(1588,37783433377474536360345636),(1589,304564685535939171768556896278),(1590,309519165960682791220285775897),(1591,103909620547612),(1592,11363757354887198122004),(1593,851280388755390492),(1594,138550680158332),(1595,309521886412797393247043813426),(1596,109963377180697),(1597,1117019164847710249),(1598,16711024736),(1599,12282282143),(1600,918828892655034500),(1601,2150185509078721673959301611405318),(1602,6235742674424087019544),(1603,128452722261108885794897958),(1604,12215189529),(1605,15237474524030059462678),(1606,136900472963112),(1607,1638599),(1608,1031437027764445348),(1609,14647012054643261980678),(1610,16913465461),(1611,14020088501504527933500),(1612,7379454300748182659112),(1613,13134568226422339960873),(1614,1067482317055295675),(1615,106390158108042179981795401),(1616,72542928694232192385818678),(1617,1135044006637437000),(1618,1085496718383685796),(1619,1630311),(1620,1139531665762648237),(1621,1008898136825954400),(1622,2576175539736601690325920241811501),(1623,38388006967746293205008432),(1624,13208400242012188368963),(1625,1116985073611890761),(1626,314473646680619381538012463166),(1627,7969754636150751002769),(1628,7969736621752241520773),(1629,136345952133193),(1630,14130777974245551693897),(1631,2535603288959610947528625515470884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2433226,get4 s2433226 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2433226 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x712660cc350ffd 0x275c6604cbd997a 0x52406f4cc1900a 0x331606687849987) (w 0x96a55ec0cb1579 0x100c5664cc78f56 0x177c59f85690af2 0x1d743b987b10bb6)) (q (w 0x33262d8862f127a 0x28f42698ac112a9 0x32c2124a3d8a42 0x32c4e94ac18706) (w 0x332e0e882c293a7 0x26520b7c16f1849 0xe244744ccd9582 0x28066528a00999f))) (q (q (w 0x30be3068581185d 0x3346222843f11c1 0x1e1a669c0230849 0x33409b4cd5819a) (w 0x33660dd8af899af 0x336e28185051071 0x22c266ec4b909c1 0x33444598cd10876)) (q (w 0x2b86570812e99a3 0x1c7a66fc19f185d 0xf0a2b8c5850ae2 0x2ee436b4ce1966a) (w 0x122c4fb865a99c7 0x1cca4fbc63b020a 0x18bc5274733834e 0x16c00d898a99cb)))) (q (q (q (w 0xde41da83af015e 0x339e02e876480b7 0x16a04ac095024d 0x20e202dc4510a72) (w 0x145428988b71486 0x10f4314451589f6 0x27e2674c6090a26 0x2362155c2ab0416)) (q (w 0xa6a675cb4d0c5e 0x15841234ced8ac2 0x27844314cef8aba 0x158413385c893c3) (w 0x15861a482c484cf 0x33c615082a310d1 0x62a679cbeb0985 0x18426d4cf58392))) (q (q (w 0x33e60cf8c6899ef 0x160467dc19f14e9 0x226c5b488a299fb 0x169a5b4c36706ca) (w 0x69c0fe4cff87ba 0x340e2b98c6c9a03 0x2252093c063024d 0x18444804d058c6a)) (q (w 0x141c2724d078c1e 0xb12684c6170712 0x1d4c2624d0b830a 0x343e2de888e9a1b) (w 0x3202688c63518d1 0x4cc09b81150042 0x2e4e5c980fc9903 0x218a689c5811441))))) (q (q (q (q (w 0x71c13f4d158cd6 0x345e237828c84ff 0x2f0a68cc5171709 0x94e329865904a6) (w 0xad43a886030779 0x31a426686008cb3 0xb8c12c86548c03 0x109c3144259864e)) (q (w 0x1eac49e8a49167e 0x2f0e4d0878d0e9a 0x14ec26b4d1b8f9e 0x34761ba83c289af) (w 0xd4a68fc50d0dd9 0xd4e18988c3042e 0x348610f82810491 0x337264ec8031939))) (q (q (w 0x1e3c3144cdd8b5a 0xb940a086569a47 0x1d400541418652 0xe0c5394d2580ba) (w 0x349e243843094e7 0x1c8a694c05d0fed 0xc2c32247238dfe 0x2d7c0e24d2b8af6)) (q (w 0xfba5afc7250f56 0xe0c2124d2d82be 0x18ec3b34d2f819a 0x16c41ff89988ecf) (w 0x139a698c5db0bc2 0x1a420dec5b3037a 0xf2c26246918c3a 0x1c021e5c583046a)))) (q (q (q (w 0x84e02382130d8e 0x6d60da81850e6d 0x12cc3e18cf510bd 0x13040c6819f126e) (w 0x2b4c4ff46c7898a 0x2eac50b87328f87 0x2412399c98d0a7a 0x131e37684c70966)) (q (w 0x21224ffc2cd1091 0x2dc33f4cf5879a 0x338c15a4d33801e 0x338e308819f060a) (w 0x29d6529893f14e9 0x1cb44ce8b9b1171 0x186c24381c50f6a 0x313c63e8c4b187e))) (q (q (w 0x2e6e1f68c4d0ce2 0x24444828cbd1895 0x313663e88b90cca 0x20a465ec3091499) (w 0x25043968ab1180a 0x71421b87af0f6a 0x1154625895f090e 0x31f445c86651222)) (q (w 0x2fec48788fd0c1a 0x19ac4878455189a 0xccc1af8a6092bf 0x118c507889310e2) (w 0x131c430836b084a 0x12cc4d08941170a 0x341c47e82610f5e 0x313c27b85391516)))))) (q (q (q (q (q (w 0xb3443d81ff0cd6 0x241430d84550fce 0x211c4af8c7d090e 0x131e47386651222) (w 0x7141848b2d0f5d 0x23f43088c4f1563 0xebc02a8c58965b 0xde429c84d3076a)) (q (w 0x131c0648829165a 0x244422a88e70726 0x257c63e849b0cca 0x2ac21dac95f17ce) (w 0x23c448488270c22 0x1e0a263c8e511f6 0x16045ab495f8c22 0x179e2f381c4965b))) (q (q (w 0xed257bcae715ed 0x24ea1dacb9b0ce2 0xb944fc8105020e 0x2cb45ae493b8c76) (w 0x11bc6954b2d8c1a 0xad44c9823496af 0x89a4c9c19704ee 0x14f426e422781d2)) (q (w 0x164299820089bb 0x181c56c84c28403 0x11ec1ba8b7695b3 0x24be49786449737) (w 0x28a64d089411451 0x13025f3c3fb0cf1 0x313630685730a1e 0x25044d081991a25)))) (q (q (q (w 0x2874663879c98b3 0x10042534cc78c5e 0x32458b4d35886e 0x34de01e83a2962f) (w 0x242c5e78bd30cad 0x9e4139866117e2 0x17841b685ff04e2 0x1d1439086c70986)) (q (w 0x1e4c0cf87ab1342 0x217c3c5878d0f2a 0xffc31485650abe 0x23942a7864d1426) (w 0x11541e188f1120e 0x18442128435089e 0x1f8447d83850a1e 0x338407483951146))) (q (q (w 0x21145658878870b 0x2b2e21c88e48d8f 0x2f4e18983530269 0x1d9466bc07519ad) (w 0x25443204d3980ba 0xca44fb495185ca 0x34ee338890693ef 0x22dc55a84431a2d)) (q (w 0x19cc4834d3d8c0e 0x1ad618086b49a7f 0x2c0a4bdc63b12f5 0x119431f4d418af6) (w 0xa8c17446338c66 0x351603a87649a87 0x316a680c1c71a01 0x34043b28c5b809a))))) (q (q (q (q (w 0x211440582990a6e 0xb4416b82d910f2 0x16a26a3c8fb1a76 0x27026a4c30f0666) (w 0x242442f85130d12 0xc6c18b89071976 0x215c2d4867105ee 0x1f8c02c8053116e)) (q (w 0x242c6a3861101d2 0x14526a5c2990cce 0x239404787910fba 0x843d180dd12b6) (w 0x217c4cf89c11576 0xc6c18b89071212 0x1f8c2d4867105ee 0x199c4858d47097e))) (q (q (w 0x352c496820502ea 0x2aec3b245158532 0x25f410185150582 0x145614c8d4b125a) (w 0x2aee19089df11c9 0xc5c48489c110bd 0x2aec2d482f70636 0x1e2c3c687ab1282)) (q (w 0x150c45b8cbb0c52 0x145427b80f90a82 0x199c448890b0c76 0x18442e680e91a92) (w 0x242207cc2991a8e 0x184453885158cda 0xe5c2ab4d4b9a8e 0x247c1168d270852)))) (q (q (q (w 0x1db40ad8143095a 0x17cc4ef8b8904b6 0x18bc28a422d890e 0x1d144728d4b045a) (w 0x1c943d589a11282 0x18a43c5878d0f2a 0x3a446688a30fc2 0x209c15b86110b9a)) (q (w 0x144c3138cbb01f2 0x3da116cd47116e 0x23c3b280dd004a 0x6da1cbc7e314a2) (w 0xe5a11fc23f0042 0x29441b1823f0fba 0x150c102897d125a 0xa646a384bf00b2))) (q (q (w 0x8b469d423f8fc6 0x8b6333890b047e 0xcfc485866d098d 0x126c07c822d0642) (w 0x34ea07ccd47097e 0x3e607c880b05b2 0x21e433882d1120d 0x19c405840f981f2)) (q (w 0x339a058c0f9108a 0x199448540f9819a 0x8fe483822d81ca 0x202c058890505b2) (w 0x21e2263c0cb072f 0x19ac48382d10666 0x1b1a18ac315128e 0xbb228ac2d705a2))))))) (q (q (q (q (q (q (w 0x86c18685578666 0x34437182be8d8f 0x3fc3ce81bb0642 0x2945268aef140a) (w 0x2a5c48589b1014e 0xc34332828b034a 0x21e415082cd108a 0x145448384550d8e)) (q (w 0xc54484860f0612 0x131c3b280cf0436 0x29e07480f9104e 0xcd44018a5115e5) (w 0x5b456840cf88aa 0xf642d340f986c6 0x14ec3cd84d9193a 0x31c415a88fb031a))) (q (q (w 0x183c5ab87a90dc2 0x3e414b866b1212 0xc1405889050fc6 0xfc207cc85f104e) (w 0x2d5c3d486e118e2 0x33c07c83111212 0xb44422890708aa 0x1f8c15b82a1059a)) (q (w 0x209c42f80b1120a 0x71c5a040cf8eca 0xb1c0ec8a1e81f3 0x21e407c83331682) (w 0x32405380bd019e 0x2412053c0cb0eca 0x29c40580b1047e 0x29e053880b05b2)))) (q (q (q (w 0xa2c4f9867d03f9 0xad40c6819f10be 0x23ec49087970dc2 0x182c31380bd120a) (w 0x350c08e84ac819f 0xbec31d8487193e 0x1e543a2878b0dd6 0x1984485423f87fe)) (q (w 0xc545388908862b 0x18a43c6823f1282 0x81c4c688b7156a 0x10e406781a70316) (w 0x211443c81c711ca 0x1d9417d82d705a2 0x202c06480cb104e 0x2414074860b05b2))) (q (q (w 0x29c44882a30162 0x8fe3078ab0819f 0x11bc538896f0f91 0x242c2438b2f0c1e) (w 0x209c05889050cca 0x241c05388910192 0x8b448243f1819e 0xfc4116c80b0162)) (q (w 0xff21f8c0cf120e 0x2e242538a8d0b5e 0x1c943d587450a7e 0x1e743d3832902c2) (w 0x29c455883ef198e 0x18ec074860f08de 0x209c4858b2f090e 0x228c3f080c90cca))))) (q (q (q (q (w 0x29c44880b1120a 0x8b4067890707e2 0xfc647280cf120e 0x241c1f882fd165d) (w 0xfc60538891019e 0x202c1fec43b11c9 0x31842f18844898f 0x1b8445b89d7151e)) (q (w 0x29c447287a9086e 0x209c33589090c1e 0x29c44880bd0192 0x131c1f880cf120e) (w 0x15ec5f640a787e2 0x31c67340cf860e 0x4a6094835287e3 0x67c31486d90569))) (q (q (w 0xa8c07488fb1232 0x534046435385f2 0x2d12263c13306c6 0x114c5d545158632) (w 0x5ec1aa883c8b4f 0x2b04080837f070a 0x169c45b87e3084a 0x3cc4d343558726)) (q (w 0x69c4db40f394a2 0x111c3e583c286ff 0x1d941c181af0056 0x3dc06e808d06fe) (w 0xd563f1835501e6 0xd5402988571079 0xb64168880b10f2 0x2c448280a70fc6)))) (q (q (q (w 0x34e21aac2d7108a 0x29cc3b243858626 0xe161c2805d02ea 0x191423586fb16cd) (w 0xc1c3198be51406 0x15ec2f085d904e6 0xb5c13e44478c16 0x5415a409b8136)) (q (w 0x1a7200ac3710026 0x71419486510132 0x1eac04d85df0926 0x1c843ca87450f16) (w 0x250417e8be50f26 0x182c07486290f1a 0x95c6a1409b8ed2 0x230c099810305ca))) (q (q (w 0xe6c1c7809b049e 0x1c1436a80150746 0x2fe438f86fb0dfe 0x18d4235846517ca) (w 0x22441518a0f05fa 0x111c42f8317070a 0x1b844a087130e42 0x1e343ca87930dd6)) (q (w 0x110c314878b0f2e 0x1f8445b8ab507fe 0x3a446688a30fc6 0x182c31380a70936) (w 0x242425f80b1120a 0x85c5cf409b86aa 0xe3e16c880a870b 0x26e04d837916ee)))))) (q (q (q (q (q (w 0x256c2d38ab50f21 0x34ac16b87a3108a 0x202c23780b1120a 0x19f6472839305b2) (w 0xf0c46b81b11921 0x53c10d821f0eca 0x209c33e885f061a 0x6c61aa89090136)) (q (w 0x18d469e83791629 0xc2440581b11122 0x242404d882705b2 0x2c448280e906aa) (w 0x1e44472409b814e 0xc2432287a312b6 0x2c4482857308de 0x193418c885e8363))) (q (q (w 0x284a1aac5650aee 0x13140cf885f0632 0x2424212836b06aa 0x268405388fb0362) (w 0x246421c86290f1a 0x182c05889050136 0x94c2ef435581d2 0x12b42f9815b1792)) (q (w 0x1bf464f848708da 0x22dc18a85f387fe 0x228c3f0835508a6 0x1d143c587ab119a) (w 0x18a43c987210f2a 0x6c448488e50872 0x241404d891911f6 0xe3c074860b0162)))) (q (q (q (w 0x15dc18e885e8363 0x23ec05889050aca 0xd560d888270136 0x224416889d510f1) (w 0x344469885f06a6 0x209c4728487085a 0x18a43c587250362 0x182c058809b1232)) (q (w 0xd4e484831501d2 0xe3e18b828b1365 0x217c183819f1a25 0x211443c8175071e) (w 0xb6416b82d11016 0x189c24d83530c7a 0x26840d8882711f6 0x2464314878d1282))) (q (q (w 0x3a430580b10136 0xac41598a2086a7 0x25044d088fb0ae6 0x26c48c86290f1a) (w 0x3a430580b1120a 0xd5448442b186a6 0x131c16343558562 0xc6c2ff890b1576)) (q (w 0x21e426181750cc2 0xb44159880b108a 0x24241aa82d905ae 0x1eac4d083530562) (w 0x1f8c314878b0f1a 0x23ec30580a701d2 0x209c058809b1232 0x239204dcacb0362))))) (q (q (q (q (w 0x74416241b1886e 0x2e4c528835b0563 0x2c31683ad0202 0x29c3f1842513a6) (w 0x22dc21a809b120e 0x6c61fe880b0362 0x200c088888906c5 0x217c0ba8a870266)) (q (w 0xbf418388271122 0xd4e3f182f70612 0xccc18681d905d9 0xac404743559682) (w 0x215c02780dd0eca 0x5d4549810101f6 0x12f45fc42b18fc6 0x25344a08be519ca))) (q (q (w 0x60c1d1870b0e1a 0x7445b876507fe 0x2e4c150803d075a 0x241446688a310f2) (w 0x10941b581b10162 0x242c317897309ee 0x24241a9860f0cca 0x241c07484550cd6)) (q (w 0x2d7a1c7c0a70136 0x252c02f43a3890e 0x14ec69784cf0202 0x23ec0ba82b110be) (w 0x339441385650af6 0xe8c3ce8a4d1406 0x24243078353071e 0x19944b9866b1216)))) (q (q (q (w 0x6c4058890501d2 0x29c22a842511ca 0x241c116809b120e 0x1746a2409b8136) (w 0x101413d85e0814f 0x8b664f88e48363 0x29c5704353916e 0xc340ba823907e2)) (q (w 0xf7c23f40a78516 0x26c24d824d014e 0xd4a053c28b061a 0x2414332890b133a) (w 0xd4e04d84630162 0xe3e20f84230201 0xc6443889ed14a1 0x1994116890a87bf))) (q (q (w 0x26c23180b1120a 0x283c3d38745116e 0x33c42f83551122 0x77404d84630c1e) (w 0x2c448288b707fe 0xac606482b0845b 0x2fc33c83c508fd 0x209c18482b50186)) (q (w 0xef40c886030562 0x1ea43d186e10ea2 0x18bc5e585730c7e 0x14e448588fb0bc6) (w 0x24143f0862d0cca 0x183c04d84630162 0x19ac484822d072a 0x1cfa116c9610936)))))))) (q (q (q (q (q (q (q (w 0x19941a9890b0746 0x19ac47284371212 0x25cc2a288b701d2 0x8b622a822d108a) (w 0x129c3308a0d1215 0x146431487950e8a 0x118c07483ff0886 0x2c4482860b0136)) (q (w 0x3fa158c22d120e 0x269c52880f70842 0xb5c42280590136 0xd4e3f1822d120e) (w 0x169c47d89491241 0x3a4243835301a2 0x10e41c980b1120a 0x211415888b711ca))) (q (q (w 0xc54116890705ae 0x2b6415786448563 0x24843c689a11282 0x118c47d89190ae6) (w 0x10e405889050136 0x564438885e855f 0x283c25784471122 0x1e4c4a087450e42)) (q (w 0xffc314878d0f2a 0xabc2d388b7156a 0x24241c988e50872 0x182c16b88450562) (w 0x228c3f1822d120e 0x2c448280e9119a 0x2242116c09b08c6 0x217c4bd81ad014e)))) (q (q (q (w 0x15cc2bd87ab11f6 0x327c5ea873f0aca 0x118c0748437090e 0xffc16688450136) (w 0x183c31e80b1120a 0x241c332890b0c5e 0x2cbc116887905a2 0x21e4168890711ca)) (q (w 0x21144ce88b7045a 0x21e416882cd120e 0x34fa04dc397045a 0x202c04d88f105b2) (w 0x26c33988f0814f 0x8b61838c648163 0x241a157c6350d69 0x32c1c040b18162))) (q (q (w 0x26c22788f08563 0xb5c4224315814e 0x1d921a9c7e3011a 0x5bc06e804d135a) (w 0x2114168887910ae 0xc5404387e305ae 0x5be04d88f1014e 0x1343b288570e71)) (q (w 0xc543f1810100a6 0xb4443c82d7108a 0x26c47880a702fe 0x32c39c8764862b) (w 0x6345374381814e 0x14c57781fb10be 0x1f8c19988571122 0x1d941c081c7014e))))) (q (q (q (q (w 0x211418a80bd0196 0xd4c16882d710f2 0x29e48480a702de 0x241404d867511e1) (w 0x23c433780b1014e 0x3374566409b8136 0xde01b87c6814f 0xda058c4870d21)) (q (w 0xd44c1416f85a2 0x5bc3f585410072 0x5bc33987ea806b 0x5bc33287ea862b) (w 0xe0626f854a86a7 0x26a1c9c5290135 0x249c04d43978a42 0xff626f854687e3))) (q (q (w 0x171a20fc4df1231 0x13ac04d442189be 0x111e278809a8847 0x26a25ec4ed0135) (w 0x137c0ed44c789ea 0x133e26f85c883b7 0x26a275c4df0e61 0x149404d44ed8a56)) (q (w 0x13d6297809a89e3 0x26a290c5330135 0x149c04d45258a62 0x14a6296809a8a4f) (w 0x1522291c5230135 0x73c04d452b89be 0x14b62df809a839f 0x26a297c5c50135)))) (q (q (q (w 0x74c04d45318b86 0x7260e4809a83a7 0x26a0e6c1cd0135 0x286404d41d583aa) (w 0x142626f85088a67 0x26a2a3cb730135 0x2c7404d454996ea 0x16fe457809a8a97)) (q (w 0x26a2e1cb310135 0x2fec04d45c18b82 0x171e60c809a8b8b 0x26a135c26b0135) (w 0x28fc04d45c992ea 0x19f6369809a8bc7 0x26a1d3c3a70135 0x304c04d42838506))) (q (q (w 0x1b1e4a7809a8d6b 0x7622f6c5ed0135 0xfb404d41d989be 0x1136226809a87db) (w 0x26a2c4c5890135 0x43c04d46d38e6e 0x3be077809a821f 0x26a2fec5fd0135)) (q (w 0x137c3e842418482 0x1cc626f8a328dab 0x273239bca430135 0x2abc04d476589be) (w 0x1e6e4f2809a8ed3 0x26a0f3c1e70135 0x137c53047c7938a 0x1f2e26f8c7a8f93)))))) (q (q (q (q (q (w 0x2df212fc4df04bd 0x272c04d47d189be 0x1f864fd809a8fbb 0x2da23f1ca3d0135) (w 0x137c593480b89be 0x806100809a904f 0x26a422ca2f0135 0x137c133409b836a)) (q (w 0x99e26f8354836b 0x1faa01ac0350fcd 0xb3401b416f82de 0xde00280090e8e) (w 0xec01c8525088d 0x5ba01cc03702de 0x1de201dc03713ae 0xe401d873d186a))) (q (q (w 0x1e1c01a83530e96 0x240028037062a 0x111a004c00b000b 0x259c5e6400b839e) (w 0xe242838bad01a2 0x19c4315826a806b 0x122c5a784a8806f 0x2064039887a8073)) (q (w 0x1ce17f893a8077 0x2d020b7c2d91019 0xb4443d43158536 0xd56002892486a7) (w 0x200a047c005011d 0x1440f44df800a 0x1fae002883c8fcf 0x21c2401c00510ad)))) (q (q (q (w 0x14140481f800a 0x20f600288888503 0x2e8a2dfc0050b7d 0x144614857800a) (w 0x21c600288ca90bf 0xe4243cc005119d 0x140464391800a 0x3be00280ee811b)) (q (w 0x79a444c00514a1 0x144dd41e7800a 0x228e00289ce9123 0x1f8a143c005050d) (w 0x144aa47e3800a 0x22de0028d24915f 0x3482461c0051939 0x145e948cb800a))) (q (q (w 0x4a60028128919b 0xf7a079c00501e5 0xb444864005800a 0x233e2d08b6087bf) (w 0x234e48683b51019 0x53a472c4871a59 0x2a920a7c21b00ba 0x1c1c44448f1852e)) (q (w 0x121c473470786be 0x2dc43a28a9491f7 0x2fcc09d81610f4e 0xc241f78ab1149a) (w 0x11bc21b84870c1e 0x1a6c16f876c920b 0xe435b8b7105a6 0x1c9c39487b10cae))))) (q (q (q (q (w 0x16e446d88d10fca 0x12a428588970b6e 0x121c25383f71a6a 0x2dc2169c8e7086e) (w 0xb4c6938a8d0272 0x129c2548d3507ee 0x10dc1c4848711b6 0x142c44b85b70b72)) (q (w 0x115460142d391ce 0x4e434e8163101a 0x34446887e502b2 0x34c0a188d28273) (w 0x4e4256840116e2 0x234437d84370c4e 0x1f2444940d3914a 0x2dc4190887b0652))) (q (q (w 0x1ec402286571882 0x349c39587290e22 0x119423586fb01a6 0x1f9445282f705a6) (w 0x121c31788db11a2 0x16e40ee84370712 0x239c28588970b6e 0xc3c3e441399052)) (q (w 0xca443d8893118e 0x211a0a1c321065a 0x22e4228899b05aa 0x2dc40b184ad0802) (w 0x1c9439f846508d6 0x186c5dc4163890e 0x31f4243843b0712 0x16dc06942d3987e)))) (q (q (q (w 0x121c30d825b0ca6 0x16dc2a984e885bf 0xc9c16180d30376 0x1bc438e813f0642) (w 0x21ec16f87b70f66 0x234445280d101aa 0x20a41c484870c36 0x194c2db816281a7)) (q (w 0x1bc43d8814104b2 0x34c693872f0e52 0x1e74507864108d6 0xa8c5f982d30e7e) (w 0x18bc3078d2d05fa 0x30fc243861b189e 0x34e1c48c7d0876 0x115406486190739))) (q (q (w 0x2dc440680990802 0x118c232846b02c6 0x1ec412d873f0e16 0x266243862f0e52) (w 0xe2404c860f0c85 0x195c0a1879d1172 0x1ca43d886530b6e 0x18bc30d8c7d090e)) (q (w 0x134209fcc3f189e 0x211c18389910132 0x16dc09f82f70272 0x1ec432b86530286) (w 0x186c627862f0e52 0xe2461f8c7d090e 0x271c08b873f1172 0x30fc63e84870c36))))))) (q (q (q (q (q (q (w 0x183c65e40999172 0x241209fc79d0273 0x1eac12d86530b6e 0x18bc45c8389027e) (w 0x4fe4eb84870c36 0x4fc4148bb90131 0x31f41c48437090e 0x275c45c8c4f187e)) (q (w 0x26636388db11ce 0x275444980d3021d 0x34447380d510f6 0x1154228880d1172) (w 0x184467d40998132 0x151c55982c4827f 0x275c420414383a6 0xb54420416385aa))) (q (q (w 0xb7e17d82b485a7 0x2321cec0dd011d 0x154e1b182ef0222 0x14041c48bdf0069) (w 0x131a30cc93d0b62 0x14c40146578376 0x18ec65a469d8e6e 0x241626f82ee91b7)) (q (w 0x2eb2483c05d19a9 0xb5c47a490981a2 0x1e0c3ad8a489217 0x12cc5c784b3084e) (w 0x238448e898511de 0x9240d58a76884f 0x22240bd8219048a 0x6ac3c347838516)))) (q (q (q (w 0x93403787869233 0xcf4029827f1232 0x201c3c18a051006 0x23d416882d910ea) (w 0x193448588410516 0xc762c8831d0632 0x1e0e39b8cd90589 0xc744a2831913d5)) (q (w 0x136a18ec8f71892 0x3fa48fc59d034e 0xb4443a49259112 0x2940578aa4924f) (w 0xcec401897d1112 0x24ee0e3873910e2 0x172c31d8d1b0da5 0xcfc19d888d11f2))) (q (q (w 0x21d40e387391682 0x247c477850d05a2 0x23cc1df860b01d2 0x172c263491f91c2) (w 0x18642df81cf0112 0x198447c86290f16 0x23cc28c843511c2 0x114c4598c8f124e)) (q (w 0x19b448f80090562 0x216c30580e9077e 0x114c39942b191ea 0x23c44018738923f) (w 0x3aa4a2c07f0f0e 0x16fc0e787d50042 0x23e4314878b0c32 0x3dc06e808d0cc2))))) (q (q (q (q (w 0x3ae28c88e1009a 0x320407a887103f5 0x26a40e3831b118e 0x3cc0758787128a) (w 0x173420688b3082e 0x3b44d440eb923a 0x1abc0658787128a 0x173420680eb084a)) (q (w 0x1f3c31d8bc281d7 0xcfc290888d11f2 0x143439c893b01f2 0x1ccc4e988ef0f0e) (w 0x21d447080eb08a6 0x3a41588b5305a2 0x3ae47a885b0c16 0x22240bd833b0fd5))) (q (q (w 0x14c40187ea81db 0x106c076810101f3 0xaac03942b18826 0x105e15889268677) (w 0x3aa20dc98511dd 0x23d2075c8f5082e 0x1f3c20d441785a2 0x1e3430c89a11166)) (q (w 0xa8c21386290f16 0xc445ad888d0c76 0x238430580e90c9a 0x89c446441b8a02) (w 0x182c5ad864b0aae 0x23bc25987cf0e9a 0x2d4c20d858d0abe 0x109e30c86b28837)))) (q (q (q (w 0x1abe47088b3123a 0x21d220dc4190835 0x216c47a841b082e 0x73c2f6441b81d6) (w 0x3b465b85be8bdb 0x1b8415a80bd082a 0x67c2bb84c50eae 0xbe42f688ef1502)) (q (w 0x73c5a0888d0546 0x23cc168887503ce 0x23d4305841b0cda 0x106e075836b10b6) (w 0x79c2df817b1549 0x268448e89c28bdb 0x144c1b585ed0b7a 0x23bc0cf89271166))) (q (q (w 0x235c68e83db07a2 0x3a4075841b0786 0x3ae42d88f50c16 0x3ac1e8c2d71081) (w 0xc7447b8c4911ea 0xc7619f873681d7 0x201a20dc4f11311 0x23d407585ed85b2)) (q (w 0x195c0f640eb9892 0x316453d86c10b56 0x195e13b85730c1a 0x2be2345c68b0569) (w 0x1eac4cc8b130572 0x31f4527879d127a 0xbf449846b381d6 0x1cce06e8af68d83)))))) (q (q (q (q (q (w 0x77e3ce81df17ed 0x2332360c60f0d81 0xa0441e82370222 0x23364838822846f) (w 0x6ac47bc2cd1081 0x4bc175878715f6 0xc3c02e8071119a 0x137c0bc833310ea)) (q (w 0x18bc32a42eb9046 0x1b1c2c38422919b 0x1eac32a8b130b56 0x14ec3178a030f3a) (w 0x314c4c345879332 0x3ac479830707da 0x302c4774907833e 0x105c47b885b120e))) (q (q (w 0x23dc167880691ef 0x241e2e68c7c91ef 0x169a47bc8f7082e 0x31743c345a7994e) (w 0x69c45749279a02 0x200c39b493b89a6 0x23d24a2c1cf14ce 0x6ec2b04949920e)) (q (w 0x2ee41fc80a69297 0x2e1c1398279127a 0x280c2d88b0f0f3a 0xe24281857b0c5e) (w 0x227c3ed8999014f 0x3ac183860f01d2 0x10d447088f311ea 0x25362f6885b1292)))) (q (q (q (w 0x253464787e105a5 0x23dc40388751166 0xb4e2f688f508a2 0xb5422381cf1081) (w 0x4fe075857b027e 0x1d443d18a03130d 0xc1c3078c8f027e 0x22cc075857b100e)) (q (w 0x21d416988ef08a2 0x17b44a488f311ea 0x277209fc85b11ee 0x4fa169c7f11732) (w 0x4fe2f688f50c56 0x21020b1c163100d 0x23d440382d5180e 0x23e462986c6929b))) (q (q (w 0x3ac16a86651082 0x67c47788f3100e 0x252409f894d11de 0x216c18385ed11ea) (w 0x13d4316413f81d6 0x3ac1838c531293 0x253622c8999033e 0x323c6a083990cad)) (q (w 0x25cc1f68a251082 0x1e8c3d287510e42 0x183c3178c531406 0x67c075857b060e) (w 0x4fc4a688b30a1e 0x2c3a1ccc99910b6 0x171427b884104ee 0xc1c307862d180e))))) (q (q (q (q (w 0x266422a80eb0af6 0x4fc42d839911de 0x183c67e439998fa 0x22344a58d088caf) (w 0x250432086c10bfe 0x18a43c5878d127a 0x23cc2bd88e1123a 0x3a445985070cce)) (q (w 0x3ac42d83070c1e 0xe6447a88f710ea 0x1e1c2298abc9297 0x22342b083510e0e) (w 0xcfc39c80eb0d82 0x23bc21a88a286a3 0x1d444ad87cf0c52 0x140442083510f46))) (q (q (w 0x199c479857b05ae 0x216c075860f01d2 0x329c4a5839911ea 0xd4647b8875027e) (w 0xee2451c10f07a1 0xc741e8494b88a6 0x23d447b887506a2 0x1dc674431d8732)) (q (w 0x23bc3f083d080ef 0x3a44598c8f00ee 0xd4647080eb060e 0x14844a6c05901dd) (w 0xd461a883d1129f 0xc1c27d84b319bd 0xf44046892692ab 0x258629e83d0924f)))) (q (q (q (w 0x322c3c54927924e 0x247428383890c52 0x255447789271166 0x34406e88e106a2) (w 0xd46075860f01d2 0x41b882d707e5 0x1e2c1c48bad01b6 0x1a5c3ca8713091e)) (q (w 0x1c6437f85710d5a 0x25045bf8a030b0a 0x3a428386290f1a 0x2bb4246860f060e) (w 0x231444f88e1123a 0x3ac071860f01d2 0xd4445188f91166 0x15c625f887511f2))) (q (q (w 0xc742b8892710e9 0xe6447a88f7027e 0x2b9c655469790b6 0x15c44b084531316) (w 0x1a5c19e82c302da 0xe6447a88f906a2 0x23dc43a831d10b6 0x2f41364571827e)) (q (w 0x2754401888d0fa6 0x25543d482410dc2 0x15c447783d11382 0x23d418e88f906a2) (w 0x23dc43a813f0732 0x4fe42d80eb060e 0x2382120c17b0b7d 0x114c5c9426d8c2e))))))))) (q (q (q (q (q (q (q (q (w 0xd460bd8cb6863b 0x197a1ccc53d0d19 0x200c16241b5836a 0x43c63f80de87a3) (w 0x276450140df839e 0xcfc19988f9111a 0x18a22b8c0eb0642 0x17e62fc85ff0e9e)) (q (w 0xf1c0238723080d 0x1e845158246878f 0x32940298a6b03fa 0xa3e14789b50a6e) (w 0x2baa203c543175d 0x22cc28388e1123a 0x31c03a86be8d1b 0x40c4d58a0e8d2f))) (q (q (w 0x18d409b812f08c6 0x2b3a356c2a305fa 0x339450188ef0aca 0x22ca35fc13f01d6) (w 0x13dc27d8513129a 0x58e4ce81628e47 0x26623a7cc0711dd 0x22cc36380eb1496)) (q (w 0x3ac184874f02c6 0x31f421a816391c2 0x1d3e4a7891c8d8f 0x274c1a88ac50761) (w 0x22443c380cb06f6 0x9fe02c813f04fe 0x16413f816d1849 0x21d43a7891d194e)))) (q (q (q (w 0x23d416c82d1100e 0x135a13fc4350d8e 0x19041cf856506d6 0x1d6c3b089410e26) (w 0x6ec01e838909ce 0x14ec5f0820511c2 0x183c074813f035a 0x292c470437b81d6)) (q (w 0x16c4317837b11de 0x23e4184828b0a06 0x19942e488b311e6 0x17b447a89d70ce2) (w 0x311c13f813f01d6 0x18bc359437b900e 0xc2447c839f81d6 0x2afa26bc66501d6))) (q (q (w 0xe244d8895d061a 0x13ac459850300a6 0x814470862f0376 0x2f8412f8c1d11e6) (w 0x6b4483853b1332 0x45c07584d711de 0x4fc43a828b06f6 0x21d420b837b07da)) (q (w 0x207c383856084bf 0x23e426bc333082f 0xc243608ce5111a 0x15cc314878d1282) (w 0x9b4075860704fe 0x97c1bd8723027e 0x101c4be89188d67 0x16435988f30a86))))) (q (q (q (q (w 0x101e09f828b06f6 0x257a359c69d07e1 0x1acc2598aa3054a 0x2ff42b684710e32) (w 0x26844a083090c86 0x23e431786290f1a 0x231444f87db0cce 0x9b4075860704fe)) (q (w 0xdec391813f0516 0xa9620388b304be 0x3ac31e864f0ced 0x15b618480ea880f) (w 0x293c31a84171119 0x101c47c833f0ada 0x23cc314878d1282 0x9fc09f8723054a))) (q (q (w 0x3ac303862704be 0x269a152c37b04da 0x101e44481cb145a 0xe6c0fd85cf17bd) (w 0x23843468389007a 0x1c6442286ff002a 0x1c4c3208be50aca 0x11a449e86e11282)) (q (w 0x1e5c3c6879508e2 0x1464314828d0f16 0x18d4151898d1166 0x15b447984d7111a) (w 0x9fc462889f0cce 0x6b413680eb0c0e 0x4fc14582a511de 0xa3a13fc37b04be)))) (q (q (q (w 0x141c35788f30b2e 0x45c0e7898d1166 0x101c40f826d0c0e 0xa2c15288ef035a) (w 0x23e412f837b027e 0x19da12fc0eb04fe 0x9fc12f81fd0a6e 0xa2c15288ef035a)) (q (w 0x4fc075863d0c4e 0xdec22a816284bf 0x23d461e825f11ea 0xa2c09f416384be) (w 0x1e1c0e38aee84bf 0x35241b186971006 0x97c1178b8102ea 0x9b60b18823027e))) (q (q (w 0x91447785650b0d 0x3a40e48189073e 0x23d463e89990c1e 0x223417e832105a2) (w 0x8bc5c0836305d6 0x97c136887502ea 0x69407581631046 0xe7c4774189827e)) (q (w 0x6240fe8be10a4a 0xb4447a8999034a 0xd8c175888d05fa 0x21d40ba822f1702) (w 0x208c09f825f04da 0x1a5c3c380eb02c6 0x5d45c0836305d6 0x208c09f822f04be)))))) (q (q (q (q (q (w 0x250435f418982c6 0xbf458d80710f5e 0xd8c44683211006 0x73c5c0885f118e) (w 0x23cc47c860f0396 0x3ac3388665188e 0x58c411813f045e 0x17b20b1c189100e)) (q (w 0xa2c0b1425f8312 0x58e09f825f11ea 0x6244038b25188d 0x242c420416382c6) (w 0xcf4163418982c6 0x201c09f883d01ba 0x2104166887505aa 0x414239425f82c6))) (q (q (w 0x28740de845d16de 0x250438e838905ca 0x1ebc3d988e10de2 0x2c4c2bc85690f6e) (w 0x263c29188b30ae2 0x183c07488c5113e 0x3ac17e82a30c6a 0x13dc40180910642)) (q (w 0x201c166887512e6 0x58c420818905aa 0x2cf41b68acc84db 0x22cc12c8a8b0dda) (w 0x1bac3d5875111c2 0x314c3ce87a309ea 0x9b4477819d19ca 0x200c048897309ee)))) (q (q (q (w 0x3a444f87db0642 0xa8c31a88f30c1e 0x4fc40f888d05fa 0x199447c82d5100e) (w 0x58c42082cd10ea 0x350a136c0eb0312 0x6445848c830212 0x22cc12c86ed167a)) (q (w 0x2fc37587ab0ea2 0x1e743d184f50186 0x339462984cd151e 0x227c3ed819d0ae6) (w 0x210409f822f118a 0x18d430780e902c6 0x13dc07582fd0546 0x2f941e08b2084ff))) (q (q (w 0x33244a087b104f6 0x139c193875b0eba 0xe2416281bb12ba 0x148c45985b111c2) (w 0x13dc13f88ef131e 0x3a444f87db12e6 0x21d416a88070c1e 0x18d40b18841059a)) (q (w 0x3ae075818905fa 0x23e413683631702 0x8bc40f888d0cca 0x21d416a8807027e) (w 0x6240b18841059a 0x1a2a12fc8f304be 0x99c0ea426d94c6 0x2664075888d1682))))) (q (q (q (q (w 0x5ec44488231006 0x4fc479825f02ea 0xb3443a82d5100e 0x19c40c481631082) (w 0xa0412140eb8312 0x10fc57a413f861a 0x5ac1c2885e82c7 0x14fc215418999ae)) (q (w 0x9ac2ae84d284bf 0xfac270426b8846 0x10ac460427f87ce 0xfa41f380e90886) (w 0xa3e14c8a7e8503 0xa966808c5b0e69 0x200443782eb8532 0x20ec29b82d905a2))) (q (q (w 0x9c45db437b85ae 0xfac1f383e5054a 0xb4443742a58a02 0xdec46882a5070b) (w 0x110c56a42a581d2 0x23743378cea873f 0x22b41cf80eb0cd2 0x1ec430582a50a7a)) (q (w 0x1e2c16c88010eba 0x3a4280827f127a 0x20ea152c37b11a2 0xa96152837b85ae) (w 0x198446e863b167d 0x21bc46c8005110e 0xf943ac82d10ae6 0x1ec41f483eb07ce)))) (q (q (q (w 0x26843e788550eba 0x9fc16c88010eb6 0x3a415288c909f6 0x3ac21c88c0873f) (w 0x23743368cea880f 0x1ec41cf88d10cce 0x232427d827f0eba 0x24ea13fc0e9054a)) (q (w 0xa964e485370b26 0x70c13e86bb0da1 0x2e545ac84e70af6 0xfac1f383e50a02) (w 0x206041808107d2 0x101a041c53705d5 0x20456a88d90cde 0x2004437808311a2))) (q (q (w 0xb5c16c82d11076 0x1ecc3d8871d12b6 0x17fc30580e9169a 0x9fc25988c90976) (w 0x10e455387908103 0x236446083e907ce 0x3a4334866101d6 0x237433388d10a02)) (q (w 0x19cc46a40818102 0x9f631e8cea8107 0x237461a899d1159 0x2344339866501d6) (w 0x20446a88c10ce2 0x20433588d484ff 0x1ecc0f08c8685d7 0x2374317827d16b2))))))) (q (q (q (q (q (q (w 0x141417588d90cca 0x9fc41d867111a2 0x23541f583e701d2 0x39407541e18102) (w 0x199446888dd0ce6 0x78413ec8010ce2 0x3aa040c08111aa 0x19ac46c41e18ce6)) (q (w 0xbae33288dc84ff 0xbaa1cfc08107d9 0x101e39487b119d6 0x34406a810f10dd) (w 0x230466884070862 0x14941f483e703fe 0x200431e86270106 0x9fc04080e9073e))) (q (q (w 0x35629189728107 0xfac1f2862f1729 0x15cc28882eb07d2 0x20407480d51192) (w 0x25ca041c0831076 0x20404188d10726 0x2302041c27d04fe 0xb5c46a40d5887a)) (q (w 0x3a4314410f8106 0x20c46a84430c16 0x20c14088d484fb 0x9f613e878b0e4a) (w 0x9fe04188d50a26 0x110c28c8d2316d9 0x13640d387348503 0x9fc4648527142e)))) (q (q (q (w 0x9fe087883b0102 0xe54175cc8f0b81 0xe6a1c9c8dd0102 0xe4c464439f98a2) (w 0x20c46a827d0a26 0x14641cf862884fb 0x9fc1b5827d11a2 0x182c1f383e501d2)) (q (w 0x9f604188d50886 0x118c44383110c99 0x33ac5a684a70c76 0x1e2c3ca87ab0e8a) (w 0x146414086290aca 0x9fe22183e907ca 0x200416886b310dd 0x2344140c29905b2))) (q (q (w 0x204074827d04fe 0x20ec04188d50c16 0x204140427d821e 0x20ec468808311aa) (w 0x6b4422427f821e 0xe4e33788d88503 0x15ec1c9439f8ae6 0xe7c464828110aa)) (q (w 0x256c06a86288503 0xa0406acb6d0eee 0x20ec305808101d2 0x146413e80eb021e) (w 0x43e04188d504fe 0x146430580e901a9 0x159404188d504fe 0x25341c240d5821e))))) (q (q (q (q (w 0x22b4290808311aa 0x2002040c08101aa 0x20c46a808105b2 0x20604188d506f6) (w 0x3aa041c44b01d5 0x19a407540d58cde 0x9f622780ea821f 0x3aa13fc67501d5)) (q (w 0x11dc075417782ee 0xdee23a80ea8503 0x3aa1c2c40901d5 0x5fc075439388ae) (w 0x5c60b880ea82ff 0x3aa0c0c18101d5 0x12c4075417d82fa 0xe7e24d849481d7))) (q (q (w 0x10321f2c49b092d 0x126c20843e78936 0xfae24d845a87d3 0x19da203c49b08fd) (w 0x186c39844098936 0x104622989d2881b 0x1d9a20bc2dd0f85 0x5ec478444b8c3e)) (q (w 0xa3e2a1828e889f 0x6f222bc61d1a4d 0x5d458b41bd8a0a 0x117631089c688b7) (w 0x337a1f1c61d07c5 0x18345144473860e 0x11de01886bc88eb 0x50223fc5f50bf1)))) (q (q (q (w 0x18ec12c41418c76 0x12562818d3084b3 0xda067c60f019d 0x18d44a840378cca) (w 0x126e1ad8706892f 0x2bb2258c61b0c31 0xbfc19d44d78c36 0x1366392845c8677)) (q (w 0x3ea2b6c61719d1 0x121c59f457182fe 0x164e0458afe8b0f 0x20e22e0c2d71069) (w 0x20432e45ed8a32 0x186604087188bf3 0x212310c0810d05 0x20435040858102))) (q (q (w 0x19a604086868cbb 0x1bea337c0810e3d 0x2041dd46738102 0x19d604089768777) (w 0x1a92195c0810655 0x2042aa46778102 0x1ae040806a8aab 0x3102341c0811789)) (q (w 0x20449546878102 0x1a3604086b68d17 0x220a34bc0810ed9 0x20449a46a18102) (w 0x1ce04080728d4b 0x17ca129c08104a5 0x20419d45f38102 0xcee2d584228103)))))) (q (q (q (q (q (w 0x30ea357c67f0bf1 0x1bfc30c46b78c4e 0x1af602a85be8d77 0x21c39946bf8202) (w 0x1b463b585ba8d8f 0x23a37dcae30ca5 0x108a0b8c1710302 0x4243524707991e)) (q (w 0x5441f24719820e 0x11a4328846082a3 0x2f2403580730e32 0x25c5a580110282) (w 0xf2c2628b910c06 0x8841d2856f0322 0x9dc2888b83171a 0xc0431785770332))) (q (q (w 0x2c6a008c7ab0dd6 0x135a035c9f112d2 0xbb2039c43d090e 0x173c5e8409789be) (w 0x178c29943a587ea 0x110c289828c88d3 0x173e23d85d689af 0x217c19a81890e95)) (q (w 0x173c02e830d13de 0xf5405a808e8313 0x1a6400c824d042e 0x4d4088874b004a) (w 0x4a42eb805d00f2 0xc342e782370312 0x6ac166884c8033 0x1d2c4408075027e)))) (q (q (q (w 0x17400c821f0aae 0x13ac2a54019861a 0x14ec0d6824503fa 0x6441741298516) (w 0xbf4184879f1132 0x73c5a0413f8c7a 0x8de33589168313 0xfb219ac0bd18e1)) (q (w 0x110c31445cf8966 0x27e04f84a68baf 0x10e428c8b19193d 0x16422981008bc7) (w 0x17cc3468bce8ca3 0x1c843ca87450f56 0x1c940178a350f26 0x12a2017c4870f16))) (q (q (w 0x13dc2e1409f813e 0xe660d783988d33 0xd8a1eec3dd0785 0x34a4662471f8532) (w 0x10aa391c7fb0fe6 0x1a342544731870e 0x35c2164733813e 0x1cd61a884de81af)) (q (w 0x20423a7c39315b5 0x73c369475985fa 0x1d860d789648eb7 0x136a3b3c1a71319) (w 0x10e4473476d90ae 0x103c05781008f0f 0xb5c42340af884a 0x323c3f0440f8ca2))))) (q (q (q (q (w 0x1b4a3cfca150a0e 0x244431d86550b56 0x224c39b8321067e 0x1e2c3d581cf0312) (w 0x22e43cf89e70c52 0x2434473843d0c16 0x79c359894f1172 0x217455086c08da7)) (q (w 0x9f23cfc901111e 0x1d6c2e583bf07ce 0x9401087d50202 0x79c359894f0012) (w 0xcfc2df817b0112 0x18ec61347a18e6e 0x1e2c3d5865508fe 0xd5c32647c38c52))) (q (q (w 0x245a158c7370562 0x1f0c3cb8899188a 0x1e623edc60b0c52 0x200644a89130496) (w 0x1f6c3c689410f3d 0x2f4400860b0c52 0x1024369827d0202 0x1f1c0f386b30312)) (q (w 0x3a4077852509ee 0x217455087988f3f 0x9a23edc901111e 0x130c51085ff0caa) (w 0x1dd43d589a11282 0x9a62b985d90ee6 0x9a4475843d1179 0x1b4c400860b0fb6)))) (q (q (q (w 0x32403f8aa507ea 0x1e7c21a8101017a 0x172c1df855d0562 0x1c0d2809b0b56) (w 0xc8419f80e90f42 0x1acc0c4894f0e6e 0x13dc3e3818d03ce 0x5ec04480ef0a4a)) (q (w 0x7ea04dc69d0b7e 0x73c0f3809b0d3a 0x3be17c89388137 0x79e13f839307f9) (w 0x245c45e84b111d5 0x102413e4269921e 0x197a158c627137a 0x209c13e840907ca))) (q (q (w 0x37407a81fb0396 0x26c313864b0562 0xac629b835706ba 0x1854475842f1179) (w 0x1d84004442f81a2 0xd7407a837f0963 0xac61ab82c70562 0xac410280530fd5)) (q (w 0x1d2a158c35706ba 0xdfe3bc873d00e6 0x208232ac357058d 0x240a34ec8ed149a) (w 0x214a359ca5300e6 0x1acc45a88bf1382 0x24f44a0842f0d3a 0x1bc3c5878d0e4a)))))))) (q (q (q (q (q (q (w 0x2c441bf862900da 0x199c33685ef154a 0x13dc0f383fd011e 0x8140dd81cb038e) (w 0x195406e80f503f6 0x189c07984350562 0xd7417b809b0c2a 0x79e57c88e280df)) (q (w 0x23b2037c45300dd 0xdfa0f3c8e703ce 0x3dc5888aa5003e 0x71c16085370bde) (w 0x200c02981fb040a 0xa6438f86670cda 0x114c037809b01e6 0xf9c1ea84da8563))) (q (q (w 0x24013801f0faa 0x71c16083fd01ee 0x200c02981fb040a 0x1bc31380f306c6) (w 0x7e158809b08a6 0x7c14b83590fd5 0x23b458d888a803f 0x7c13e402791ce)) (q (w 0xb0c07a81fa803f 0x254c258406f90e2 0x294c27288ff0bee 0x1d941b182f709ee) (w 0x81431588e90712 0x1e746358b05011a 0x1d94474838916d6 0x23410284f70c56)))) (q (q (q (w 0x12c41fe42b1886a 0xac4489866d0c96 0x8141b1862b1176 0x34406e80f5011a) (w 0x1bc0dd81c7058e 0x1be00f80f30136 0xb043158ba10fa5 0x14c0fd8205038e)) (q (w 0x7c037880306b2 0x9fc486401f88a6 0x3ce305807280df 0x9fc13442b181aa) (w 0x182c31480730f16 0x9a636a843d0562 0x2b541acc6910f15 0x35445c8439090e))) (q (q (w 0x9a44b188bd0cda 0x21c407c81fa84d3 0xd441ce80fa86ff 0x32c004439d9112) (w 0x72c00f839d038e 0x2c14684401f86fe 0x2dac3c586290bee 0x10f41c485070c2a)) (q (w 0x10be61a8ca286ff 0x2c7a258c4871855 0x20ba2f7c62915c6 0x200c16145f78fa2) (w 0x7c600f81f100a6 0x7c407b89a91741 0x3fc22a89a71112 0x7c64d3888903e2))))) (q (q (q (q (w 0x265462981a711fd 0x243417b8913122a 0xd8c06a810f03c2 0x2340c6809b04fe) (w 0x7c080802501ba 0x26540d383fc8587 0xe5404d81e10c57 0x80c13f801f004a)) (q (w 0x37404682c30582 0x11da161c10103e2 0x20ac2dc8ce3054e 0x1c740648aa309c2) (w 0x1cac2598b8b1342 0x218c47f84f70e4e 0x69c4be848708ae 0x24541c48183034a))) (q (q (w 0x229c4748cbb132a 0x23406882b703ba 0x9405e81f101ba 0x19c404d86d5003e) (w 0x23aa153c1010cce 0x245a23bcc3518a6 0xc841da84771a22 0x240d287390fb6)) (q (w 0x63404d866b082e 0x301c00f8025017a 0x2d040648665112a 0x7c080897303e6) (w 0x25f21dac2c3054e 0xa9c1da89950c56 0x2341ca809b0586 0x40401281f101ba)))) (q (q (q (w 0xa9e07c80ed003e 0x19b448942c388aa 0x1c9c4d08657076b 0x30d422b890d0c57) (w 0x2a6447f827d0712 0x7c4068843511d2 0x6ac43182a70136 0x29d2325c2c3003e)) (q (w 0xff42bb86490376 0x192c48a8667121a 0x63404d81ab10c6 0x23a406e808d072a) (w 0x7c54c88ff0c22 0x115a324c2c303e2 0xff433389150c56 0x26540d2897d10c6))) (q (q (w 0x2a6447f827d0c92 0x3d416188e90712 0x37404682a7086a 0x7c04d81f101a2) (w 0xa8c16f40f5872a 0x2454629891283e3 0x158417b8311121a 0x61c0c282ed051e)) (q (w 0x3d445d818d0136 0xccc00f8a9911fe 0x269c44480f6854f 0x114c1a2839c8587) (w 0x7c1538995004a 0x1942153c0f51176 0x3b607a88bb01da 0xa3c43180ef1219)))))) (q (q (q (q (w 0x2f45d08185034a 0x3d445d809b01da 0xa8c54c88ff0c22 0x3b61538895003e) (w 0x2212153c9a71249 0x22e45a08c5305fa 0x19c40f988b5117a 0x25cc60588bf0cd6)) (q (w 0x3d407689d70cca 0x3b600f818d0136 0x214c4aa866d1179 0x199c45f88b50356) (w 0x26c076862707fa 0x17bc13e40f5803e 0x89c36b42df886a 0xb7c1a880bd056a))) (q (q (w 0x214c190880305f2 0x3d439e81a50e72 0x6345a088850546 0x7c0f984f70c2a) (w 0x22d4259860b1162 0x189c1fe8667117e 0x18a207ac09b01da 0x69c07a42df8872)) (q (w 0x6bc07a439d803e 0x3d600f839d0e7a 0xe760bf827d0201 0x18ae4aa866d11d5) (w 0x6ac03988e310b2 0x7c0d783fd0c16 0x192604d80ed0c4e 0x245c3c689a10cad)))) (q (q (q (w 0x219c30a8b5119d2 0x1924476864b9206 0xff433385cd0356 0x189c04d801f035e) (w 0x7c012839d01da 0x3cc04d464981ea 0x9fc1fe40f381da 0x3b4313809b034e)) (q (w 0x1e2c56a4655803e 0x182c13f8789006a 0x3b421e80f30caa 0xd604d801f03e6) (w 0x21641fe862b11c5 0xd43bc81a5034e 0x3d40768627003e 0xff201ac6490136))) (q (q (w 0x1de447681a70cce 0x3b4313801f0136 0x1734333864a81e7 0x7c0d281a707fa) (w 0x3b404d80f30c4e 0x3cc5b2874a81e7 0x7c0f98649006a 0xf4c1f4403581ea)) (q (w 0x10441ce83510762 0x329c014802508a6 0x3ac08784988053 0x3ce0bf8c25071e) (w 0x16f468781f11049 0x1e5c3c686e11342 0xf58c16 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,20937592543552548705730212672303054852),(2,1139513522344272025),(4,1327236),(5,1044943977483411558),(8,37728980954609214362199486499327418611781169651718),(10,802278237025131771430510755890),(12,1144017121300422782),(15,100616656683161),(17,125357748953229),(19,115461787800152702699880510),(20,594271973615160842041720610919),(22,9740061028098951421956),(23,34438048587561561346478013827378494446695044284432),(25,13208400238713586335751),(26,8597083558890781745288),(27,1121524964639948902),(28,7748752016770491319457928920629279),(29,846776793020416028),(32,129661463554701342867070988),(34,812120101421584147896101838865),(35,1459208065542299652),(45,9187509983536232071320),(46,102815948365981),(47,900812294115631236),(48,15906676909),(53,314470926117855854011290730555),(55,136347495825504),(57,38387859407304502142492745),(59,2576175541247943418765349703090221),(64,427415755685924351888863206407067406483460),(65,14564270176),(66,1823983139865886726),(70,11879653534),(71,11678236816),(74,703177749821777115434740514833),(75,103366643761296),(76,1121528259952902167),(77,100616656592998),(78,13577312604388730216457),(79,12986944728738600517649),(81,309054892253195811177102440716122681313377372537405444),(83,11602063203521503361977257837257096933678378229766),(87,594277717746996138682736648340),(88,15237582615368985927702),(89,130855911088294),(93,102261359853597),(98,163418362088262686699541282820),(103,37783101295542764218720297),(105,616566679245830845756460195865),(106,2072672),(107,103367511432038939214929939),(109,10256632915856673923090),(111,100616656584806),(112,12215107735),(114,69826572460057),(116,119),(117,8191345279406278180960),(118,100616656593016),(119,287236245069096512236263153684),(121,65289668992034380782305376),(122,7647032977455400424456906063773716),(124,100616656593033),(135,2089056),(147,85838935588831610712334356),(148,75264340165641138009907369),(156,1711437685778554909),(159,139646433468477),(160,945881095376874730880709836831),(161,945856314463810666059197759590),(165,16711630906),(167,103366643785891),(168,14966546529),(174,50779570405772536815624232),(177,812122821726034709945124069384),(183,131951596871792),(184,11678261344),(187,88521223381088),(190,88520954880096),(191,10805780576),(192,10805715040),(196,102816619503718),(200,107598678076773038303813667),(216,111225344855152483302187025),(218,9408920463560983011431),(220,103366643867802),(222,108203214796074094030086185),(225,10846928735012546469922),(226,14093884498192760496190),(228,92919941062758),(230,96218610196582),(231,100616656707686),(233,100616522457190),(234,100617059360870),(235,819750800968704162),(236,94019519832167),(237,819750800901554279),(239,7727890246089855207347660639248421),(240,2039904),(242,742798178566701107933872422941),(243,108208232882488017395826726),(248,11363716799399867949076),(255,16712007881),(256,7416352317238737576038),(265,2150123606636259107719760406921220),(270,1058441031329284259),(272,309521885785355860172880551948),(275,1860056472877809723),(278,14020097521899197571117),(283,139654687867004),(284,7010609519858673754265),(285,10604470301),(286,51177813426154451514315065467030765588),(287,4686035998007800348701),(288,100616119722086),(293,9298276037813899034733),(297,519972560543223766163619605086582148825094),(300,945881095376874730880709836847),(301,14093884496544902397999),(303,56826890396706565481745107193631588368),(304,1080989266169692197),(306,106389641527147773028442129),(307,842273747243434087),(308,42207045801216251647340131719932731414),(309,76775645027645354099114086),(310,2535588435190407518493646237499412),(318,14563876960),(319,1974368),(320,14832345184),(321,842268249416818790),(323,8892235967669762031774),(324,38387674926352966432956457),(326,2535603294400404433199147340464188),(327,1085478022457639065),(330,8892235962171398496401),(333,128654404575399),(338,139104396026025),(339,7969817691493336531080),(341,94905362591999278646140963),(342,5030572432558413719957629421158500),(343,14020088509751938736173),(344,9334624524977075576905),(353,6752269523437428572296),(356,1044945625811288209),(357,855784545655709849),(361,1148520721598988440),(367,113643491687329514818117719),(371,812122821726079750340384202820),(373,1148550411500191846),(378,104466155389079),(394,1053945129424224427),(398,905323590928466056),(405,14462819345579271913478),(410,11363865454475817140269),(413,127556637286502),(418,102816619552937),(424,972870438513442961),(425,131953610137712),(426,11476967556),(428,13909417040412630769686),(440,1459221259950268420),(441,12913153249393756520478),(443,16175112393),(445,14832738400),(447,4464575984432985718806),(448,9150666052577034305639),(450,114912455172192),(453,179226167279687),(454,179227241021511),(456,71333375658322752183730333),(457,119310501748832),(459,132506789388390),(460,125907571646597),(462,84122572750944),(463,17047478369),(465,1022593785492007485904763158615),(466,3969826682704340257978078249500699758106001489),(467,1071976021816033382),(474,136355616096376),(477,1824016129241743426),(478,881448370989410184924271812644),(480,14020088508100255383581),(481,1917132),(483,3542139693309100163076),(484,12214853751),(485,7221280614359363798183568682098724),(486,16644489257),(487,128452353245149422426816524),(488,12282282128),(491,1139531665762648205),(494,15906717917),(495,136355548889143),(497,11474446824332237398038),(498,14966571105),(499,1080978823225868385),(500,1080978823225409633),(501,1117012018022514785),(502,136900540309606),(503,38388006895683750492110877),(504,8892154899028178436198),(505,54503702640835042062978554688285376516),(510,9150666052578913615975),(515,1135028615823720545),(516,1144052860462170209),(518,139654620700775),(519,72542965488655444674027632),(520,120959769190533),(523,138548934582331),(525,129757741654118),(526,38387564223370526038818857),(527,1080989263015518311),(528,1144046262788374631),(529,130857454583910),(531,249107796535023791748814233035526306979913),(532,519972560624373217060128007931353023217730),(535,5111783765341586976432895059304535),(544,109961364316249),(547,127556637737062),(548,8707723493135684427916),(549,1720444884026351671),(550,104465886896230),(551,936841641494454412),(555,103367843486943064869093398),(557,1139531662541136012),(558,12618036868861905264713),(560,15237560095721850101786),(564,1031434826929193062),(569,4686036001857030864941),(570,1032479775680835256241600561188),(571,5111481691046154321733883632517156),(575,37178933551661625973080100),(576,14094316844858177626215),(584,12913288357382577635358),(585,13503584176538450182190),(586,111230362392060729863249968),(587,309520072654889869058316320794),(589,102815545696409),(592,7727912532637671866965966688362585),(594,1116958684795838537),(600,1022576860013929463193937829926),(606,130857454321766),(610,13134568226422339960868),(611,130855172620390),(613,14130669884555758592073),(614,93394131737694472273100836),(615,1080995317913337959),(616,63477776672428870512534530815850905687),(619,20771662187728113116753906963248128060),(620,15237474527328661594185),(622,8707894637617837539461),(623,12819325072),(629,100067035111527),(630,132506789159014),(631,1139547060871864440),(632,128108474212454),(633,16644374553),(634,136904835670118),(644,900812292571865191),(650,139103590645933),(653,9150341748867803717656),(655,1026930674324283433),(656,128106594902118),(657,136904835899494),(658,136904835407974),(659,128108473950310),(660,132506788896870),(661,8855486619451510816871),(662,132507192090726),(663,140203773485158),(664,132507191599206),(665,125907571605606),(671,3763460089245669244944),(675,1071984266945257574),(676,8892402610752518905958),(677,1121526064956604518),(680,21103786607843360405955800021114101766),(681,7010609527555255173277),(682,28683330126454147471867255597749883952221590355986),(683,103366643867818),(685,37726371512884956802973384372658518878577282498566),(688,140200283398310),(694,1693419987123494985),(695,107598678072269438676475945),(696,972861642219094112),(702,162183737049159),(707,115457101795693092269727831),(708,139103590490214),(713,1080961228892078239),(714,1117025214645706872),(716,74961960898083664354541612),(719,1139536612960870563),(723,1031434826929086567),(724,855787295105851545),(733,13503521126143666995246),(734,13134626772667739963428),(735,100615582777446),(736,102265856663610),(737,1022608594833284245516976848983),(738,136904567357542),(739,1139543212245418086),(740,136901479964774),(741,1144046262788374702),(743,1121489226216284259),(744,2576175539736601658794677415632945),(746,107598678099293235598630948),(747,113643491687329514818117705),(753,2576165636820861038084578152734793),(755,314474552637028746872188534829),(756,106389641527148872540069905),(758,7379454300749256532008),(759,21103948896836493291947468701408149563),(761,285879954698489965113258796356429416505147352338898950),(763,76775644883490027472691228),(764,1783450743219552262),(765,103367511432038939214995487),(766,9150440845103311290470),(768,20771540473460427820903393935518629908),(770,12655015938598263078962),(780,1783483732595408962),(784,1751925545827958790),(785,108203030288100962167349295),(793,14020088509751603503195),(796,14093884494344469831742),(802,1711436585126035516),(808,905316444572688532),(811,13134644787066249486381),(812,69956870547575367779617375823159656468),(813,777463219196379063835288641562),(814,1805968741356404742),(817,9150666049826107293801),(820,1841997538375368710),(823,1837526928123854914),(825,1769972933713297474),(826,262470491963644309505084358662),(827,3991994022093162792976291258303359534369996806),(828,22972247214591635689095172),(829,14499438098204019703812),(830,1031433177661751398),(831,14647012050793696116740),(832,115457101795695841719967806),(833,519972560441794387891505622361117085007878),(834,15089733908562725355524),(835,7951650389209365051915210374381574),(836,14056963984600561680472),(837,14811038588914364519153670),(838,13903864545800483934175238),(839,3547421),(842,3252489),(843,19042721724462630468452358),(844,1022576860345975359570379997271),(845,15385134048311526514714),(847,15827855906080555753498),(848,30529029805961730265759748),(849,15938536370522813063194),(850,262470491963644302907209203716),(851,15532708014096953131058),(852,16712007879),(853,3252503),(854,465513817597031817392912056379),(855,163421989087109479419942584324),(856,3318043),(858,1085493417767968870),(859,12214804505),(861,1463728159052103746),(862,905324140684189798),(863,65289410674554309681774694),(864,208915598770235),(865,3547433),(867,65289373781070560779034777),(868,3416365),(870,2535603292888877971567018068181004),(871,3547437),(872,14610325770566240092206),(876,3088693),(877,12483518615),(880,3547445),(881,3383607),(882,905319193217540233),(883,3547447),(885,3383611),(886,107599010140684363212816420),(888,3547451),(892,56826376431345803499569292),(893,13909417055807807012958),(894,106390158035981287140491293),(895,3252549),(898,3252551),(899,130857454600294),(903,3449161),(904,3481929),(905,3514697),(906,2292174757820739162940198795452420),(907,136905037226185),(908,2150123604822501335320604474130436),(909,125907840114851),(910,3481959),(911,1085471976418779296),(912,3481969),(913,5608481266640972120088),(914,3383639),(916,3449175),(918,3514711),(920,12618469227620675027031),(921,58487999441028388546135400738057289734),(922,7969853730187033911444),(923,104465886945382),(924,104465886945443),(930,3514721),(931,92369849450536),(932,1116981778567045240),(933,139648849444990),(935,7416352313939464454240),(936,3449189),(937,3121509),(940,1134990673075200024),(941,130854166012006),(942,3449191),(943,89070911914012),(946,16643973223),(947,125907571646627),(948,1148518520562253926),(950,129757741613229),(956,10872717398),(957,819750251279982646),(960,309521886412797387749083021362),(961,108205871442508969830916197),(962,89070643478552),(963,1080930438539386969),(967,3088753),(968,13872514559910437724247),(972,563009331008929812),(973,100616253931622),(981,3383679),(982,6715335505642343530632),(989,1080989268317118505),(990,14020088508101597700156),(992,103367843581523604913446934),(993,16991874570942369420592564020294683008649746956324),(996,7010609527556194762855),(997,1117002665797935145),(999,1603343596663906349),(1000,72542928577138602074185756),(1001,761192459732680849),(1002,62870636635070970534658181),(1004,756674562896945192),(1006,1139536611417333862),(1007,38387305919409498479984711),(1008,1031433178601300070),(1009,8892393618947433750630),(1011,16174686366),(1016,1148520721598988442),(1024,623996742056111843916250382356),(1025,12819292304),(1029,99139296414992465398530115),(1039,842273747243368601),(1054,11879686302),(1064,1139547061073256568),(1067,15369347237),(1071,11678261405),(1080,824256049930616985),(1084,855786745350176925),(1092,11678261401),(1098,12483231802),(1099,38387453524891685003911241),(1104,13135108664975163940900),(1111,13221798050),(1115,102815948316813),(1121,1067482316921069712),(1123,102816619503773),(1125,71335294173757310690893964),(1126,14093884498194169970750),(1127,8855504637150501380208),(1129,1080929888783286296),(1131,15705350341),(1133,314473344264683520846176174139),(1135,131953610121328),(1138,38388006895680451890094105),(1149,1080933737074270303),(1154,103366643630224),(1156,15237690705058577702985),(1165,83571004678233),(1167,125907571646617),(1168,13872496541113680330839),(1169,12618009843414642122777),(1172,4685981958111746195501),(1174,1044935730609332360),(1175,1697925786243924028),(1176,14020088509751603200059),(1177,3449141),(1179,125355869667365),(1182,3383655),(1183,2941285),(1184,3416445),(1185,4612172457768638513172),(1186,1085478023397187686),(1187,855787295844180131),(1188,136903694819430),(1189,8560226109437798195336),(1194,4686036011203013943341),(1195,157909795787513668235255293011930066239556),(1196,139104060145821),(1197,3449209),(1202,129757741351045),(1205,314473646385435442063478226985),(1206,3121521),(1208,846786653761943454491970101270),(1209,16712007833),(1212,500914421643819640010762882085025894088710),(1214,1044931881915932808),(1215,3137889),(1216,2576168112700718175857000131002448),(1218,129757741654185),(1221,127558718398628),(1222,125907571646628),(1223,136904567234713),(1225,2353039321115683229208564346290188),(1226,136350314561656),(1227,314473646385435442613838135344),(1228,16711139424),(1231,70126110045674207448203396),(1232,3416421),(1233,4685981958111746457645),(1234,1139547061072363564),(1235,100617059377302),(1239,1080973869852729385),(1244,106389051208817216625811481),(1246,17114259606),(1247,14020088509750529458235),(1248,14020097521898190503981),(1256,13134626775416653520932),(1258,12550856854),(1259,16711753897),(1261,1031445275444060308),(1263,14093884496543493054526),(1264,1117023015084687404),(1265,1117025214644813868),(1268,12483739706),(1272,111225861386506744800010320),(1273,779215655409049736),(1274,1117018059966849061),(1275,945881095376780154737839562781),(1276,94905362591999278646181930),(1278,56826413320329801267052684),(1279,136350717116471),(1280,132506722279588),(1281,14020097521899197530172),(1282,855787294904623264),(1283,111225344855152483302244369),(1284,13134644792563942072361),(1285,1044945627757355141),(1287,208915598639163),(1288,1085496718383685828),(1289,139102986404013),(1290,1080989268317249641),(1291,127558718136453),(1293,309521886523486867637536489532),(1294,14020097521899197399100),(1296,940942028867007175288410308644),(1297,138550948053053),(1298,107603585473683982331453508),(1299,812122821504678280811744927752),(1304,1062975419631083684),(1307,94906986175694842307764274),(1308,9408956470916115529789),(1309,106389641527147772021833753),(1312,2454463750953957205017653802631204),(1314,1053944579265757355),(1315,14966800539),(1316,13208440776058035019846),(1318,114852638899398225428971549),(1319,14020088513050473963580),(1322,139654620708983),(1323,76775976785270118072426605),(1324,100616656674968),(1325,2535588436701712380475322606780464),(1326,2535603292889062655211325952065584),(1327,9187383881097264046233),(1329,309517654655852345188011106340),(1330,139648178307193),(1332,119307280253014),(1334,1144051208039677992),(1336,14020088509750864994333),(1340,14130777986341454839868),(1341,2535603292889062664220725840674864),(1342,103669226351078687398985736),(1343,8560194570494699421849),(1345,977366891315003420),(1346,104465886863513),(1347,66497856833785376866992273),(1348,7140254967139149959708272107266117),(1349,14093884498194169839678),(1351,1387177408666566676),(1352,8560194570494699421841),(1353,7969898749689559416977),(1356,1117018613012013176),(1357,8560262142083443261509),(1358,14093884494344469569567),(1359,111225344855152483302449200),(1362,62870636635070971071570060),(1364,125355600224293),(1365,851283146124476444),(1366,12215189625),(1371,12215058553),(1372,14130750960895399886936),(1374,972865490711093381),(1376,1031445275443667077),(1377,8892235962171398430856),(1379,9372026914931900637239),(1380,7221300425027028199148617258532884),(1384,855787295844057244),(1385,102265051390013),(1386,13872496542763753201752),(1387,7969898751338826858641),(1390,11275534457),(1391,1062975419295572101),(1394,129757741424773),(1396,140203706007647),(1400,3137851),(1401,7969813187894178947217),(1402,812122821726039217393512292360),(1404,13208440776058035019814),(1406,12215083159),(1408,3763523139640452431888),(1409,111225344855152482161369129),(1411,66497856892333821625868428),(1412,2150098839976533167854894152990724),(1413,163418362088262686699541340166),(1414,2576128492272046993798200480104454),(1415,2576175539736601708340871392886832),(1417,14093884496544566927422),(1421,14093884491596093177915),(1423,14093884482798926413883),(1425,128656552149046),(1426,12282282136),(1428,107603769972649918026539109),(1429,19275996696640531701773554442528407620),(1430,309521885859327508242703425577),(1433,132506990715081),(1434,1139539913710731452),(1435,55313042283376089710239792),(1436,8892362086603887812806),(1437,111225861386506195044180016),(1438,107598678099292685909925924),(1439,14093884496544566927454),(1440,12550856870),(1441,14130755464495027208242),(1443,128656552034344),(1444,4259615216634763967248433248561690547450937350),(1445,14093884494345543311407),(1447,14093884496544901898271),(1450,8032705742153564118512365650313222),(1451,14020088508101597437981),(1454,13134644787066249257001),(1457,72542928649196196112113708),(1458,17114259622),(1461,15237542078024470020118),(1467,990902432094724249),(1468,12752183335),(1469,14462751817976563679278),(1471,14020088509751536091181),(1473,2535603292889062637183731960750121),(1474,107599010100150317097525289),(1475,2535603292889062664220725840838716),(1476,14093884496544365551703),(1478,309521885896220999688657412137),(1479,2576168112700939608848426888577074),(1480,2576175539736601717350269737992240),(1481,972877585339023496),(1482,2576168112700828914875934930878544),(1483,7139687984254186017595323293343765),(1484,10403119255),(1485,112713432015001),(1486,14056968488200189001778),(1487,104466155389086),(1488,1116981778298609784),(1490,2576168111189487141387865214869552),(1491,8449581673792694198408),(1492,13134604257418583777347),(1494,15237474524030059487254),(1495,8560194570494699405465),(1496,106390158035981836896362576),(1497,111225344864159682825420845),(1498,111225344864155832655675433),(1501,292183169190877665041144479814),(1502,129757943210201),(1503,14093884494345342271579),(1504,812120101569158104334538973254),(1507,136355146989688),(1508,2576145827663652890332513010057222),(1510,124826276857169123924820030),(1511,106389641527148872540430368),(1514,2535603292888878138225496202870864),(1515,10256632915856673923093),(1516,279805582334304714428468559919),(1517,309521886228262383120697229360),(1518,616565474636986240824618754200),(1521,111225861386506744732852297),(1522,14020088509751939129404),(1523,2292152470063664610789291982897156),(1524,13577312601638340780073),(1525,14020088509751603519580),(1527,20771540473460427820876360792882413597),(1528,2150175607069896720337866078683142),(1529,2535593389368157999788778764943420),(1530,972865490711117833),(1534,14020088509750462349341),(1535,14020088509750865256508),(1536,118757188673605),(1538,118757793144982),(1540,1044931881914916901),(1542,1459221259950268425),(1543,136902620446792),(1544,465517444485211665817465389188),(1546,21103969186674342085033905772875726936),(1547,13023932792477925957654),(1549,118779396900493377734230020),(1551,108203214755541699262816303),(1552,108203214814089044510162982),(1553,972864940955304072),(1554,7969817686545936883848),(1556,13909417057456940220476),(1558,11437661439066603184166),(1559,314474552747727231760134938660),(1560,14056991003448674394150),(1561,102264782921786),(1562,4685981958111478079561),(1563,131953610063897),(1564,38388006967746293205270566),(1565,16644489241),(1567,16711139440),(1569,13134644792563942072356),(1573,16711024726),(1574,107599010140682713744089156),(1575,16711123056),(1577,38388006967746293205008420),(1578,314474553079809160784839671856),(1579,14093884482798926389303),(1582,1031434827398979717),(1583,871548175147294562115559874592),(1585,14056950457307058716694),(1587,8449545644995675234437),(1588,37783433377474536360345636),(1590,309519165960682791220285775897),(1591,103909620547612),(1592,11363757354887198122004),(1593,851280388755390492),(1594,138550680158332),(1595,309521886412797393247043813426),(1596,109963377180697),(1599,12282282143),(1602,6235742674424087019544),(1604,12215189529),(1606,136900472963112),(1607,1638599),(1609,14647012054643261980678),(1610,16913465461),(1611,14020088501504527933500),(1612,7379454300748182659112),(1613,13134568226422339960873),(1615,106390158108042179981795401),(1616,72542928694232192385818678),(1619,1630311),(1620,1139531665762648237),(1622,2576175539736601690325920241811501),(1623,38388006967746293205008432),(1624,13208400242012188368963),(1625,1116985073611890761),(1626,314473646680619381538012463166),(1628,7969736621752241520773),(1629,136345952133193),(1630,14020097521899197440029),(1631,2535603288959610947528625515470884),(1632,616545222288380312672094920728),(1633,10805772439),(1635,314474553264303617621537292335),(1637,855784546259722390),(1638,74961850415803443956621432),(1639,1116958685198360647),(1641,8412706208290255831181),(1644,13208620927740382339173),(1645,900812292034994279),(1646,108203214796076295335501894),(1648,1139536614571737276),(1650,14020097521898996146236),(1654,131403183644839),(1655,8818602109914232160396),(1656,12483739699),(1657,7708197100478817945883887130083364),(1658,136351657033848),(1659,125907236135076),(1660,37783433377474536360345645),(1663,9298240007368016109740),(1665,309519165702428374188352053273),(1666,102262970998904),(1667,16913301621),(1669,104465886912675),(1670,14056905430107817541668),(1674,139099764621356),(1675,20771662187728113116767417761861697565),(1676,107599010086637867270250537),(1679,107599010176718108034105380),(1689,119988322720104708374110214),(1690,106389051217826615373930513),(1691,99136972084698533870510148),(1696,111225787599528249327460393),(1697,11585104750433446215706),(1700,842273747444670617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2433226 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222c077c2a301dd 0x1e1c21c88e310b2 0x102418880f50c52 0x1fc227880306c6) (w 0x63432880bd0192 0x182c04d8615003e 0x15f203fc0ed0c4e 0x138c31481c30872)) (q (w 0x268449e878d09c2 0x185425985bd0e9a 0x10e455c8b8881eb 0x240c471888f0c76) (w 0x9bc2d582f501ea 0x2224401824f134e 0xadc0ee807f02f6 0x26c30a801f031a))) (q (q (w 0x1fe076860b072a 0x3cc03f833f0e71 0xdd40c18187034a 0x13dc1b588af0752) (w 0x150c00f81f303f2 0xf4203fc4530a7a 0x329c22983b1070a 0x1ce400440f38136)) (q (w 0xb7c01340f59006 0x1d344d087ab0f1a 0x1ac44740278c2a 0x1ae4e8890311fa) (w 0x23f4447843911b5 0x1f0a0c3c90311c6 0x15dc2d888590872 0x1b640f841c38c2a)))) (q (q (q (w 0x1e1c44988290c52 0x3b430a801f031a 0x70c43341f98136 0x1ac0c381f90aee) (w 0x1ce41908333004e 0x7c0c6809b034a 0x32405e80ed0c16 0xd64314402786a2)) (q (w 0x1de43a58439090e 0x3cc5b280f5004e 0xec41fa82a701a2 0xa4229860b00fe) (w 0xd42a1853d194e 0x185400f84f703e6 0x25f2013c09b01da 0x282c6128009011a))) (q (q (w 0x329c496888908a6 0xcf416540298136 0x614438897c806b 0x13ec134406b803e) (w 0x214c45a88bf12aa 0x19b4473407f86fe 0x12cc61789a311d6 0x23b447188590a0e)) (q (w 0x197a03fc07f1162 0xf9c1df83e5099e 0xd8c17b807f0cce 0x1f540dd82c107ea) (w 0x374046808f0406 0x6ac161839d01a2 0x240d780250042 0x7c0c6809b0052))))) (q (q (q (q (w 0x1ac496888901da 0x843ea401f804e 0x7e07c801e804f 0x3fa014cb5711d5) (w 0xb92035c05302fa 0x19d203fc6030bfe 0xaa04dc109020a 0x131a015c383035e)) (q (w 0x3b442440f3991e 0x3be30880ee81eb 0x37a07cccef0b95 0x2a420c3c84901ea) (w 0x70e19e8803011a 0x7ce0e785210e6e 0x43a0fcc0f51649 0x3445b58773153e))) (q (q (w 0x15ec5878915137a 0x140c4898c95060e 0x23a41c480e9121a 0x245461a80d4849f) (w 0x23a421f824f0cc2 0x218c138880f121a 0x3d442482990516 0x2e24041424f830e)) (q (w 0xfd42ee87730f56 0x2cdc47f82ad18ce 0x31fc0e381f5132a 0x23413888e9194e) (w 0x16c414588630af6 0x244c14c890d0c5e 0xf541f4810e83eb 0xdf426e8ca70766)))) (q (q (q (w 0xcf439c899500a2 0x1c945f8842c84d3 0x16cc2d6840507f6 0xabc53d8a5d0f3a) (w 0x225421d86350602 0x1d940da87f1021e 0x3440aa814d11d2 0x15ec19e87e9114e)) (q (w 0x26f4306890d09f2 0x7bc0fb826911fe 0xa2c431829904e2 0x31fc04682971226) (w 0x23440781f5122a 0x212463f808c829b 0x24a4330891483df 0x23fc1cc899483eb))) (q (q (w 0x5340f781c703ea 0xa64145890d10c6 0x9c40c380f51092 0x29a0a6c24f1176) (w 0x10ec47240a7887e 0x2454072890c83df 0xc5c41541f5867e 0x93e27e847283ef)) (q (w 0x22520fbc1f710c5 0xbdc17e83630666 0xa9e62e899484d3 0x139a156cc3119c9) (w 0x16c449e82c1999e 0xb0e4868503122a 0x159443181ad0721 0xb0c3ce8641055e)))))) (q (q (q (q (q (w 0x3a442f82a71176 0xab447f862f0c1e 0xb2e48a890d05fa 0xdcc201804302c5) (w 0x9640a08b3f0cea 0x1d8c3ae86f10f62 0x140c161870b0582 0x243431785b10fd2)) (q (w 0x229c339873b122a 0x10c51888ba8087 0x2ff42b28863035a 0xabc5268be50782) (w 0xab447f862f0c82 0x22ea021c915121a 0x7c40c6898d0586 0x10c3ce87a90dc2))) (q (q (w 0x23fc165882b0182 0x225415182fd055a 0x245430780e9101e 0x10240b84043921a) (w 0x29c47442c186c6 0x22ea053c7e9114e 0xc3443180a7054e 0xc2415688ff0582)) (q (w 0x10c19988791056 0x3a4407863d0c1e 0x22ea021c90d122a 0x13ba053c8e9186a) (w 0x2b42153c64d0ac6 0xc441778363028e 0x2a6442889648583 0x225407788ff132a)))) (q (q (q (w 0x203c41580c10582 0xd8a077c863038e 0x7d4077831b10be 0x244c486880f01aa) (w 0x6ec0e581c70086 0xb0666182c681df 0xc6406a81f506c6 0x203c021891301de)) (q (w 0x7e40e381cb0376 0x212407a8187029a 0x3be0f788e88087 0xccc03886ad1129) (w 0x1d241b183211006 0x218c077882b10be 0x7d625988bb049e 0x102c0138ac3036d))) (q (q (w 0xcf4401828700ae 0x20aa013c85f06c6 0x244c0fa802701de 0x71c0e5827f0cda) (w 0x1e72013c8ff122a 0x218c4e081b7844e 0x12cc1878317112a 0x24520fac2f70c22)) (q (w 0x24540fa882b01de 0x23fc01383b504fe 0x14dc50b8994804f 0x71c4078043004e) (w 0x3d40c3814d03f2 0x18d467c40279092 0x1b4015889511fe 0xae025874910f2))))) (q (q (q (q (w 0xa8c31a8b9d0d81 0x26f45cc87f1112a 0x19840da89130496 0x1844259833f01d2) (w 0x61c013866711fe 0x5544de404381ea 0x53462e80430097 0x72c0138995011e)) (q (w 0x1b642481f9038e 0x22541578a7103ed 0x2dac3f883630f3a 0xcfc0688b991986) (w 0x325408789bd11d2 0x3a433081b51226 0xe2421f890d067e 0x199c474806d1176))) (q (q (w 0x3d4407814d004e 0x72c047804b030e 0x12e42481f9004e 0x2652036c08707c9) (w 0xcfc431831f0056 0xae33089131472 0x28ec45d853d0591 0x11bc53887a70e8a)) (q (w 0xc5c0d6882b02be 0x244c08788950056 0x812015c661192a 0x28ec0c688bb0a7a) (w 0x1e9c370874503e2 0x3042378a710f52 0x56442f80ab1056 0xcfc087802b06c6)))) (q (q (q (w 0x22543308c951226 0x1b40da82d30086 0x199c486804b021e 0x3d44078027067e) (w 0x71c0e5814d030e 0x15c2013c84903f2 0x1d44008402b84fa 0x1e743d487a30d9e)) (q (w 0x46180860d19ca 0x1fda021cc350f35 0xfb4431404b803e 0x19945b1886680db) (w 0x25cc43140ab8ce2 0x15045b181e081df 0x1b443180ef0a8a 0x3be332886680db))) (q (q (w 0x2162036c86300da 0x219c2d880f59712 0x24dc2b9823c829b 0x13dc0a685c510ba) (w 0x1ea43d586e112e6 0x11bc3178a4d0f3a 0x1b433281e110ce 0x183c05e886308aa)) (q (w 0x53606488170612 0x21920aac67110c5 0x1d34512415f9a2a 0x118c212836b0746) (w 0x2164243843717aa 0x217430780e90c5e 0x13d442984550b8a 0x300431f418792e6))))))) (q (q (q (q (q (q (w 0x183c3a6879d1936 0x61c166884e836b 0x13d42b9885307fe 0x20c42e2897310ba) (w 0x1eac07a418788aa 0x14e405540f58b62 0x282442e897303c2 0x20c40c380f50e9a)) (q (w 0x218c03681e10c5e 0x554430815f029a 0x1b643187f701de 0x2ae31885ad14f5) (w 0x22077c1e110c5 0x17445d240f5819a 0x394433414d8c5e 0x2184077806d0cca))) (q (q (w 0x2be2036c86302aa 0x3be0df8a09127e 0x2e520aac4511291 0x61e243815f8676) (w 0xb5c16c804b1061 0x24f43c1404b80da 0x7d6050868a838f 0x1f8a0fbc54d0e0d)) (q (w 0x14840e141f9991e 0x98c5a041c3839e 0x23a102c55710be 0x7d42ec423d8292) (w 0xb4442741f58bb6 0x25c2025c06d0096 0xb4349862101b2 0x9541d0809d03c6)))) (q (q (q (w 0x1a2a036c3ff0bb2 0x26e204ec16102b6 0x5fc08041e388de 0x127c2ec424f8726) (w 0x7360e68a7e84c7 0x21f2143c19f0989 0x116c1f542c3804e 0x11f41ec83e1084a)) (q (w 0xb2e23e8ce08593 0xb4e2228443101d 0x13403e82c912b1 0x4cc57e87d301ee) (w 0x116c0ba80c9003e 0x203a164c31b08fa 0x37a16fcc3b156e 0x774013880500e6))) (q (q (w 0x9c30582d91026 0xe540ee82c905be 0x2b7440740df8cc2 0x164c08a42c989e6) (w 0xb7458f83210b52 0xc0606481750266 0x155c054825d053d 0xa9a054c31b1a92)) (q (w 0x2ed410385650b56 0x1b3c39082e9046a 0xc043db87b30de2 0x225417c82a30c76) (w 0xf340cb82770152 0x2454486884911d2 0x116c03186610096 0x11f40ba81330206))))) (q (q (q (q (w 0x37c16480c90cda 0x2442df40638636 0x1eac5a58a9d005e 0x30d441a86290f16) (w 0x213441f80a90a32 0xb5c2218aad108e 0x116c33680630c16 0x11f406f84f30592)) (q (w 0x35433580e90cc2 0x8141998552805f 0x1044549807c80c7 0x22ec22d84531736) (w 0x19ac064847d005e 0x37e01382de8153 0x19ac16442058cd6 0x2a6054820503ba))) (q (q (w 0x81655b83150aad 0x8ac1b18cc31995 0x9ba114ca450452 0x8ae42f836103a2) (w 0xd8c08a87390b25 0x1e6c210822b026a 0xb0409b41358452 0x8a409a80f48453)) (q (w 0xcf458340f5877e 0x25641f080f506b6 0x2adc336866108fa 0x2a45cd83bf040a) (w 0x4d616880a881eb 0x3240048a5915b9 0x8160648ab7019a 0x281a114c50d050d)))) (q (q (q (w 0x73c164422b84f2 0x2ddc2128ab7074e 0x268411487cf06d6 0x976313847d0f1a) (w 0x21cc137c01f107d 0xb5c21c891b053f 0x976286825d0c52 0x20242298a930b7d)) (q (w 0xa9e21c82d915aa 0xb5c26381cf1085 0x1c943d58731167e 0x10e424382a70f16) (w 0x21dc44788e30c76 0x182c330825d1206 0x114c549425d81d2 0x155c46186b70ff2))) (q (q (w 0x157c2ae856504ba 0x5d4207425d92b2 0x25642d2825d02de 0x19b409a82cb040a) (w 0x35407a80a90096 0x4d6168886c81eb 0x816436801f1071 0x97616882d70ffe)) (q (w 0x2a401780f505b2 0x2684564402f8636 0x1e5c3c680a98dc2 0x74c2a480f281eb) (w 0x196c155871881e7 0x2efa153c2ff0c76 0x1aec1b842ab890a 0x51c08942c186ca)))))) (q (q (q (q (q (w 0xccc0dc806306c6 0x2ca448140638516 0x44c258816e8227 0x24f44d081e700c6) (w 0x246c314878b0f1a 0x19b406a841f0c16 0x9c3308189081a 0xb140dd81dd0cd6)) (q (w 0x1ffa0a3c01f0666 0xb6440241e785b2 0x29940f382b10597 0x18c14d858d130a) (w 0x155c01382c5028e 0x77419981890cd6 0x1fca031c661003e 0x20620a3c01f05b2))) (q (q (w 0x20ba0a3c14705a2 0x19ac41641898cca 0xac618c804a8537 0x12a174c6a9088d) (w 0xa4c02542f9861a 0xc062b98a9e8527 0x3222186c5690581 0x4a4025431593ae)) (q (w 0x108a094c5650af6 0x2f7402543198aba 0xd6656f804a8677 0xd86154832513f1) (w 0x175a1b8c4890bf5 0x1e3c54f43738a32 0x23a1bfc51906e6 0x25b4322438f83aa)))) (q (q (q (w 0x76a1c8c57b1a82 0x15cc0a641db92fa 0x6b60d6804a829b 0x2e3a1ccc2771959) (w 0x10bc48b43a78966 0x5ec57943a9989e 0xdd41db83e9076b 0x11442a28a5f00b2)) (q (w 0x78433283a886eb 0xede1ee89da8753 0x106a0d4c1a90095 0x160432343bf90a2) (w 0x112a1e9c60d0c5e 0x181449143d59686 0xa742f843d9913a 0xf7635a804a853b))) (q (q (w 0xe6e1d08c0d0735 0x5e442f8217012d 0x2c343ef81bc87c3 0x121c24586770972) (w 0x16c41ff840507f6 0x1ae40b341bd8a0a 0x1bec31441678cba 0x178412a85d887d3)) (q (w 0xfae16c891484ab 0x323a206c5970095 0x103e0e787e108d2 0x109a20fc6171009) (w 0x108628c860b01d2 0x20143ff8c8f0fc2 0x18e1888062884f 0x2c043348bc10cdd))))) (q (q (q (q (w 0x16bc13c85f30dfa 0x2f8c2ec85e10fe6 0x1ff41178577005e 0x10be06a83ff0f72) (w 0x10fe04888030f05 0xffc0ee85e10d16 0x2f3c37e8164888f 0x197458686750d72)) (q (w 0x15d42b3843f07fe 0x1ff45a5842f088e 0x1d14389893d0f72 0x2a743c987210f2a) (w 0x110c314878b0f56 0x1fec40485130c12 0x198440980d500c6 0x19b44064165883e))) (q (q (w 0x71a0b2c165085f 0x18a465a878b0642 0x246c2868609083e 0x18ec06a8809087f) (w 0x203403187fb1026 0x80a223c6610cda 0x15c22381cf0a42 0x15e0b287ff052e)) (q (w 0x200c39b843f085d 0x1984409863b00ae 0x18c3fd80d51012 0x121c31d8c1480af) (w 0x198440941658a02 0x2034402891b02ca 0x107c06a81f30cda 0x7ce30580630ff6)))) (q (q (q (w 0x110c33084271025 0x35402b81f30ffe 0x7cc152880c83e7 0x1454025405780ae) (w 0x15e02b8adc83e7 0x2eca152c5771605 0x19ac407441f84ee 0x33dc025442780ae)) (q (w 0x1db42c788ce885f 0x111e572805e887f 0x2bf407080871209 0x11a631b868088b7) (w 0x184c2d8850107d1 0x126600f88728913 0xb5c14fc2d1053d 0x12a258c4391236))) (q (q (w 0x10e443942438486 0x7f402c83fc8973 0x68c58443fd83f6 0x17cc4394195832a) (w 0x85e10b804a8347 0x133e6278cbd187d 0x281457e804d1821 0xc841a880fb0202)) (q (w 0x5d446980c908aa 0x1376313880d01da 0x22544698665158d 0x3b443d84dd061e) (w 0x234a26ec627101a 0x30fc3138325059e 0x34c292800a89eb 0x275c64788b911ce)))))))) (q (q (q (q (q (q (q (w 0x13d443d801f101a 0x24440f781e08017 0x203448788290cca 0x239c00f8063118e) (w 0x2e313800b112a 0x1c941c484370861 0x133c1ba879d1172 0x13741f68829194e)) (q (w 0x2c46f8099101a 0x7842438c4f0c1e 0x2c61b8c3f11ce 0x18e18b82388017) (w 0x2c486801f06a5 0x34e00f816e8133 0x21ea0b7c00b07bd 0x2c486816f01a6))) (q (q (w 0x34e19987c88017 0x12a0b7c3130095 0xa4402541ef862e 0x6960d2804a8523) (w 0x12a0d5c1ab0095 0x162c02543138b36 0xc7e117831e862f 0x12a126c24d0095)) (q (w 0x168c0254245848a 0xf7e2d0804a86a7 0x12a03cc0790095 0x91c02542498492) (w 0x8961178224848f 0x6ca03ec22f00f9 0xa2c02541b3845e 0x86e10d804a8517)))) (q (q (q (w 0x12a03ac0750095 0x164402544cf8b1e 0x87e10f804a89bb 0x12a10ac2150095) (w 0x1c402542198432 0x13d6117899e80e3 0x12a27ec9f30095 0x207c0254515950e)) (q (w 0x1126224804a8a73 0x12a2a0c83d0095 0x215c0254543940a 0x154e38d804a8a93) (w 0x12a2afc9470095 0x174025406180c2 0xa5614a804a80bb 0x12a2b3c59f0095))) (q (q (w 0x1f7402545718ef6 0x15f61178cec8aeb 0x12a10ec21d0095 0x284c02542398472) (w 0x163645b804a8b17 0x33fa2c7c8cb0095 0x99c0254591845e 0x16002804a84cf)) (q (w 0x12a141c2830095 0x8bc2c9414f829e 0x165e572804a8b27 0x12a2cdcca90095) (w 0x8bc08940198032 0x3e607c804a8227 0x12a017c22f005d 0x10fc025422f87c2))))) (q (q (q (q (w 0x10fe223804a87c3 0xf0a025c0630095 0x112c439406389ba 0x2c42344479712) (w 0xb64338802689bb 0x1f1400f87be8b3f 0x76c10145a18f72 0x80e10c856283b7)) (q (w 0x136210cc4270ff1 0x2aac01d45a3890e 0x16f61508cf10b4b 0x134e269852d11ad) (w 0x10ba1f5c67107d5 0x55440e442f8352 0x2e241d185b1086e 0x3a40da87ab1042))) (q (q (w 0x15cc28881e11506 0x20b431786711052 0x20bc16688190cd6 0x6d616b882b0cca) (w 0xccc226828904cd 0x32c3cc80091036 0x20b42b981b5017a 0x1994414882f0cd6)) (q (w 0xb3441588190ce2 0x18440ce81dd05ae 0x3bc1338818836b 0x3be338882903ba) (w 0x14e407781d51111 0x2b4c09f88191682 0x1092077c309060e 0x19e422a83c5080e)))) (q (q (q (w 0x221d1c36b0f9a 0x16fc0e9817b157a 0x17642d58c8f098e 0x2fc39083a307fe) (w 0x3bc51081b50f4a 0xadc33281e10c7a 0x130c25b86ed0026 0x18b427b860d0ae6)) (q (w 0x19ec37482da8747 0xe8c3df8815017e 0xadc31380ed01c6 0x1bb400984bf1142) (w 0x18342b984c3096e 0x1132009c62d09ee 0x352437c800906ae 0x16fc0568049014a))) (q (q (w 0x40436382db82ea 0x189c076801302ea 0xb6c5ab875e8027 0x5ec08085390092) (w 0x27542df81d301ba 0x189c36088951682 0x90429c40ed83c2 0x1e64638889505b7)) (q (w 0x1d4426180130c06 0x3b43d487a30dc2 0x189c306862d09ee 0x143c41c40138ae6) (w 0xf1626183bd0747 0x15cc52787530779 0x15cc5d244078c1a 0x6bc3af444d8c5e)))))) (q (q (q (q (q (w 0xc642a541a7834e 0x17da18cc5c5006e 0x19c4354831913ae 0x78429d8665034e) (w 0x17546048af8834f 0x1ebc3d989a10e3a 0x16c42268b8904e2 0x2084332882f0c5e)) (q (w 0xa6c2b9860d0a8a 0x19c441481a7104a 0x14940af431982aa 0xffc61a8487191e) (w 0x208431785730a1e 0xc6440e882501d2 0x6240d386711052 0x9aa0afc1e10536))) (q (q (w 0x1fca0c4c6a9082a 0x69e0af881505aa 0x782135c52312e6 0x69c338898f0fa2) (w 0x9ae1358665105e 0x57c40a81b5034d 0xa220afc26b104a 0x19c40c441a78c1a)) (q (w 0x20520c4c5c50a46 0x57c41582d7028e 0x57e0bf8538828f 0x26845c2858117d5) (w 0x184c5a541b59282 0x6840c9867884d7 0x175a0c9c4c30982 0x18bc2c3429b8a26)))) (q (q (q (w 0x25c14882448633 0x24c204bc2f90436 0xc0c4df421b8606 0x105628e8a9e8607) (w 0x79613b819703c9 0x2972226c66b1229 0x33740f48bf10af2 0x2bd42538be904ca)) (q (w 0x23b41ff84370712 0xb54409898f117e 0x24f438787210e8a 0x1e743d187a50f4e) (w 0x14140a58a0f0c6a 0x2664237818901a6 0x77407488ab0fde 0xc2430786711222))) (q (q (w 0x10dc1734513922e 0x245422685128a5b 0x28240aa80128a27 0x9b43d180bd0ea2) (w 0x11544cc846f0c8a 0x6742b982d51026 0x144c48185458a22 0x113448b860f0612)) (q (w 0x144e48a86711222 0x183c33885451221 0x10dc5fa8a268a8b 0x19c4488899906be) (w 0x171445f88ed0712 0x3044098455131e 0xbdc2a28903017a 0xb5c48a88810a26))))) (q (q (q (q (w 0xe82060c7a30e1e 0xffc21b838903d2 0x6244cc88ed092a 0x263c45f86711222) (w 0x1c3c39082d51026 0x240c32287a30f4a 0x220428982f70a8a 0x1bda0f4c2d7122a)) (q (w 0x4ec0498331010a 0xb94091812504ae 0x66c0c787191a86 0x1bac370868f03e2) (w 0x283c3ce87a90182 0xbe40a582a30c6a 0x144c17b88ab0fde 0x15e42bd860f1102))) (q (q (w 0x245433889110ad2 0x622049c1e905ae 0x19c448880930a0a 0x144c17b85451206) (w 0x24e16b89151102 0x2454049846f1331 0xb5c48a823705ae 0x9dc2bd84148127)) (q (w 0x116408989488183 0x1c8406088bf131e 0x24443d187a50ea2 0x115407640c18ce2) (w 0x52c18780d30192 0x7744cc80c10d82 0x245c33889110af6 0x4f434640c18cd6)))) (q (q (q (w 0x200a076cbd5095e 0x150437c85a900e2 0x32422a80fb01ba 0x30400c81ef02ea) (w 0xb544094019828e 0x6604988810032 0x6600c82d71229 0x24e0e882150315)) (q (w 0x13e42b9860f0c01 0x44e14081468183 0x64426801f1101 0x784092c91514ca) (w 0x52e3358124827b 0x2d5c44c88c7028d 0xfac26e860f055e 0x2204426801f1026))) (q (q (w 0x52c48b813d0032 0x240c38b833a8317 0x18d43608a4f0aca 0x137409f88c71132) (w 0x213400f881307d6 0x52c48b80191102 0x29b20c5c18b024a 0x51a0c7c1250032)) (q (w 0x25043a1818b03c6 0x52c48b870d0e1e 0x63c45f83ff088a 0x7c40983eb09ba) (w 0x4f400c8881109a 0x340c2bc830c8337 0x318c0c541e398da 0xfc07381e3028e))))))) (q (q (q (q (q (q (w 0xe245f9816305ce 0x4fc30780e911da 0xffc222814b122e 0xfac26e818f117e) (w 0x2204426801f1026 0x17240cd813d0032 0x4944408019109a 0xc1401781468033)) (q (w 0xfe02e8146805f 0x51a073c2d10031 0xd4c031412583de 0x4f6073844c80c7) (w 0x10940a5c0c9028d 0x17520b1c46308de 0x1c3c3a8872100da 0x1e743d187a50e4a))) (q (q (w 0xdbc0b1864514b6 0x10dc1c48b2b06d6 0x295c2e788ed07fe 0x245c4818d07027e) (w 0x22fc27b853b1332 0x25cc09e83ed08aa 0xb3c426881313ae 0x24543388911059a)) (q (w 0x1fbc074801901ce 0x18fc1b581628033 0x1dd44d08941189a 0x12cc2b9862f17c6) (w 0x1c145aa406d8c1a 0x17644bc838b0946 0x13843298b130556 0x1c843a2814d0072)))) (q (q (q (w 0x1284018893d0f56 0x30e43ce87a50f4e 0xdac1b281630c7e 0x15cc2d8861b0c5e) (w 0x1b427c860d0966 0x194c131863e80db 0x1d443d587a30eee 0x13e403684c10e9a)) (q (w 0x18bc2b984b30c1a 0x1f2036c5b10c36 0x54c098804b07b6 0x2e4c0708afd009a) (w 0x3240ba8c0506a2 0x118c2378163028e 0xdd4458404b803e 0xfb400f8671194e))) (q (q (w 0x1eac390831917c6 0x19c404c879d0f4a 0x183c31f40e787da 0x39e31780e7027b) (w 0x225411c80c90e69 0x32f450782f7028e 0x4fe307862f0c86 0x238c4f482f90251)) (q (w 0x1e743d58319088e 0x12c073857b027e 0x2641f685b100da 0x643178627003e) (w 0x6f42ef404b8ce2 0x1e743d2893d0e42 0x26628285b10c36 0x3843bc807513f9))))) (q (q (q (q (w 0x288c02e822f0a72 0x1b6a073c0c905ee 0x4a609981370b1a 0x31bc0ba8a1d08c6) (w 0x51c0648c0501ce 0x15443078099197a 0x18f42bd85790ad2 0x34da04cc7d7113a)) (q (w 0x22c43bb81010e1e 0xde44f880c902ea 0x127c24e814706d6 0x176209fc46f02c6) (w 0x1e9449e8721037a 0x26409f813d0f3a 0x186c3eb889d0c5e 0x2662e285050b62))) (q (q (w 0x2f8c0b183791161 0x17a09fc62f027a 0x118c56087170a2a 0x301408080e7143a) (w 0x51c63780c902ea 0x15942bd860f197a 0x1ecc4a08721027e 0x171404c8b3f0f5e)) (q (w 0x18f4625883f11c6 0x7bc09440998c5e 0x51c0648175180a 0x552073c46308de) (w 0x1c43d5805f0632 0x1b6c507812f0f3a 0x2209fc627112a 0x1b6a02ec13f00ba)))) (q (q (q (w 0x1d41e1812f0b1e 0x404094847b00ba 0x15940648175180a 0x22d202ec57b01ce) (w 0xc6464f818902aa 0x1e743d387ab0e8a 0xbdc02e41298032 0x4a465e8643028e)) (q (w 0x18bc2bd860f01ce 0x4f202ec04b0032 0x39e00c862f0252 0x3840988d490db5) (w 0x17c04380ad014a 0x40400e8973075a 0x760648175180a 0x58c00e846f028d))) (q (q (w 0x7421240a588c6 0x174073401d8192 0x115a02ec04b014a 0x142c21b838914fa) (w 0x13741b583791172 0x1e7421b84d8815b 0xc1c4c78a1d1172 0xf430780ad07c2)) (q (w 0x5d4602810101a2 0x121c05286710192 0x6fc61040ad8b8a 0x46c084832f149a) (w 0x19d432e869b0dea 0x12a4253803907ee 0x1c7439f87b1008a 0x1c9439489410e22)))))) (q (q (q (q (q (w 0x121c31787270e56 0x16e41c484370c3a 0x39e28588970b6e 0x117208dc3f70ce9) (w 0x1374243843701ce 0x39e33887e5114a 0x19c4073898f1171 0x23f405681470b8a)) (q (w 0x38c04c805d11a6 0x12c05280190c4e 0x315c41f405d8ce2 0x67417c8833106a) (w 0x20fa04cc4bf1552 0x16ac07c8b89083e 0x6c00b81d7098e 0x2f4080805f000e))) (q (q (w 0x22c043809904da 0x183431780e1191e 0xbdc00c806d0ae6 0x3ec05e826c800f) (w 0xbdc1ae80070132 0x1e743d581550c1a 0x15cc09e87a50e42 0x25cc27b862f014a)) (q (w 0x19c4025801900da 0x20e4166886c800f 0x1f141b68bc8802f 0x20fc1668c9b04f6) (w 0x2a2c31c848b00bf 0x2e1c13883630642 0x5c64f83ff0602 0x2ea43d581550c5e)))) (q (q (q (w 0x21e07485730c1a 0x22540a3845b1809 0x1c04382fd0612 0x1e8c3a8879d0c4e) (w 0x1e9c3a287a50e42 0x18bc0528573027a 0x64036897309ee 0x121402f40078096)) (q (w 0xc045c384ab0916 0xc2400b8c9f07fe 0x1c0ac8175028e 0x1d143d2872102aa) (w 0x1e8c3a88ba90f4e 0x183431780a5027a 0x1b44b984f70ae6 0x20fa003c04b0032))) (q (q (w 0x9b200bc839193e 0x4c05e80c901de 0x1c15b8017033a 0x1e9c4b9874509ee) (w 0x15cc036813d02aa 0x12c05280190c5e 0x1502003c05d0c1a 0x350a009c269060e)) (q (w 0x4642dd867f041e 0x1dc45c480c3017e 0x1bac3d586e1151e 0x1a5c39986690bf2) (w 0x2874663879d0f52 0x56409d86c70026 0x18bc0718d350952 0x14e2009c437056e))))) (q (q (q (q (w 0x283c0a3889502ea 0x1d044a081b5197a 0x3a447388fb0026 0x644b9852b04c2) (w 0x183402580a50c4e 0x1eec45c87e5114a 0x4e33884dd097e 0x5e33882cd09b9)) (q (w 0x4e338801310f6 0x11cc00b826710f5 0x137427f804b0032 0x5e0aa84b30ce2) (w 0x225417e81b71439 0x4c0aa84b3002e 0x174306800711a6 0x189c071804b014a))) (q (q (w 0x1e0f086710032 0x1a009c14503e9 0xea4475400788aa 0x1c42583ed000e) (w 0xa8c1d340178cd6 0x121c13388950c76 0x21fc0f088eb0512 0x1c31380190cd6)) (q (w 0x5c0ee861101d2 0x1c6278017059a 0x1760aa8c0e8097 0x17202fcafd05e5) (w 0x2402025c0070096 0x12c33588bd131e 0x30d4475404b800e 0x243c48085c500bb)))) (q (q (q (w 0x1c0f086710032 0x1b6335804b08aa 0x12b430181210569 0x26843a283c5193e) (w 0x1dfc3ba877d0dc2 0x121c1ff8611072a 0x15dc18282a5086e 0xffc28b819d03ba)) (q (w 0x1d1439085f2810f 0x1b5c36f86dd0f56 0x21fa052c4370133 0x30d404382cd05b6) (w 0x19c4487806d11d6 0x64003866b03c2 0x21e0a3804b002e 0x1c8439f87b10be5))) (q (q (w 0x2b639587250e52 0x90407d80d1085a 0xb340f8887f017a 0x11dc2438437014a) (w 0x1844074845511d6 0x22a43f68517033a 0x225420b8671121e 0x7840368147010e)) (q (w 0x6402580170c4e 0x327a036c0070cd6 0x23ac2438437182e 0x74602846301a2) (w 0x1b4338890f08aa 0x3a4025866b03c2 0x5c0ee80070032 0x5e02e88bc800f))))))))) (q (q (q (q (q (q (q (q (w 0x156a00ec15d1071 0x51a025c2310916 0xeec362405d82ee 0x21e12d86d080db) (w 0x10ba052c4390bdd 0x146434440c986f2 0xbc2070c607055e 0x19c426e40e789be)) (q (w 0x293a07cc84901df 0x4864a084dd0612 0x26a094c28506c5 0x26e171865b0412) (w 0x8f2098c59f1875 0x4ee16282c703aa 0x4c633882d50261 0xb94108810900d9))) (q (q (w 0xdf41ac406d85c6 0x4fe0718440827b 0x53616882d70409 0x16fa0aec13f04b9) (w 0x62e1208177957a 0x200a0c7c40b0539 0x7bc14985a9052a 0x6d6168887e8337)) (q (w 0x7742858cdb1171 0x22ec28b88fe836f 0x16520dec7bb0ce2 0xb5c0de81bf8ce2) (w 0x75c269870683af 0x6f427b86710f96 0x147448641d785ae 0x6dc0c481e39176)))) (q (q (q (w 0x62616b81bd03ae 0x7fa0dbc5490a65 0x23fa0ebc18909ee 0x19b44868511077e) (w 0x7a60eb818905ae 0x26545d081591971 0x174c43e85470956 0x1d145c482cd0b56)) (q (w 0x280c3ce87a70f56 0x114c0b1860f060e 0x7744f082d50a36 0x14cc0f489130c5e) (w 0x23a4243841b0aca 0x144447f84f706f2 0x75c16b8189121a 0x165420d41ef8032))) (q (q (w 0x816279880e83ff 0x75c104c2d703ba 0x6240cd83cc841f 0x63c2df419b83ae) (w 0x2e2416685ab10fa 0x51c65e879d0f56 0x83c31784f70336 0x18344f1801911d2)) (q (w 0x7bc0c483dd11fe 0x75c16b81e91226 0x126c0bb85fc831f 0xe34219419b9682) (w 0x16ec3b587051a66 0x1b34119820d0416 0x66c44a8a8f03d6 0x96c5c482cd10fa))))) (q (q (q (q (w 0x1c943d586e10d9e 0x179c3ce87a90642 0x229c1ca85811382 0x7bc2e6862f0fd2) (w 0x183c2438a5508a6 0x83c4748197060e 0x6240eb81e91226 0x23fc0c782d70032)) (q (w 0xb5c0c481ef03fe 0x144447f418f83ae 0xee413f8379121a 0x13dc2df838500aa) (w 0xb5c0eb81890106 0x8140eb83cd031e 0x63e16b81d703ba 0xeca0cdc5951665))) (q (q (w 0x66c48641e9994e 0x63c27f850511fe 0x62616b818903ae 0x5f602a817d0201) (w 0x5f209bc137028d 0x13c5c9417d8726 0xb64404418f932a 0x1e33280068337)) (q (w 0x51a0ebc00f0e29 0x1f2c175416f82de 0x2af20f7c3770312 0xb243b4845302f6) (w 0x6240ee81b3079a 0x141420d89e10a66 0x6ce0f781e3121a 0x7744ed84530591)))) (q (q (q (w 0x22542b083cc840b 0x159410280bd0f32 0x14bc2c88913031a 0x14cc0d98185097a) (w 0x2784428818909ee 0x78c48685050836 0x2fc352418583de 0x11e42cd41898186)) (q (w 0x229c33888a48367 0x203c338880c83c7 0x816574801883df 0x82e3f486710fc9) (w 0x83e45d86711171 0x198a0dec51f0379 0x19c44f142118016 0x35e31280d6842b))) (q (q (w 0x24a117c3151875 0x15dc11440938352 0x8c6288841e8453 0xc0211bc5110549) (w 0xc140f242398a1e 0x25e0d4809683cb 0x1da11ec6090535 0x185c2f140778c2e)) (q (w 0x3d630880f484af 0x29212ec60706fd 0x14141cc40a58c2e 0x98e3038d1684c3) (w 0x135a133c6070519 0x1844136427b8c12 0x2ae2b480aa84db 0x5920cac19f0329)))))) (q (q (q (q (q (w 0x184c1f441658c36 0xa1630d83a68503 0xe92146c0330ced 0xbfc04d42958ba6) (w 0xa6e33280188137 0x6214ec6610031 0xd2400c42a58cce 0xb9e19f801885c7)) (q (w 0x62175c3390031 0xd0400c42f3869e 0xc361a180188603 0x6218ac34d0031) (w 0x14bc00c43198696 0x43e08780188673 0x172a00cc65f0031 0x193c1cf433b8c9e))) (q (q (w 0xd063278408867f 0x51a095c12b028d 0x4b40a341118222 0xd0e23d8146825b) (w 0x51a03cc079028d 0xc3c0a3431b8636 0xd2623e8146861f 0x51a0bac175028d)) (q (w 0x5e40a3417382e6 0x336066814682f3 0x51a063c0c7028d 0x1c40a3407580ea) (w 0x5ae0b5814680e3 0x51a0b4c169028d 0x4bc0a341338266 0x1ee08b807a825f)))) (q (q (q (w 0x55a08bc117063d 0x4020a3c3470222 0x620abc04f018e 0x4c589431f85c6) (w 0x1eac3908623167e 0x16c43ce87a5127a 0x52c08984248027 0xd2e0668008868f)) (q (w 0x21da08ac115025d 0x19ec5bd434d803e 0x8960ea8224869f 0x11b4034836d079d) (w 0x18bc13343538b06 0xb6440843598c26 0x14a40e781fc86bb 0xdd6497862883fb))) (q (q (w 0x23fc1e987530cad 0x23a1bec9131176 0x2c8a180c30d0602 0x10a2186cbc705a2) (w 0xb5c425437f88c2 0xe3600f81b4870b 0x8e1a38023026d 0x4da1ccc30f06c5)) (q (w 0x734444439f99a6 0xe8600f835c839b 0x6d2176c21705d9 0x5ec09d43a18742) (w 0x5ee00389128277 0x22ea1d2c01f0709 0x285410888ff0a1e 0xd4e1fb8352874f))))) (q (q (q (q (w 0x51a1d4c4391761 0x8403d414781ba 0xbba010c249048a 0xbb2177c16f0222) (w 0xc5417742ed8632 0xbce17982c485df 0x23a18ac2e3058d 0x444047431982f2)) (q (w 0x5e41b143ad920a 0xd0c03c81368767 0xb441a6884280f3 0xb64404834385ae) (w 0xc8458d81c2869b 0x2c621c80b08777 0x53c1dfc0750011 0x78447f43c5826e))) (q (q (w 0x9f40a58022879f 0x291c07540238226 0x8c08081330756 0x44c13e814b068e) (w 0x66c1a183ce8757 0xbb4047419b879e 0xf3e0bc816b0687 0xf4e14d834d11fd)) (q (w 0x1c47e80e51011 0xf4c1a688ff0ce2 0x5bc176419b8336 0x5a60b98169011e) (w 0xf0a0b9c9090629 0xb12189c3170626 0xd140b842e385c6 0x5c619982f90a86)))) (q (q (q (w 0x66c0de83a309b9 0xd3606a8810862b 0x12f20f6cb7903d9 0x72c17943a389da) (w 0x1cbc05487268397 0xbce0a586508153 0x5be0b782ef0685 0xbbe286857306e9)) (q (w 0x2bca1a1ca850a81 0x1fe20c0c18104fa 0x143410843d385a2 0x2d2108c6270336) (w 0x21ea05ac08f0dca 0x2f1a1edc87d0ce2 0x2b5c0b743e180f2 0x5a60a5845302d2))) (q (q (w 0x26520b7c0751329 0x6ec15f40c7818e 0xffc3068bee87d3 0x66c1d388bb1226) (w 0x185452043eb8b9a 0xdd21f6c60909f6 0x10262c0830b08de 0x67c20ac4b107d9)) (q (w 0x182420444178aee 0x107e0ba82f28813 0x1b8415a80bd0639 0xc143e782a10eae) (w 0x107c02c8611033e 0x137400f829b10fa 0xc760cd81dd054a 0xc721dac01f0769))))))) (q (q (q (q (q (q (w 0x77415284dd082e 0xfa218ec19b021e 0x1c48643e981a2 0xb5c26e4429854a) (w 0x10a4219c2a5085f 0x11360038848888f 0x1134166800710f9 0x8dc0eb823488ab)) (q (w 0xc1c06080ab0c66 0xa74453891304ee 0x115415b829b0586 0x1d4436787a30eee) (w 0x18440cf87cf0eae 0x111c20b84f90aee 0x2ae18e810f0336 0xa6c060c2a51219))) (q (q (w 0xa6c14e891283af 0x1d443d18b57063b 0x13720ebc1d70f9e 0xb5c0eb4447854a) (w 0x66c08780ab088e 0x66c05581d7082e 0x8e448940ab821e 0xbac1cc41d79176)) (q (w 0x1b0413888950733 0xa6c45d89130472 0x2ac0878175053a 0x1d443bb87a30aee) (w 0x5ea11cc19b0f9e 0x1e8c11c8b57053a 0x66c22387cf0ea2 0x1c0eb4239821e)))) (q (q (q (w 0x1f3c13b87510eee 0x66c11c829d0852 0xfb2055c0ab021e 0x105c21942398b02) (w 0x2ae087819b0156 0x1ffa1f6c2cf0585 0xa6c06f441798f2 0xa6c42444558156)) (q (w 0xbac18787c888b3 0x82614d820888b7 0xf4a22ac0ab08aa 0x115405582d9084e) (w 0x67c258823887a7 0x2341d9423986ba 0xd140dc8111075a 0x8e21d9c30f05d6))) (q (q (w 0x43c0cd845507a6 0x32c3d640ab8156 0x42c191807e8473 0x12dc3b880c50cd2) (w 0x2cf4261836f0926 0x9e43758751050e 0x2e1c3ce87a304e6 0x229c31a86c117b6)) (q (w 0x133415a80e30fd2 0xc1c0cf86110b02 0x118c099407f8542 0x9c40468a5b0222) (w 0x2254175830f06c6 0xe9c26e83ff00fe 0x52c17982a51176 0x1844055810f02ea))))) (q (q (q (q (w 0xc1c0cd85810586 0xa6c14e80df1226 0x2340e6407f88b2 0x114c085c6511846) (w 0xa143c0590a42 0x9cc2ec8003896e 0xfac1ff8b3d0986 0x2fc14388bb074e)) (q (w 0x1c8415a80bd0186 0x1e8c3d286e10ea2 0xa9426e8b570f52 0x244c16185810542) (w 0x2ac08788a70fd2 0xc140cd819f0c22 0xa7403f80df0536 0x118203fc4590536))) (q (q (w 0x119424183d38172 0x3c38a88e9018a 0x29743ce84b5096e 0x1b044008b8d0d9a) (w 0xa9448682770a22 0x184408782dd0c6a 0x229c071807f033e 0xc1c0cd85810fd2)) (q (w 0xc7a007c29d1226 0x155c18fc3e50afa 0xd8c2c983cd05c6 0x2254175830f054a) (w 0x1fc0ee810f001e 0x1fc104800702ea 0x17fc08f8460801f 0x64c35082350906)))) (q (q (q (w 0x1d441ca83fb11d2 0x33c06180bf0d9e 0x1e743d487a307d6 0x9dc2888b5704da) (w 0x67c30882a5121a 0x66c2c087e9060a 0xa74489810f08de 0x7ba007c07f001e)) (q (w 0xa6c007407f85aa 0x64e1d281b4801f 0x64c104c3071435 0x84426e857708fe) (w 0x3c08784b1054a 0xa740cd819f01d2 0xb7c1738736874b 0x189c05583a515ba))) (q (q (w 0x3e00782d7001e 0x4a41b182970759 0xc62055c2eb061e 0x1484085412982d6) (w 0x19c4487410b80b2 0x1c408a42979226 0xc7414e8192822b 0x5e40e5808e8327)) (q (w 0x64c1ae41cb82d6 0x22220c9c31d053a 0xc662a182ed85da 0x2a9218ec521175d) (w 0x1e41f3830100e2 0x5d40a582f306c6 0xa94424880f0516 0xf3a1d2c1250536)))))) (q (q (q (q (q (w 0x1c422743ad824a 0xbcc180807907ce 0x5d409285430296 0x20e4138825c879f) (w 0x20d4175816906c6 0x5d426e8125079e 0xf3e2588a1a82d3 0x3a40b4863505fa)) (q (w 0xd8a0b4c4dd0ae6 0xeb609282eb075a 0x1fec31a8759079d 0x1fd4074828b075a) (w 0xe9415284dd02d2 0x18f4007810f0336 0x6945d041698326 0xe9c18e8287074b))) (q (q (w 0xa2c2e6819b09f2 0x14840e643ad801e 0x244082868a839b 0x416190830105ca) (w 0x297434581610129 0x188c1c382950646 0x12cc27284e3057e 0x69427e831d0376)) (q (w 0x3fc05e8ba101a2 0x24f4371860d0ca2 0x1d443d4868f0f3a 0x11bc2b986450f46) (w 0xb0c3f486350516 0xacc093409580b2 0x6340fd84eb0486 0x7c14583091886)))) (q (q (q (w 0x2540ac835f039a 0x1a3c074805908a6 0x19143d187510f52 0xa2c184846f0ae6) (w 0x12cc3c040958546 0x130c0618002824f 0x15cc3068943167a 0xe2b98943017e)) (q (w 0x16ac04e82050955 0xffc12a85d9020a 0xeb404a88bb03ae 0x18d4151829b0fd2) (w 0x1c843ce86eb0c7a 0x19143d387450f4a 0xc24237819b0ae6 0x256007810f0326))) (q (q (w 0x225417582f90631 0x111c226800f012a 0x27614d880e812b 0xbba04ac169012a) (w 0x416074860d0962 0x11bc04a8309088e 0x64c087819b02d2 0x4440b7812e812b)) (q (w 0x16fa088c1250a82 0x31a417383630522 0x67431a82fd079a 0xd8c063811082d3) (w 0x5a444a82eb007e 0xa6c0ba82a5121a 0x64c007819b024a 0x9d40018b86818f))))) (q (q (q (q (w 0x18f445d83eb07fe 0x130c2ff8a091752 0xc2432287a30ea2 0x15cc0ce810f08de) (w 0x66c28881930c1a 0x95400141118fd2 0xe5402383fb170e 0xb6c38088950222)) (q (w 0x3c3f483cd0d0a 0x2fc06184750eea 0x1bb45048ba904da 0x1d4426185ff0322) (w 0x11bc18486450f46 0x18342b9819d021e 0x1c0cd85110326 0x25404e80c70852))) (q (q (w 0x26843068cf28007 0xd0c1b1400f9282 0x25416b8002808f 0xa6c14588488007) (w 0xa6c1f6409586c6 0x3344ca409d8006 0xc16a809c818f 0x33609582f0813b)) (q (w 0xe00182d90139 0x6e41b181490475 0xb9c14582f913aa 0x44633684dc813b) (w 0x2e408686b10edd 0xb9431c820d0b76 0xd840a0844b04b2 0x8e427a410d864a)))) (q (q (q (w 0x1c7c19b84df00a6 0x14a40868895061e 0x31c4179820f0cae 0x1bac3d586e10ea2) (w 0x1e743d487a302ea 0x66c07489c105be 0x137407c8299004e 0x18bc07782c30542)) (q (w 0x44414b83070006 0x2432086c4dd04fe 0xa5c62781118cda 0x5d422986be8257) (w 0x1f0447441498296 0x17940794169886a 0x5a40bb89950286 0xdbc63880c5016e))) (q (q (w 0x346464d81910c06 0x5d40a4820f037a 0x3a410581e301c6 0x1c94486862f0b02) (w 0x1d445ae879d0f56 0x1b8416683db0f46 0xc1c00189c10f52 0x774164819b0c22)) (q (w 0x4ac086890d04fe 0x1fe003807e816f 0x3ba05bc10d016e 0x317c15f407f80fe) (w 0x56406883f509d2 0x8e407e81e9070e 0x22c05e836b1416 0x31c426484f50376)))))))) (q (q (q (q (q (q (w 0x114c02c828f03b6 0x24f437087510e8a 0x1e9c1be84f70dc6 0x30bc3ce87a90f46) (w 0x1844074813908de 0x160431e8305033e 0x12cc00182a10532 0x243406f827f0336)) (q (w 0x4ac161802701f2 0x21c155408b816e 0x12dc35080a30cfe 0x1eac001819b096a) (w 0x83c1a98c77010f 0x2f406180bf050e 0x1ea43d286e118e2 0x82c0f181390f3a))) (q (q (w 0x1604182861101d2 0x9fc001819b0c5e 0xb0c150890d01f2 0xb7c04580b70256) (w 0x11bc13f408b804e 0x18bc0cd8305165a 0xdfa051c90d0006 0x8d42ac8069023e)) (q (w 0xd3a062c7ab0466 0x3140f581910ade 0x66c2438b8904b6 0x2fc47487ab0006) (w 0x82c0f18c710186 0x1604182819f01d2 0x1b3c3ce846f0c5e 0x1ea437087a30ea2)))) (q (q (q (w 0x28c0cd86110272 0xdac4a540c58006 0x13dc0de80550816 0x180c53185bf0992) (w 0xb3440783db018a 0x11bc3d1875105aa 0x67c30880030272 0x24340cd8581060a)) (q (w 0x4ac045827f0146 0x1fe03f890d016e 0x22e43f831b0075 0x28e00f866d1095) (w 0x137405182d10115 0x4c4408408b80fe 0xb5c04584dd0cda 0x50c3a3408b80fe))) (q (q (w 0xbcc2298aad02ee 0x18bc0ba814d09da 0x8f43ce87ab12aa 0xc1c4e087a312b6) (w 0x2de00186130336 0x1fe4062c9450ffd 0x255426e80b70fea 0x256c11e82d905a2)) (q (w 0x66c18389c10f46 0xc03f86130116 0x1fc16b84dd04fe 0x2de1a281288117) (w 0x6d2079c2270175 0x28e16b80a30cda 0xb7c07cc05706b9 0xb5c16c84dd0146))))) (q (q (q (q (w 0x13d2051c07f0c4e 0x42c02c8baf004a 0x2f5c3cc40258532 0x17e434b84570d56) (w 0x121c663809f0a7e 0x1eac01c8725047e 0x1e9c3a2846f0f3a 0x20ca07ec62f0272)) (q (w 0x534229802504de 0x2b7406282de804b 0x102427b80fd004a 0x137416884b10b42) (w 0x11bc16c82d704f6 0x28c2c0862f12aa 0x1824313819f060a 0xc04586130336))) (q (q (w 0x1564153402580fe 0x28e13f84dc8117 0x96012807f05ae 0x2a2203fc2d90699) (w 0x112a062c8e9090e 0xaa419283610116 0x3434323408b85fe 0x3f6306847106da)) (q (w 0x19a431b848b167d 0x42e38187090ce6 0x203a086c66b1021 0x394095c849083e) (w 0xf32098c003004a 0xa240a4c2c90292 0xc012813103ba 0x432098c19b0c22)))) (q (q (q (w 0x121c12983710876 0xaac341810b0716 0x1eac0198a491962 0x9cc3a68725127a) (w 0x24a43e7840507f6 0x268c2d884b309f2 0x941ca819b02aa 0xc098800701d2)) (q (w 0x3540f089128067 0xaac02540338066 0x2cfc31185db0bb2 0x16c425984f91886) (w 0x94317819b0aee 0x1d443ce87ab127a 0x187c3d287210f46 0x394001404b8006))) (q (q (w 0x7740a4410b804a 0x31a40aa410d834e 0x4aa098c19f060e 0x66c08680271876) (w 0x4c400180250066 0x940cd80330c5e 0xae434140338006 0x1d3449e87ab15f2)) (q (w 0x1f3c20283fb04e6 0x940cd89a31252 0xc44178410d8006 0x3fc44a8afd02a6) (w 0x1eac0b6835518ae 0x72436b808d0402 0x32c5d082b509ea 0x16414388e9017a)))))) (q (q (q (q (w 0x1844013880f08a6 0xc150819b033e 0xcc182810d0a42 0x212445387e90586) (w 0x244c06a82c3059e 0x18444998658811b 0xb8423386a281ff 0x2cec1198b4b0cea)) (q (w 0x1a403289f70102 0x1b2c3d886e100ce 0x7c44c986ef0eee 0x9dc0cc857701fe) (w 0x66c30880e90a22 0xa8c31d8025060a 0x402034c003090e 0x1a4040c0bd0482))) (q (q (w 0x21f422986bd11d2 0xcc45387e9059a 0x9dc0cd80031252 0x1a60ee82c9004a) (w 0x30c05f8be7046d 0x3fc3ba81911936 0x8cc36586c90ea2 0x22541888557040e)) (q (w 0x664489857700d2 0x1844012851104ee 0xb3443e83050336 0xe5401987e9011a) (w 0x2360be85be80d3 0x1a6489806901a9 0xb7c1508335050d 0xc2c52787a90dc2)))) (q (q (q (w 0x18bc012819b0066 0x212416180270006 0x229c025810d80d2 0xcc1858a4f0fd2) (w 0xc31780250336 0xf1a025c2c300d2 0x2e1c26081a104f2 0x12cc27c8c69195e)) (q (w 0x1d4430685770b62 0x940cd8a4f0f46 0x434098c0030c5e 0xcc18583950096) (w 0x19c109404b80d2 0x15bc26283cb0b6a 0x64411882210466 0x66413b85110022))) (q (w 0x1b3c3a887210096 0x293c3d487a30f4a 0x1a4306862f0616 0x15dc00188a70fd2) (w 0xcc1ca819b004a 0x23 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1867902),(2,1139513522344108076),(3,2039961),(4,1327236),(5,16107511920),(7,126035128867289459990429732),(8,1117018065403314221),(9,4248464844035498660633657783203833837737279494),(10,802278237025131771430510755890),(11,76169705905376451808256097),(12,130856783429758),(14,60452489658759507140681768),(15,12282306713),(16,584369360696268334557657661469),(17,68916151262428047923216412),(18,15301738541),(19,136351723749416),(20,114857250531363011189645341),(21,84122707066976),(22,9740061028098951421956),(23,16979042349),(25,1026931224012496924),(26,100616455315609),(27,1121524964639948902),(28,7748752016770491319457928920629279),(29,846776793020416028),(31,102815276302364),(32,129661463554701342867070988),(33,453135323713980694441245728841),(34,812120101421584147896101838865),(35,7010609525355627880492),(43,1139511321240215576),(45,9187509983536232071320),(46,88520954478620),(47,846779546498056343),(48,15906676780),(49,16980484140),(53,7969754632302258954336),(54,28683330122368432716989370272080975888956438888477),(55,136347495825504),(56,79724055724060),(57,38387859407304502142492745),(58,77524495597596),(59,314474553374916524219818278957),(60,7564011834921724510236),(61,918813498284212253),(62,918813498284212269),(63,83571206201440),(64,7969817682696102264853),(65,14564270176),(66,1823983139865886726),(67,2531853254510849740815526284580747084923171566253762461700),(69,520003631430082736619234383390742983786500),(70,7416415360485621022816),(71,11678236816),(73,1031424931727171628),(74,57430913128111818255204392),(75,1062975418691510316),(76,3445638016223782219740277501017369583026413574),(77,3501383071578177821898116451357111458084290566),(78,6899906535216369729565),(79,12986944728738600517649),(81,7516979240),(82,314473344264642985150927847483),(83,74960780085759623610294369),(84,849261929783504842638739406868),(85,842266049789280284),(86,3824750684598802813146384711652391728628080646),(87,594277717746996138682736648340),(88,15237582628563729440790),(89,130855911088294),(90,515043811359191457726523973772),(91,842273746974941212),(93,102261359853597),(96,136347898544240),(98,58492969012677394587123937217348182085),(99,1116981778029936668),(100,125907571597356),(102,57430913249733200202276892),(103,37783101295542764218720297),(105,846779546565148775),(106,2072672),(107,12617996333166656675859),(109,10256632915856673923090),(111,136349643374632),(112,309521584181328967794074017837),(114,69826572460057),(115,846779545692618896),(116,119),(117,8191345279406278180960),(118,263409090428369661284554253295425851805203632515842054),(119,16711024680),(121,124828453636026813370875933),(122,113945243463828611589767188),(124,824242303015002136),(126,20771662155537440301454946815128666141),(127,1042379669217645921210976206868),(130,37783396483985289161441340),(133,125350835494937),(135,1032288),(136,139104864895088),(137,14831845404),(138,465521675725584817320467202076),(139,1135011022428807197),(141,17614238560735380040744109782501294086),(144,126039371694997502456823837),(146,12683935772),(147,2535603293493636222963436197740594),(148,11678261276),(149,9150490350058421321752),(150,121506437898268),(151,6936696432327499284508),(152,68913383867975833355780141),(153,8117414157133414563868),(154,109963377582152),(155,8117414157133011845148),(156,1711437685778554909),(157,855784545320116326),(158,1062975419630788652),(159,109959283679257),(160,945881095376874730880709836831),(161,945856314463810666059197759590),(163,67102282895142189979082780),(165,10268876828),(166,109961431425096),(167,103366643703852),(168,14966546529),(170,16711753830),(171,7969898751338826735644),(174,109959283679304),(175,842273745900666924),(177,7969876229490519842909),(178,2576165636216287402776824765931579),(179,29015916919841163460083718),(180,846825948278475166161071513622),(181,10805829660),(184,842273746974408748),(185,1022594996483866932142093819977),(186,10805780508),(187,7969817686545534066790),(188,10805714972),(189,138548733771896),(190,905307647674294368),(191,10805780576),(192,819748051182821472),(194,1117018609723187241),(195,2587155967768122846926396709174963056216301648),(196,262470491963644302907947524102),(197,972878135094714470),(199,614083548896218668159531647096),(202,262473816140623294619778695174),(205,1867876),(209,2341928588890643076951771811098432582899732447696594903046),(211,38388006967746293204885545),(212,125905155678252),(213,92919806599212),(214,125905424130092),(216,111225344855152483302187025),(217,139101979770924),(218,138550679928953),(219,125907571097644),(222,125357748199465),(223,132507057823864),(225,905328540744228966),(226,14093884498192760496190),(227,124828601462210120983126117),(228,92919941062758),(229,824251651346907164),(231,100616656707686),(233,100616522457190),(234,100617059360870),(236,94019519832167),(239,7727890246089855207347660639248421),(240,2039904),(241,8053981251),(242,11068555393317841739805),(243,109961364316232),(246,732917933985353549356053331976),(247,83570937692184),(248,11363716799399867949076),(249,139103590645804),(250,61146779990770796269376243384201756678),(251,74962256325244458479452262),(252,8892393618947567968358),(254,8892154899028178665574),(255,9150670553977705136230),(256,7416352317238737576038),(257,1071986469458272300),(260,309521886523486867637536489517),(264,131956697145449),(266,132507056930860),(267,102816082649132),(268,139098421903384),(269,14020088509751603191837),(270,1058437182904361004),(271,129205167022124),(274,56221802890618590693474349),(275,1860056472877809723),(276,13134626778165298102317),(277,111225344855152483302219793),(278,14020097521899197571117),(279,13490372633),(280,13577312605488040747049),(286,13872496543862459473993),(287,4686035998007800348701),(289,6936768498718703976492),(290,8707709976289287110700),(291,8707655929794820931628),(292,8707709976289286914092),(293,9298276037813899034733),(294,8707709976288884260908),(295,905307647674220640),(298,13577312604388730732591),(299,314473344264683517547909931081),(300,945881095376874730880709836847),(302,309521584181328978790801023024),(303,56826890396706565481745107193631588368),(304,314474553190503135473471692841),(305,2535603294400404379152103252656157),(306,106389641527147773028442129),(307,309521886523486862689130184764),(308,6752301052481432911933),(309,14093884495994810753071),(311,100615582302248),(317,2535603294400404365641304639086652),(318,14563876960),(319,1974368),(320,314473646680619379888812179544),(321,842266049990410284),(322,314473646496138424504342528050),(323,905316444102885478),(324,38387674926352966432956457),(325,11879653420),(326,487303957775044286251988678992109318160400),(328,11879456812),(329,16174686252),(333,2039934),(334,2072702),(335,84120760401960),(338,1974398),(342,38388006967746293205008422),(343,14020088509751938736173),(344,16980090924),(352,3911160153072286081028),(353,136347495350312),(356,16644374680),(357,10201538646),(361,1116976276981882953),(365,842273745900716076),(367,16644489368),(369,102816619479166),(371,12819292286),(372,136904768274534),(373,12819325054),(374,6936818033366064414764),(378,104466155389079),(380,12685107244),(384,12818972798),(385,14020088509750529450013),(390,136355146989750),(391,12685107228),(393,16175177772),(394,1080989268317634665),(395,132507057872940),(397,16980090908),(398,7416383844085396611174),(399,463044889358518253313327898669),(405,14462819345579271913478),(412,131407411134566),(413,1080995317913337983),(415,14966317153),(416,1135043461646377057),(418,102816619552937),(419,972885281919991836),(420,16980353052),(421,10872856604),(424,972870438513442961),(428,38388007003775639376035900),(430,138548666663033),(432,11585127268431583174698),(440,103367511445549738097106975),(441,113643491687329515422097481),(442,2535600817613557674722533804015676),(443,16175112393),(445,14832738400),(448,9150666052577034305639),(450,138549740404857),(454,1135000025098584185),(455,824250551634100326),(456,309519165813086324480763338793),(457,119310501748832),(459,132506789388390),(460,842269898079977500),(461,6653432566578965880628686281580614),(462,84122572750944),(463,564567156804106473091441524764),(464,138549807513721),(465,1085498365570236518),(466,74959636558781983816089644),(467,1117024664285675625),(468,106390158144070977000759376),(469,68915708531563079639236636),(473,842273746974654492),(474,118758598451345),(475,8744810659159710703764),(477,945846945583946652945073709115),(478,881448370989410184924271812644),(479,89069904560156),(480,14020088508100255383581),(481,1917132),(482,66497856896837420581224476),(484,12214853751),(486,16644489257),(488,12282282128),(489,124826092304153396033789971),(490,2576168112700939595334876609830962),(491,1139531665762648205),(492,20273120547284909334665504747204001817),(493,100063612108854),(494,1085493417767387180),(495,130307497500716),(496,614088988582692501183770492956),(497,11474446824332237398038),(500,93697912912762799110152242),(503,38388006895683750492110877),(504,8892154899028178436198),(505,54503702640835042062978554688285376516),(510,5030631861839736980818286116806759),(515,309521886228262393015429308452),(518,132507057823788),(519,125906363687014),(520,120959769190533),(522,4464598511229095125028),(523,109963377836104),(525,129757741654118),(526,38387564223370526038818857),(527,110512261242908),(528,453124442237842974315735867465),(529,130857454583910),(535,16107118704),(537,8456708208),(543,71335072866861174397935660),(544,109961364316249),(547,8456634408),(548,8707723493134476345388),(549,1720444884026351671),(555,103367843486943064869093398),(557,6899906534666614399004),(564,14093884494345543704638),(569,4686036001857030864941),(575,37178933551661625973080100),(576,14094316844858177626215),(580,314473646680619381538012512344),(584,12913288357382577635358),(587,309520072654889869058316320794),(588,92919000907830),(592,7727912532637671866965966688362585),(594,1116958684795838537),(600,8120967257),(604,819721659145199670),(610,13134568226422339960868),(611,130855172620390),(613,14130669884555758592073),(614,93394131737694472273100836),(615,130307900350508),(616,63477776672428870512534530815850905687),(622,16107044904),(623,12819325072),(629,100067035111527),(631,1139547060871864440),(632,128108474212454),(634,70126110045672555966136365),(638,761199607430578220),(644,900812292571865191),(656,128106594902118),(657,136904835899494),(658,136904835407974),(659,128108473950310),(660,132506788896870),(662,99136086636484344456749124),(664,132507191599206),(665,125907571605606),(668,842273746370895916),(671,3763460089245669244944),(672,11879563308),(673,855787294636113964),(676,15369281580),(681,125907840032812),(682,28683330126454147471867255597749883952221590355986),(687,855787295844098092),(691,1139536612960788524),(694,1693419987123494985),(696,819748051987382316),(698,1139536611148349484),(708,139103590490214),(709,139102986403884),(715,129757741097004),(716,74961960898083664354541612),(720,29689498501127),(721,124826276812129278353924169),(722,842273193393045532),(723,1031434826929086567),(734,100063074738204),(735,100615582777446),(736,102265856663610),(737,1022608594833284245516976848983),(739,1139543212245418086),(740,136901479964774),(747,113643491687329514818117705),(756,106389641527148872540069905),(758,7379454300749256532008),(761,285879954698489965113258796356429416505147352338898950),(764,1783450743219552262),(766,9150440845103311290470),(780,1783483732595408962),(784,1751925545827958790),(802,1711436585126035516),(825,1769972933713297474),(826,262470491963644309505084358662),(829,14499438098204019703812),(830,1031433177661751398),(831,14647012050793696116740),(835,7951650389209365051915210374381574),(838,13903864545800483934175238),(839,3547421),(842,3252489),(843,19042721724462630468452358),(844,1022576860345975359570379997271),(847,15827855906080555753498),(848,30529029805961730265759748),(851,15532708014096953131058),(852,16712007879),(853,3252503),(855,163421989087109479419942584324),(862,905324140684189798),(864,208915598770235),(865,3547433),(870,2535603292888877971567018068181004),(871,3547437),(880,3547445),(882,905319193217540233),(883,3547447),(885,3383611),(888,3547451),(894,106390158035981287140491293),(895,3252549),(903,3449161),(905,3514697),(911,1085471976418779296),(912,3481969),(913,5608481266640972120088),(914,3383639),(918,3514711),(923,104465886945382),(930,3514721),(931,92369849450536),(935,7416352313939464454240),(936,3449189),(941,130854166012006),(946,16643973223),(947,125907571646627),(960,309521886412797387749083021362),(962,89070643478552),(968,13872514559910437724247),(972,563009331008929812),(981,3383679),(990,14020088508101597700156),(996,7010609527556194762855),(997,1117002665797935145),(1001,761192459732680849),(1004,756674562896945192),(1009,8892393618947433750630),(1011,16174686366),(1024,623996742056111843916250382356),(1025,12819292304),(1029,99139296414992465398530115),(1064,1139547061073256568),(1092,11678261401),(1098,12483231802),(1099,38387453524891685003911241),(1104,13135108664975163940900),(1126,14093884498194169970750),(1165,83571004678233),(1167,125907571646617),(1168,13872496541113680330839),(1182,3383655),(1183,2941285),(1184,3416445),(1186,1085478023397187686),(1194,4686036011203013943341),(1195,157909795787513668235255293011930066239556),(1197,3449209),(1205,314473646385435442063478226985),(1209,16712007833),(1215,3137889),(1216,2576168112700718175857000131002448),(1221,127558718398628),(1222,125907571646628),(1226,136350314561656),(1227,314473646385435442613838135344),(1232,3416421),(1233,4685981958111746457645),(1234,1139547061072363564),(1239,1080973869852729385),(1258,12550856854),(1259,16711753897),(1261,1031445275444060308),(1263,14093884496543493054526),(1264,1117023015084687404),(1274,1117018059966849061),(1276,94905362591999278646181930),(1279,136350717116471),(1280,132506722279588),(1281,14020097521899197530172),(1284,13134644792563942072361),(1288,1085496718383685828),(1291,127558718136453),(1293,309521886523486867637536489532),(1294,14020097521899197399100),(1307,94906986175694842307764274),(1315,14966800539),(1316,13208440776058035019846),(1319,14020088513050473963580),(1326,2535603292889062655211325952065584),(1332,119307280253014),(1336,14020088509750864994333),(1340,14130777986341454839868),(1341,2535603292889062664220725840674864),(1356,1117018613012013176),(1357,8560262142083443261509),(1358,14093884494344469569567),(1366,12215189625),(1371,12215058553),(1376,1031445275443667077),(1386,13872496542763753201752),(1390,11275534457),(1400,3137851),(1402,812122821726039217393512292360),(1404,13208440776058035019814),(1406,12215083159),(1413,163418362088262686699541340166),(1414,2576128492272046993798200480104454),(1417,14093884496544566927422),(1423,14093884482798926413883),(1433,132506990715081),(1434,1139539913710731452),(1436,8892362086603887812806),(1438,107598678099292685909925924),(1439,14093884496544566927454),(1440,12550856870),(1443,128656552034344),(1444,4259615216634763967248433248561690547450937350),(1445,14093884494345543311407),(1447,14093884496544901898271),(1451,14020088508101597437981),(1471,14020088509751536091181),(1473,2535603292889062637183731960750121),(1475,2535603292889062664220725840838716),(1476,14093884496544365551703),(1480,2576175539736601717350269737992240),(1483,7139687984254186017595323293343765),(1487,104466155389086),(1488,1116981778298609784),(1490,2576168111189487141387865214869552),(1491,8449581673792694198408),(1492,13134604257418583777347),(1494,15237474524030059487254),(1501,292183169190877665041144479814),(1502,129757943210201),(1507,136355146989688),(1510,124826276857169123924820030),(1511,106389641527148872540430368),(1514,2535603292888878138225496202870864),(1516,279805582334304714428468559919),(1517,309521886228262383120697229360),(1522,14020088509751939129404),(1524,13577312601638340780073),(1528,2150175607069896720337866078683142),(1529,2535593389368157999788778764943420),(1535,14020088509750865256508),(1543,136902620446792),(1549,118779396900493377734230020),(1551,108203214755541699262816303),(1556,13909417057456940220476),(1558,11437661439066603184166),(1561,102264782921786),(1562,4685981958111478079561),(1577,38388006967746293205008420),(1578,314474553079809160784839671856),(1579,14093884482798926389303),(1582,1031434827398979717),(1588,37783433377474536360345636),(1592,11363757354887198122004),(1593,851280388755390492),(1594,138550680158332),(1602,6235742674424087019544),(1606,136900472963112),(1607,1638599),(1609,14647012054643261980678),(1610,16913465461),(1611,14020088501504527933500),(1612,7379454300748182659112),(1615,106390158108042179981795401),(1616,72542928694232192385818678),(1619,1630311),(1623,38388006967746293205008432),(1624,13208400242012188368963),(1625,1116985073611890761),(1626,314473646680619381538012463166),(1629,136345952133193),(1631,2535603288959610947528625515470884),(1632,616545222288380312672094920728),(1638,74961850415803443956621432),(1644,13208620927740382339173),(1646,108203214796076295335501894),(1650,14020097521898996146236),(1656,12483739699),(1658,136351657033848),(1665,309519165702428374188352053273),(1666,102262970998904),(1669,104465886912675),(1679,107599010176718108034105380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2433226 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4eb80e50fe9 0x78400180250022 0x104402404b8022 0x24f40a2828d00ca) (w 0x1df45d2896b132e 0xa2411885f50ee6 0x15dc2d884b30c36 0x940cd851104ee)) (q (w 0x55400840418006 0x19402081e080cb 0x1c01983950096 0xf5c03e40118022) (w 0x2bf43e980f7009a 0x5d40a58133026e 0xc6c0138849101e 0x327a019c9130692))) (q (q (w 0x17ca020c9df12fe 0x1d143bb88e9086e 0x1d343aa87510f56 0x17341d387e9114e) (w 0xb0c001861f1176 0x1c9415d842c8097 0x940208c9f0e7e 0x10dc00184870c3e)) (q (w 0x62405480d680cb 0x10dc03284670d42 0x17fc25b88e9090e 0x130c59e836d06de) (w 0x42c019804b098a 0x15dc308819f005e 0xe9c3f488a70336 0xc16189130b9a)))) (q (q (q (w 0x35400888bb004a 0x10dc2e140339226 0xef42ff88e9090e 0x15340cc8611083a) (w 0x1dd44d0877303ba 0xcc13b80030bc2 0x22ec1ff85cd074e 0x66c01285770022)) (q (w 0xf4a019c91301aa 0x2c34339867b08ca 0x1a1c262836d06de 0x9cc13c87ab0ea2) (w 0x12dc3ce87a318e2 0x280c2668bdb096a 0x67c18384730542 0x18bc0cd860d0aee))) (q (q (w 0x12e01283ff0006 0x17341d387e9114e 0xb0c01280111176 0x88c17a40658066) (w 0xd4426f804d132a 0x22c1bd8895061a 0xdb41b78347084a 0xe7401584c506d6)) (q (w 0x2f437587ab0ea2 0x280c638879d0f46 0xc1c150827d099a 0x229c2bb82df033e) (w 0x22ec2e683a70fd2 0xc0cd860d0022 0x21241618027004a 0x7da015c0650066))))) (q (q (q (q (w 0xc1c62a804d8b56 0x77400885cd074e 0x66c0158277034e 0xae01980250006) (w 0xadc63a80338cd6 0x1ffa032c02b000e 0x73c174406781ca 0xffc4d185c880d3)) (q (w 0xcc42588bd10fe 0xc012819b00ca 0xac0f0802b0022 0x1ee4287804a8067) (w 0x4415b810b082e 0x280c3d187511142 0x18440cf8003060e 0x12e0cd80250aee))) (q (q (w 0x16ac3fc875b0fe9 0x143c1ff8b8701ca 0x15dc003804b00ce 0x9463486110022) (w 0xcc317819f060e 0x784015819b0006 0x12e16680338056 0x9400180e50431)) (q (w 0x194072881080cb 0xc012802b000e 0x12e01581e10096 0x2e0c1ff80070ffd) (w 0xac008830701ca 0x66c30680330a22 0x94001804b0c5e 0xb44008c02b03c2)))) (q (q (q (w 0xa1c05e80f48057 0x20cc43f8629005e 0x67c20a86090972 0x10ac1b8853e805f) (w 0x1c842da89df0456 0x1e4c14087250f56 0x10e4490847f0f16 0x8443098609090e)) (q (w 0xc0cf84150b9a 0x66c00880250aee 0xbe137802e8067 0x23ac025c2d900ad) (w 0x15dc019802f10e6 0x173410886130336 0xac01280030022 0x21b400f804a805f))) (q (q (w 0xac01788bd1072 0xb5c008402f8022 0x35443f402f805e 0x7c06a884a8067) (w 0x44019807f0097 0x4416b802f0056 0x1a3437e8674805f 0x16845868bcf169e)) (q (w 0xdb401582d907fe 0x8a459e822b04aa 0x26843a287211752 0x1e343ca87930f56) (w 0x8f41ff847f0f16 0x84430485770886 0x44309819f0b9a 0x15e0cd80250006)))))) (q (q (q (q (q (w 0x12c02b802b0065 0x4402b807f00ae 0xbe017801105ae 0x4400189550335) (w 0x11bc0824033805e 0x940ae841f0616 0x82401780110336 0x9400886130336)) (q (w 0x15e001802f0c5e 0x6341fa8a9b1a3d 0x724138820114ba 0x14843a8800909ea) (w 0x32c52781310f46 0x16420f874f0616 0x8440cd86090aee 0x18bc01280110b9a))) (q (q (w 0x9f40bf8003005e 0x2f4046405780ae 0x180c50d8c710962 0x11cc18384cd155a) (w 0x53402b819f12aa 0x844309819b0aee 0x18bc01280110b9a 0x71a02bc003005e)) (q (w 0x293c16f879d0386 0x9400886270336 0xc1c001802f0c5e 0x440f38033005e) (w 0xce02b801115ba 0xcc21e802b10e5 0x44220801f0022 0x66c1048033072a)))) (q (q (q (w 0x18bc01280110c26 0x20fa012c003005e 0x66c012830700ee 0xcc001802f0022) (w 0x22ea008c01105ae 0xf8c15f4025981e 0xbe0e484fc8057 0x1e2a019c35d1225)) (q (w 0x1740114057844e 0x4da011c011024a 0x110450d405d877e 0xb640b887fb05fa) (w 0x66c317801105be 0xc30986270146 0x1de0f0802680cb 0x1dc03ec1e105bd))) (q (q (w 0x1e41e1406580ca 0x236032807e8117 0x23403b80d518e9 0x3541c6406580ca) (w 0x286c21e8498811b 0xf2418482d1029a 0x234001862f003e 0x28c032819b0046)) (q (w 0x150c0c084de8153 0x440bf801f05f2 0x130c06186a081eb 0x4240ca880101fa) (w 0x2d2c24b8469020e 0x3d444a832506c2 0x1e8c37587ab0ea2 0x18bc1848ce50f3a))))) (q (q (q (q (w 0x22ec48982a10c1a 0x92c45387e90586 0x8c1e480d50152 0xe9c001819b003e) (w 0x28c2e6806503c2 0x440b882de80cb 0x16c439b40a983c2 0x9ac0a083bb03ea)) (q (w 0x1e9437587ab0e42 0xbf415186c10f3a 0x1f416c87b90ff6 0x143403f85730152) (w 0x28c001819b0c26 0x244a03ec01100ca 0x9c117407f81aa 0x1940f0807d101e))) (q (q (w 0xc7466c83fc80fb 0xb443ce8571127a 0xa2c2e68309149e 0x18bc0cd801f0022) (w 0x107c0f0808d0006 0x13f40dd82ac811b 0x1fc5d08309005e 0x5fc20f874f011a)) (q (w 0x78400880030336 0x28c032807d00b2 0x20ca02ccadd005f 0x1fd402c8077059e) (w 0x15b41374059805e 0x8c090878d155a 0x212c31785cd1072 0x1c424800301aa)))) (q (q (q (w 0x28c0cd802f00b2 0x7c408381948047 0x2f424b89f900e2 0xa440be8321016a) (w 0xb1426380b30112 0x1d1c0e985bf006a 0x16ac2d885af02ee 0x1c840a0826b03ea)) (q (w 0x1e9437587ab0dc2 0xa8c360879d0f52 0x2ab429c883505fa 0x18343df88370046) (w 0x4406a884b0ae6 0xc309817f04fa 0x16400388490a1a 0x8e051819b005e))) (q (q (w 0x8c0ee81e10591 0xd60f0806e805f 0x8a02cc14f1329 0x2442fc406585ae) (w 0x16fc33f8b4b0282 0x14e406180bf112a 0xf3437587ab01fe 0x1e743d18603096e)) (q (w 0x314c2b98ce5080e 0x1fa445389f50336 0x4418480e9000e 0x3f203bc0030c5e) (w 0x1dc037407d8afe 0x5fc011806500fe 0xeaa011c02f000e 0x44c092814b078a))))))) (q (q (q (q (q (q (w 0x44017817f0046 0xc9c2dc88cc8047 0xa2c18e402f8c26 0x1de06a81b480cb) (w 0x2360ea85310745 0x16609b807500b1 0x204203ac2d10b41 0x1c3fc409182f6)) (q (w 0x2ce16680a990fa 0x2d63f480070f71 0x1662059c2d70165 0x325c2aa40f58a52) (w 0x225417e86c117fe 0x34406c87d309be 0x35c07a81bb0056 0x1ed437889410e5a))) (q (q (w 0x10dc0e287b70f5e 0x18bc0cd860d090e 0x22ec15080230006 0x150c190828b000e) (w 0x440a5812502ea 0x4ac424834111d2 0x2440118003000e 0xffc28781868057)) (q (w 0x15cc35487ff100a 0x7bc3fa852502aa 0x2a4317802b101e 0xf24011819b0122) (w 0xd02015c0030166 0xb4401d80b38b9a 0xc00881250046 0xae015862701af)))) (q (q (q (w 0xd2400881250b15 0x452015c02b01eb 0xa4c1b18803067a 0xb6c00380f78682) (w 0x8c00181750296 0x17207ec011024a 0x10c21b8bd508c6 0x18bc3068011090e)) (q (w 0xffc0cd85730006 0xe3c16240438046 0x10c0b5817906b6 0x440f78125100a) (w 0x10e40781550ffe 0x10c05e87990e45 0x7bc2b98011033a 0x17243fa40438336))) (q (q (w 0x3212021c80f0086 0xd041f881fd0036 0x189c16b87f50516 0xc07e88110086) (w 0x3d401580110046 0x854224812e8037 0x5d409284df00e2 0x186c093402b8296)) (q (w 0xa84001862f0c1a 0x315a021c2fd0336 0x40c53482e515e2 0x10c2318133073e) (w 0xc84015889505fa 0x4ac42485430682 0x2a431782a1059a 0x49401180030122))))) (q (q (q (q (w 0x52c00381750022 0xae00380d70036 0x2014021c4870509 0x66c30681ef0542) (w 0x17601180030c5e 0x53c12281ab0f09 0xa2c0928317043e 0x1fe455b805c81af)) (q (w 0x3d400d802b1022 0x1c0a580f68057 0x8c00181750a72 0x1760158011024a) (w 0x1d343d58b891009 0x8c317819b1412 0x3de00181ef0b62 0x7bc07b8cc10fe9))) (q (q (w 0x3de0118003101e 0x1c8c06b80b70115 0x18a2045c1250ff6 0xd0404584b100ae) (w 0x189c16b84fb0fea 0x174408860d01ee 0x66c25980110046 0xac001801b0c36)) (q (w 0x334124401b81ea 0x150426f808f042e 0xae092816b02f2 0x39a02bc2d50035) (w 0x87c1248071025a 0x49402c83e1062e 0x85401540598526 0xae01f80c700b2)))) (q (q (q (w 0xea01fc2cf0035 0x494011803f01ca 0xfe008801b0006 0xa02cc2d90035) (w 0xc5202ec0230fb2 0x55433884f700d2 0xc07280ee80d3 0x16401f8023004e)) (q (w 0x21aa00dc0570036 0x15e00d803f85a2 0x15c00f82d90ff9 0xb5c41b40578036) (w 0x15e00d805700b3 0xd9c454862f07b1 0x1ff4001802306d2 0xa840cd861101d2))) (q (q (w 0x11144ab408b90d6 0x8c03481551136 0x1ff41b4836506ce 0x23e0cd8611000e) (w 0x13e4524893f1751 0x22a40458573011e 0x78c00386110cd6 0x6c1b38057114e)) (q (w 0x79a00dc0030336 0x9ec27d8211128a 0x18bc237830904c6 0xc309801b0336) (w 0x189c16480230962 0x15e55b82d901f2 0x21b2047c57100c9 0x1f1400d808f0346)))))) (q (q (q (q (q (w 0x6ec2b883fc816f 0x23c0a640c795f2 0xc24131827b09f6 0x440cd862f08de) (w 0x12c400186130036 0x23e1688aad0046 0x1d143c587ab016d 0x18a43c987210f2a)) (q (w 0x8c008866d0422 0xc309819b0c12 0x18a43c5893d018e 0x21fc336821109ba) (w 0x2ab4168828b011e 0x182431380110962 0x8c00186130336 0x97a047c2d700ae))) (q (q (w 0x2de0018023090e 0x10e40b240c78bd2 0x10e404f80b6819b 0x17412c8a9d04de) (w 0x1bac39287ab0e8a 0x4e413d879d0f4e 0xb5c00f861308de 0xbec001863b0046)) (q (w 0x4416d80bb0546 0x31a02ec19b0036 0x1eac3a287210be6 0x1e2c3ca87930e4a) (w 0x29449083270652 0x137441f8439090e 0x174425866d0422 0xb6c16b80bb0b42)))) (q (q (q (w 0x66c304801b0022 0x38c01180030c26 0x15c047801f056e 0x27e16b826e80bb) (w 0x1e344a081390709 0x6c04f84390c52 0x8c00186130c12 0x2960cd84fb003e)) (q (w 0x137421c84870911 0x2ec336883f0c76 0x174052800505ae 0x182400d8011003e) (w 0x15c01180030336 0xfe01f8057811e 0xb643fe801f00b1 0x201201fc057007e))) (q (q (w 0x5543ff8057993e 0xc011800701de 0x23a421b84d080b3 0xa0c5d082871176) (w 0x44145802305f2 0x23a202ec003007e 0x212402e80bb18ae 0xb341678059101e)) (q (w 0x1e743d387ab0e8a 0x8c317846f0272 0x66c001803f0036 0x17c3e9802080b3) (w 0x2e844d28bc7043e 0xa0c0d982cf101e 0x6c42489130516 0xfc00882f900b2))))) (q (q (q (q (w 0x19ac16788108043 0x8602c8021000e 0x4414383a500c9 0x4745e7405d807e) (w 0x1740128041086e 0x1ed4378874505ca 0x23a42438c570f6e 0x244c08882cf101e)) (q (w 0x16415080231092 0x2ec19282fb0c76 0xfc0cd801b0042 0x19ac04840218006) (w 0xfc02c8021059e 0x965d0818e8043 0xf6a010c2cd0041 0x8402cc0a901ca))) (q (q (w 0x8601f80030046 0x18bc23783090f01 0xf2400d80231226 0x8425986110006) (w 0x17601f82a10336 0xed426f855f0049 0xfc22980110562 0x2ec31d83d4804b)) (q (w 0x18441e4801b004a 0x2124150819b0966 0x8402e81110b62 0xfc167880f0006) (w 0x8c02e8111014e 0xb34010803f0006 0x4e42b98012804b 0xb3c04880b50c5e)))) (q (q (q (w 0x12cc01f801b0022 0x3bc27c80030046 0x94166866b0336 0xfc01180590042) (w 0xc2468140138006 0x323400d80230336 0x17240aa87f51072 0xfc013800701de)) (q (w 0x212c4eb80168043 0x5e07780230006 0x1c843a2803903e9 0xc412884a10f56) (w 0x15cc3ce87a50f4e 0xc2409c8caf055a 0x19ac00b862f08de 0x3bc01085b109f2))) (q (q (w 0x6c011819b004e 0xfc008800301d2 0x4c010c2d5002f 0x4040468888804b) (w 0xad405e84530d7a 0x8c09c87a90dc2 0x2ec17d86110546 0x5c0ce801b05b6)) (q (w 0xc60cd80110006 0x6f403e8087044d 0x3a448680311176 0x30c3ce863b0fd2) (w 0x1ea437082b5017e 0x184415180230272 0x203c16d80bb05f6 0x66c00b819d004a)))))))) (q (q (q (q (q (q (q (w 0x4400180130036 0x6c43574031807e 0x14442038573096e 0xad406180bf0062) (w 0x1b843908259153a 0x1ea43d286eb0f56 0x3a401181390f3a 0x1fa400b819d0c22)) (q (w 0x2ec15182fb0c76 0x6c012880f05b6 0x4400180130336 0x80c4444031807e) (w 0x17f4208817709de 0x2e2458f85ab0642 0x6c16d80bb0c76 0xc01188e90336))) (q (q (w 0x4401f8453134a 0x1b8404082b48073 0x114c35e80390f6e 0xbec00b819d0c22) (w 0x6c16d80bb0546 0xa01cc0110336 0x8c21b801b0132 0x8c0268b8880b3)) (q (w 0xfc47480030c76 0x1d145cb8c9e809b 0x16415a804d0f6a 0x121c01c88bb086e) (w 0x44433688e90a22 0xbec15180311226 0x9440782db0176 0x3a400d80230fd2)))) (q (q (q (w 0x5c0ce81dd0c22 0xfc00880030026 0x1d0402b40318336 0x2442b9846f001e) (w 0x8c01281ef0ffe 0x66c00b819d0036 0xc40348155000e 0x19ac001803f0026)) (q (w 0x3c4163400f8062 0x56425583f50762 0x3ca018c4530046 0x8fc19080310a72) (w 0x18444748ca7090e 0x32fc1b5879d0966 0x674237862f0612 0x4e43d387450336))) (q (q (w 0xb5440780230036 0xfc0088003002e 0x22ea018c013001e 0x1c943a28031018a) (w 0x4e465f879d0f4e 0x8c317846f0612 0x5c0ce80e90036 0x66c01f80030026)) (q (w 0x10c4744031801e 0x1405d863b0546 0x8c0cd86110036 0xc008803f0222) (w 0x14012880e800b 0x4c01f80311226 0xc246294005801e 0x6c0cd81ef0122))))) (q (q (q (q (w 0x6740128003007e 0x3c0cd8013002e 0x143358005000e 0x1ff4010808a8007) (w 0xc01f88a7000e 0xfc00188a70cd6 0x280a002c4bf0007 0x3aa007c57b0616)) (q (w 0x4cc1e28a47015e 0x9f40a581250226 0x1524001401182fe 0x323c0e4867c8027) (w 0x247c2938a170012 0xc0c08940178006 0x10340fc401b88c6 0x131a010c00307ba))) (q (q (w 0x9610e80238676 0xa018c53d0005 0x14dc001403986f2 0x10e26d8002807f) (w 0xa026c4d50005 0x167400140578706 0x1761ef800280b3 0xa02fc5350005)) (q (w 0x133c0014065835e 0x1f659a800280d3 0xa040c5c70005 0x2144001408798ba) (w 0x2364c580028117 0xa047c5530005 0x159c00140918b12 0x29659980028133)))) (q (q (q (w 0xa054cb390005 0x2b0400140af974e 0x2de6668002816b 0xa02dc05b0005) (w 0x1f8c00140bb977a 0x3162918002817f 0xa063c3970005 0x14cc00140d793b6)) (q (w 0x3c6278800281cf 0xa00ac0050029 0x169c00140f39422 0x3de4c6800281eb) (w 0xa07cca010005 0x1416040fd86ee 0x40e20d800281ff 0xa082c7670005))) (q (q (w 0x7cc001410b9532 0x4561db8002821b 0xa08ec1a90005 0x165c001406180c2) (w 0x16002839a8243 0xa093c9e10005 0x6fc001412d8aea 0x4c60d68002825f)) (q (w 0xa09bc43f0005 0x32400140938126 0x52648f80028193 0xa0a7c40f0005) (w 0x6dc0014097812e 0x5560c2800282a7 0xa0acc1ff0005 0x8741e14003827a)))))) (q (q (q (q (q (w 0x5964d785ec827b 0x25e09080971329 0x45c0b5c2dd0d2d 0x5be37383e882db) (w 0x5964d7816509b9 0x5c616f80171559 0x52c08980d70021 0x5c424401184fa)) (q (w 0x5e16f8171079a 0x4fe09f82d30ffd 0x5e602180690785 0x2201fc03f0015) (w 0x22c081406580ca 0x26604c800882f7 0x2404981d30049 0x74c08e813c804b))) (q (q (w 0xc6c3264093811e 0x1a45a3413d8692 0x24c004405d80ba 0xb22030c0610242) (w 0xf0a034c2df029e 0x157405d405980b2 0x1aa43168423006e 0x9201bc069018a)) (q (w 0x323c16b8747023a 0x8400f81030242 0x172012c017006e 0xdc00f802505ae) (w 0x15ec6144025802e 0x10f40b284dd0c52 0x40c647814d017e 0xb5c41f83070c26)))) (q (q (q (w 0x1e4202ec037003e 0x18bc25884870d32 0xdc00f82d7107e 0x18a421e814c80d3) (w 0x1d1c0a184f701e2 0x1a413e817f02ee 0x1e743d187ab12b6 0x20fc02e85651406)) (q (w 0x18bc012830705ae 0x32543098037003e 0x5c00f8385002e 0x841a04025806e) (w 0x323c011405d802e 0x3240e9811d043a 0x5dc2df89950112 0x8402e827d02fe))) (q (q (w 0x860128037002e 0x16ac2b28a791711 0x5646478423017e 0x8e31788e9018e) (w 0x114c07886bd0771 0xffc45d803900bb 0x8c4868b8307ea 0x9c0aa862f006e)) (q (w 0x2e408f8b0a8047 0x9dc24b87990d9a 0xa8c13f890d0af6 0xc841998183112a) (w 0x5fc0bb85fd132a 0xc1c0cb802304fa 0x9c307862f0042 0x943f488a71226))))) (q (q (q (q (w 0x8600b803701c6 0x2d1c0a883390031 0x5d4092813300f2 0x99c13184630296) (w 0xb5c25888350c6a 0x59401b82db01d2 0xb9c0a982a5029e 0x6417e85c08033)) (q (w 0x6601b82db029e 0x642fe81270241 0x6600b802105ce 0x64011c3851225) (w 0xbd200cc017029e 0xb8c4ea80dd063e 0x5da012c2e7006e 0x39c68587470276))) (q (q (w 0x10e4070814d08a6 0x10bc16b8835107e 0x1a60748037029e 0xfd41ff805d1175) (w 0x55431a80571706 0x9c48688950bfa 0xa9401b830700d2 0x640128c9505ce)) (q (w 0x53c0118021002e 0x66010810f002e 0x25a010c12d1559 0x8e00c802100c6) (w 0x18ec192804111d1 0x243445d8023112a 0x354231802110fa 0x40c336829d021a)))) (q (q (q (w 0x86030801900c6 0x162011c0910031 0x1e2a012c64d00fa 0xb5c314883f0162) (w 0x240c584350c16 0xb1416381d301a2 0x594309802506ae 0x5c40a780230cda)) (q (w 0x20fa012c0370032 0x182c16b814d04ae 0x10640408463085e 0x5c40a78019004a) (w 0x62011c023006e 0x8e0118025853a 0x15e2b18225098d 0x8e00c802301a9))) (q (q (w 0x17f432684130315 0x22c01b83330622 0x1660118019002e 0x5a202ec4370159) (w 0x17f40c582c701a2 0x17401b864d06ae 0x22c05f890d027a 0x5ec45d80e9191e)) (q (w 0x5c474802702aa 0x8c3f488a70032 0xc84685805680bb 0x260402080430b56) (w 0x174231841909de 0x121c02c88950c76 0xffc474843701d2 0x323c04580bf121a))))))) (q (q (q (q (q (q (w 0x5c0bd88bb0042 0x35401280230032 0x3144b940178032 0xdd200bc037002e) (w 0x4c404640198af6 0x19407b40218062 0x4bc0524023820a 0xc601182c8804b)) (q (w 0xd14094871f0681 0xde199830f0766 0x52c03c801302f1 0x1060ba81250072) (w 0x52c05280f30229 0x15e02f803908a6 0xf4202cc1491559 0x37402a86e503a2))) (q (q (w 0x55c07d81010012 0x5d402c84530296 0xd8c0a387e680bb 0xa940ba8333067e) (w 0x18607a838480bf 0xc202ec05d0061 0xf40f640418082 0xec417386c3007b)) (q (w 0x19141fa887d0f52 0x9dc2bd80cf059a 0x24340aa819704c2 0x15c0958163194e) (w 0xc1c07184530072 0x244c3078041002e 0x1092020c03100ba 0x20c08980c90696)))) (q (q (q (w 0x8c56e40578072 0x8e011884880bb 0x3f44868261021d 0x183c02b83070046) (w 0x5c020805d1226 0x52c08980d68047 0x8e02080230726 0x2bc08280510011)) (q (w 0x329c228805b0013 0x1c00b80230083 0x140400c40238046 0xb643c24019802e) (w 0x640058299010e 0x1d9448d80210616 0x414307802308de 0xb240ee80df002e))) (q (q (w 0x8602c80198066 0x1d141d783f50751 0x4e41ac87a709ee 0xce184843908de) (w 0x14600b8501088d 0x2d0406e81d9173d 0x98c31a883513aa 0x114c01982e700a2)) (q (w 0x10e465387650072 0x8400f8309107e 0xb5c00b80230032 0xce0a488488043) (w 0x17ac0544051879a 0x1eac59f890d014a 0x18bc50e84870f3a 0x5c184860f08de))))) (q (q (q (q (w 0xb9c17c87c880af 0x4744ca405b802e 0x49c01c80430006 0x1b0c01e83b08007) (w 0x9dc1c887a907ea 0x2434001819716ae 0x14402b82e7004a 0x11bc01c845302aa)) (q (w 0x8447480330612 0x5c65380190046 0x244c03080188043 0x5a00cc0170042) (w 0x6400380190082 0x6404180088033 0x2600b8ca70592 0x1d1a010c0fd085d))) (q (q (w 0x5c07a80c905ae 0x45c0a2816a804b 0x1eac1b18b3f1626 0x1e74138827904e6) (w 0x9840078b910f7e 0x200c012830b0af6 0x5fc011804f00aa 0x14042d8862f0032)) (q (w 0x16415b80f50042 0x15ec5c3400f802e 0x32c1fa80250616 0x329c007824f0762) (w 0x641c980230072 0x8428085b10c5e 0x984001400f802e 0x3d407e8849121a)))) (q (q (q (w 0x8c0078309002e 0x43a001c60f0012 0x22001c0030032 0x5c001891300c2) (w 0xb0a001c01903c2 0x2640782cf05aa 0x1092007c0d50005 0xc200cc14b0692)) (q (w 0xc44069402380b2 0x20d2012c017003e 0x5c00f826f019a 0xc305802505ae) (w 0xa7401080310046 0x3d44ff40218006 0x8443e80170062 0x22c09080988047))) (q (q (w 0x42434f40338072 0xca4193867508ce 0x177c2b584050136 0xcc13b81e50bb6) (w 0x1ecc37886cf0e42 0x18ec5c487b70f6a 0x23a444a84870546 0xe42298019004a)) (q (w 0x229c3f480310006 0x16c401180270a0a 0x5c01080fd121a 0x3e0078003053a) (w 0xe007866b0005 0x3e2bd8307170d 0x1bfc20083890009 0x2dfc30c867510e6)))))) (q (q (q (q (q (w 0x11942358141005e 0x1bac3d589410e26 0x1e2c3c6879506b2 0x21a463985d705ee) (w 0x21ac3e2803b0b4a 0x53425882d10a0e 0x16f430d8003036a 0x42c07c4005802e)) (q (w 0x3254005803f000a 0x175a002c0b305be 0x1e8c0a6895b0a0e 0x5c30d80030272) (w 0xaec22b4019836a 0x1c9421b8389047e 0x23a400b81390f3a 0x21f400188bb1226))) (q (q (w 0x1416f8c950032 0x1467a8aad000b 0x2e336800a800b 0x173400182d11941) (w 0x2c05380170016 0x2ab4005c0170006 0x140058cf5000a 0x79c03982ca800b)) (q (w 0x7c0ee80270c16 0x2e00b8003000a 0xb2200cc11d0099 0x4c12640218016) (w 0xc4c1b1880300e2 0x5d409283410526 0xd6416b8c988027 0x5c284846f0612)))) (q (q (q (w 0x22f403988ea8047 0xc64a80130046 0x1bc451b4013802e 0x71403887b70492) (w 0x225419088030546 0x494015826906c6 0xa4c31788e902ea 0x56c08d40238626)) (q (w 0xfbc5dd8bf302c2 0x16dc011846f0612 0xe2424388970b72 0x24344748cb31976) (w 0x1fa445389131176 0xc64a861b0026 0xc0a64013802e 0x96187805e8047))) (q (q (w 0x5c015c073013d 0x168c00b402f8046 0x19d42658a9c8063 0x186c018870b008a) (w 0x16dc2dc84870712 0x2f52018c017112e 0xce2c2846b07ee 0xc1c1c48bf30061)) (q (w 0x18bc24380330c36 0x56c1974031802e 0x2254012823f07de 0xcc33986f30062) (w 0x225c5f985b90b6e 0x32cc65d8389090e 0x2434474862f060e 0x229c48988bb0586))))) (q (q (q (q (w 0x3254009802f0fd2 0xadc30d80030042 0x4e00b800b000a 0x5c00182d70039) (w 0x2c0018013014e 0xc0f3400b802e 0x182c01580228027 0x30d4088401d802e)) (q (w 0x8400e88bb11d2 0x5c00580050006 0x140608433000b 0x7ec27582428017) (w 0x150c180805300e2 0xa2c0988175024a 0x9c41cc401d802e 0x124460f8bd88043))) (q (q (w 0x17fc0ad873b0cea 0x99425784a70ce6 0x1ef45f28bff04c6 0x14041d0830908de) (w 0x25043c5893d07fe 0x1c4c40587450f1a 0x185430583730f2a 0x972012c0170886)) (q (w 0x15ec07088690042 0x5d400e81b505a2 0x8c2218075004a 0x38c30a800303ba) (w 0x1416f8aad002e 0x86002829d0016 0x4e010801f0025 0xa2c09281cb06c5)))) (q (q (q (w 0x3843fd402585ce 0x4c01282d91022 0x4fc0028615006e 0x2c0018021003e) (w 0x29c46194013802e 0x4c1d08b57013a 0x4fc56a878d1282 0x2c0028003003e)) (q (w 0x4e00b860b0042 0x494023402595ba 0x116c00b402b82ea 0xb5c0708834805f) (w 0x110c015802f070a 0x5c17386150046 0xe1453885c08063 0x18541b9878d1282))) (q (q (w 0x5cc0144033802e 0x1e344a0803300b6 0x8c22183730f16 0x182c00980250062) (w 0x840058615000a 0x4e002829d002e 0x22010c2d5004d 0x5d405540098026)) (q (w 0xbe417680948047 0x9c00e402585d6 0xb9c015401d9092 0x10c200ec01d079a) (w 0x19d45f8838901b2 0x3b4232846b11d2 0x5c07188a70fd2 0x16cc2d68279094a))))))))) (q (q (q (q (q (q (w 0x3c52e87250e8a 0xabc31a879d0f4e 0x21241618023112a 0x22ec1ff850301d2) (w 0x15ec1838c950006 0x8e00b8913003a 0xf345c1802f1a09 0x74183802303ba)) (q (w 0xc45d83ff0a06 0x7600b8913192a 0x15e434982550c41 0x337400680ff005a) (w 0xe2457a852d0906 0x129c132815b11d2 0x140c07487e9095e 0x5c23780e307fe))) (q (q (w 0x1c3c3908745094a 0x1e8c3d287a7127a 0x2254538800d8f3a 0x325400188bb004a) (w 0x7c2011c01d1226 0xb9408381191926 0x2142fc86f70662 0x2fa4257826502b6)) (q (w 0x1bac37087210e8a 0x1e743d487a50f4e 0x22541518a710c6a 0xf341668cbb00b6) (w 0x229c3f4802303ba 0x325400188bb07fe 0x244c00e846f0612 0x33c0064023802e)))) (q (q (q (w 0x74237802316ae 0xffc28180051226 0x2c00180131176 0x1414e80170012) (w 0x3ac3d58480800b 0x3c50183f50f3a 0x16c4317857b060e 0x5b41b14009802e)) (q (w 0x2cfc0898321028a 0xb443d585a1119a 0x2843ce827104e6 0x3c116800914f6) (w 0x18f4317857b060e 0x14042d8860b0c2a 0x2e00b817f01c6 0x9fa006c29f0595))) (q (q (w 0x79a009c4dd000a 0x5c00184410842 0x4e006801305be 0x2eb41f9800101b5) (w 0x54168886d0712 0x186437f86950d56 0xbe45f283c119e2 0x150c65882f7024a)) (q (w 0x24f437089410e26 0x1e54190848d091e 0x12243c587970f1a 0x18540018ad5196a) (w 0x18bc28085b101c6 0x572000c017003e 0x60018001087a 0x139c15e84211065))))) (q (q (q (q (w 0x1e2c49e8bad002b 0x10f41c48ad5196a 0xc31780011072 0x5c28085b10c2a) (w 0x402580768003 0x60bf860b0146 0x28c000827d0015 0x6002800d0026)) (q (w 0x2eb45e682bd09cd 0x16c445e887f0712 0x1e2c06a8017127a 0x140430a800315aa) (w 0x2e00b860b003e 0x7c005843d0269 0x2f32005c0a30006 0x1e2c49e8bad002a))) (q (q (w 0x182c21e838915aa 0x1404000800b1072 0x3400980a30b62 0x5c30a80050006) (w 0x6002810f05ae 0xb7c0008021101d 0x5c18382608017 0x140c0048010801b)) (q (w 0x9f408980350b9a 0x244c0bf80031176 0x4600b80d5192a 0x4e002800100dd) (w 0x1ac3db816f03f5 0xc8426f8b1300a6 0xa2c0bf82f90a86 0x1aa00ac0170262)))) (q (q (q (w 0x1b403d81c1185a 0x2dc1238183011e 0xf041038565016a 0xd845f28a030036) (w 0x1ebc37386f11282 0x2254192844b0f6e 0x16c4453827d002a 0xa2c06a89130c5e)) (q (w 0x3a400b88490262 0x244c1848c950542 0x4443e83cd01aa 0x12ec0618c1a802b) (w 0x2d2422f86a70246 0x118c1bd8bc70a9e 0xa84453827d0012 0x1ea434787a3060a))) (q (q (w 0xcb407485b10ca6 0x1e743d58b130656 0x5c3f4862f045a 0x9cc589832d02ce) (w 0x2e4420183f90f56 0x8b42bd800f0f3a 0x38c3f4862f0c1e 0x5c18285030b62)) (q (w 0x44009801500fe 0x22ec005817f10fa 0x2600280010006 0x4dc02480191329) (w 0x3e001839d024e 0x86c5c881df0f31 0x2f45d080190aca 0x444748389001e)))))) (q (q (q (w 0x244c64a889505fa 0x3a445d80d502be 0xe042d880270f96 0x5c001801f0b9a) (w 0x244c64a800c801f 0x9c009800f01aa 0x4002800b0012 0x19a000c005021e)) (q (w 0x39440240038006 0x3ba001c003186a 0x4338880d05aa 0x2001c0170006) (w 0x4003800303c2 0x10536 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2433226 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3949,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1020 u92 92),Z2029,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z306 7),Z4049,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u96 Z1210 96),Z2382,Z3324⟩,⟨⟨(R Z598 u92 92),Z4156,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1509,Z2652,Z3641⟩,⟨(R u96 Z804 96),(R u106 Z1756 106),Z2771,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3972 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1064,(R u106 Z2156 106),(R u57 Z3013 57)⟩,⟨⟨(R u7 Z344 7),Z4091,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 (R u26 Z1239 26) 57),Z2440,Z3386⟩,⟨Z665,Z1553,Z2674,Z3675⟩,⟨Z883,Z1843,Z2798,Z3875⟩⟩,⟨⟨⟨Z158,Z3992,Z158,Z158⟩,Z1122,Z2233,(R Z3180 u64 64)⟩,⟨⟨(R u26 Z452 26),(R Z4116 u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,Z1384,Z2562,Z3509⟩,⟨(R u7 Z720 7),(R u96 Z1588 96),Z2691,Z3759⟩,⟨Z935,(R u101 Z1896 101),Z2837,Z3900⟩⟩,⟨⟨⟨Z191,Z4013,Z191,Z191⟩,(R u71 Z1163 71),(R Z2299 u41 41),(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R (R Z545 u73 73) u107 107),(R Z4140 u107 107),(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1461,Z2615,Z3570⟩,⟨Z773,(R u128 (R u96 Z1652 96) 128),(R u101 Z2742 101),Z3791⟩,⟨(R u28 Z975 28),(R u101 Z1941 101),(R Z2885 u64 64),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z2055,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z321 71),Z4055,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 Z1217 96),Z2389,Z3331⟩,⟨⟨Z609,Z4160,Z609,Z609⟩,(R u26 Z1519 26),Z2656,Z3651⟩,⟨(R u65 Z849 65),Z1773,Z2780,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3976,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1073 u69 69),Z2187,(R Z3073 u64 64)⟩,⟨⟨(R u71 Z363 71),Z4099,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1248 57),(R Z2458 u64 64),Z3412⟩,⟨Z679,Z1569,Z2678,Z3719⟩,⟨Z897,Z1856,Z2804,Z3879⟩⟩,⟨⟨⟨Z178,Z3996,Z178,Z178⟩,Z1126,Z2243,(R Z3184 u64 64)⟩,⟨⟨(R u106 Z479 106),Z4120,(R u106 Z479 106),(R u106 Z479 106)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2566,Z3528⟩,⟨(R u71 Z736 71),Z1592,Z2696,Z3764⟩,⟨Z947,(R u37 Z1907 37),Z2855,Z3907⟩⟩,⟨⟨⟨Z267,Z4034,Z267,Z267⟩,(R u71 Z1172 71),Z2339,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u28 Z558 28),(R Z4144 u107 107),(R u28 Z558 28),(R u28 Z558 28)⟩,Z1472,Z2620,Z3582⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),Z2755,Z3820⟩,⟨(R u28 Z987 28),(R u37 (R u7 Z1973 7) 37),(R u128 Z2896 128),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3958,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1046 u5 5),Z2061,(R u57 (R u26 Z2955 26) 57)⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,(R u96 Z1222 96),Z2404,Z3341⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,(R u96 Z1530 96),Z2660,Z3656⟩,⟨Z868,(R (R Z1813 u97 97) u107 107),Z2788,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1077,Z2195,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z368 71),(R Z4106 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 (R u26 Z1300 26) 28),Z2483,Z3447⟩,⟨Z700,(R Z1578 u32 32),Z2682,Z3733⟩,⟨Z909,Z1866,Z2811,Z3883⟩⟩,⟨⟨⟨Z183,Z4001,Z183,Z183⟩,(R u7 Z1135 7),(R u106 Z2263 106),Z3231⟩,⟨⟨Z493,Z4124,Z493,Z493⟩,(R u28 (R u26 Z1398 26) 28),Z2586,Z3545⟩,⟨(R u71 Z746 71),Z1598,(R u37 Z2703 37),Z3778⟩,⟨Z954,(R u101 Z1932 101),Z2863,Z3918⟩⟩,⟨⟨⟨Z287,Z4040,Z287,Z287⟩,Z1182,Z2349,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨Z577,Z4148,Z577,Z577⟩,(R Z1497 u125 125),(R (R Z2644 u113 113) u123 123),Z3596⟩,⟨(R u96 Z794 96),(R Z1734 u42 42),Z2762,Z3825⟩,⟨Z999,(R u101 (R u71 Z1999 71) 101),Z2908,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1053,(R u106 (R u105 Z2148 105) 106),(R u57 Z3003 57)⟩,⟨⟨(R u7 Z339 7),Z4064,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u96 Z1226 96),(R (R Z2434 u107 107) u109 109),Z3372⟩,⟨Z653,(R u96 Z1541 96),Z2664,Z3665⟩,⟨Z877,Z1831,Z2794,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3987,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1106,Z2229,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z392 1),Z4110,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u28 Z1346 28),(R u57 Z2499 57),Z3472⟩,⟨(R u7 Z710 7),(R u96 Z1583 96),Z2687,Z3746⟩,⟨(R Z916 u90 90),Z1870,Z2824,Z3895⟩⟩,⟨⟨⟨Z187,(R Z4009 u107 107),Z187,Z187⟩,(R u7 Z1145 7),Z2269,(R Z3235 u64 64)⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,(R u28 (R u26 Z1410 26) 28),(R (R Z2591 u113 113) u122 122),Z3564⟩,⟨Z758,(R u128 (R u96 Z1641 96) 128),(R u37 Z2716 37),Z3784⟩,⟨Z966,(R u101 Z1937 101),(R Z2880 u64 64),(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z293,Z4045,Z293,Z293⟩,Z1198,(R u106 Z2372 106),Z3317⟩,⟨⟨Z594,Z4152,Z594,Z594⟩,(R u26 Z1505 26),Z2648,Z3613⟩,⟨(R u96 Z798 96),(R u106 Z1752 106),Z2767,Z3829⟩,⟨Z1009,Z2023,(R u57 Z2919 57),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3950,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1021 u92 92),Z2030,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z316 7),Z4051,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1212,Z2383,Z3325⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,Z1510,Z2653,Z3644⟩,⟨Z811,(R u106 Z1758 106),Z2772,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3973,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1067,(R u106 Z2161 106),(R u57 Z3014 57)⟩,⟨⟨Z360,Z4093,Z360,Z360⟩,(R u57 (R u26 Z1242 26) 57),Z2444,Z3388⟩,⟨Z675,Z1565,Z2675,Z3691⟩,⟨(R u26 Z884 26),Z1844,Z2799,Z3876⟩⟩,⟨⟨⟨Z159,Z3993,Z159,Z159⟩,Z1123,Z2240,(R Z3181 u64 64)⟩,⟨⟨(R u26 Z457 26),(R Z4117 u107 107),(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R Z1388 u89 89) u92 92),Z2563,Z3515⟩,⟨(R u7 Z722 7),(R u96 Z1589 96),Z2692,Z3760⟩,⟨Z938,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2839,Z3902⟩⟩,⟨⟨⟨Z247,Z4014,Z247,Z247⟩,(R u71 Z1167 71),Z2329,(R u128 Z3296 128)⟩,⟨⟨Z546,(R Z4141 u107 107),Z546,Z546⟩,Z1469,Z2616,Z3572⟩,⟨Z776,(R u96 (R Z1653 u92 92) 96),(R (R Z2748 u113 113) u125 125),Z3792⟩,⟨Z982,Z1958,(R u128 Z2887 128),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3955,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1028,Z2056,(R u57 (R u26 Z2950 26) 57)⟩,⟨⟨(R u71 Z330 71),(R Z4057 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 Z1219 96),Z2392,Z3333⟩,⟨⟨Z611,Z4161,Z611,Z611⟩,Z1520,Z2657,Z3652⟩,⟨(R (R Z859 u89 89) u113 113),Z1787,Z2783,Z3858⟩⟩,⟨⟨⟨Z87,Z3977,Z87,Z87⟩,(R Z1074 u69 69),(R Z2191 u41 41),(R u128 Z3095 128)⟩,⟨⟨(R u71 Z365 71),Z4101,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1253 57),(R Z2459 u64 64),Z3425⟩,⟨Z680,Z1571,Z2679,Z3721⟩,⟨Z902,Z1857,Z2806,Z3880⟩⟩,⟨⟨⟨Z179,Z3997,Z179,Z179⟩,Z1127,(R u106 Z2260 106),(R u128 Z3199 128)⟩,⟨⟨(R u106 Z481 106),Z4121,(R u106 Z481 106),(R u106 Z481 106)⟩,(R (R Z1392 u92 92) u123 123),Z2567,Z3530⟩,⟨(R u71 Z739 71),Z1594,Z2698,Z3769⟩,⟨Z948,(R u37 Z1912 37),Z2856,Z3908⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4036,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1174 71),Z2343,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u28 Z563 28),(R Z4145 u107 107),(R u28 Z563 28),(R u28 Z563 28)⟩,Z1487,(R (R Z2641 u113 113) u123 123),Z3589⟩,⟨(R u96 Z787 96),Z1712,Z2757,Z3821⟩,⟨(R u28 Z988 28),(R u37 (R u7 Z1974 7) 37),(R u128 Z2899 128),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1049 u5 5),(R u106 (R u105 Z2144 105) 106),(R u57 Z3000 57)⟩,⟨⟨(R u7 Z336 7),Z4061,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u96 Z1223 96),Z2408,Z3351⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4165,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,Z1534,Z2661,Z3658⟩,⟨Z871,(R (R Z1817 u97 97) u107 107),Z2790,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3982,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1098,(R Z2196 u41 41),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z370 71),Z4107,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 (R u26 Z1302 26) 28),(R u57 Z2490 57),Z3449⟩,⟨Z701,(R u96 Z1580 96),Z2683,Z3735⟩,⟨(R Z911 u90 90),Z1867,Z2813,Z3884⟩⟩,⟨⟨⟨Z184,Z4005,Z184,Z184⟩,(R u7 Z1137 7),(R u106 Z2264 106),(R Z3232 u64 64)⟩,⟨⟨Z500,Z4125,Z500,Z500⟩,(R u28 Z1402 28),(R (R Z2588 u113 113) u122 122),Z3546⟩,⟨(R u71 Z748 71),Z1605,(R u37 Z2706 37),Z3780⟩,⟨Z958,(R u101 Z1933 101),Z2865,Z3919⟩⟩,⟨⟨⟨Z288,(R Z4042 u107 107),Z288,Z288⟩,Z1186,(R Z2351 u42 42),(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z579,Z4149,Z579,Z579⟩,(R (R Z1498 u89 89) u125 125),(R Z2645 u123 123),Z3608⟩,⟨Z795,(R Z1737 u42 42),Z2764,Z3826⟩,⟨Z1000,(R u101 (R u71 Z2000 71) 101),(R u57 Z2914 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3964,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1054,(R u106 (R u105 Z2150 105) 106),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z340 7),Z4079,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1227,Z2435,Z3382⟩,⟨Z655,(R u96 Z1542 96),Z2665,Z3666⟩,⟨(R u26 Z878 26),Z1839,Z2795,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3988,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1111,Z2230,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z398 1),Z4111,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1347 28),(R u57 Z2503 57),Z3498⟩,⟨(R u7 Z713 7),(R u96 Z1584 96),Z2688,Z3752⟩,⟨Z917,(R u37 (R Z1888 u5 5) 37),Z2829,Z3896⟩⟩,⟨⟨⟨Z188,Z4010,Z188,Z188⟩,(R u7 Z1149 7),(R Z2274 u107 107),(R Z3236 u64 64)⟩,⟨⟨Z514,Z4129,Z514,Z514⟩,(R (R u28 Z1419 28) u32 32),(R (R Z2592 u113 113) u122 122),Z3566⟩,⟨Z762,(R u128 (R u96 Z1642 96) 128),Z2722,Z3786⟩,⟨Z969,(R u101 Z1938 101),(R Z2881 u64 64),Z3925⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4046,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1201,(R u106 Z2373 106),Z3319⟩,⟨⟨(R Z595 u92 92),Z4153,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u26 Z1506 26),Z2649,Z3620⟩,⟨(R u96 Z801 96),(R u106 Z1753 106),Z2768,Z3830⟩,⟨(R Z1017 u92 92),Z2025,(R u57 Z2920 57),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3952 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1022 u92 92),Z2031,(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4053,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u96 Z1213 96),Z2385,Z3327⟩,⟨⟨Z602,Z4158,Z602,Z602⟩,(R u26 Z1517 26),Z2654,Z3645⟩,⟨(R u65 Z840 65),(R Z1761 u97 97),Z2773,Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3974,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1070 u69 69),(R (R u106 Z2169 106) u122 122),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z361 71),Z4095,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2450,Z3390⟩,⟨Z677,Z1566,Z2676,Z3716⟩,⟨Z891,Z1850,Z2802,Z3877⟩⟩,⟨⟨⟨Z160,Z3994,Z160,Z160⟩,Z1124,Z2241,(R Z3182 u64 64)⟩,⟨⟨(R Z462 u42 42),Z4118,(R Z462 u42 42),(R Z462 u42 42)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2564,Z3524⟩,⟨(R u7 Z725 7),Z1590,Z2693,Z3762⟩,⟨Z944,Z1905,Z2843,Z3905⟩⟩,⟨⟨⟨Z261,Z4015,Z261,Z261⟩,(R u71 Z1169 71),Z2332,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u28 Z552 28),(R Z4142 u107 107),(R u28 Z552 28),(R u28 Z552 28)⟩,Z1470,Z2618,Z3578⟩,⟨(R Z779 u32 32),(R u37 (R u1 Z1666 1) 37),Z2753,Z3801⟩,⟨(R u28 Z984 28),(R u37 (R u7 Z1962 7) 37),(R u128 Z2890 128),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,Z2058,(R u57 Z2951 57)⟩,⟨⟨(R u71 Z332 71),Z4058,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1220,Z2394,Z3335⟩,⟨⟨(R Z621 u5 5),Z4162,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 Z1528 96),Z2658,Z3653⟩,⟨Z864,Z1788,Z2784,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3978,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1075 u69 69),(R Z2193 u41 41),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z366 71),Z4103,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 (R u26 Z1289 26) 28),(R Z2460 u64 64),Z3430⟩,⟨Z687,Z1572,Z2680,Z3722⟩,⟨Z903,Z1860,Z2807,Z3881⟩⟩,⟨⟨⟨Z181,Z3998,Z181,Z181⟩,Z1128,(R u106 Z2261 106),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u106 Z484 106),Z4122,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u28 (R u26 Z1396 26) 28),Z2580,Z3531⟩,⟨(R u71 Z742 71),Z1595,Z2699,Z3775⟩,⟨Z950,(R u37 Z1913 37),Z2859,Z3915⟩⟩,⟨⟨⟨Z284,Z4038,Z284,Z284⟩,(R u71 Z1175 71),Z2344,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z573,(R Z4146 u107 107),Z573,Z573⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),Z3591⟩,⟨(R u96 Z790 96),Z1724,Z2758,Z3823⟩,⟨Z993,(R u101 (R u71 Z1988 71) 101),(R u128 Z2900 128),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1050,(R u106 (R u105 Z2145 105) 106),(R u57 Z3001 57)⟩,⟨⟨(R u7 Z337 7),Z4062,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1224,(R (R Z2429 u107 107) u109 109),Z3353⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4166,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,Z1535,Z2662,Z3661⟩,⟨(R u26 Z873 26),Z1818,Z2791,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3983,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1102,Z2223,(R u57 Z3112 57)⟩,⟨⟨Z386,Z4108,Z386,Z386⟩,(R u26 Z1313 26),(R u57 Z2493 57),Z3458⟩,⟨Z702,(R u96 Z1581 96),Z2685,Z3739⟩,⟨(R Z912 u90 90),Z1868,Z2815,Z3885⟩⟩,⟨⟨⟨Z185,Z4006,Z185,Z185⟩,(R u7 Z1139 7),(R u106 Z2265 106),(R Z3233 u64 64)⟩,⟨⟨Z503,Z4126,Z503,Z503⟩,(R u28 (R u26 Z1408 26) 28),(R (R Z2589 u113 113) u122 122),Z3551⟩,⟨(R u71 Z749 71),(R u96 Z1635 96),(R u37 Z2710 37),Z3782⟩,⟨Z961,(R u101 Z1934 101),Z2869,Z3920⟩⟩,⟨⟨⟨Z290,Z4043,Z290,Z290⟩,Z1189,(R u106 Z2366 106),(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z581,Z4150,Z581,Z581⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z3610⟩,⟨(R u96 Z796 96),(R u106 Z1749 106),Z2765,Z3827⟩,⟨Z1002,Z2011,(R u57 Z2915 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3968,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1056,(R u106 (R u105 Z2152 105) 106),(R u57 Z3011 57)⟩,⟨⟨(R u7 Z341 7),(R Z4087 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 Z1228 96),Z2436,Z3384⟩,⟨Z656,Z1546,Z2666,Z3668⟩,⟨(R u26 Z879 26),Z1840,Z2796,Z3873⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,Z1112,Z2231,Z3158⟩,⟨⟨Z440,Z4112,Z440,Z440⟩,Z1358,Z2511,Z3500⟩,⟨(R u7 Z714 7),(R u96 Z1585 96),Z2689,Z3756⟩,⟨Z924,(R u101 Z1889 101),Z2832,Z3898⟩⟩,⟨⟨⟨Z189,Z4011,Z189,Z189⟩,(R u71 Z1158 71),(R u37 Z2285 37),(R u128 Z3246 128)⟩,⟨⟨Z525,Z4130,Z525,Z525⟩,Z1447,(R Z2593 u122 122),Z3568⟩,⟨Z765,(R u128 (R u96 Z1647 96) 128),(R u101 Z2729 101),Z3787⟩,⟨Z970,(R u101 Z1939 101),(R Z2883 u64 64),Z3926⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4047,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1203 u32 32),(R u106 Z2374 106),Z3321⟩,⟨⟨(R Z596 u92 92),Z4154,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u26 Z1507 26),Z2650,Z3632⟩,⟨Z802,Z1754,Z2769,Z3831⟩,⟨(R Z1018 u92 92),Z2026,(R u57 Z2922 57),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3953,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,Z2033,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z320 71),Z4054,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1215,Z2388,Z3328⟩,⟨⟨Z605,Z4159,Z605,Z605⟩,(R u26 Z1518 26),Z2655,Z3649⟩,⟨(R u65 Z843 65),Z1765,Z2776,Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3975,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1072 u69 69),Z2175,Z3052⟩,⟨⟨(R u71 Z362 71),Z4097,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u26 Z1245 26) 57),(R Z2456 u64 64),Z3397⟩,⟨Z678,Z1568,Z2677,Z3718⟩,⟨Z894,Z1852,Z2803,Z3878⟩⟩,⟨⟨⟨Z162,Z3995,Z162,Z162⟩,Z1125,Z2242,Z3183⟩,⟨⟨Z477,Z4119,Z477,Z477⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2565,Z3525⟩,⟨(R u71 Z733 71),Z1591,Z2694,Z3763⟩,⟨Z945,(R u37 Z1906 37),Z2853,Z3906⟩⟩,⟨⟨⟨Z264,Z4016,Z264,Z264⟩,(R u71 Z1171 71),Z2333,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u28 Z554 28),(R Z4143 u107 107),(R u28 Z554 28),(R u28 Z554 28)⟩,Z1471,Z2619,Z3579⟩,⟨(R Z783 u32 32),(R u37 (R u1 Z1672 1) 37),Z2754,Z3816⟩,⟨(R u28 Z985 28),(R u37 (R u7 Z1971 7) 37),(R u128 Z2894 128),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3957,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1041,Z2060,(R u57 (R u26 Z2953 26) 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4059,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1221,Z2401,Z3339⟩,⟨⟨(R Z625 u5 5),Z4163,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u96 Z1529 96),Z2659,Z3654⟩,⟨(R u26 Z866 26),Z1791,Z2786,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3979,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,(R Z2194 u41 41),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z367 71),Z4104,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 (R u26 Z1299 26) 28),(R Z2461 u64 64),Z3445⟩,⟨Z699,(R Z1574 u32 32),Z2681,Z3724⟩,⟨Z906,Z1865,Z2808,Z3882⟩⟩,⟨⟨⟨Z182,Z4000,Z182,Z182⟩,Z1129,(R u106 Z2262 106),Z3211⟩,⟨⟨(R (R Z487 u73 73) u90 90),Z4123,(R (R Z487 u73 73) u90 90),(R (R Z487 u73 73) u90 90)⟩,(R u28 (R u26 Z1397 26) 28),Z2583,Z3534⟩,⟨(R u71 Z745 71),Z1597,Z2700,Z3776⟩,⟨Z952,Z1931,Z2862,Z3916⟩⟩,⟨⟨⟨Z285,Z4039,Z285,Z285⟩,Z1177,Z2345,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨Z576,Z4147,Z576,Z576⟩,(R (R Z1496 u89 89) u125 125),(R Z2643 u113 113),Z3593⟩,⟨Z791,Z1728,Z2760,Z3824⟩,⟨Z997,(R u101 (R u71 Z1997 71) 101),(R u128 Z2902 128),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3961,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1051,(R u106 (R u105 Z2147 105) 106),(R u57 Z3002 57)⟩,⟨⟨(R u7 Z338 7),Z4063,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u96 Z1225 96),(R (R Z2430 u107 107) u109 109),Z3359⟩,⟨⟨Z652,Z4167,Z652,Z652⟩,(R u96 Z1540 96),Z2663,Z3663⟩,⟨(R u26 Z875 26),Z1819,Z2792,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3985,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,Z2228,(R u57 Z3116 57)⟩,⟨⟨(R u1 Z389 1),Z4109,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1341,(R u57 Z2497 57),Z3469⟩,⟨Z704,(R u96 Z1582 96),Z2686,Z3741⟩,⟨(R Z915 u90 90),Z1869,Z2817,Z3886⟩⟩,⟨⟨⟨Z186,Z4007,Z186,Z186⟩,(R u7 Z1143 7),Z2267,(R Z3234 u64 64)⟩,⟨⟨Z509,Z4127,Z509,Z509⟩,(R u28 (R u26 Z1409 26) 28),(R Z2590 u113 113),Z3563⟩,⟨Z754,(R u128 (R u96 Z1636 96) 128),(R u37 Z2712 37),Z3783⟩,⟨Z964,(R u101 Z1935 101),Z2875,(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z291,Z4044,Z291,Z291⟩,Z1195,(R u106 Z2368 106),(R u128 Z3311 128)⟩,⟨⟨(R Z593 u92 92),Z4151,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1500,Z2647,Z3611⟩,⟨Z797,Z1750,Z2766,Z3828⟩,⟨Z1003,Z2022,(R u57 Z2916 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3970,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1058,(R u106 Z2154 106),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z343 7),Z4089,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1231,Z2437,Z3385⟩,⟨Z657,(R Z1551 u90 90),Z2667,Z3670⟩,⟨(R u26 Z882 26),Z1842,Z2797,Z3874⟩⟩,⟨⟨⟨Z156,(R Z3991 u107 107),Z156,Z156⟩,Z1119,Z2232,(R Z3179 u64 64)⟩,⟨⟨(R u26 Z446 26),Z4113,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1367,Z2541,Z3505⟩,⟨(R u7 Z716 7),(R u96 Z1586 96),Z2690,Z3758⟩,⟨Z926,(R u101 Z1892 101),Z2833,Z3899⟩⟩,⟨⟨⟨Z190,Z4012,Z190,Z190⟩,(R u71 Z1161 71),(R u37 Z2291 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4131,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1450,Z2594,Z3569⟩,⟨Z771,(R u128 (R u96 Z1648 96) 128),(R u101 Z2736 101),Z3789⟩,⟨Z971,(R u101 Z1940 101),(R Z2884 u64 64),Z3928⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4048,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1209,(R Z2379 u109 109),Z3322⟩,⟨⟨(R Z597 u92 92),Z4155,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1508,Z2651,Z3635⟩,⟨(R u96 Z803 96),(R u106 Z1755 106),Z2770,Z3832⟩,⟨Z1019,Z2028,(R u57 Z2923 57),Z3948⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
