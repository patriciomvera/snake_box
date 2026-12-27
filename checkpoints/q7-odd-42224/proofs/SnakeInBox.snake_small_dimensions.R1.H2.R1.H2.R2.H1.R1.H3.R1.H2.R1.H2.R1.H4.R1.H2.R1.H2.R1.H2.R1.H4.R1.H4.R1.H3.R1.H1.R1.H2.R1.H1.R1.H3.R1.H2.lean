import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2275482 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3288719403) (lf 53332287332425) (lf 3375385)) (node (lf 1812127763) (lf 12282405033) (lf 9445746397716005191888) (lf 3244363)) (node (lf 88521223397517) (lf 175926222913568) (lf 68727060930637) (lf 3391869)) (node (lf 95119098552483) (lf 14832738501) (lf 1745077) (lf 16644522042))) (node (node (lf 13221666949) (lf 8781505959783715651750) (lf 136904298930329) (lf 3227943)) (node (lf 99516339658901) (lf 1531963) (lf 1603340847951675428) (lf 3408215)) (node (lf 6375596055) (lf 5704851525) (lf 7584211051) (lf 2031623)) (node (lf 88859811120685952352403462) (lf 62127843418185) (lf 1007675) (lf 2031823))) (node (node (lf 110512261111941) (lf 91882494649641645491191824) (lf 68725987057749) (lf 3309873)) (node (lf 7896026205551489900678) (lf 103916399599773) (lf 62129454243881) (lf 3539297)) (node (lf 53330676293661) (lf 7896134315035445444742) (lf 62129856716849) (lf 116559507521576)) (node (lf 10920940892388331929608) (lf 6107603027) (lf 141303956250849) (lf 10920940892388331929608))) (node (node (lf 927837191354318982) (lf 3959840803) (lf 6510338135) (lf 3473729)) (node (lf 50031738724379) (lf 4228341815) (lf 7449976939) (lf 3342703)) (node (lf 123708011454609) (lf 8560262142083443753096) (lf 1007735) (lf 14228553812)) (node (lf 1417261) (lf 103367511432038939215151126) (lf 3383707) (lf 1417261)))) (node (node (node (lf 1204359) (lf 7449468971) (lf 119311441764553) (lf 3490073)) (node (lf 10403111059) (lf 16711606441) (lf 9445746397715736690848) (lf 3178833)) (node (lf 8117414157133615939732) (lf 141300197744801) (lf 7315497005) (lf 3506557)) (node (lf 810740302977712260) (lf 15906480269) (lf 974903) (lf 117660629778496))) (node (node (lf 188423) (lf 35737416622121) (lf 6376087579) (lf 3375401)) (node (lf 1237015) (lf 94905178124557991190806554) (lf 108203214782563847118798886) (lf 3539287)) (node (lf 12819095707) (lf 5704818693) (lf 7449960495) (lf 94568469331996)) (node (lf 127005875298467) (lf 62127843385361) (lf 208915598884956) (lf 16644751446))) (node (node (lf 24740957888517) (lf 132504104607919) (lf 68725718556749) (lf 3424567)) (node (lf 48930482233367) (lf 103915996946589) (lf 7047028777) (lf 3457381)) (node (lf 53330676293649) (lf 44535120453701) (lf 13577312604388730732592) (lf 16644374568)) (node (lf 1400875) (lf 46734814781461) (lf 1157563659344150720) (lf 1400875))) (node (node (lf 2214731785) (lf 1499191) (lf 105784551419033653416149022) (lf 3162439)) (node (lf 10404369013426501148690) (lf 4228309023) (lf 7449960491) (lf 3457393)) (node (lf 6644097059) (lf 1925325) (lf 1007715) (lf 16107602032)) (node (lf 97318390292645) (lf 999917878962077846) (lf 3162383) (lf 97318390292645)))) (node (node (node (lf 1597603) (lf 12819243183) (lf 136903762043081) (lf 3277083)) (node (lf 46731190542357) (lf 12148088985) (lf 811043) (lf 3342673)) (node (lf 1302559) (lf 565315) (lf 139104396091565) (lf 3408255)) (node (lf 30239724216359) (lf 778319) (lf 2040041) (lf 138551351017536))) (node (node (lf 1237127) (lf 62125695672361) (lf 122060556427418) (lf 3522857)) (node (lf 30238650343447) (lf 104466222637210) (lf 130857454854310) (lf 3277151)) (node (lf 1318945) (lf 954873085387358340) (lf 132507192090799) (lf 116558702215196)) (node (lf 1384489) (lf 101553901350691461298487312) (lf 7449862207) (lf 16644882534))) (node (node (lf 95118293082253) (lf 132504104607917) (lf 121510733455517) (lf 3359035)) (node (lf 10330573015638421454868) (lf 4362592315) (lf 132506789404841) (lf 3408231)) (node (lf 106113677910173) (lf 99135754527527676485861384) (lf 132507192107185) (lf 12215287862)) (node (lf 58827831877675) (lf 12544200349672429731908) (lf 3252619) (lf 58827831877675))) (node (node (lf 10805715085) (lf 11437512784544503578646) (lf 1843297) (lf 3375433)) (node (lf 102815008776339) (lf 105015911309471) (lf 130857723322538) (lf 3391859)) (node (lf 93469629776035) (lf 5436448837) (lf 811059) (lf 12214362166)) (node (lf 130304007577765) (lf 122060220711062) (lf 3293455) (lf 130304007577765)))) (node (node (node (lf 11074084997) (lf 16040452267) (lf 119311307448473) (lf 3522845)) (node (lf 86321931657363) (lf 16711491737) (lf 1603340847951921220) (lf 3473749)) (node (lf 2080595991) (lf 1630403) (lf 1135039063399415980) (lf 3539327)) (node (lf 56628540137507) (lf 1827023) (lf 8389615707) (lf 116561655005256))) (node (node (lf 22541666164741) (lf 62126769446953) (lf 53332555816989) (lf 3326251)) (node (lf 84023517438318590189256710) (lf 106115557187757) (lf 1908841) (lf 3408225)) (node (lf 18143888220177) (lf 98530627489893313900199942) (lf 1080995317645164718) (lf 12080971816)) (node (lf 26940786647049) (lf 123709085524113) (lf 1720442135247568958) (lf 16913465468))) (node (node (lf 9961593105864873607174) (lf 8855301943827497287824) (lf 9298167940976811344076) (lf 3350935)) (node (lf 10268876937) (lf 4362592303) (lf 136905372803241) (lf 3539303)) (node (lf 106113677893777) (lf 8560262142083443769540) (lf 8892402629997261095088) (lf 1597620)) (node (lf 102815948431523) (lf 12544200349672429617172) (lf 3350935) (lf 102815948431523))) (node (node (lf 11879587985) (lf 12819292311) (lf 141302345490653) (lf 3490121)) (node (lf 85837127537679366701088780) (lf 1441187619047604256) (lf 7315742765) (lf 3449251)) (node (lf 3020202019) (lf 5167947789) (lf 2040021) (lf 126456051843126)) (node (lf 8707709976289488486540) (lf 48934106603545) (lf 3211543) (lf 8707709976289488486540))))) (node (node (node (node (lf 1204357) (lf 3288719399) (lf 53332287332377) (lf 3408153)) (node (lf 3422740499) (lf 12282405017) (lf 8302034753247350751392) (lf 3260747)) (node (lf 121506840682651) (lf 12953575601) (lf 68727060930605) (lf 3416479)) (node (lf 99517413499043) (lf 15906480325) (lf 138555109834932) (lf 109964048269376))) (node (node (lf 13221798021) (lf 1450033) (lf 136903761928345) (lf 3260711)) (node (lf 99516339626117) (lf 11585104751532957909034) (lf 1892455) (lf 3424599)) (node (lf 86441664369572614550798358) (lf 46734143692805) (lf 7584211047) (lf 2031751)) (node (lf 127004935774371) (lf 62128917192781) (lf 2072701) (lf 117661971955796))) (node (node (lf 6198790635083801870468) (lf 97318524526761) (lf 53332555767837) (lf 3277107)) (node (lf 1253401) (lf 106115557138605) (lf 57731273269289) (lf 3375461)) (node (lf 35736342700049) (lf 8486430125394151096454) (lf 13577312605488510992464) (lf 117659019165736)) (node (lf 10920940892388331913224) (lf 5704933395) (lf 141303956250817) (lf 10920940892388331913224))) (node (node (lf 1187857) (lf 3959840787) (lf 6510338079) (lf 3506497)) (node (lf 32437673615379) (lf 4228341807) (lf 7315742819) (lf 3375473)) (node (lf 2617548835) (lf 876635) (lf 974947) (lf 14362771542)) (node (lf 11068532859376786292772) (lf 103367511405016791359471638) (lf 3178765) (lf 11068532859376786292772)))) (node (node (node (lf 1335431) (lf 7449468967) (lf 119311441764505) (lf 3522841)) (node (lf 84672462880915) (lf 16711606425) (lf 9445746396616225063072) (lf 3211601)) (node (lf 8117414157133615939724) (lf 12953559217) (lf 68726792233005) (lf 3539325)) (node (lf 1368103) (lf 8707854109071898083468) (lf 7986798679) (lf 126456722931776))) (node (node (lf 319495) (lf 62126769446959) (lf 104576584825608357357961242) (lf 3408169)) (node (lf 17044108140563) (lf 105015911211163) (lf 108203214755541699262988326) (lf 3359067)) (node (lf 14966579355) (lf 117111747322053) (lf 7449927727) (lf 12080873500)) (node (lf 127005875364007) (lf 62128917192721) (lf 1711436586065690716) (lf 138552827412566))) (node (node (lf 9887797112474236461060) (lf 97318390276241) (lf 68725718556701) (lf 3473719)) (node (lf 18143619751945) (lf 1564735) (lf 62129453998121) (lf 3506533)) (node (lf 87045020344130017658339344) (lf 44535120453641) (lf 132507192107241) (lf 138549740404776)) (node (lf 32438747504683) (lf 51133264076869) (lf 3187075) (lf 32438747504683))) (node (node (lf 3288604689) (lf 34638307581975) (lf 123710025195735) (lf 3211591)) (node (lf 102815008792731) (lf 106115691405487) (lf 16040960235) (lf 3482023)) (node (lf 87650737709102135901454371) (lf 1794243) (lf 1007699) (lf 2031796)) (node (lf 103915460059301) (lf 122060287959190) (lf 3211535) (lf 103915460059301)))) (node (node (node (lf 873787397950718084) (lf 16040468655) (lf 119311441666201) (lf 3326235)) (node (lf 46730922074117) (lf 16711590041) (lf 7315677253) (lf 3375445)) (node (lf 2214846487) (lf 581699) (lf 132507057627309) (lf 3441023)) (node (lf 56628003282983) (lf 909391) (lf 2040025) (lf 2031683))) (node (node (lf 1368199) (lf 35737416605713) (lf 1810525) (lf 3195179)) (node (lf 47830836387863) (lf 855787295844155546) (lf 1071984270166769830) (lf 3318163)) (node (lf 18144022470681) (lf 954875284410613892) (lf 132507192058031) (lf 117658213859356)) (node (lf 22542605918217) (lf 132505178579145) (lf 1720442135784570974) (lf 138553901154406))) (node (node (lf 95118293049477) (lf 132503030833297) (lf 123709890928797) (lf 3391803)) (node (lf 10330573011789929414664) (lf 35738356211759) (lf 136904835915977) (lf 3424615)) (node (lf 123705863954589) (lf 128106595147973) (lf 132507057660081) (lf 12483723322)) (node (lf 10994736874783114616866) (lf 12544200349672429731860) (lf 3260675) (lf 10994736874783114616866))) (node (node (lf 14026940557) (lf 11437512780695877238806) (lf 12986944728738600517712) (lf 3408201)) (node (lf 120409073868947) (lf 864796144030826654) (lf 1941613) (lf 3424627)) (node (lf 1351717) (lf 6241787981) (lf 679987) (lf 109963377180726)) (node (lf 130303739076749) (lf 1777753) (lf 3326223) (lf 130303739076749)))) (node (node (node (lf 13221568645) (lf 12819226791) (lf 136903762026649) (lf 3522847)) (node (lf 99516339626131) (lf 864791196094234776) (lf 1603340847951921188) (lf 3490133)) (node (lf 4228112411) (lf 1613893) (lf 1135037413930401964) (lf 1474567)) (node (lf 56628540203047) (lf 1958095) (lf 8389615675) (lf 16644636744))) (node (node (lf 22541666230281) (lf 62125695639569) (lf 68725718605909) (lf 3457325)) (node (lf 84023517546408279781031942) (lf 106115557187741) (lf 7584161895) (lf 3440993)) (node (lf 35736342732825) (lf 98531217785703672605851654) (lf 1076488969238724782) (lf 100066832859176)) (node (lf 10920688686960707141640) (lf 132505178546321) (lf 1720439936224313406) (lf 10920688686960707141640))) (node (node (lf 1302673) (lf 3959873587) (lf 9298154428528259072156) (lf 3375425)) (node (lf 1269787) (lf 4362592287) (lf 132506789159081) (lf 3211631)) (node (lf 123705863938193) (lf 8560226109437932765320) (lf 9445818464107209818288) (lf 13423247432)) (node (lf 129205167038635) (lf 1761367) (lf 3449251) (lf 129205167038635))) (node (node (lf 14027071633) (lf 12282290327) (lf 123709890961617) (lf 3539273)) (node (lf 10478164982626875818004) (lf 175926223028272) (lf 68726792478765) (lf 3187075)) (node (lf 24741763391493) (lf 14027432133) (lf 2039989) (lf 131953610063926)) (node (lf 8707709974640019669132) (lf 53332287348809) (lf 3227927) (lf 8707709974640019669132))))) (node (node (node (node (lf 1335429) (lf 4228259887) (lf 48933972287513) (lf 3424537)) (node (lf 82814444134824463330082835) (lf 16711606453) (lf 9445746397716005191840) (lf 3293515)) (node (lf 121506572230797) (lf 12953575585) (lf 8389501005) (lf 3441021)) (node (lf 99517413531813) (lf 15906611405) (lf 974951) (lf 12885549120))) (node (node (lf 7231862348606289805445) (lf 26941189365801) (lf 9150562459341049888920) (lf 3309863)) (node (lf 117108525670533) (lf 11585104751532957909018) (lf 61029808136231) (lf 3473751)) (node (lf 12819112095) (lf 5704884293) (lf 7584210991) (lf 12080840728)) (node (lf 127005338443943) (lf 62128917192777) (lf 1711436586065690716) (lf 16644735060))) (node (node (lf 1155085) (lf 106114751783085) (lf 68725987057741) (lf 3359031)) (node (lf 18143619768341) (lf 106115557138589) (lf 7584161865) (lf 3391845)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 13577312605488510992432) (lf 126455112319016)) (node (lf 11342766217) (lf 1744981) (lf 141303956119745) (lf 11342766217))) (node (node (lf 3288473613) (lf 11289668611578869858322) (lf 6376087639) (lf 3522881)) (node (lf 50029859659795) (lf 4228341791) (lf 7315742763) (lf 3408241)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 974931) (lf 15033860192)) (node (lf 90673421184014633310388236) (lf 103367511432038939215052822) (lf 3195149) (lf 90673421184014633310388236)))) (node (node (node (lf 1335443) (lf 7449600047) (lf 123709622509769) (lf 3195163)) (node (lf 1220629) (lf 12953493673) (lf 843875) (lf 3244369)) (node (lf 8117414155484147122316) (lf 12953559201) (lf 132507057873069) (lf 3359103)) (node (lf 30239321546787) (lf 663631) (lf 7986798647) (lf 131954281152576))) (node (node (lf 581639) (lf 35737416605737) (lf 14967087323) (lf 3424553)) (node (lf 30238247673875) (lf 855787295844155546) (lf 108203214782563297027211302) (lf 3211615)) (node (lf 14966579351) (lf 112713432342661) (lf 110620845065368920025317422) (lf 100066027552796)) (node (lf 6715398561535624495238) (lf 101553310987325458780586000) (lf 8255299679) (lf 16644833376))) (node (node (lf 9887797121270329483268) (lf 132503030833321) (lf 123709890978005) (lf 3506487)) (node (lf 48930482233353) (lf 35738356244535) (lf 136905372803303) (lf 3539301)) (node (lf 87046200935750735069642768) (lf 99135164195684672269221896) (lf 141303419363565) (lf 12081004588)) (node (lf 32438613270563) (lf 51133264076821) (lf 3195139) (lf 32438613270563))) (node (node (lf 5436088337) (lf 11437260579116744491030) (lf 123710025162911) (lf 3227975)) (node (lf 102814874558611) (lf 106115691405471) (lf 15906726059) (lf 3539313)) (node (lf 11208532131) (lf 1925339) (lf 1007667) (lf 16912908412)) (node (lf 130303739125925) (lf 118761685827734) (lf 3244303) (lf 130303739125925)))) (node (node (node (lf 2483101701) (lf 11745452199) (lf 136903762043033) (lf 3375389)) (node (lf 46731190509573) (lf 16711688361) (lf 6644342821) (lf 3391829)) (node (lf 4228128799) (lf 811075) (lf 139104127393965) (lf 3473791)) (node (lf 56628540153895) (lf 1712335) (lf 1024123) (lf 2031811))) (node (node (lf 1630343) (lf 62126769446957) (lf 53332555817045) (lf 3244331)) (node (lf 47832447000599) (lf 103366643761306) (lf 127558852591782) (lf 3342687)) (node (lf 35736342749213) (lf 1630279) (lf 1080995317913796814) (lf 16644276252)) (node (lf 26940786663433) (lf 132506252353741) (lf 1720442135784570942) (lf 16644964464))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 123709890863261) (lf 3440955)) (node (lf 10330573015638421454856) (lf 35738356211743) (lf 128108608430249) (lf 3457383)) (node (lf 123708011454623) (lf 128107132035271) (lf 9445818464107210014928) (lf 12886376512)) (node (lf 10994736881380318601250) (lf 12544182333624451366932) (lf 3285391) (lf 10994736881380318601250))) (node (node (lf 10805715081) (lf 11437512784544503480342) (lf 12986944728738600517664) (lf 3424585)) (node (lf 981871590655615122) (lf 860289795624386718) (lf 68727060930667) (lf 3539315)) (node (lf 24741763391523) (lf 7315529805) (lf 13651140118577370775602) (lf 116560447045686)) (node (lf 6936768500368374268044) (lf 53332287348821) (lf 3391763) (lf 6936768500368374268044)))) (node (node (node (lf 11074117765) (lf 16040452263) (lf 136904298930377) (lf 3178785)) (node (lf 117108525670547) (lf 1116992775226982552) (lf 1603338648525766692) (lf 3539285)) (node (lf 6375596059) (lf 46734412161093) (lf 1135039063399170220) (lf 1474695)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 1007723) (lf 138551887888456))) (node (node (lf 40134926082057) (lf 62126769446929) (lf 68725718605853) (lf 3522861)) (node (lf 118209782145171) (lf 103916399665325) (lf 7047274569) (lf 3490145)) (node (lf 53328528777241) (lf 98531217821735768159698950) (lf 1974385) (lf 105564391079976)) (node (lf 10920940892388331929636) (lf 132506252353681) (lf 14093861976347205419070) (lf 10920940892388331929636))) (node (node (lf 1433745) (lf 3691405347) (lf 1826911) (lf 3408193)) (node (lf 32437673631771) (lf 34638576148527) (lf 1117020816129196200) (lf 3285391)) (node (lf 123708011454621) (lf 8560262138234951729288) (lf 9445818464106941382832) (lf 1474639)) (node (lf 129205167055019) (lf 52232641372183) (lf 3514795) (lf 129205167055019))) (node (node (lf 14027202705) (lf 104465886920854) (lf 123709890961569) (lf 3162443)) (node (lf 10478164980977407000588) (lf 175926223028256) (lf 8389533805) (lf 3219847)) (node (lf 3020234789) (lf 14832771277) (lf 2072789) (lf 16644489270)) (node (lf 8707709976289488437388) (lf 53332287348761) (lf 3277079) (lf 8707709976289488437388))))) (node (node (node (node (lf 1597573) (lf 7449485359) (lf 53332287234073) (lf 3473689)) (node (lf 10403094675) (lf 16711688375) (lf 9445746397716005126304) (lf 3342667)) (node (lf 6936696433977169445004) (lf 17248559295) (lf 8389500973) (lf 3473789)) (node (lf 99517413499013) (lf 14832738445) (lf 974935) (lf 116561118134336))) (node (node (lf 73735) (lf 35737416622125) (lf 6376104027) (lf 3326247)) (node (lf 7822230218758660702340) (lf 11585104751532957843482) (lf 108203214782563847118798918) (lf 3490135)) (node (lf 10671579287) (lf 46734412128261) (lf 7449960551) (lf 16644243480)) (node (lf 127005338427555) (lf 53331750363153) (lf 208915598884972) (lf 138552693194836))) (node (node (lf 24740957921293) (lf 132503030849709) (lf 68725987057693) (lf 3408183)) (node (lf 18143619768329) (lf 106115557073053) (lf 7584161833) (lf 3424613)) (node (lf 53330676293657) (lf 1646665) (lf 13577312605488242360368) (lf 131952670539816)) (node (lf 11879653513) (lf 51133264076883) (lf 141303419248833) (lf 11879653513))) (node (node (lf 5435957261) (lf 12148056213) (lf 6376054815) (lf 3547567)) (node (lf 10404368998033204142098) (lf 4228309039) (lf 7449960547) (lf 3441009)) (node (lf 3422871587) (lf 1794253) (lf 974899) (lf 15436513382)) (node (lf 11068532859376786243596) (lf 122060287959238) (lf 3326221) (lf 11068532859376786243596)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 136904298930391) (lf 3244315)) (node (lf 46730922074131) (lf 12953493657) (lf 876643) (lf 3293521)) (node (lf 8117414157133615890572) (lf 9445602264933595480224) (lf 139104127639725) (lf 3383707)) (node (lf 56627600613411) (lf 647239) (lf 7986667575) (lf 16644571200))) (node (node (lf 1122439) (lf 26941055115281) (lf 14832853147) (lf 3506473)) (node (lf 47830433718291) (lf 104466222637226) (lf 130857454854342) (lf 3244383)) (node (lf 14966841503) (lf 117111478853765) (lf 132507192090855) (lf 109961632350236)) (node (lf 8486322024707362447494) (lf 101553901283135817486237712) (lf 7986733119) (lf 131956831289446))) (node (node (lf 95117487743109) (lf 106114751766673) (lf 123709890977949) (lf 3522871)) (node (lf 10330320810210796666888) (lf 35738356244511) (lf 132506789404873) (lf 3359079)) (node (lf 87046201075363972919820304) (lf 99135754527523827993837576) (lf 132507192107217) (lf 16644407340)) (node (lf 58826892337187) (lf 51132995510293) (lf 3227907) (lf 58826892337187))) (node (node (lf 5436219409) (lf 11437512784544503578662) (lf 1004422578034032798) (lf 3342663)) (node (lf 120409073885339) (lf 105015911309487) (lf 16040943787) (lf 3359091)) (node (lf 11476983971) (lf 1053962173398220994) (lf 811091) (lf 105565330604086)) (node (lf 130303739125901) (lf 999917878962077846) (lf 3260687) (lf 130303739125901)))) (node (node (node (lf 4630618117) (lf 12819226795) (lf 123709622493385) (lf 3391773)) (node (lf 10182728842672787832836) (lf 16711688345) (lf 7315726405) (lf 3424597)) (node (lf 6375612447) (lf 1614019) (lf 1135039063399416012) (lf 3506559)) (node (lf 30239724199971) (lf 1695943) (lf 8389615723) (lf 16912449603))) (node (node (lf 1122313) (lf 35737416572945) (lf 68725987057755) (lf 3309867)) (node (lf 47832446984211) (lf 106115557187765) (lf 130857387475110) (lf 3375457)) (node (lf 35736342749209) (lf 56630687899719) (lf 1080995317913600174) (lf 138548935098396)) (node (lf 57727112241161) (lf 132506252353737) (lf 1720442135784439870) (lf 138554572243056))) (node (node (lf 918820095555379332) (lf 132504104607889) (lf 121510330736797) (lf 3522875)) (node (lf 10330573015638421438472) (lf 4362592311) (lf 136905372803273) (lf 3506535)) (node (lf 123705863938201) (lf 128107668906121) (lf 9445818464107210014896) (lf 1474627)) (node (lf 102816082665643) (lf 12544200348022960848916) (lf 3326211) (lf 102816082665643))) (node (node (lf 11879456905) (lf 12819292327) (lf 12986944727638820388896) (lf 3457353)) (node (lf 1286173) (lf 1581121) (lf 8389501035) (lf 3252619)) (node (lf 2751766563) (lf 6241755205) (lf 2072825) (lf 117659958689846)) (node (lf 8707709976289488486564) (lf 48934106603593) (lf 3277077) (lf 8707709976289488486564)))) (node (node (node (lf 11074183301) (lf 16040583343) (lf 123709622395033) (lf 3457315)) (node (lf 86321931657349) (lf 1116998272919339160) (lf 1603340847549022244) (lf 3359063)) (node (lf 4228112407) (lf 5167980613) (lf 1957999) (lf 12885426183)) (node (lf 88859811084653856798556166) (lf 53331750395977) (lf 1007707) (lf 2031695))) (node (node (lf 110510650499205) (lf 91882494582086001678942224) (lf 53332555767885) (lf 3178801)) (node (lf 6715326495144419672198) (lf 103916399665309) (lf 7047274537) (lf 3514795)) (node (lf 35736342732817) (lf 127008023060679) (lf 62129856913457) (lf 109962437656616)) (node (lf 10920940888539839889416) (lf 5839167571) (lf 141304224686273) (lf 10920940888539839889416))) (node (node (lf 1433759) (lf 3691405331) (lf 6510338139) (lf 3440961)) (node (lf 32437539397651) (lf 34638576148511) (lf 1117024664621220008) (lf 3309935)) (node (lf 123708011454617) (lf 8560262142083443769480) (lf 9445818463007429755056) (lf 1695924)) (node (lf 1053937981860438178) (lf 103367511432038939215151174) (lf 3547567) (lf 1053937981860438178))) (node (node (lf 7674638256168252833928) (lf 12953510069) (lf 123709890896033) (lf 3195211)) (node (lf 10478164982626875768844) (lf 1441187619047604256) (lf 7584194605) (lf 3375485)) (node (lf 2751766533) (lf 15906513101) (lf 2072757) (lf 138550679928886)) (node (lf 1433647) (lf 48934106505241) (lf 3326231) (lf 1433647))))))
set_option maxRecDepth 524288 in
private def p2275482 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1bf42f245d78df6175a333c6fb0cd1048e33381228c63199c318463d8cce18f22f6c6f90bd919d637c86748bd31c0c2f440858e060212329c7030ca5190e35f86a68c3f1afc33c416b8dd605aa30dc6eb0dd117d637586d48be31bac33b442b8e1e10aa2bac6f50ae917b637985748bd31bc42ba442b8d5610aa1b2c68506c90996321826482d7187c0b541238c36048a042c5f5010901662f880588baf17a402c45d38bda0162000c5d30001162e2eb8000816f162c05b434987f60d221cac395111d1f4e014886e8cff0e4c33f468388021a0a29cc2c110650e6e1cd883c86f720341bd4537897e1f4a296c3f9116911a612d882e834300ac0d0419d805606720cfc02b033d0ebe1c683ae87630e4c29643ad872211a219ec02d06790cee016833a867300b419c41af871a0eb205fc38d076102ee01480ba817300a405c404389a2220a017c02f008500c601880be818300c40604033806606ba0d6c03303590cc618b83308a6b0e6c29a446f873614da1ccc39b0a710d161cc846e86330c641a2434186320d0229dc39b0a750d0e18c834289df086427740898062022245dc5231173123425448b7867e12ba45ac3bf016a0f822f7c5ef00b11fee23483650ff61ab22e6c5cd000122ce190834e901306540df46578cce195a328c70f0ca101e603c88088fbf1c3c3ef424784a6091c030460f83b20aba2e7c0e70002173c307467f86ca14b433f86fd0db522c615581f4915f11741f34387870a0e1c0fc486b90d616a2456c2c11157076c15748a988ce11943fe48a791320f4230ec61d00b10d26239834907bd229628f84b6829701640a5861d8bd21bec30e48a38b2a16a21f7c33f07dd17be36e85ee914310bc158489580a2041a447c88f11290cce18b8332913f0b2c187445b81ee116a44ec33f07cd226e16582ae913315bc1e4849c912f0efc1e948958aba157c1c284eb06dd224e21683e691230e041be8358911f0c5c18c8358872b0e6c1ca855c911b158c24d488b8b5215ac1e84889877e0f8a443c0a908ba0faa277c4ef03bd22160c081d903e9068e0c081a303b205c2441c1a50a6612c2440c7050b4921fe2ca85b690fb1e3c43dc57b0ea921e605a80d290ef02b406946a38b2a16922edc4750bb61a8a343c68706c909f60c5827c90eb15ec14d4845891a12fc422885b093521ce22083d290e315ac1e9486f816202b43e6485986422162436c5ab10d720c41e94869831e12aa433c5a70fee1522432c0b50b1e09c2156c0eb0559218e19b84aa90c3093c12280608c7f18fc02c480f827a11da3e2c5a50d93203c364460b89fa169a302c6f90c09177e2ef860a8bd717ac02c45e18bc2163c05a87c490bf016434486fb0bd118b637c862c8d07024434147f98ff211da42ec18b066a12d2340c68106c91f8e09d82fc8d2b1f8c34a485b8d8a18aa42cc48d0931215e19084c50941215624e856f07a92146200885090a70c84403485186420f62341c13d0d05213e2028683807a035a2eac3650baa1a0a426c05503f90b760c882dd04dd182635f860885f3034417c87cf8f9e1812425c58d032a09ba40dc81b0b4d21262db8847903216a2422c4bf032a06f2421c195098606fa34fc70f0d3d210629784ae8cfb11ac1f345cb85ae0bea124c6450dfd066e12b824900c106662e5867d06c902de138826f016e066c0cc87cc907f16542d3483d89d614dc10f8219055d20ee2c482d70a4613043dd483989c2139c24c45bb877e0f822dcc5bb0ac216e241bc5a1054520d62b3856d0b6d20ce028882c90631c1434bc6f90d2d20be2c482e104e120b6410806101d60bc4158482183ae2082415c3c108760f5a414c33f07e1209e076808a904b19fc1b24823857a0ac2410c2ef055d207e0ec82b490170bac405481788c216da092c2b1056a049440b42438486018240ec57f0f71206e2db88198e1a1bfa40bc21700c1205629184a88c2f1c0c30b455989e61562409c33f07d920462ca85070b4d18ee0f3863b0b4d203e3758706901b0c5c18c835c90170bb403048098422049403046198bbe186231dc7070dd618ea362c7030d890dee1af835d06f60cca2edc5db0d75201e1df83d48c1b17e437e860c8c671bf43194805876e0d7a401c29905221daa20fc423083e1eb2363c6f90d8d0a4e14982910e91104e21184130f51095612a855c8c471b7431148018e1a1ada3ffc2e10b6d1ff602c83650bd61fee37e867e8ff3198c35ec6bf0d791c0623a87010e061ae23fbc7d50dc91fd638686e28da71be4369464f8bbe193a3f9c443028211d2386c70f0e19049e36986f90e2502260938089017d1fc629185448fdf118423a47ed82760c023f5c45d0b651fa638986498df219223f3c7130fcb1be435147e38e06180a377c5750b521bbc38786fe8fc3112c2d447df8dde15d23eec4330b491a6e02881fc8be719bc2ecc0590bb217ca2eec5dd0d351f660a387d88fb71f5c17e47d985fa16a43ebc65d0fab1c0c38047d38b1a12340be8195093612a43e8c6c30d9f1c3c36746458e1e19123e7c6f90cbd1f3600080590b9a1bf42f545d18002173e2e885ce8f971bac36446658bbe19923e4c7030d291f1e00083650b9e1bdc34047c58c8a09c231fc5e90df618fa3e1c2c1055607e23e0c15b02a601823dfc57b0ed11ef619083d08f770654254857104dd) (q (ReplayFast.packedGroup 6 0xd424c4c6bd06920f4245dc4bb1175261e22388a2930b20fc16b87da930712344ab49778c9a1924321871312ed178e18c84110685012e2eb85e3009525fe2ce897e93030efc1ef497f8b3e1ff24bec0b507fa21942b983e092f715bc24f49798d9e129a4bbc3e10ad6205a4bac33507c906ce25e848d036525ce27f854492e3051c17f41b38d421a9436285f10bea12741a781b3095525be1eb856f0939257e19b895e92db08e4265496b8bda1c124b4c3b3071524f607682b0902b219449e83968bcb1b3c40a411b850a1db2026c0fb01fe046c02685e50bd517ce19c866d0d01064e25484a7032617cc19c49678bea192a4b2c56d0b69248e27c8922816702cc05787cc92c7097412f85cc92c305f4422495f8b1a130c4af85710ade212c49e83de92bf16340ca84ab0db21b5c3278643109615cc1ef45db8806176c1cb495d907e1fdc2a2495b8af61d4a4acc6050d75255e4a7850712ab1f2c38385a692a7161c23085b2924f169c3fb854291a7161c34f870d07be234c2d948e3880211042d487050d8e1a5c37f8321099221444a4894107a2141427b85730aca0f0c44c868711c605fc2c5491b8122112c493891a92a300f4261858d032a210c36e8273038205ec11787d2929f141c4664873880621ca10ec4b5095e08740d6494d87aa252e34a80d292930c842648947893215bc1e849458b820edc20e848a8c270a9404084e585460a9427280e70c261a1a4a1c0910276213a4a0c3c1087624942d4493f8a0608c4433493d8c86193249dc72b058e1d3249cc0bd1025201e1fc8806926f100c2208935924e1692499c5f10d311fb611c87ec912f0fe444b493181ba04cc07d487388820efc2c3846110e60f84062847491930b8412d88c90fd22192497c6750e0924b63ad84d30ecd24ae20188728fb311043ec48c784b60b8442587e9118d24a63ea85a8924f1c1434b83d8924b1c1434b83d08d37093c34d4923891e2332298c5310ab52486089812108e91b6e36d83b0923f098424885e884c7098c1e185e8923b082c10381bc9237166c3f049198226034a48bc2070cfd2456247849885bb096c16e42df84b602c416f49138d0212442e8491181520cd41f8490f84520b6417d46338c6617aa486c1a90961215636287c9065205fc42a464185c216d2120c6410481242e1e083d0921308dc0a183008e530b141618728920f04641524501889214042d24905847601b42a44903871a0e442394901871a0e4c2a148eb892223aa0bac175031a06f2379c26f0de609c247fc03902fe070a47ec4e903a523ee01d81a103810b7e16f827091f3023c1ea485f90be06ba47bc5450a3e13c247ac14705f923ce11781c291e300ec09c80d683cb012c0f248ef84460c3a476c2e905ce17aa475c177093509f6165827c802b06f400a81c0886b10d423a4547871a0e4c2a343d386e60dc41ec437787a60ddc1ea42cf826e0b3c17e48dd8b42239c46e80d091d30f0421a845f085523762d0812111b9239e08a81170b6d053e30e814e91cb0e4c1c885b291c705dc24888990fbd188e2d082e30a4a16d2166c5a10b120b3412d82fd0cb61914328870d08d209bc41b82a511c616dc2da80ad0162082c0b2842901ce067c311861091c70b4446348e18c42068246fc5230b0a16ca46ec2e50b6d236e2c387a880bf017c02d825891b31fd42a248d7843e11ba37dc2d10df51f8e16887e291ab00a401380d291a70cd428f84ae919f0b6416d85d283330ebc0cc86888d07024422188cf0d0523463628672919f180c3e48850905b1d7c41648cd82fa126a1d2c239028e0e9417f48cb8d3e1802464c5a1102d231e2d088c2874b198c35e865f0cea18141d2427b896a09ec1f648c5864212723f8c6c50dca1fc240bc587102d230e2c285230b6923062e9866d067522d62c68195097e22d245fc6750dcd22f60ca88b5891a12aa459c51f09611bd626984b0800f001c37a42a980b217bc31b861103a6039c154488f88be118c3fe48838076051406b44cb807a132c0e1486f81ae034401d87d2907b00e40df4833845e011c0f3482f87860f4a416c011001e001c1b748258b120644292826f101b1fa42da47958f721d662bf876a8e1f028c04d80128e0713a402c86df07611bf626488b2874b051c201803d09960e944278351079e11da37dc22d05f51be638685b48def0b842c4825b08d209bc379c1910de51bd6008800f0025072e0e587cc8de706343e946f18aee15ec3b6432386460f62375c64d0c860f8a374c2310a911b760c68175037d1b561c785f3067907360e688368d7f05f40e146b38b1209ba355c2c100a207d233cc67905611a9e07582f105651a3e15c8245049e0ab2342c4fd0e8d0ab640582ad00c119e6079836a8cb307e40fa850d0022001c0c4452d858220b21cbc58f0a59004e391801286df1c7432c4319872e0c621a0c39706810d0e1cb8342867b0e3c19e433b871e0cea19cc38f06710cf6189833c86770c4c19d433986260ce2008c01106dd001e003836e801f003c1b740138f2a004a32cc75900250dae1b58012862f0c5c009458b8cb2162a31cc6590c71189e32c86268c27196430945ff8cb217fa2f3c6590bcd0d96359836480b31acc02c46778d661a3a000c6dd0001188637b86208bf71bdc2fd466d8dee19b2334c6fd1049173637e85cc8bcb) (ReplayFast.packedGroup 6 0x1b3436385250a421c3433286310e0a21fc17f81c30b4a140408b842700d21ff247bc4f305820a1c26587550ec21d6c42b86cd0c6225b4446c28b0e49132e269839b096101f650b82c10016207c0ec81f3030606040b9850f03f2088c3478a2114521da427e84c70ec2165426582cb0422096403e888d09a612c425a851f067e2364455c5870ec522363b084fd000a1d6c515885700221b1c37388f68997088c2518181030605cc455846f05162434269892d10b6132a372c4c709fa22ac27882cb0a3e15142ca86e511b21b144464a2783b207cc16081f90016289a515c76109fa0cc43ad838b10ae10cc3e24a2983b2002c0f982c103f21a3c0c08a2100be289e505860e9443060c28a4a1d87f22882287c81f143a143c512c6f10f71288e1c2810a94430efc05a83e2943f15c42b1826e86c30b2c307433380ee01f450b800508de0da4199859306c1287650e82c103e607640fd81830ed911be109846e943b0b040ec81f303f6060c50dc5770ed5238647088ce943302d41d6424b8b021daa0f9c2c103e6183a121c00b110a092c1214a178b0215e43b54a158f6a13f43dc49e38b2a230c4f187108e8b1d1c4dc8744942716544614a118ed208e439c451583b20b0415782b5025207cc005881f048e145432c44cb8e4a1da43ad84cb0e71205e2ca881683e70764005881f05820154028801110160ad4094852d05e6086c10f81f309e114560ec800b0582060435582b5043604a4030450f8a2a143c008465983f2144c32c4a0f8e961d1c4f487449417084450547af941e12fc26387ae941f1d1c25d8744941b0764160800b043607d4505c68f05e5282627e84a0834f05b40b781a70d560ab2503c5610b4d1ace17086b2903f0b04077881e90ab024c42a482f811e20ba502c2eb0565280e2ae837f0aad280622083d88c77141c0be863a93ff27143a849fd8af61d42106c5b7041a16ca4fdc145007603520eec2eb03ba0aba4fcc50713cf0c844a348718f921f5443849c58af61df2351c5070d45270e07782b0936313b4157461d8bde17f405d43fb888e050423083fb1001053630e814c90b7216c42b48b3891a16240ca84bf09561b64369864f0e26210e41a884a8d7f132435f42d5832a163401e82d5108519e615886790569210e0ca858d007a193c318884b04ea210c0e0825d02fe08dc11487d28c0f062c45945f383b6143429784f08b7700ec303451d862617ca079c00901e50d2622085950b521bfc386895307ea1a7c1df858708c20f7c382869707a21c2435e8349102e08342dd811f072600a423a847300da174c336833b06e2175c3448523075d146628c83690a39181e1d5860692cf009c4b3498f8726263a3e6c02b0f9925f62c7897c8f7716343dd40b3805202ca454c3911151223e1c8888e8be70e442f942ad85760ab24d4c3f71351250628989c280eb135c03a48e98b32250242cc4bd10b11a6e2cf88e8858f0b1c34d46d5805a1b5249dc4cf13891ca6394893a800f1e8400345e3806a178a18cc03506310d0e01a834292cf00ec01c89b08aeb219432785748cf3085c17941ed83ae0aba0f5c631037907a60ed82b4809f065426189668033013c0018023003207ac0f481ed056201fc1c5810301e903ce079800d00060db433c89e7056927de05280128be7118422f85f293c71b144f14341806a0d02499c93307a127664ec8710874f15ec3b24149874e052423b4863897a123443149db8abe276c2ae49f5877e112c048886c928f16ac38286970d8e251a445c7c90faa222a4f9c4bb0a4627b21adc39d006e0d6a4f8c5770ed91fde27e84410a8a1fdc2d249ef8b0a0b6429585b487070ccc1c1855e9373165427e89b893db13f44ae49e58122112c4f249eb8122112c43549e989fa26444f149e7842e077a4f2c59510d9278e27e89e1891a12ec24d49df8882275e27e859513ad277646986fe93af16942c289d693b713ac29d49d98faa20424ebc5230dfe1b3c24684bb095127562bc857b0ec1274e2bd872489cb139441f4407828e101a4e8c52f096d273e00d8332939b112c44b4189800600340c449cb8b2a1f62218c4470e01101e01e840701ad086e10b821b02e1021e043843090e321c42d249c987aa15bc24c44398872117c23a4913891e244a4e3c207040612a20a8c15902a1271629788b68f03256c3c049c3849a2132333c6670d1105460a88060938304c406b49bf903216d24dec59709f6169a4ddc147060124de1928936937312ec4cf4607828a08ec06a85490c36181a3e6c191031a1f324acc95901a926de096803092cf163405a83ff066e26dc1f185730ade09cc4b384aa936f163435486a50c9e17d41398571095526d6457887e9367051c201844108e926c64b185ea80eb10742e083b706b20d7c00d802f00ea01dc4a28489085a0e524d7c57307c520062db880108e926b627b81770f8d26ae2da87e904e926a62c680b5066e222246cc8d90b69269e06989a5811e024c2e649a388761ff245fc549117e0d4216ac2d505a6193c31881bf038205fc0bb82370fa617ac4d0c96304e5267e461852311b126763ea84410b51266e3ea899989fa20fa4cbc23702920c024cac5690b49264e4a28433114526463638705107d13d627a85970b4d263e29285210ff91c0638085a8931b0bf43e780d4931713dc41f49339266))) (q (q (ReplayFast.packedGroup 6 0xe3e1c788c08bcb0c8436287c9114e214229ac57f0a6a1ee22d7c5810f4914e63d383fb8b2a0fea29ac59511c514b636484a08a2b0efc38887170f92190c4c4450f8b2a10c2278c0ed020d132e33282fa88df241c30940bd817a209a22cc1470ac2100c22087d90b5e1c021efca03000d0e061c0845885a71d3c289850d000d027e169822b05f5026604f8099002506a60d484b484fb1594190840107a106ee17d827d03750e6e2b184c911890e6649288a2813b02744fb40bb823202ea13bc3af08e500460078011062d071612b83bb072904b6220827680630d0c1f34003867e204c25a83e7025a00c40e2800306f50dfe2b0860a823f047c06a405f936e0f9a005c05f001501e602f807886e7017c505415180be0542007c05f001d0da602f88608023017c008424780be091a0cdc05f03350d8602f8538824b017c092435580be14b21a9c05f1015018602f80608667017c3e042ad80aa07d41c3801f021d09de0d3892a81cf158c27f84c7119902ee04080e70c1a02ea13ac33f00e9090e202879a843711844bb42138c42233a108c33707bd028e05180530219083e1b987fc83f7065445d41f3933619720f8c4fd02d906b619084fd07a2069e41885a482df05bc0d6402f91a20d3a00dc01b005d068e0ca82588303096c359405f80be1e820b6c5cb0fae20fa06cc6530c8d017e2bd875e80670bec3eb88108017002c0d1803300be01f62bd873880bf00cc005821100fa144c02f82130ed1017e2bd8033801607c40d381a303e6076416080330a7a1dac0c1833303e900ce16081d903e608443b5818303f6144c3da400b8582002c0ec81f3042200cc353807906c2017a053c7f113c101e6123851303f1017e16081f303b200cc35382430a1e1ebc02f818303ea07ec2bd822309e61ed42ca899f0f61017e02f82c102e61da40fa822306a9017e1a98768806708441b4850f0582002c0ec81f300661a3c0fc81f509e6144c0b981830a6a017c16580790d0a1dea03cc7690ece148c4f0858d0b2a1be4361405f83b20b040f9800b0d1e07d40c1816d042207e41bf8387142e00140068221055a054403f810f01b2029a019c2110a1e0b0400581d903e600cc02f820f00f2086c0c0824303f603ac511421b80be0b040f981d90a1e0844019821b0a2607ec0c1873884370b04107822305961d12107c1d9110a07e4289827480bf00cc108850f0b460b0400581d903e60acc07582430e7a1cec16b805f03f207d4289839a80bf088c123874480670b04019805f0c1d00ce0198211058207640f981f903ea144c237405f80660844160800b03b207cc03c805f041e07ec1c28513021e02843b4420f8066060c28a876880bf002c03c80330422285c160800503b207cc006805f03f6060c0538769020e03ac123405f8362144c02f8a0a806706c416081d903e6086c0c181f502e2083c019421b8a1e002c0ec81f3043619643b382390ea20b5c4dc421b858207640f9850f043607e427982770472132a13bc1b10a7a1ebc3c5876f13c212340ca858d0bca1b0a10dc50f0446132a108c2c10016207c0ec81f30022183c15a80eb043607e42788247042209dc1cc44cb8ece1d4427e884484ef086c0ec82c1056a03ac0f88a268437076410d818302e20b0430781f3056a03ac13b8a0c843707cc0ec800b0436132c32cc2c102e607d434787548997086c3aa84cb09e60b0430782cb0a1e069c32c468593c61de232cc65913c21d9a32cc6c30e1a284c3b344cb8436002c40f80110a1a0b040f981d90f1a1a3c0fa846f83061da210dc81f0022143410d87b5103e0044286821b0f7d109e3df87b48437207c008850d058207cc0ec82b501d6090c307850f043609d40f887390306283213ac5a304ea0e6e0b98a0e84eb0b2c0ec81f504461d1210dc50f0582183c165823904ea086c2bd835593721d9a1a9c9e30ecd086e13a82c103e6076415a80eb0486183c3b581d9030605c410d8277006509d640f80110a1a084a136c4c702fe0ca4504425984ea159c1364213834e068c0f981d905820d4c10981f502e2083c12c4353858207c40d3805d00b60bcc30742138306084c3b5433380be2834307407d83e6076416081fb02da01f2109c16d084d07c60d381a30582002c0ec86a703520e6c12384cb03e21d2437a84d304260ccc12c41f185820764353800b0736091c0d4817103e201f43da850f142e0b04005881f03b207cc0d48171073607c403e84cb0d4e091c11181730dca0044237890d096e0d4c19f8355071611543d287a906921eb2265c4cb05820764353800b0736091c0d4817103e2285c0b981a30a1e01f43428746899707640d48171142e060c28785a30b050e6e0ec81a902e2060c16081a3142e207c0f981f90cb2132c46b84df073624323a3c7410e8e1cfc4c8885689970b0440f81d9035205c40c181a303e619640fc850f0b46285c265858291af076416081f9035205c40c1817303461da447b8738884f109c0d3c1d903e60b04005868f03ea060c3b581d903e60b04005881f03461a3c0fa81830cb207e40d3839b0b2212c2213c2c100fa07c421384d3096213ac30781d90582207c0c1818103e6196446b442783e6285c287817303060604160881f03b201f40f8865911ee13cc263871b0eae1d743aa876114221d443ad85950b120b5c42b88d90d86) (ReplayFast.packedGroup 6 0x16542ae855f0a3e13cc2fe85b48bff1f9c41a4375812617fa1b8c375072615ec018861705ae1d44144876d0e4a1ce41b8876d0882165449486b886e30dc43b48a110b150dc639c853d05b20b6c3b68441028e100c3ae87570e36228c3858665132e0dc230bc76d0b2a00c43ec87248ab3165432d865d0e1a1f542da85a50a3e15621c8c00b0e1d0dd601883930ed60dd41c882d70c0b0a043be439187221c9a2fec8190b490dd6018839306ea1c9c3a481470e42100c16c82db0f7211043cf879311461c2c38486650d7a26ec4cb823906e3176434884410b2a10d423b83710ffa0ebc27b85c9864212a625485a486e314141b888808b1711042ca84fd098e16943fb87090b621af44d9437580620e4c2e483750e4d0e464e587b886eb1d242fe81470e42100c47a865b0cba197c331870d0f921f5431686bd072210d43c987b90f6a165422085b50b4a20bc23b851f09c213cc1ce83750ab615541b28687044612e436f88ff123a06f41d8818f0b1517f63a481470e42100c11c87930f7225c42ca84410cb6197440086050e1a1f5422f85010bf9183644488cb01a5181611e83ab0ff20bfa1fdc9630de50dc61b8837507f5013604886030c0a185c3e4865f01fe0f6418082fd121e242400b8379045a0132303c0310e4d09de2ec888f0d2209da2fec5b50bfa16da29ac44b0a6917fe01c80d6847f18fc11f4325864a0f622fec463131d17e634383ef0b1517de444866b0675167e2838984874f0e9c3d64327864e02541eb40b792c602da2bec73d0b6914e64ea87a48983181c2da44a987f61c12218c57b0e990fee363869712f60f42018c80300610fa628f82230ab90e4e2bb875887230e4c1c885b883e308e40f8403180620e9c1f4409785ae025c2be43e980621eb20a5c449122d0526318801481eb0abc07a82b4806300c42bc824b00610506322870d04e2221c43f4031806221ec1fd4031806201f41fd403187f600c40a0853905ae15dc0a487a705fa19743ea898682930b5c0a084430a6a1bc207ac12901e9025e25484c10ada212a018c3fb13aa14e41fd843108c200c42bd87628063052c01886f10af61174061871b0eae1d9c04b889d0eb5025e220859505ae100404b86470d7205241f485a50e0a1a5c363894887d31184231845f072213dc282888f0d0e06442ff826f04b2097c05c403188c6117416b80c30de21654220857b0e361d5c0188347097e0fa4323864b0faa17d42d288bd09ee141428e40318946117401844c18a46130446184a9024e1eea218c53907f60b5c37884410861025e20084c9012d16762d081810fd216da254c6490e26192c2fa8195098212a4461457d85ae148c2dc87190e2a193c2fa883a801f03b40f4800e8a73108c1fd44318b2a2122211c6c913f90fee1fd878e8837065445c4419832a060220ac203040e102e4b2826e87f70fec3ac868e87f71d2420982d70296030c3d287590f72165422083fb10fe117420584410b2a1c843c9879f1146238c37f831d0f35102e231845d0f4a1c843c982d70f62065425f848d07d2192c1f385f5066a12aa1fdc8470f710fa624684bf032a0f6c42581a304be02a405c83e90bf20cd44b184ab0fa20fba1bdc37b00460d721f7c17f0e2d0c763868645067e0fbc054825904e2062c2b688a50b69052e18e841b0f5a0c7420d878f0d92052c18e83c50816106420d86850efa0b5c20a87a90f360fec3dc44158afa0c7618e83a70f5a0c7643e83f30d920c7439d874105ae1d2420a84230e861cfc39c87450afe1d2a18ec14b07e61b242fb8415084615dc306843105ae0c72218c77f0eee1654218431d8bfa0c743d185390f310c760a084430a6a1e5c3d5879d08c20efc372895f10021adc36086b90b3a167c38686650f9216e417f831d07a118361f9872d0d0a1cdc399872f05ae1d122fec1410ee21dd43bb8773088611841df847510021adc36086b90b3a167c34f870d0cca1f2430685b905fe0f4419b831d84720c7448b45f782961b243ac87a50efa1ee439a844305ae050429ac7db11451456014802b04b1104e364877c8297052c2c0841b0ed5052e0a583a70f5a052e2098423082a03dc1f986c9018614d43c2871f0f0e1e243c183bf08c217dc3c88595088214540a586b90f921ef22fbc577082514d6211841507e614d42bb857b0ec61d8416b875b0e8a1db229ac4150eea1ddc2bb83490efd104e3a4876b0f4a104c3d287210f261e7c29a45e58b2a14044c7409786421f242f2885107a205dc0bf83c3000217dc04b40158d9e191416b819510961c040d187bb04ba097c090852b017217e42fe80150b991d1623084410a2a205a39ec51f031612ca29ac5350f351cc6413800b00251c5e194849c8703014c0878107004a10bc1c047018c8a1c3442140158bde08dc00a46f58ce60d3a0d5c1ab0a661bd237cc4bd0f351b961fa87f28d930a2c2f6461386921d8a307c90f0c1e0bf430983008d67123425f894e8d1f1e943dc83490f5117b6141876a886b117c21a45ad8bda19522b4c3490f49104e209857f0d1d12a62b485ad09511a9e2bd87488d1f0d243dc41b38ec20c840d946858e6a106c398414b841a11d423988e700da052a32cc2fb05fa08dc0a64009801203b444a8060886311840a084308c6718cc0e94613846e233a307c135027e174a306c4611301)) (q (ReplayFast.packedGroup 6 0x82447e41538cf61c641a783dd10fd053638e85c105960b444ad82c1115a270c4168513076a115402a855f0716091c19880eb02a6008408441498d521f9432787130afa0962059c20b0cfd00d600a80c30062025c17b80b300ea0cd401a831910ea15ec3b385950062170425f848d12ae1d343ae871b0eae0edc20e84d702921cac03c814d06aa1d4c0b3865b0cba1b3c36287d504c612ac41f88a31316063c282843b0bf1059e17e81670262113c4a24167876e107426b85c105f60bf41118131072a25120a6c3b709ae1704129815b029a17f203cc5c105960b444ad82c1138601e20a4c13b0fc21bfc38586cf0cca129c1f4830081670d0c00a8031016615ec3b387570e361d743ad8751097e0b5416b804f0e321d8c43f840f115d04460e081b281670d0c00a8097022215ec3ad87670c7e1d3438f872b0eba1c6c3ab80310b8202cc3b1840f02ce05244ad4167880a0c8447484bf02ce06ca107c60301a506ce01e865b0ce21bfc48482cf121e0d44451898b041d059e38689b4829319f403c827907d9046e155810681670c8401e8405097e12343ae87570b2a0f141df833703660d3c44486710cf619cc367870d0fbe199442a886313de059c48480b282230d0c01885c105960b444ad857b0ece1c6c3ae875b080a00f431f874d02221d8c207867d00f2013439540798e3a22b4160882d076a115402a8481091611b419981d700f10136202804c82230c8425f848d078a0cdc0d9834f042219c42d88978802b025c27a80310b820054266811b0af61c943a88421022200c41db875d0e361c942e0847102921cac0f981571325053621989448293165422587e10bfa1c2c11184ca82231d7438d871d0e4a00c423881490e5607cc0ab883f114613cc219848b090a0ef422e887f0e32199417d890f044619642ab81110dc905263ad832109921d7438d87570b2a1f8436086ff0e161c143b181410cca1b1c2b8825d04be183c1f785d0802b025c27a80310b82046c2bd87670eae1c6c3ae8751097e005417d82fd0292088c098875b128a135c1db84330bf9052625f80150b2a00c423882fd121e05340a487e10e5a0c4432c414d864216540a6431190fe044c38c864f0345052637f81490e15053619b82fb05fa243c36088b3046e045c0a640978de2025c3df422985ae16542d3898502da1bfc3828137028608a4322870d0d8e17642f583fb0b6a1b84194817f0762139c24f404d8276112c026894283e71bfc385870d0cca1cb443f41c184b6165432286510e1a0b7415285b510fe10a433f4097812e01f20d0c2a302ca067a04bc5950472151c04b402791b20bfc29281370286009c2f2843b0b4902ae11c84c70cc2186c2a4865d0d8a23ac136865f0c5a165446c8525004e169421d85010a4200c423880ab0d0e19a434086270d160e8447d81ae804f131c11c803108e21c2c38287070cca18c434b86c70c360bfc4758549026e050c01381c10056016431281a103e60c4418a84988743131c32d865d0c8a1b1413688eb0ba202b412f827083e71bfc38586450cca18c417f88ff026e050c1fd85ea812f025c0f940ab8b2a08e426388d90a4a1484202803d06420f4c45f817707420ea439985a508761a043fe85d1026e02aa399c6ff0e161c1438686650cea21fc17f834f115204dc36a43d390b625b204bc733012e00c423884a3019b13f411c85950b4e1c2c332830112121c1436386970c620b6c16c82d7098e23ac4338027038200ac4704027804e033406583d30e6d151e26385468e6701f427a81f28e2b03b4397810883e708e40f982fa89eb0b5c256c9fd02370a144464097895a1d2c3db87b3012e046c3bf44e3807a0702256c4ad00f9027e2ca850105ae172c04f82fd0b5213d411e8137134512b639987be8193065416b8595006211c439d890f05fa242409b85d90cde1ad4064873d0dfe20fc2d484490ffa138427185b50e321c5432785f503461eec25680b509860ce239ec6450e0228640d140c988760f042d486ff0c8a068c06480c510d51cee2ca865b0cba191438687010faa068c2da85a9016a02c4293844908761fea399c57b0e661d9a39bc03b007a217a2a3c8e50fea151a399c23913e51cbe2278455001d1cb648782fd022e196200ac2d70cb6197c32286cf0e0218b40d188bd07ba005238fc13b0a691c5e3f687d70fc1084e22a810e833b084c0ce46b7898a1ada387c4fd0642169c38286970d8e2722372c53300c11b061df83f70d8118fe40885070c7d061e22488a88307061c0c180128d9315ec3d8452d9022141c0be852c8d83112c49287e08d6f0c8427e895514111a4626d88048d1f12fc3a446858b4e18fe38286c710b108461df83f70421181e4e98726898327c43b540a782fa13fc053446f828617aa1b8c6450e1a13040c042f98cb61914328846f08d10aa62748429055100c61d383710ed600c437840ab811e02ac17c4371806206e62bd881c8063181c17b859500621c943ec86070ed6181c17b82d70ea200c4392837105121ce416b82db05b21d740dc46078c0e18fc4e546638e1e1cd231fc3710c0e0b6c16c82d70af61df43cf82810e9206e6201814708820d24451870b0e0a19942ef8697121226ec41781b90052035230ec74f07221cd2303c57b05ee181a1b8c2f706e100a6014861c8c2f080c10389aa8bfb) (ReplayFast.packedGroup 6 0xb4417d865d0faa0dfa010c0250a7a02ac06585610eda1c5c39580cd02ce1d34160800b115616143b3871d0b121d443b583c509fa0524496875b08220cfc49c836f06aa00fc1af837b06ba0ee403d80210701052626380cb0472161c2c28563080a00f40a440cd8a7a02ac0658239004a1d743b685850b1603320a4c321093222fc36686cb0d8e0ea4332861f0dce0bfc1a78545026e149436a40258a7a02ac2c489c50af60094031c2810e91009629e80ab0af61ee411c80250f020b4417d865d0faa285450340258af614f405580cb0ac21ee438b873504721e4c391872111b615942b182bf0292059c3a7861d0016285426380bd0026060c029882106aa018c0a5879b007e009418d84990d9a1b1c33287050dce0bfc2d28545026e10ec2f2414b8e2e1cd43918405074a06b43d684330666043a0a4c0cb047214f405587b90b0a162c0a540cb8c0e032c2c484130c0e032c2c484228227044c473856d04e1026604c81488343096c2d081a1030108d638686450a4a0644205422b8e1a191408e8119106a09c2065c53d019500661b38018814f08c405341fb8b1207ea0cec58d03390886481827682530b0409440b78a2a02da00cc05b003108562c78574814f12fc053421385ce20920fdc2e10b39071e18a891280130b0400441a585821c520cec4bf083505be2c281fa82cb0b043974163805a0e3a007c2c1001d028e16480a2828308540b740cb8156000c3ac40ab80061ee400ac003002a1ed204fc2c102c500560a080ab0e3e059c00a81b100061e4c390879f0ed6032c3c082810efa096c16681370286027c3228651033a06040b28836813f196c37f809e833b096c2ca86450ca21c3423482a5106e21fc2da8623015a0aa2065c0ab02ce000c3a7876b02821c7c39a82c9002a061439180c3006218741408a1502c604a406584b909761ec40ce8333034a087c258419d85920424087808900a61cc2065c0030ed60a04065877c8253002c391844f08aa1cbc003801303b6014c15a81f502520dca0b1c00b0e46270c157893d03ae076c0098333033a001a065c5950362000c2d3816302da261437f87050f62191434f870d0cea16d428f854101961e6c26a88b704561ea20d5c1d70441067602982128283050400a4167846a00ca0a0c0030ed60a4439340ab802a0b5c00186050ed5005600187b9000600543da40278e5a16da00ac0030e92050400a82390b2a000c01884710f261c843cf8a15098e052c055802682971e7c066414180061d2400181410ed5052608780530025050639381f101670a0c3be40439212268c4514015802a000c3dc4015800600543da4035889214142d2401589461ebc29189ed0472058a001c5770de206740d5801509b200c414c83c5006a0a242bd87510ece02cc207800300620054144857b0eb60c840d58405081e0f6c38e875105ae1c7c395876700860ccc3ae871b0eae165426c85c10a7a06c40a4874d049a052c38681410b6a21fc12d851f08ba256c50184850be6113c416414b880a0c8447482d70062196c33886ff05fa228c4c58137086611243348097091619ac063839d067a0d320a4c2d71022141c01986ff0e0a261411381410d2e067c2b9825d134a0f52059c03105ae0054021859509b21d8c059814b068102ce05a84af0292147c406822a812f0b5c2ca80790cb61974322870d0faa222c12c85b513161124059407985ae16542e582fd0c2e025a020c50700f204dc4c24035833a08f401885c1002a15ec3a881ab05ae1c7c395859509b20a6413c8041006a0edc0b3865b0cba1c343ea85b5107e147c2798554806b1d4416b84a300620bdc1a1875b07ce0fb401a863f08da02244ad874d058219e2020c71b0eae128c01883c50ec60c6403a875b076e0d6434881c700820e0a13cc71b0eae00c420e840f0eb601d43b1423d851200520cec57b0ed215ec3b681ab0af60054144819c8467101419084c5139212640478093122508ae1df83f9016a096442e83e2835715ec00a82990e49067e09b846e833b067427e8595006220fc37f870b0e0a1c343328675033e16d443f82fb05fa149429f854108ba08f409b80cb0ece1a7c38d87510eb60e3c20e831d143a1d8a0cfc2d70ea1067600a81b102c5061e1fb885282c712ec29184fd0b2a20fc4f489f3124e1bfc11e822b071a1b3c38688bb0b6a00ac0b182d70339032e20283210e1e032c1a840158aee00520a6c9430f9e1f8a00ac0150de1025e0a1823e80fb196c3964015802a01f203cc0b505ae165401988110c2e08cc37f85d30c8a1884432825904ba067a03ac2d70b2a26a435486a10fca19943ea871305f60bf441f88a310fe16d44f7806b09c2061a01ac3e707da1174054887f0fd211a200ac031012e0bdc00a80c3006a15ec03c807505360cfc0d5876302970fe41df83b7083a1c7426685950b8227ac3958333128a1224219845d13ba16a203cc097002a00d406182f710ea15ec38d875d0eb60134395803d080a1d5c26684a30b2a00c429e814d081e1324190852d11d21d3403c827b066a0d3c338867b0ce61c3433286c5111616d417d8839029505362bd871b0eba1d6c026872b080a1d5c266859500620f141a084af0a3e1324190852d11d21d340a685b50e321c4433287d51116242417e890f1316112409b87fc842317442e78635054e)))) (q (q (q (ReplayFast.packedGroup 6 0x15fc01740818aee00ba03ec4ed056901362ca87d905fa0bec09b8143044e17bc2ec86b1009a0eb440d4075918627bc11f404d8a1613ec343402f805e013403e811b00e901f63be8589006204fa03ac02f0f7201343d687490f3616543cf87210f26238c09f404d805e01343c0808108e204fc0d8802f0f720b442ca879b0f3e1c843c9802700421014190891b11d2046c3be858900ea025c09b8143013e05b42e5850509ee196c3fe870d13de01f204fc58900420b442ca809f00fa1bfc4088035131608fc2ea82030d620eb40fd409784b60b442ca898505fa141417c40758b12101419088e91236008416880b500ea020c02082cf012d027e0108595091a12f431f823f13de049c4e34083877e165432d865d0ca21c343e487d5123e21fc2da88071022119c0478093042102060268781005e1ee43cd879f0e421e4c01387490ed602043be85af03e2162426482d1080a0c84064822911d2141427b8110810309a401785af005e01343c082d10f72009c059874f0f3600f426484710b2a1e7c3908793080a0534190873511d20b240d986510e1a020404f83db010604c409b81430146159c2b282a50732036c05d8433021202344a640a38b2a21fc2da83ad0d5e1ac433685ef067a14a407e85d481070bf44c6865d01761f5442a82a5006a262c04182610f8d027e013802f0f3610143dc879f09920c84390879311d206cc38683c5007a0b442ca80c30f52236c21283bf10fe16d41cc845d08ce10cc224809f0262120c1ce83510cf619cc33286c50faa243c41c8042813f0b4417e898d0cca054a040c405064223a401e84c90b2a161434289ef10fe141427b86690d5a067c17e898d0cca054c09083ac809b00bc3cd804d028e1dac3be81b108e21ee40a485af002b1d3c15e81850efa162416b80270f720bdc00a871f049a1cd430e800b013e020409480130146014c45841498b120b5c01385950f3e1c84408859f02ce00cc37f81370286089c38680590bde21fc2da86df0d62052402083b106c60eb20a4c63f0b5d051e026811b805e03a6140876a809b00bc013804d017b030c17b829e809b00bc3b5802f0e921ee40a380e90f3616bc01380b30e9e0af439180210e3e01343da87350c3a0bc417780bd048e0ccc030818300a2046c3554147805e1dac165802f0f361d243dc85af009b13243cf8721004e0c84026852d026903a601780270e92030c17b80e9053d02060b28080827f092c3d241358e9e1cd430e809e81fb0c7c282834f125e169a074c02f0ed600bc3cd85af11b61ea426487b90b2a1c8c00a83210ed61b0429687350c3a1d3c160809f05e20bbc1238061066601440a488b1020d02de05a80b6819b16241b840b78c8a1a7c05b40a5814a043a017c579005d02de4d78864805f00bc2bd87610006162405b402f805e009c06685630aca15ec3b0871b0eae1d743b6875b0e721d9401e840506421324220814704fa24cc34e86990d2e0e7c2ef87cb0d76101c1ba839b093210d404789ac805f00bc4ea80030b1215ec05bc2890ea100be01380b7005e03342b085630aca16142c4857b0de21d8438d87570eba1d6c39c88ab0ece1d44190817f02ee00f420284c9081e133413d8335069e19cc3e486c50faa0f541e88499006a023c21d84f70f8d00be01380b7019a16142c4857b0ec21d6c39c88ab0ece1d4401e8405081e133413d833506421324017839a819b000c4ea40b793aa00843df402380460c5a013c027016e1daa013c579004d02e611682370c65009e05b80270ec1003e22b8451001d02de01380ab93aa16ba050c4bf130502662bd87b4810f15ec3d24027804e162404380270b1212b2013c0030ed6009c40e40958b6a16dc1d8836309d2139c1d68837077e16b203ec25b0c8a19443868181106e16d410584e903420ec431386e0804f000c066877d0f3e1e4c39087270ed6008401884710156165404a878104b60a4c04c873500fa07cc05081570b5210cc22480b90e9e0b2408480db13160a940e086530cb61c440134099816e026205cc6fb137a070432d409984b6165401085350fc204d409f86ff0e161914328870d0cca060441b85b50b96080c381407d84b6065442581fb0c8a01f204ac003019a1df43cf87930e421c9c3b580210f6a00c405582a1052602e43d880950e6a028415f815701661d3c2f9800b034a026422a844f000d02e600187270efa0a4c3cf87930e4200c405b873501420afc0ab80b30e9e002c0d28183013204a404f40b78b2a14d422587e1026a04fc37f870b0e0a191438687010cca1a5c42581a30b6a27bc307825f0a4e17ec05b80b8812b16540188471004214d422587e1026a04fc37f870b0e0a1c3433286190d2e16d42db85cb040e17bc02c85eb0d62184436f83b106c6139c1d683bf0dde097c4b180e9012a0f5c00b80fc829306940c140b78bd60efc05b8327115104662828498819b000c2f68726816708b401940ab85ae27fc055872505161daa055c283050a1c9a043c76b01661c9a010c0ab14360082040c72301da24f415a821703b60ccc179810b034a04bc02a8087000d00a608c80810051032e2c486450e1a259443240ab8afe0082012c3f91112035401e803b02c5008629e80ab0b1200943b5875100420a2439c407b89fa10140d684490465008629e80ab004a1db411c80210f02) (ReplayFast.packedGroup 6 0x85e1db83a6842311b41d3420b88f20e9a104c3b5074d081e22a83a6840b114c1d342038b8e0e9a100c5c5074d05760ae83a683f7105c1d341f182da05220abc157082207c20f9c41d074d033617080cc83e305b40c7c18f001a017a092c32107ae15bc08840b7857202da007c0ed001d01c603881250211069e22581a700c507b60e182b083d70ea436a41e787f2222207ac00d03b2002c07a40bb88c202ea0a1c1e10a3102860a180a08147050c051401182860042011c143004505460a18150839b050c1b441cb82860daa0cdc143033504960a181248387050c1a940618286018200cc14305820df41c2805301d6040c1b482ad03fa1f0c0eb801900c1070623188e708e906ee20483e680bf017c1f641b988ba16f2080c56d0ae621b203bc4a300ed01d62518074819b033408041b5908204020d9c5f3020106a64148100834b274408041a1916e04020cfc93b0201064e4698100831f08740804185902604020b6c33f020105a6299810082cf14bc080416589a204020adc4a309b9055e269810082a7133c080414d896e04020a5c4b30201052625a8100828f128c29d4145899a04020a1c71d0af61c8a09dc03d101104de190896e826b0eac099c23b0a9102564c780950a8904063648766801f003c08440a182a202840eb810103f104ae2cc84370b4904a628186e8824f0b9c11a41218b421ffa08fc0b10266034208ec443101d02f634b80bc82371b1c08840a580a60292088c4fd098a1262037c145007611dc03781c281fb03f435940dd8b420a9441b80dd01be072a086c9d9102d03f628387c480230cbc195801081f714240f383790941033e2d086408197112c2d28709012217741ec40c981260c8a063c4c309c5031609582b080ef01dc02e83bb13b502f635d8014806311042c4859508c20efc04080b50bb60e5c17482e7028a1aa435085eb0c9e1f244958093006102ee09e850e8173165c27b85a4816f0bac0f640b385ca0a9408e85b6815f141c2e440a386a626c2050c2c102a2075c502409f85c60a8c10485b4812f0d9c1b6851a812b16cc2dc820512fd020e08a811e80e30434038810880f306e4260407587d6178c1f8406381222732026c389000d010e21f83248083117440a4031934a258c01885e8806712fc359817d03d61b32018c56302d209ca017c45d072d00a613081cc804f00840e3849d135a1262010c43b121500561fe87ee8007000c3b5857f00061dac2c080030f4a1ee401380150f5a1164018401580061dac00187a500421ed401783b70f72009c02083db081a00a4021877d0e3e1cd4031874900661d3c00a818505921e044a0804d0f620cfc49d867d000d013612d80030e9200843da874f049a00bc26d80270e3e16242ca879f0f261234026865b0cba156432286510faa098c21d844905be1392026c25b004e1654001879f0e42172c17e82cf028601d411f87190402195c15140338b12009c010859500061e7c39087930b3e20440198227026e050c0cf86ff0e161c142ec870d0cca1a5c37085b5009a0d8c21d83c107621234377825d12c626940414063804e000c06182f703620a7a021c029005e10341ed80030f4a00843da83b700861ec403c806281070ca44154079804e161438f848d08e2000c01087b50b2a1e7c3908793005e0d1c05984bf012a1e0403c865b0cba1b3c36287d504c60fbc01a88a3131610ec340866d0ba20ce44344079897e12340138909121e0bec16780790dfe262c04f4079805e0d1c00187210f3e176433783390d6a16142ca86510d9e1c340c984ab10fe149c0c783ad017210a41534029805e10341ed80030f4a00843da83b705960b4416b82d90f021df402187b100c612342c280030b2a1e7c390802f068e009c25f80a1026a04ec3f0809108961bfc38586cf0cca177c30c89090602183c07d866d00520ce406781b50955010e19f8939099e06a41ac835f00260cb44e7404180061ee4010879f0e42009c3d488db07f2010c3be82d7016a020c0d88041002a01e2041c043000602f401340798f02096c23488150c8a119c32d80788083009c05a82d700061e7c390881100821bfc32280cb016e129412c40438006018c001847100421ed40178027012e1c7c05980950f02000c46d80270e3e1ea41df85950f3e1c843c980430cb6197438687d5123e21fc01a883f1316119434080830652124c13185d08087000c46d87a9077e009c1fc85950f3e1c843c98909121e0bf41678043033e1234051843b089202ec3fe40958e9e1cd41db872306c21874005835502b6094c03f81a5007e004a021c00311b61ea401085950f3e1c843c9802f068e009c484890f05fa0b3c2ec85d302c61ad43708095006a262c021409587f21bfc382869f0e1a1a5c4448095015e031413085d10652201a05dc98b0a4e26fa051c86b0dde09844d2409f8b2a000c3cf87210f26009c01a8042812f000c46d87a9077e009c1fc8595005e0d1c16582d105b60b643c089eb026a08b4050881102fa1bfc385869f0cca18c4484830102c6222405480c70375020605a83fd08c2025a001c577010215ec2bc800280cb019407f40038006009a040c5790af60202001c7610eca1db422c8002810300bc01380c30ec2008400187690b0a162445587670ea20a2413a402f810200bc3b54097843621942ff897c805f)) (q (ReplayFast.packedGroup 6 0x1440f6411187f2183200dc57b0035032600d876a818b096c1708836816f0834156827c812b168417084190fd216f2035c4410b4900d62c482e905160a6c4d0401b80f2275401a875b0036104430981f2809f0c842ca84fd035a16942b7811b0e0900d60018755018a08044ea80350e4a101403c87570e36164c14a82870b221ce43a8803d0192191434f8111022e0e7406e86030c5619cc37e833500d61d8c1cb80b7009e11743b4815f049901ae01e8405031e0fb40ca80a9018e025403580d481bb132420283210f921b1442a80dc822f00f42648405064224cc1a886730f921b1442a82e2822300f4264840506421d5c38d84330892112c395815d04760e741a886730f921b1442a82e311f2009a064c03d0992101419087570e3619c406483510866112c1ce872b02ba08ea064c4c9080a0c8434986c30192037617183d0818b000c179875481730c841df87c90d8a061c1e880210222024c0478449038d02de19084c50b1e02d41df87570e3600f44a68093011e0244395815d016e1a4c34e86990d3e177c2f887cb07c203541a88111022e0ea42b882ee816f0c841df83d10866112401386c30d961a7c30f83e106a211741ce82468167094416b40b1807a131420286fd03d60d4203ac2b905ad00d600182970ea9009638987050b120b8443f85a508ba10cc11f401b8036000c3aa401b8eb6009401a82170b86135c37882870ea20a5439c829700ea006c19a88b50db21b3c32784190f0202c436186b305ad02c610b84d70b86094406e855d09d602dc0a34075842e170c26b89d5050e1d4414b8725052a055c062815f0ec61d4c126825b05c2010201ac75b004a275437882870ea20a5439c82970e4a14f43ab871b08061104095876302ae16342ca80b3015202c403a83ed08ba0cd445a86d10dae1b4c3ea86bd0e2602e401a82ad041a0882059c59508061d5c38d816305ce0ba40c9899d0c0602ca0c9c5950882100c323864d0faa182435e80b9006a27ec11041638b2a163422081a30c8e192c32487d50bea1c4c05c8035116a147443f412b8eae1c6c01840b393f602560ca858d04e6068c12e82e705d20a2c14f89a6804b1bc44ea8769052a1ce401282870ea206544eb8441040202ca012c6f1052e1c9414387510eb624b417c80b50ed20a5439c84c70b120bdc3ab871b0b2a13f404a820113aa0fe40d3872b02ba04ac22e8467047e0934219839d0b4a1bfc38587070d3e049c2ef861b111200942a4806b02c504ae1df859509fa069c1fc80b5098e16241cb81930d421f9430086c30dfe215438988eb0a0216942db85b3041a10ec174852100d2023c15040958b2a02d42c4808108c20ff417382e90b76058c1f286a10d4a1f943ea861b0e261694095844501290be614a829702ae1d8a059c19513be02ca057c595080211040be80ae85e701e42ca875713aa1c6c14a82930e7103a6074877c85e3168406642ef853609ca172c141055d094e223880e83f7094c0fd42e38ade0f0c08cc119004d092e22e824a85b70ce445a42d983360c3a102c20302ba08140fd40b3832a13f4263859502de275c36786d308661b8c38980b285af10c43a742d5877e0fd42308192802f266437f870b0e0a18f4363801685a316042b440bb87fa02ea167c3f90a0e27d2166c45d049903a607487488577080c3da41b5857606d41a082170aaa157418189b08593091c11f8217084907ee0fd821704750b060978344857f057c12342bd842e1552156c2ad08e909ae0c5826b12ea052a156c06d08e5098628f814a80d3034403480d281e307b4078806082ff070c18740df82fe20f206ec4d704c102ce29188df0a8611741ce823c80cf0554108824c809708fc1be824c802f1c34328859509fe05f411884c7127e255c31d80e7124623ac07d84a112ba15c42b780670c46005c059898f0096037406f843d0b6210aa06fc0df01c20a82154c16d11250716116823c82c310e40cc414582aa05840304077832a00f409d80c70dba05ec112822f04c5006e1ac835f00ee006a062c1450b860a54143829702ae085c0af824d047610b40e28395068a070c18580c480e303bc0384253842e057a0ddc21702a608b40b6815f04a608ec1af8891139d057e101816102aa057a008c16d0376054c00842a782c2095c187406980d2053a0cfc0030f1d00c60cf803081bb067c06e4199833e0662013c19f004d0a860cf87c680f7067c03d41c7833e071a14fc19f12cd0a6e0cf87cc8097067c0254299833e2542149c19f11c5053e0cf814e8523067c379428b833e23b2144c19f06c90a160cf85d48507067c3344281833e1a1a13ec19f0bd501660cf805884f7067c2eb4279833e174a13bc19f10dd09d60cf86f684c7067c3e9425382da08b41ac419f84a61e7a008c21703f608e40b6819f00220d62130c2170abd094e2bd875c82bf01840cd81690ab9045620f815f047502564808094813f168404f40b38b4202ca089c115022504ee261813a824f162409340818b1e0202115c5890455033e2c480ce82431624090424d89120e9a125c483074d091e24383a6847f12141d3423d89020e9a11dc48b074d05860b083a682ab05541d3423988d60e9a11bc44f074d08d622683a6846711f41d3415f82be0e9a116c40d074d08a623f83a6844f11ec1d3421d877a0e9a10dc3b9074d) (ReplayFast.packedGroup 6 0x228415a81ed010e0bac181830505da087412680c1084a002c0528005007e028406c807e8017006c079808b01b2023403f80370f721ea43be86070016018a052c1cb018e0292067c7b90f52181c2ca81a6813f1e4c390879b0e92045c303402985c21944386809f018a00a406781d10b9a1b6a0d4c45d015206a20f3c153057907861ff887883bf101401e8919109d052e076811a81ef0b9c17485df00d1015e07b8056820f041c0a541098212052a0edc2070295076611b814a80a7014c0a541d7858a052a077c0ef02950416082814a81d703ac0a540ed81da052a030c40500c102de0e080b6803f163c00f40258b360092011c589004501a646a806881730fdc05c41d385ce10520b0c203057d02562c28094802b163c00a41238b2a048a07fc44301fd00460088160805f131c017411d880604720e6c57b0c39071e00d82d2822b15ec08a41ad8af606b20e2c01b0f3506ee00d8720836f006c3c940ff812204f407f41b592d6169a0d9c203054d06b6147819e83570a6c0de410f821e052a0d1c72703430a3c0644161840606ea06bc49714021a7434b85df0d7623c40b08252819704f42018091019621c418d86030d72035c1ad8252832f09fc3be4193888201e200cc33b092200620c7c075055d062613f80c8830f08b411c824c830716ac124841882f7006c264879a806300c40f882cb05c9056615182a503a603840ac41698036157c2ad815b02d105c611c81c482d70514114853082cf123c27c849a82bb006c0cf4159851218da0abc5e10dfd05460ae814b80361cd20a4c203028a003a038c7d50d8a253c283899480c300f4030807082771b143e4885500c2009a095c19702d502fe11d824704721092036c06d017d02f605e889680430c8401e84050c5618bc3e486c501ba2154304802111d6245422480610541048e27e81a681630c84058400f801e0b5a07ac0f505ad025e0f08096823707a416b411583060b5a079c1e101e5044e41182d6821b073416b410b870e0b5a081c1e109dd03660f782d681ab091416b40cd83b60b5a063c1e10a35014e02982d6814b076416b40a183c2077a04ec1f905ad026e0fb82d68107143416b4081849e0b5a03bc2c305ad01ce01d88f280e3065401e813b00ee031c36e817b034608bc11285d1010609e2030c08f10ed01560eb82d680a307d416b404d80b20902018c16d029206840c5851f081500be11889728057096c3ef40238e1a191423182e9124208ac0898122803f02d44d285f680332694335400f84a20ae4187400b8d2a002a004c01b0011002e05a83f901a500263b58195097206dc26387b509921e6c01780090016062c3c082e104b6000c3c78589001d00561df80b510ca0fe4375400f851e1c9c08d80b510ca1934321858102921e9419a81e680170b5c001878f051e1c9c0d982510016085c2af85110a261ee400380510e6a16043d281bb0896024409587a880170b5c001878f051e1c9c16182510b12062c015800b061e07c409887a908c20ff405a80d50c02191434f870d07c225f42b5810280170b5c001878f051e1c9c12881c30776157c288800b0f71002626387b500061e3c10181b10316065425c858909921e6c01782d7009a002439a876b001e06dc001878f051e1c9c09e81f10f520ff405a89590029002e3c985810f4a00c408d400980061e3c15c81b304a2002c03080710032001c07780090026014c0fe801f020d002615c893d03da0bb417582c700120e440c440198572094402a884d0032062404d84f08033094415c884d00aa002c0098023003e25a400c810680e3000c3c7800f057206cc2df87b909e6144c0a580070596270a030c2b904a20182007c2b90b7e1ee410182510866111c22087350f4a003c030c0a102a20c242a681aa801f002c04e80a5001e004a026c4c70f6a13243cd84b90ed6000c3c78781040606540c581f10f5223241478726805f062c0ca84b909921e6c3b584c70f6a020401780030f1e080c2df87b90a0e16540f887a90b021e9422085a505aa1bfa017c02f0e6a1dac001878f00f2013439381f10f520b4410b8114809b046c2ca80030f1e0b3c3d280bb03f500be3b580030f1e01e414781f10f52168c0f080030f1e1c9c05a8061009a1e041708469021a19340ae82050592190c01787a4809b0b140f682b504ae0eec0ac855f0216025c276804c80c3000c3c782c501b603343c080eb033603bc030815102d207741ef406181d6066c16280f7061e0184155866304ce05c2030c0eb03360b14087807102ce07742ae807300c103362ca825b05c211a406c82a480e30b1403880eb000e066c1d983890abd02063b584c90f36131c3da84b9032a055c39a807900061e3c219818b0b2a141c04082cb05c21e0406682030b4a1bfc34f870d051e1c9c08d81038b1211841fe89530a3e09aa066c0030f1e0b14158810301d60b62040c507086616240a58081019a1e020a5c59500061e3c10185a50dfe1c3440b85b50f52147c0b6814a8103165421980030f1e16241478727030e169404086ff0f521c340b682610b69061e1028237040e06ec00381670369033635186ff0b2a03320b1c167000d055e3b584c90f3606dc25c8195031616bc3b580030f1e10cc0f887a9051e1c9c048812b816a0fe44a58896823707c43d440518572057411b80ef0216))) (q (q (ReplayFast.packedGroup 6 0xcc2ca834709fe0a3c13f87270efa1624021800d0f520fe405a801f0a3e1494290814d066a222435486a10c621b143ea807102ea12841e78038803f002c2638231005e007c376863102e90036116816d00be053400680ed02060ad200fc0b507f2002c01780470dc61a7c00f403987f208c428085a508760a0c140866b0bce18e419d81d511120444354803b007218f40f240478b12002c263823109fe00bc46c80f70dd9010e0d8818b0282226c04640338036285c00580790e421e4c2ca800310fa13fc3d2844100d61bfc38287070e121c34363861b0d7a0324014817d098e04a4073894f11d604d40178167074615bc292888f051e1c9c201812d134a02da014c00310fa0324010c28d0e91002e21380c9003616bc00581c5008601e42ca85070172032401480790086057400581c501860f140528033064206ec0db82030036141c13f8151051a27fc353817d02f600f425080210d7e1b7436186cd0d9601cc112869f0bbe187c1a886fd073a011c1ed8397084a0b32023c33d0daa19ac4d281de806706ec0db8507097a216436186cd04fe0a3432285df0c6227fc03086a68017006c09f802902ba010c061801b00f2165428385a30192002c22580cf002203f4060400b8052085c0ae80430186006c03c80c904fe05440eb89ff0b120a34353804702a600443d4805b016a002c0b0845d072e1aa435085df0c9e1b14234878100660284138403382a2080c17b82cb05ce0ba4019807f00d1002e014815d0406006c03c85a30016076c0ec816303cd011e0be8029042e057410180790a0e168c29b88450a3e088c2ad830f00ae001404b812f00ba08ea021c15d0036068a015c5a1005500c63868645024206a4234402d84d200b2014c0c90132031c30380c9003601e401480310b5e111c2ca80fd10221c143638697003602ec3d48507078a02ac0a9816d019500c600d80c901d216bc2c480790052204438486bd0e0a1a5c38586190dfe1c343838447018e181c09e85950a0e06ec0db84030122279405c80ff023a10d441781c10202010c2b78049008e0ebc0cc868d0d12174413d8179039e04aa014c01b019216bc064800310fa00a413f89fe8053006c0698079015e1e6c283859500d61c1436386b30d2e031c30386ff0d3e1c2435e88730f52054c20180c9000621f40c9882f0e1a19140be84a9065206c40eb82690b1200c42c481bb036e1e0412d802881a7032400180c110f9031e00181a110f9030614686a681031ca4040810d01aa03ac078810700a6004a020c0410f5102e6048844b080a0c8449a40ab8f4a1e6c05289488117131c3d483f90e42030c3cd8425007a0c8405c86a10ce60e5c1a8845d011502a62bd81ad0e4d028612c85710012253a046c17d037a18a431586450d8a287c4a7408b873a0932043c17b026e0712041c6c50f9215bc1e183ef023101fe046810880bb08b41a24057848e00142ad403f83a60132019c0eb02a20b62016c1530061007604e809b003a015a005c143000b006c0cf800500ba0322002c0c90726006c3dc8203070a00fc0168083000a002c3a4827f0efa065403f81c708b600cc0a881d711dd01fe2798433085e025c089859500fd001601f800b005a006c34782cb060a0a3c13f8083003600fc0058217005a080c27983930b0a00143a48187144a27fc3c98607038e065429b89610d6614ac11786c30d9a1914318826f04b2037c12e8262810700fc005802d08660e4c00d82350e9228940e3859501f9017614780ab005a006c37c80a509e610cc1c9801b0f721e6c2ca89e6805b13cc21983930036160404380a1011612e40b2802d010609fc14789ff014a1ee43c987210c0e1d243cd817d0042037401e81bf0ce6062c37e8335034900b61c2801b000e160404380a101160e4c14780a50866006c0b284b9085a076402e87b9014600b418983350c0e1d243cd83f10122037401e80a9041d029600d82430c0d028e00d87b90f261c8430387490f360374190803d0de901761c9828f0b02017404340a18b020044002408b851e0a341018581010e00fc21983930036022c2ae839d0f72027e00d809e8117006c1c982030b02021c14680b30f72154c0cd8433000a019c1f985950e921e6c0bd89f8807f0e1400d84eb007e08d4003403f89d60e1400d80070a9a021c03c815d051e0a342a7854b0866006c21681d90f261c843038749012200fc0af8005049a061c1f9879b007a05ec06e83210c0619cc1a7891101a500fe0ae828d003615343a4827f0efa10bc21680790a9e13cc219803f07e609341868305028a08642ca82b300ff060c3c0403f83b21534043815d051e181c048828d00361d2413f877d085e01e42a7855109d613cc2198005028e07fc10f8219007e0c341598781083221c4323403f8f26061c187879b00ee21c408086470c560a62005c4db042e080c12a40058406021c01f82b7000a0db40ee89b101460514176821d068a002c126403f851e09fc1c9803f00bb13cc00d80ce807f0e1400d81d9007e020c003405b80361ea41fc8606807f10cc1c9801b13fe1ee43c087a90c0e1a8c170825b02ad00de02e805b05ea06ca005c28f003610941138233070a080c1c982b7000a0db427589b1014601f422d8303020a15741ab807e800b0e1415b8203051e09fc1c9801b000e10b4217823503b2) (ReplayFast.packedGroup 6 0x24da009c58900161ca40c08011805a1e02007c08f01261624002840301a611042ca80030382003c248817704ba001c2f486c51131003e04780930a0a13dc0028403088216544d282a108be02da003c62b0c8e1624002800b00de00fc0d54005942e14e4063801b002201e42d18a170016000c43e800f000a00542c181510e52073400981db03b2001c0668307031d0056064878104b601e42d1800310fa00141018a15005e1c843c987270b2a006426388c7003a1e6c00a87a9002e180434986c30dc61bfc475826d0b4a140421d801f07960f1c1e68915050a0a8435880ad08d2191c32480850e26038c1d68120803f000c43e8005005e01e413684c70b46080c50a88eb04b6165410987210f261c9c007801f011e0f3c013401f8b1209dc4828275029e192438988dc803b096c2ca8213118e0b842c48405009e10ec00e86470ce60b7c43280b0803b101419084c700610066001802110f90016134800310fa003c0a8800b0e5200a40d88005053a073400981db03b2001c06680f50296046c0408115020a0142009c10f0212014c07680ef01ea004a002c727000621f4007815100161e04170825b0032007400281c7003e085c12381870081007e3c08019001600740e38005005201e450b800310fa003c0a880a5017e0e7400f40198032032200ec7810052000c43e800b0166007410b80330abe1b640a9864f08310076001887d001e0544005872901660c3c01481b104d201e4052801f073a156c2af801d02b6076c0ec8162803b285c05f8247003a0b0200fc7270f3600f4190817b03621c843c9809f06a2112433d86730bbe04ea00ec00310fa002c059824702d2084417a401980521c843c9872700f216542d18099142a231c00e8347002a1ea400b80250dfe1f7200ac25b05c20efc00f801500320852012c0790132007401484c70b46285412d82e10b121e4c393800310fa003c0a88017045a1b0c371823b004a09b41ce864902660a4200ec25b005201e42ca8213118e131c0d885890e421e4c3938a17000621f400781510f36137c0458321080a0f6c027843b003a02c416f864700631f24362808300f5007646382f10ce1003e00d800f00231df4064800304fe21f2007c01b01921c9c04880d300f20044001887d0016003c00e8031040600140e38037042e05c402d87a900c602d4349869d0d3e177c1cb80d108ba04c41234037803a002c008807901a61c9c0078031038e001450b800310fa080c04887210f2606c422585a3013e02940bd879b01460e741a580dd017e180c4e040318e4e02442c4844b0b2a168c001887d001601d404c81230b4a1ea437f87050e1a1a5c36381250f3608b401c807d0226145c1758385028a00da00ec01100f2034c393800f012216242258595000621f40058031005e069c2d287a90dfe1c2c38286cf0e1a186434b86c702de049400e879b045a05b401c8113006e082c1f340398d9e05bc1348089030900de16581c310fe086c1254031802201e40698727001e000c43e800b00ea00c40598037042e00cc2ad855f0da212e40a986c5091a126c0b9809b00aa03340a34037800621f400580b30e4e0244390879301a606c403c844b0b46004404f80a502f61e6c051839d06960c8406e855f02d20f64323860302b6052434c88f1023e078416587cb0daa12640c88a1e806302442c4844b0b2a168c50b800310fa002c03a8099024616943d486ff0e161c14367870d0c321a5c363816f024a1e6c116801d00620aa422d837d0096019c22e810d113e21fa018c22d00ea08fc11d8211043604340bf401d800621f40058075026205540a2810d05d60154089809d01b6011407c400f8122162422585950b46000c43e800b09e613f450a802f016600743cd82170066156c36886d30a3e1f2438980630f5208b40188037001e093416581b8806f02cc03a8145060a05ac02a88a10216001a018c00310fa13f401785950fd608f200ec00310fa002c2d18a15016613f4017850509e61c843c981b1068e101401e811701ba0e7430186730abe213c0f086fd02b601b4333833c802303243c080790896034c2d0800310fa15ec0548011034e16ac05c87a90dfe1e6c0cb80178c8a10640184011801602a4048857b0e421e4c001887d00ee1e0403c844b0b46034c27984fd09ee141450a802f016609fc01b877d0b1200e430086150c52004432a86490da60b7423481810066005c004818d014a23fc47882628023002c2bd80a90f26000c43e807704fe1df401c869300c61ea422580910c2a24c4361825b05c202cc01785a1018a0a940e480e101360074142817304121ac4043855b075a004428f80948073096c17085890b42002c322865105ba06040c681588067085c2ad855f0a3e06740a940018b9a000433582db04c900be10082ba802f24c4026813900c90036139825904be00d2005c01b142e00343cd800b0f4a01e42ca802902fa1ada006c0c90af6285c3ca85950016003430587070c361c14363870b0c7a1bfc3908793068e13fc3d2802902fa08c42638017127e20cc13688eb005e078c07d81670a4a075431a86370ba219dc02c828901ca1a6c0d7401f87f20efc4328815002a085432384650676123c3e4866b06ee0a0a006c01b142e1e9406480790f261c840058029002e1e04263823102fa029c001887d03ae)) (q (ReplayFast.packedGroup 3 0x1c34322879301a61c84149879b06921ea40058729018e1c9c0d8877d001a000400484bf0025000629e8005088216542d4870b0dfe100c38486bd01a6008c2c487050d2e20bc2ef870d0c8a1f54001800110d6220c1ec857306520a4400382e7006a05dc13140018a7a001422085950b521c2c37f84030e121af406980230b121c1434b882f0d8e1c3436786450faa0a4c1a481b10006024c0078007128e23ac24a83c9036a00ac0008010801b001438586ff018e1c9c20187090d7a034c22080230b121c1434b882f0e0e186c36386450e421e4c2d187b5142a131c093826d026a23ac14d82630019005600285950a0a) (ReplayFast.packedGroup 2 0x285c29c8079003605740c480c70e4e00140018091088204f405e87a90e421e4c069800b0efa1a0c064879b00ee001c29e800101a600143418091002a04f420184410b2a12e425f816d019613dc06b4007800a16542d18a15001a01aa001c189000a11042ca85a90dfe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2275482 : (runProg 6 (evenMask 217) (s2275482,get4 s2275482 0) p2275482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h30 h50 h60 h63 h64 h92 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2275482 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1132 7),Z2234,Z3432⟩,⟨(R u1 Z398 1),(R u92 Z1422 92),Z2482,Z3665⟩,⟨Z680,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2767,Z3874⟩,⟨Z891,(R u101 Z1936 101),(R u122 (R u121 Z2982 121) 122),(R Z4062 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),Z1177,Z2268,Z3501⟩,⟨Z478,Z1447,(R (R u50 Z2567 50) u58 58),Z3718⟩,⟨(R u7 Z723 7),(R u50 Z1726 50),(R u63 Z2808 63),(R Z3933 u60 60)⟩,⟨Z943,Z2023,(R u63 (R u57 Z3118 57) 63),(R Z4127 u60 60)⟩⟩,⟨⟨Z183,Z1206,Z2341,Z3550⟩,⟨Z544,Z1534,Z2654,Z3764⟩,⟨Z774,Z1813,Z2869,Z3990⟩,⟨(R Z995 u28 28),(R u57 Z2070 57),Z3307,(R Z995 u28 28)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1253 57),(R u63 Z2388 63),Z3617⟩,⟨Z609,(R u63 Z1566 63),(R u37 Z2703 37),Z3825⟩,⟨Z804,Z1870,(R u57 Z2919 57),(R Z4025 u26 26)⟩,⟨Z1076,Z2193,Z3341,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1145 7),Z2251,Z3437⟩,⟨(R u65 Z424 65),(R u92 Z1429 92),Z2486,Z3689⟩,⟨Z701,Z1642,(R u50 Z2772 50),Z3878⟩,⟨(R Z914 u114 114),(R u101 Z1941 101),(R u63 (R u57 Z3012 57) 63),Z4071⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1187,(R u37 Z2291 37),Z3508⟩,⟨Z493,Z1473,Z2616,Z3724⟩,⟨(R u71 Z745 71),(R u50 Z1732 50),(R u63 Z2821 63),Z3961⟩,⟨Z958,Z2030,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4144 u60 60)⟩⟩,⟨⟨Z264,Z1217,Z2346,Z3575⟩,⟨Z553,Z1543,(R u50 Z2663 50),Z3780⟩,⟨Z778,Z1819,(R Z2885 u64 64),(R Z3996 u60 60)⟩,⟨Z1023,Z2126,(R Z3313 u127 127),Z1023⟩⟩,⟨⟨(R u7 Z339 7),Z1341,Z2404,Z3642⟩,⟨(R Z625 u5 5),(R u63 Z1572 63),(R u37 Z2716 37),Z3829⟩,⟨(R u1 Z827 1),(R u101 Z1892 101),(R u57 Z2923 57),(R Z4030 u26 26)⟩,⟨Z1103,(R Z2218 u105 105),Z3382,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1163 71),Z2257,Z3446⟩,⟨Z453,(R u92 Z1434 92),(R u57 (R u50 Z2497 50) 57),Z3696⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),Z2794,Z3882⟩,⟨Z922,(R u37 (R u7 Z1973 7) 37),(R u122 (R u92 Z3093 92) 122),Z4077⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1195,(R (R Z2325 u105 105) u125 125),Z3515⟩,⟨Z499,(R (R Z1496 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),Z3754⟩,⟨Z758,(R Z1762 u114 114),Z2836,Z3971⟩,⟨Z970,Z2035,(R u63 Z3231 63),(R Z4159 u60 60)⟩⟩,⟨⟨Z287,Z1223,Z2362,Z3589⟩,⟨(R Z569 u28 28),(R u63 Z1557 63),Z2680,Z3786⟩,⟨Z787,Z1844,Z2889,(R Z4017 u26 26)⟩,⟨Z1032,(R Z2138 u58 58),Z3322,Z1032⟩⟩,⟨⟨(R u71 Z362 71),(R Z1364 u28 28),Z2435,Z3652⟩,⟨Z637,Z1591,(R (R Z2748 u113 113) u125 125),Z3835⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1906 37),(R u57 Z2927 57),Z4036⟩,⟨Z1115,(R (R Z2222 u105 105) u123 123),Z3388,Z1115⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1171 71),Z2264,Z3458⟩,⟨Z467,(R u92 Z1440 92),(R (R u50 Z2562 50) u58 58),Z3712⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),(R Z2801 u114 114),Z3886⟩,⟨Z932,(R u101 (R u71 Z1999 71) 101),(R u57 Z3111 57),Z4105⟩⟩,⟨⟨Z155,Z1200,Z2333,Z3525⟩,⟨Z515,Z1528,Z2647,Z3759⟩,⟨Z769,Z1787,(R Z2857 u127 127),(R Z3981 u26 26)⟩,⟨Z982,Z2055,(R (R u63 Z3235 63) u64 64),(R Z4165 u60 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1233,Z2376,Z3613⟩,⟨(R u92 Z586 92),(R u63 Z1562 63),Z2691,Z3792⟩,⟨Z798,Z1865,Z2908,(R Z4021 u26 26)⟩,⟨Z1054,(R Z2143 u58 58),Z3328,Z1054⟩⟩,⟨⟨(R u71 Z368 71),(R u92 Z1373 92),Z2464,Z3658⟩,⟨Z674,(R (R Z1627 u28 28) u30 30),(R u50 Z2760 50),Z3861⟩,⟨(R u50 Z871 50),(R u37 Z1912 37),(R u122 (R u121 Z2975 121) 122),Z4045⟩,⟨Z1126,Z2227,Z3424,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1135 7),Z2236,Z3433⟩,⟨(R u1 Z401 1),(R u92 Z1423 92),Z2483,Z3666⟩,⟨Z682,(R u92 Z1637 92),Z2768,Z3875⟩,⟨Z895,(R u101 Z1937 101),(R u122 (R Z2998 u114 114) 122),Z4067⟩⟩,⟨⟨(R u65 Z71 65),Z1182,Z2269,Z3503⟩,⟨Z483,(R Z1469 u30 30),Z2594,Z3719⟩,⟨Z728,Z1727,(R u63 Z2811 63),(R Z3934 u60 60)⟩,⟨Z947,Z2025,Z3158,Z4132⟩⟩,⟨⟨Z188,Z1209,Z2342,Z3559⟩,⟨Z546,Z1537,Z2657,Z3775⟩,⟨Z775,Z1814,(R Z2880 u64 64),Z3991⟩,⟨(R Z996 u28 28),(R u57 Z2074 57),Z3308,(R Z996 u28 28)⟩⟩,⟨⟨Z334,(R u57 Z1254 57),(R u63 Z2392 63),Z3618⟩,⟨Z611,(R u63 Z1568 63),(R u37 Z2706 37),Z3826⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),(R u57 Z2920 57),(R Z4026 u26 26)⟩,⟨(R Z1098 u30 30),Z2194,Z3372,(R Z1098 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1148 7),Z2253,Z3439⟩,⟨(R (R Z436 u89 89) u105 105),(R u92 Z1430 92),Z2487,Z3690⟩,⟨Z702,(R u92 Z1643 92),Z2773,Z3879⟩,⟨Z917,Z1957,(R u57 Z3013 57),Z4074⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1191,Z2299,Z3509⟩,⟨Z494,Z1487,Z2618,Z3733⟩,⟨(R u71 Z746 71),Z1749,(R u63 Z2824 63),(R Z3962 u26 26)⟩,⟨Z961,Z2031,(R (R Z3183 u30 30) u58 58),Z4145⟩⟩,⟨⟨(R Z269 u5 5),Z1220,Z2348,Z3577⟩,⟨Z557,Z1553,Z2666,Z3782⟩,⟨Z779,Z1825,Z2886,Z3997⟩,⟨Z1025,Z2128,Z3318,Z1025⟩⟩,⟨⟨(R u7 Z342 7),Z1358,Z2409,Z3644⟩,⟨Z628,Z1581,(R u101 Z2729 101),Z3830⟩,⟨Z833,(R u101 Z1898 101),(R u57 Z2924 57),(R (R Z4031 u26 26) u60 60)⟩,⟨Z1107,(R (R Z2219 u105 105) u123 123),Z3384,Z1107⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1165 71),Z2258,Z3449⟩,⟨Z455,(R u92 Z1436 92),(R u50 Z2547 50),Z3707⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1672 1) 37),Z2795,Z3883⟩,⟨Z924,(R u37 (R u7 Z1974 7) 37),(R u122 (R u92 Z3094 92) 122),(R Z4097 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1196,Z2329,Z3519⟩,⟨Z500,(R Z1497 u125 125),(R Z2643 u113 113),Z3756⟩,⟨Z759,(R Z1763 u114 114),Z2839,Z3972⟩,⟨Z973,Z2049,(R (R u63 Z3232 63) u64 64),Z4160⟩⟩,⟨⟨Z290,Z1224,Z2368,Z3591⟩,⟨(R Z570 u28 28),Z1558,Z2681,Z3787⟩,⟨Z788,Z1847,Z2901,(R Z4018 u26 26)⟩,⟨(R Z1046 u5 5),(R Z2140 u58 58),Z3323,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z364 71),(R Z1365 u28 28),(R Z2456 u64 64),Z3653⟩,⟨Z644,(R Z1604 u127 127),Z2753,Z3837⟩,⟨Z864,(R u37 Z1907 37),(R u57 Z2928 57),Z4038⟩,⟨Z1121,Z2223,Z3390,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1172 71),Z2265,Z3467⟩,⟨Z472,(R u92 Z1441 92),(R (R u50 Z2563 50) u58 58),Z3713⟩,⟨(R u7 Z719 7),Z1712,(R Z2804 u114 114),(R Z3903 u26 26)⟩,⟨Z935,(R u101 (R u71 Z2000 71) 101),(R u57 Z3112 57),(R Z4111 u60 60)⟩⟩,⟨⟨Z158,Z1201,Z2335,Z3531⟩,⟨Z519,Z1529,(R u50 Z2648 50),Z3760⟩,⟨Z770,Z1788,(R Z2858 u127 127),Z3982⟩,⟨(R Z991 u28 28),Z2056,(R (R u63 Z3236 63) u64 64),(R Z991 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1248 57),Z2380,Z3614⟩,⟨Z599,(R u63 Z1563 63),Z2692,Z3820⟩,⟨Z799,Z1867,Z2909,(R Z4022 u26 26)⟩,⟨Z1058,Z2170,Z3333,Z1058⟩⟩,⟨⟨(R u71 Z369 71),(R u92 Z1375 92),Z2472,Z3660⟩,⟨(R Z675 u30 30),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2762,Z3866⟩,⟨Z876,(R u101 Z1932 101),(R u122 (R u121 Z2976 121) 122),Z4046⟩,⟨Z1127,Z2228,Z3425,Z1127⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1137 7),Z2238,Z3434⟩,⟨Z410,(R u92 Z1424 92),Z2484,Z3668⟩,⟨Z687,(R u92 Z1638 92),(R u50 Z2770 50),Z3876⟩,⟨Z901,(R u101 Z1939 101),(R u63 (R u57 Z3010 57) 63),Z4068⟩⟩,⟨⟨Z87,Z1183,Z2273,Z3505⟩,⟨Z484,(R Z1470 u30 30),Z2613,Z3721⟩,⟨(R u71 Z739 71),(R u50 Z1729 50),(R u63 Z2815 63),(R Z3942 u26 26)⟩,⟨Z950,Z2028,(R (R Z3179 u58 58) u64 64),(R Z4137 u60 60)⟩⟩,⟨⟨Z247,Z1210,Z2343,Z3572⟩,⟨Z547,Z1538,(R u50 Z2659 50),Z3776⟩,⟨Z776,Z1817,(R Z2881 u64 64),Z3994⟩,⟨(R u92 Z1004 92),Z2117,Z3309,(R u92 Z1004 92)⟩⟩,⟨⟨(R u7 Z337 7),(R Z1256 u26 26),(R u63 Z2394 63),Z3619⟩,⟨Z612,(R u63 Z1569 63),(R u37 Z2710 37),Z3827⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57),(R Z4027 u26 26)⟩,⟨Z1099,Z2195,Z3373,Z1099⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1149 7),Z2254,Z3443⟩,⟨Z440,(R u92 Z1431 92),(R u57 (R u50 Z2490 50) 57),Z3691⟩,⟨Z703,(R u92 Z1644 92),Z2783,Z3880⟩,⟨Z919,(R u37 (R u7 Z1962 7) 37),(R u57 Z3014 57),Z4075⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1193,(R u101 Z2304 101),Z3510⟩,⟨Z496,(R Z1494 u89 89),Z2620,Z3752⟩,⟨(R u71 Z749 71),Z1751,Z2829,Z3963⟩,⟨Z964,Z2033,(R u63 Z3225 63),(R Z4150 u60 60)⟩⟩,⟨⟨(R Z270 u5 5),Z1221,Z2356,Z3578⟩,⟨Z564,Z1554,Z2678,Z3783⟩,⟨Z780,Z1840,Z2887,(R Z3999 u26 26)⟩,⟨Z1028,Z2130,Z3319,Z1028⟩⟩,⟨⟨(R u7 Z343 7),(R Z1362 u28 28),Z2415,Z3645⟩,⟨Z631,Z1582,(R u101 Z2736 101),Z3832⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),(R u57 Z2925 57),(R Z4032 u26 26)⟩,⟨Z1109,(R (R Z2220 u105 105) u123 123),Z3385,Z1109⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1167 71),Z2259,Z3451⟩,⟨Z458,(R u92 Z1438 92),(R u50 Z2551 50),Z3708⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),Z2799,Z3884⟩,⟨Z926,(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3106 57) 63),(R Z4098 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1197,Z2330,Z3521⟩,⟨Z503,(R (R Z1498 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z3757⟩,⟨Z761,Z1765,(R Z2853 u127 127),(R Z3977 u60 60)⟩,⟨Z976,Z2051,(R (R u63 Z3233 63) u64 64),(R Z4162 u60 60)⟩⟩,⟨⟨Z293,Z1226,Z2370,Z3593⟩,⟨(R Z571 u28 28),Z1559,Z2683,Z3789⟩,⟨Z794,Z1850,Z2906,(R Z4019 u26 26)⟩,⟨(R Z1049 u5 5),(R Z2141 u58 58),Z3324,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1366 u28 28),(R Z2458 u64 64),Z3654⟩,⟨(R Z647 u69 69),(R Z1605 u127 127),Z2755,Z3841⟩,⟨Z865,(R u37 Z1908 37),(R (R u57 Z2929 57) u58 58),Z4041⟩,⟨Z1123,Z2224,Z3403,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1174 71),Z2266,Z3469⟩,⟨Z473,(R u92 Z1444 92),(R (R u50 Z2565 50) u58 58),Z3715⟩,⟨(R u7 Z720 7),Z1723,(R Z2805 u114 114),(R Z3904 u26 26)⟩,⟨Z938,Z2011,(R u63 (R u57 Z3116 57) 63),Z4112⟩⟩,⟨⟨Z161,Z1202,Z2339,Z3534⟩,⟨Z535,Z1531,(R u50 Z2650 50),Z3762⟩,⟨Z771,Z1791,Z2859,Z3984⟩,⟨(R Z992 u28 28),Z2057,(R u63 Z3237 63),(R Z992 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1250 57),Z2382,Z3615⟩,⟨Z602,Z1564,(R Z2697 u114 114),Z3823⟩,⟨Z800,Z1868,Z2910,(R Z4023 u26 26)⟩,⟨Z1064,Z2188,Z3337,Z1064⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1393 u89 89) u123 123),Z2474,Z3661⟩,⟨(R Z677 u30 30),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u50 Z2764 50),Z3868⟩,⟨(R u50 Z877 50),(R u101 Z1933 101),(R u122 (R u121 Z2978 121) 122),(R Z4047 u60 60)⟩,⟨Z1128,Z2230,Z3427,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u7 Z1139 7),Z2241,Z3436⟩,⟨(R u65 Z418 65),(R u92 Z1427 92),Z2485,Z3670⟩,⟨Z699,(R u92 Z1639 92),(R u50 Z2771 50),Z3877⟩,⟨Z907,(R u101 Z1940 101),(R u63 (R u57 Z3011 57) 63),Z4070⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1184,(R u37 Z2278 37),Z3506⟩,⟨Z490,(R Z1471 u30 30),Z2615,Z3722⟩,⟨(R u71 Z742 71),Z1730,(R u63 Z2817 63),(R Z3957 u60 60)⟩,⟨Z956,Z2029,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4138⟩⟩,⟨⟨Z261,Z1212,Z2345,Z3574⟩,⟨Z551,Z1540,(R u50 Z2660 50),Z3778⟩,⟨Z777,Z1818,(R Z2884 u64 64),Z3995⟩,⟨(R u92 Z1013 92),Z2118,Z3310,(R u92 Z1013 92)⟩⟩,⟨⟨(R u7 Z338 7),(R u92 Z1328 92),(R u63 Z2401 63),Z3620⟩,⟨(R Z621 u5 5),(R u63 Z1571 63),(R u37 Z2712 37),Z3828⟩,⟨(R u1 Z825 1),(R u101 Z1891 101),(R u57 Z2922 57),(R Z4029 u26 26)⟩,⟨(R Z1102 u30 30),(R (R Z2217 u105 105) u123 123),Z3380,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1161 71),Z2255,Z3445⟩,⟨Z444,(R u92 Z1432 92),(R u57 (R u50 Z2493 50) 57),Z3694⟩,⟨Z704,Z1656,Z2788,Z3881⟩,⟨Z921,(R u37 (R u7 Z1971 7) 37),(R u57 Z3015 57),(R Z4076 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1194,(R u101 Z2311 101),Z3514⟩,⟨Z497,(R (R Z1495 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z3753⟩,⟨(R u71 Z751 71),Z1753,Z2833,Z3968⟩,⟨Z968,Z2034,(R u63 Z3230 63),Z4158⟩⟩,⟨⟨Z285,Z1222,Z2359,Z3579⟩,⟨(R Z567 u28 28),Z1556,Z2679,Z3784⟩,⟨Z782,Z1842,Z2888,(R Z4014 u60 60)⟩,⟨Z1030,Z2135,Z3321,Z1030⟩⟩,⟨⟨(R u7 Z344 7),(R Z1363 u28 28),(R Z2434 u127 127),Z3651⟩,⟨Z635,Z1590,(R u101 Z2742 101),Z3833⟩,⟨(R u65 Z849 65),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z4035⟩,⟨Z1112,(R Z2221 u123 123),Z3386,Z1112⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z1169 71),Z2260,Z3452⟩,⟨(R Z461 u26 26),(R u92 Z1439 92),(R u50 Z2553 50),Z3710⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1692 65) 101),(R Z2800 u114 114),Z3885⟩,⟨Z928,(R u101 (R u71 Z1997 71) 101),(R u57 Z3110 57),Z4099⟩⟩,⟨⟨Z141,Z1199,Z2332,Z3524⟩,⟨Z509,Z1527,(R (R Z2646 u113 113) u123 123),Z3758⟩,⟨Z764,Z1773,(R Z2856 u127 127),Z3978⟩,⟨Z980,Z2054,(R (R u63 Z3234 63) u64 64),Z4163⟩⟩,⟨⟨(R Z295 u69 69),Z1228,Z2373,Z3596⟩,⟨(R Z572 u28 28),(R u63 Z1560 63),Z2690,Z3791⟩,⟨Z797,Z1864,Z2907,(R Z4020 u26 26)⟩,⟨Z1051,(R Z2142 u58 58),Z3327,Z1051⟩⟩,⟨⟨(R u71 Z366 71),(R u92 Z1372 92),(R Z2461 u64 64),Z3656⟩,⟨Z652,Z1606,(R u50 Z2758 50),Z3854⟩,⟨(R u50 Z868 50),(R u37 Z1910 37),(R u122 (R u121 Z2973 121) 122),Z4042⟩,⟨Z1124,Z2225,Z3417,Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1175 71),Z2267,Z3483⟩,⟨Z477,(R u92 Z1445 92),(R (R u50 Z2566 50) u58 58),Z3716⟩,⟨(R u7 Z722 7),(R u50 Z1724 50),Z2806,Z3909⟩,⟨Z940,Z2022,(R u63 (R u57 Z3117 57) 63),(R Z4126 u60 60)⟩⟩,⟨⟨Z180,Z1205,Z2340,Z3545⟩,⟨Z540,Z1532,(R u50 Z2651 50),Z3763⟩,⟨Z772,Z1799,Z2866,Z3987⟩,⟨(R Z994 u28 28),(R u57 Z2067 57),Z3305,(R Z994 u28 28)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1251 57),(R u63 Z2385 63),Z3616⟩,⟨Z605,Z1565,(R Z2699 u114 114),Z3824⟩,⟨Z803,Z1869,Z2911,(R Z4024 u26 26)⟩,⟨(R Z1072 u69 69),Z2191,Z3339,(R Z1072 u69 69)⟩⟩,⟨⟨Z386,(R u92 Z1421 92),Z2476,Z3663⟩,⟨(R Z678 u30 30),(R (R Z1631 u28 28) u64 64),(R u50 Z2766 50),Z3873⟩,⟨(R u50 Z880 50),(R u101 Z1934 101),(R u122 (R u121 Z2979 121) 122),Z4048⟩,⟨Z1129,Z2232,Z3430,Z1129⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2275482 ok2275482)
