import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2485851 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 2523189) (lf 106993846205060452603936802) (lf 10470088732)) (node (lf 47830836387863) (lf 140200551866543) (lf 16980484301) (lf 11274936360)) (node (lf 53328528777241) (lf 647239) (lf 8523620417) (lf 116561118134336)) (node (lf 58827831877675) (lf 14832853147) (lf 3375425) (lf 58827831877675))) (node (node (lf 1630343) (lf 136902151184537) (lf 13208364209916567142438) (lf 15301927012)) (node (lf 1261056276323049480) (lf 1613893) (lf 15906513073) (lf 123156845821996)) (node (lf 123708011454621) (lf 5704933395) (lf 3178761) (lf 2031811)) (node (lf 7449485359) (lf 105181121531399715726917660) (lf 3342667) (lf 7449485359))) (node (node (lf 1187975) (lf 16980074653) (lf 15638241449) (lf 13892780056)) (node (lf 51129505521677) (lf 14027382981) (lf 2039991) (lf 15301640244)) (node (lf 15302197410) (lf 47834326425623) (lf 3522841) (lf 2031823)) (node (lf 35737416622121) (lf 1826911) (lf 3514795) (lf 35737416622121))) (node (node (lf 1812127763) (lf 34638576148511) (lf 1941613) (lf 13087506460)) (node (lf 12819112095) (lf 1794255) (lf 8255266875) (lf 138550679928886)) (node (lf 1384489) (lf 15101272277) (lf 3309873) (lf 139652339056726)) (node (lf 11879653521) (lf 6510321697) (lf 3359091) (lf 11879653521)))) (node (node (node (lf 1597587) (lf 1396149973036711958) (lf 1603338648727339076) (lf 1105972)) (node (lf 84023517438318590189256710) (lf 4362592289) (lf 139104127393965) (lf 123156577386536)) (node (lf 53330676293657) (lf 1695943) (lf 3195139) (lf 126456722931776)) (node (lf 129205167022243) (lf 68725718605909) (lf 3178821) (lf 129205167022243))) (node (node (lf 9739988966106397196292) (lf 1531963) (lf 1071984270166769830) (lf 16912539772)) (node (lf 12416393353) (lf 11953868503918561476612) (lf 130857454665904) (lf 138550008840236)) (node (lf 123708011454609) (lf 48933972369477) (lf 3211535) (lf 17047249022)) (node (lf 7449600047) (lf 139103053766869) (lf 3424597) (lf 7449600047))) (node (node (lf 1433735) (lf 16979959965) (lf 2040041) (lf 125354526933016)) (node (lf 10805813403) (lf 15638077637) (lf 1892567) (lf 17046683700)) (node (lf 30239321546787) (lf 12617996333166656798742) (lf 3490077) (lf 17047347326)) (node (lf 35737416572945) (lf 105784551419033653416149022) (lf 3457381) (lf 35737416572945))) (node (node (lf 1269907) (lf 69823216672815) (lf 68726792429645) (lf 123155772080156)) (node (lf 14966579355) (lf 1925339) (lf 16980484317) (lf 13893058618)) (node (lf 1333091880732508168) (lf 14564368537) (lf 3473717) (lf 138553498501216)) (node (lf 3959857203) (lf 123710025212065) (lf 3219847) (lf 3959857203)))) (node (node (node (lf 4630618117) (lf 106115288719529) (lf 129757943210180) (lf 12886007872)) (node (lf 118209782161559) (lf 12953460897) (lf 13503584176538449985582) (lf 138549740404776)) (node (lf 123705863954589) (lf 15101206733) (lf 3326211) (lf 14227767363)) (node (lf 1351139265060642858) (lf 68725987057749) (lf 3211591) (lf 1351139265060642858))) (node (node (lf 11342585993) (lf 12819325099) (lf 197919140249640) (lf 92369177608216)) (node (lf 1269787) (lf 15369674949) (lf 1007667) (lf 12885426228)) (node (lf 6644097059) (lf 1531274456545771588) (lf 3326223) (lf 14362992726)) (node (lf 12819226795) (lf 123709890928797) (lf 3408215) (lf 12819226795))) (node (node (lf 3288473613) (lf 1564735) (lf 1925227) (lf 139648178307096)) (node (lf 14832378013) (lf 1044953874094915720) (lf 136904768684216) (lf 12214460470)) (node (lf 56628540153895) (lf 53332287348761) (lf 3375401) (lf 16644735060)) (node (lf 106114751783081) (lf 123710025162911) (lf 3539303) (lf 106114751783081))) (node (node (lf 14295474329) (lf 106115691405471) (lf 15906726117) (lf 138548935098396)) (node (lf 1318945) (lf 7315497029) (lf 8523735103) (lf 125356808634426)) (node (lf 1333122667527872520) (lf 16711884953) (lf 3408183) (lf 138553766936676)) (node (lf 3691405347) (lf 1013431976714698912) (lf 3473789) (lf 3691405347)))) (node (node (node (lf 581639) (lf 136901614297257) (lf 56631493189671) (lf 14362001415)) (node (lf 1261025489527685128) (lf 680003) (lf 16040911023) (lf 102266124582956)) (node (lf 106113677893785) (lf 1712273) (lf 3482023) (lf 15033983072)) (node (lf 1941677) (lf 68725987057693) (lf 3195211) (lf 1941677))) (node (node (lf 24740957888517) (lf 12953542813) (lf 1908967) (lf 102264782405656)) (node (lf 10404368998033204142098) (lf 12027664488512300269574) (lf 1666398938913718322) (lf 1695796)) (node (lf 11611218083) (lf 120960776315076) (lf 3326231) (lf 15302516836)) (node (lf 16040583343) (lf 139103053717661) (lf 3359067) (lf 16040583343))) (node (node (lf 11879456905) (lf 69823350956087) (lf 16040960235) (lf 100066027552796)) (node (lf 4228112407) (lf 1695949) (lf 8389615675) (lf 123157516910646)) (node (lf 100617059377319) (lf 15101272279) (lf 3309867) (lf 125358687682646)) (node (lf 12953460909) (lf 9371950412022486253726) (lf 3285391) (lf 12953460909))) (node (node (lf 1237015) (lf 140200686117047) (lf 139104127639725) (lf 100066832859176)) (node (lf 53328528793625) (lf 14832738501) (lf 140203773386943) (lf 139650460008506)) (node (lf 8560118009301034123400) (lf 6241869907) (lf 3359035) (lf 139653412798566)) (node (lf 20669964338) (lf 7181475939) (lf 3539327) (lf 20669964338))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 1876069) (lf 11275395112)) (node (lf 47832447000599) (lf 7084410014100092207262) (lf 16980484269) (lf 13892911144)) (node (lf 53328528777233) (lf 778319) (lf 8389402689) (lf 117660629778496)) (node (lf 32438747488291) (lf 122060556427418) (lf 3408193) (lf 32438747488291))) (node (node (lf 1122313) (lf 136901614182553) (lf 13208364209366475784230) (lf 2031623)) (node (lf 10805780631) (lf 55531042086981) (lf 130857723298000) (lf 125355869110316)) (node (lf 106113677861009) (lf 6107619411) (lf 3211529) (lf 16912449603)) (node (lf 3154468903) (lf 123709890978005) (lf 3227987) (lf 3154468903))) (node (node (lf 1302673) (lf 12953428125) (lf 16712016101) (lf 116558433779736)) (node (lf 1279039888305635340) (lf 13356277897) (lf 2089191) (lf 15435874356)) (node (lf 15302230178) (lf 12617996333166656897094) (lf 3277083) (lf 16912449615)) (node (lf 35737416605737) (lf 53332690034775) (lf 3539297) (lf 35737416605737))) (node (node (lf 5570224147) (lf 69823216705591) (lf 68726792478821) (lf 13892812828)) (node (lf 14966595743) (lf 1925327) (lf 8255135803) (lf 139650191573046)) (node (lf 26940786663433) (lf 136904298930389) (lf 3375413) (lf 125359358771296)) (node (lf 12953460881) (lf 106389051217826615441096736) (lf 3252619) (lf 12953460881)))) (node (node (node (lf 1597603) (lf 1396146124410372118) (lf 1603340847750594628) (lf 12214255623)) (node (lf 84023517546408279781031942) (lf 1441187619047604256) (lf 9298226494919463764140) (lf 125355600674856)) (node (lf 53330676293649) (lf 1827023) (lf 3227907) (lf 16644571200)) (node (lf 837765199746654370) (lf 51133398294557) (lf 3227973) (lf 837765199746654370))) (node (node (lf 9740061023700435124228) (lf 11584834533905444192282) (lf 1908841) (lf 17046683655)) (node (lf 14563877001) (lf 11953940561512599404548) (lf 129757943038128) (lf 139649520484396)) (node (lf 7084274890716363292816) (lf 12544200349672429731908) (lf 3244303) (lf 14227767375)) (node (lf 11879702699) (lf 139103053766813) (lf 3490133) (lf 11879702699))) (node (node (lf 1433759) (lf 105565599924380) (lf 16712016041) (lf 126454038577176)) (node (lf 1286299) (lf 1044953874766020804) (lf 1892535) (lf 102266795671606)) (node (lf 56627600613411) (lf 1777753) (lf 3178785) (lf 117661971955796)) (node (lf 11215841098488869093392) (lf 123710025195735) (lf 3359079) (lf 11215841098488869093392))) (node (node (lf 10537345171) (lf 69823216672799) (lf 68726792429613) (lf 125354795368476)) (node (lf 14966579351) (lf 1053962173398220994) (lf 16980476124) (lf 116560715481146)) (node (lf 1333122667527872550) (lf 16711950553) (lf 3506485) (lf 139653010145376)) (node (lf 3557187619) (lf 123709890961617) (lf 3375485) (lf 3557187619)))) (node (node (node (lf 73735) (lf 106115288719513) (lf 1892455) (lf 1597575)) (node (lf 7895918115861830975622) (lf 869299194036617376) (lf 16040943847) (lf 139649252048936)) (node (lf 106113677910169) (lf 1712333) (lf 3350935) (lf 14228676692)) (node (lf 1351139265060642828) (lf 53332555767837) (lf 3227975) (lf 1351139265060642828))) (node (node (lf 11342651529) (lf 12819325083) (lf 15638257893) (lf 94568200896536)) (node (lf 32437673631771) (lf 125908377247941) (lf 811091) (lf 548916)) (node (lf 10699552943005631823907) (lf 1531274456747122756) (lf 3358995) (lf 15033172047)) (node (lf 16040452267) (lf 139103322218701) (lf 3490135) (lf 16040452267))) (node (node (lf 2214731785) (lf 35738356244535) (lf 7315742763) (lf 92369446043676)) (node (lf 1810589) (lf 1044953874766020744) (lf 8523849851) (lf 13893025846)) (node (lf 56628540137507) (lf 53332287332377) (lf 3457321) (lf 138552693194836)) (node (lf 11879702697) (lf 140202833862815) (lf 3178857) (lf 11879702697))) (node (node (lf 10470228114) (lf 140200686117051) (lf 16980484331) (lf 139648446742556)) (node (lf 18144022470681) (lf 6241755149) (lf 8523604031) (lf 126456320278586)) (node (lf 11879653543) (lf 9150593986187843240088) (lf 3473719) (lf 139653278580836)) (node (lf 3691405331) (lf 1013431976446263456) (lf 3539325) (lf 3691405331)))) (node (node (node (lf 1122439) (lf 136901614297241) (lf 13208364209916567371846) (lf 14362402902)) (node (lf 1261056276323049494) (lf 811075) (lf 17114718383) (lf 105564659515436)) (node (lf 123705863938201) (lf 15101206673) (lf 3514795) (lf 15302418532)) (node (lf 1433647) (lf 68725718556749) (lf 3244363) (lf 1433647))) (node (node (lf 42334217805837) (lf 16980123835) (lf 15638257833) (lf 105563317338136)) (node (lf 120409073885339) (lf 12027736546106338197510) (lf 2089209) (lf 14227767348)) (node (lf 15369314467) (lf 1761367) (lf 3375385) (lf 15435874383)) (node (lf 1450033) (lf 139103053652125) (lf 3277149) (lf 1450033))) (node (node (lf 14026940553) (lf 69823350956079) (lf 15906726059) (lf 102265050841116)) (node (lf 6375596055) (lf 1679555) (lf 8523833451) (lf 125356540198966)) (node (lf 100617059360931) (lf 136904298930391) (lf 3457325) (lf 126458199326806)) (node (lf 11879686289) (lf 1843297) (lf 3309935) (lf 11879686289))) (node (node (lf 30238247673875) (lf 140200686117039) (lf 16980484325) (lf 102265856147496)) (node (lf 53330676293663) (lf 15906480325) (lf 140203706269886) (lf 13087801408)) (node (lf 1400875) (lf 6241869851) (lf 3391803) (lf 16913465468)) (node (lf 20669964338) (lf 6778806307) (lf 3211649) (lf 20669964338))))) (node (node (node (node (lf 1335431) (lf 34638307680279) (lf 57731139264581) (lf 11543085063)) (node (lf 47832446984211) (lf 1581121) (lf 15906480301) (lf 116559507521576)) (node (lf 53330676293661) (lf 909391) (lf 211114689036352) (lf 123158187999296)) (node (lf 10994736874783114616866) (lf 1810525) (lf 3440961) (lf 10994736874783114616866))) (node (node (lf 22541666164741) (lf 1116998273120780440) (lf 131407277777095) (lf 2031751)) (node (lf 10805780617) (lf 46734412128261) (lf 130857723297968) (lf 126455380754476)) (node (lf 123705863905425) (lf 102157552558725185994768402) (lf 3227913) (lf 16913031292)) (node (lf 4228243499) (lf 139103322218715) (lf 3277139) (lf 4228243499))) (node (node (lf 1433745) (lf 16980123821) (lf 136904835899561) (lf 117657945423896)) (node (lf 1279072873855819802) (lf 14564335815) (lf 2089175) (lf 2031668)) (node (lf 15302230184) (lf 12617996333166656897046) (lf 3326235) (lf 16913129596)) (node (lf 26941055115281) (lf 69825498701915) (lf 3228003) (lf 26941055115281))) (node (node (lf 10109185075051814371347) (lf 69823216705583) (lf 59930565189677) (lf 116558702215196)) (node (lf 10671579287) (lf 1794243) (lf 2072701) (lf 105565599039546)) (node (lf 57727649128487) (lf 123709622493337) (lf 3391797) (lf 126458870415456)) (node (lf 7084346957107568115856) (lf 123710025212121) (lf 3449251) (lf 7084346957107568115856)))) (node (node (node (lf 106663500726406) (lf 1396149973036613654) (lf 1603340847951945796) (lf 12214919222)) (node (lf 100615582834835) (lf 12953575601) (lf 1957999) (lf 126455112319016)) (node (lf 87046201075363972919820304) (lf 1958095) (lf 3252619) (lf 138551351017536)) (node (lf 1417261) (lf 68725718605853) (lf 3260741) (lf 1417261))) (node (node (lf 92919001391241) (lf 11585104751532957909034) (lf 57731273498665) (lf 17046757502)) (node (lf 101715631349897) (lf 14295867589) (lf 1007715) (lf 12214255668)) (node (lf 1335331) (lf 1531274456747122770) (lf 3260687) (lf 14228774996)) (node (lf 12819243183) (lf 123709890928845) (lf 3539285) (lf 12819243183))) (node (node (lf 927837191354318982) (lf 138550948757660) (lf 1908905) (lf 16644243480)) (node (lf 14832345243) (lf 972891882010476680) (lf 1761463) (lf 105565330604086)) (node (lf 30239724216359) (lf 53332287348821) (lf 3359011) (lf 123159530176596)) (node (lf 11215908654132681342992) (lf 140202833862875) (lf 3408231) (lf 11215908654132681342992))) (node (node (lf 14295441555) (lf 96114251527134608856825886) (lf 59930162339885) (lf 126454307012636)) (node (lf 14966841503) (lf 1679437) (lf 2089087) (lf 117660227125306)) (node (lf 1333122667058085896) (lf 15101272217) (lf 3522869) (lf 126459138850916)) (node (lf 3557187603) (lf 1013431976714764496) (lf 3416479) (lf 3557187603)))) (node (node (node (lf 188423) (lf 136902151184567) (lf 61029942616163) (lf 1695879)) (node (lf 7896026205551422750854) (lf 565315) (lf 17114718443) (lf 11543150636)) (node (lf 123705863954585) (lf 1843409) (lf 3416479) (lf 14362001475)) (node (lf 11879686315) (lf 68725987057741) (lf 3342663) (lf 11879686315))) (node (node (lf 756688309946753158) (lf 104466155389082) (lf 15638257893) (lf 10200973336)) (node (lf 32437539397651) (lf 1026937276964839618) (lf 811059) (lf 1597492)) (node (lf 1368227) (lf 14564368581) (lf 3211543) (lf 15034081376)) (node (lf 12819226791) (lf 139103322218653) (lf 3539287) (lf 12819226791))) (node (node (lf 3288473609) (lf 69823350956091) (lf 8255299691) (lf 94568469331996)) (node (lf 4228128799) (lf 1044953874766004360) (lf 8389615723) (lf 116560447045686)) (node (lf 56628540203047) (lf 1549291054346977304) (lf 3522857) (lf 139652204838996)) (node (lf 12953460911) (lf 9371954918371161194702) (lf 3228009) (lf 12953460911))) (node (node (lf 14228357266) (lf 106115691372719) (lf 15906726061) (lf 94569274638376)) (node (lf 53328528793629) (lf 7315496973) (lf 69827243663423) (lf 16644522042)) (node (lf 12416589993) (lf 1794139) (lf 3506487) (lf 16644882534)) (node (lf 3959840803) (lf 1013430876934635680) (lf 3359103) (lf 3959840803)))) (node (node (node (lf 1237127) (lf 106115288604825) (lf 13208364209916567371814) (lf 15033171975)) (node (lf 1261056275853262856) (lf 1614019) (lf 9372022478413690945710) (lf 13892943916)) (node (lf 106113677893777) (lf 5839167571) (lf 3547567) (lf 15435874371)) (node (lf 3288719399) (lf 68725718556701) (lf 3260747) (lf 3288719399))) (node (node (lf 112161730035853) (lf 12550774941) (lf 16712016101) (lf 13087473688)) (node (lf 981886983818403986) (lf 15503909063) (lf 2040039) (lf 14362001460)) (node (lf 15369347235) (lf 48934106488855) (lf 3408153) (lf 15436734566)) (node (lf 26941189365801) (lf 8265136760400524181660) (lf 3277151) (lf 26941189365801))) (node (node (lf 11879587985) (lf 69823350956063) (lf 16040943787) (lf 105563585773596)) (node (lf 10805829787) (lf 1794253) (lf 8523833435) (lf 126456051843126)) (node (lf 8486285992611741450374) (lf 16711885015) (lf 3522861) (lf 16644751446)) (node (lf 106114751733905) (lf 53332690051105) (lf 3342703) (lf 106114751733905))) (node (node (lf 47830433718291) (lf 140200686117023) (lf 15906676941) (lf 105564391079976)) (node (lf 18143888220177) (lf 15906611405) (lf 8523849825) (lf 12885549120)) (node (lf 32438747504683) (lf 104576584825608357357961242) (lf 3277119) (lf 17047683198)) (node (lf 20669964338) (lf 7181492323) (lf 10201653272) (lf 20669964338))))) (node (node (node (node (lf 1335443) (lf 1396149973036711974) (lf 1603340847951945826) (lf 425991)) (node (lf 47832447049751) (lf 4362592305) (lf 139104127590605) (lf 117659019165736)) (node (lf 53328528744465) (lf 1712335) (lf 3187075) (lf 125357211287616)) (node (lf 129204227498147) (lf 53332555817045) (lf 3547567) (lf 129204227498147))) (node (node (lf 22541666230281) (lf 1116998273120665752) (lf 16040911047) (lf 16912449543)) (node (lf 12416458905) (lf 55531042021381) (lf 130857723101360) (lf 16644407340)) (node (lf 123708011454617) (lf 1744981) (lf 3162383) (lf 17046683715)) (node (lf 4228243495) (lf 123709890977949) (lf 3391829) (lf 4228243495))) (node (node (lf 1302663) (lf 16980123805) (lf 15638241449) (lf 123155503644696)) (node (lf 1279072873855819788) (lf 14564335813) (lf 2089143) (lf 16912449588)) (node (lf 1368103) (lf 12617969311018801217558) (lf 3391773) (lf 17046683727)) (node (lf 35737416605713) (lf 69825498701911) (lf 3391845) (lf 35737416605713))) (node (node (lf 1237139) (lf 69823216705567) (lf 68726792478765) (lf 117658213859356)) (node (lf 12819095707) (lf 1925315) (lf 1711436586065690716) (lf 12482895930)) (node (lf 57727112241161) (lf 16711885013) (lf 3424565) (lf 16644833376)) (node (lf 3691421747) (lf 123710025212113) (lf 3187075) (lf 3691421747)))) (node (node (node (lf 4630585349) (lf 855785096552431766) (lf 130307766132933) (lf 12483354682)) (node (lf 100615985504407) (lf 12953526449) (lf 13503516619794991923246) (lf 16644374568)) (node (lf 106113677910173) (lf 1712209) (lf 3285391) (lf 139650862661696)) (node (lf 26941055131661) (lf 53332555767885) (lf 3162439) (lf 26941055131661))) (node (node (lf 10268844169) (lf 11585104751532957909018) (lf 197919140266084) (lf 85772107743256)) (node (lf 7969822190145161576584) (lf 15369609413) (lf 1007699) (lf 12482723892)) (node (lf 2886000675) (lf 1531272257522516036) (lf 3293455) (lf 14362001487)) (node (lf 16040468655) (lf 139103322218709) (lf 3359063) (lf 16040468655))) (node (node (lf 1140957193) (lf 138551351410844) (lf 16712016041) (lf 138548666662936)) (node (lf 1319069) (lf 1044949476048404616) (lf 1144050660230742198) (lf 13087719478)) (node (lf 56628003282983) (lf 48934106603545) (lf 3227943) (lf 126458065109076)) (node (lf 11879702701) (lf 140202833862871) (lf 3457383) (lf 11879702701))) (node (node (lf 14295474323) (lf 106115691405487) (lf 68726792233005) (lf 16644276252)) (node (lf 8191210140627843104918) (lf 6241755205) (lf 8523833407) (lf 123157785346106)) (node (lf 10920940892388331929608) (lf 136904298930329) (lf 3359031) (lf 16644866148)) (node (lf 3959873587) (lf 1013431976714764448) (lf 3441021) (lf 3959873587)))) (node (node (node (lf 319495) (lf 101717107875993) (lf 57731273482311) (lf 14228185172)) (node (lf 1253401) (lf 581699) (lf 17114718439) (lf 100067101294636)) (node (lf 123708011454623) (lf 15101206673) (lf 3449251) (lf 14362894422)) (node (lf 1450157) (lf 53332555702301) (lf 3162443) (lf 1450157))) (node (node (lf 24740957921293) (lf 12953542829) (lf 16712016103) (lf 100065759117336)) (node (lf 50031738724379) (lf 1630279) (lf 679987) (lf 647220)) (node (lf 1400995) (lf 14832804037) (lf 3277079) (lf 15301640271)) (node (lf 16040452263) (lf 139103053717709) (lf 3342681) (lf 16040452263))) (node (node (lf 10805715081) (lf 35738356211743) (lf 7449960491) (lf 10469408796)) (node (lf 2080595991) (lf 12175328519692063703106) (lf 8389615707) (lf 117659958689846)) (node (lf 88859811120685952352403462) (lf 14564384981) (lf 3195179) (lf 123159664394326)) (node (lf 11879686313) (lf 9371954918370892693662) (lf 3211631) (lf 11879686313))) (node (node (lf 14228357272) (lf 106115691372703) (lf 139104127639781) (lf 11274715176)) (node (lf 35736342749209) (lf 14832771277) (lf 14093884496544365527102) (lf 138550948364346)) (node (lf 12416524425) (lf 6376104027) (lf 3522871) (lf 138553901154406)) (node (lf 20669964338) (lf 6913040483) (lf 3383707) (lf 20669964338)))) (node (node (node (lf 1368199) (lf 136902151184553) (lf 13208337187768711561254) (lf 15033491552)) (node (lf 10330573015638421454856) (lf 1630403) (lf 16040960209) (lf 117659287601196)) (node (lf 123705863938193) (lf 6107603027) (lf 3383707) (lf 2031683)) (node (lf 4228259887) (lf 68725718491165) (lf 3293515) (lf 4228259887))) (node (node (lf 9961593105864873607174) (lf 16980074669) (lf 1908965) (lf 10201194520)) (node (lf 1286173) (lf 8486466157489704943750) (lf 2040023) (lf 15033172020)) (node (lf 11544101026) (lf 52232641470487) (lf 3490073) (lf 2031695)) (node (lf 35737416622125) (lf 9298154428528259072156) (lf 3318163) (lf 35737416622125))) (node (node (lf 7674638256168252833928) (lf 34638576148527) (lf 130857723322538) (lf 10469531676)) (node (lf 10805829783) (lf 1925325) (lf 8523833403) (lf 16644489270)) (node (lf 8486322024707295297670) (lf 14564384921) (lf 3178801) (lf 138552827412566)) (node (lf 12953460905) (lf 6510321753) (lf 3482023) (lf 12953460905))) (node (node (lf 30238650343447) (lf 105015911309487) (lf 15906676909) (lf 13087604776)) (node (lf 35736342732825) (lf 14832738445) (lf 8523849793) (lf 13893107776)) (node (lf 32438613270563) (lf 14967087323) (lf 3350935) (lf 139654889193596)) (node (lf 20669964338) (lf 6913024035) (lf 10469212167) (lf 20669964338))))))
set_option maxRecDepth 524288 in
private def p2485851 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8414f40938612024a15dc309057d0a5e180829685730c0415c4297852e0aea15cc29705710bae30982ea8017002c175400980120baa006c7190019173e392800c8b8b18f400645c18e4200322dfc6cf001916e637d800c8b671ad400645a58e2e00322d1c6610019167e38d800c8b271ca4006457f8cfe0032172c2e500190a7e14f800c85b70b6c006429d853a0032000c57f000115162bf85448a7315fc29c42d78b7e0b5a01fc5bf007d16362ec858c8803178c20043258bc60c922c7c5e30ba9153e2f1854e8b0f178c2c945498bd21522284c5e90a11149e2f385268af7179c2c745558b0e15522aec5870ab915362f6857a8a6717042d9452f8bbe173a1bec5f706f904ce2fb813280cb17dc03244018b8a10021bec5b906f90c962d183248a57169419242d78b3e0b5a099c54d026501962998064807f14bc01f45278a4e00fa288c52b007d0006288800083bb20d40ee45a7802a169a247c305091d208e14d88228a43004c2904599869e16623fec2210f9114c610e85308fb31134418449183de1ff20abc01702ad0c9614c832488030a6c20043d9860a1242155c29505550f2618183c885530a54154402b802600aa014c01300510aee00c82ba8573006415c408b802a022a044c0150111024e14f87d8806b006c01a401d803a024a04ac01d0129057600f815c82bf007c0af430b86160f621ebc30b07ad0f5618583d4857f0a7c15f449d861a1272052c01b014921461fb841c900709e41494599863a020c1a2452d8a5a00fa29ac001100614d2284c509000115e61178563035b17dc2bc405d80ba06b225cc5f70971076e0ed81cf0099123e16b848f0b3217a42eb484f8936129a426c7f90659152e01f85270bce152a2bec30b060e0fca136c26d0afa00fa296c5d90a59212e0f3881490871bbc37c83c70dd907760ee8842856b0a7415a43bf817e0efa424c49508ea129a423c1e7103d21160a882ff83fa154c0b5403d8aa607f2016c02d05fe00f22b2c5ed0ac9210e25484ab05fa11641754841863a0cb241fc2f905ee0b2a41ec27704ea01322b6c5870ada1e3a41dc2390cb1077614e829f059507460ee81d09073077c149405f812202ba016c02d00bd20de23084e70be6161c2b68200906b0c3418384a8868f0c741a344b58a2e12d2419c43f082112d625a81fe90630784018817887870c8c1e183428b17178c2c5482f806605e2292c5e30a4920b624084ea8fa308443e840a580ae029401a45a18b420b5a3d4c31d0f9502660fd87a9013107de1a981f69057087c268482983ce082a413c1e904a61722412c3a9070512d625884b509ce1504203482387fa0ffc3c547cb87220cb22c0c25303de0a2c2c085c88be311243ea45a780fe01ec28645658aca169c0fe84b70659154e3e585528b53139c2d4832c8b93020c10445418be2172228ec51d0a8114a6294803e90431f3420341f783ee1ea405045198a32154a2cdc59b05ad207e3f3832c87bb0f7404d481d828e05aa40dc02302e1206620484b3065d205e3ca87908b3b1f9c1974567889a12aa287c2d70a1e167229fc5c10a7d145e2b385690a2e14642f785c909ce12b420345e1822a178240ac151040d204e215840c9023005400b820a901f10b40a8816a8b5f17dc2d7457d8a5a17642be480d87960fb2405c495101311cc25141d383a60132403c471082120160f181d50099165e257832c8a0f141c2cb82d6900717a42844801863a0d123ffc4df0459179624d81d3095116a62f785e50b511ff61318208836b06d40bc47fb856210422a4c59905ad146e28d85488ff307a43f347f788f61c1a138c2590df109be13782708feb140c3bd40cb819608d23f6c2230fd91fce18a836d07e91fc613d827d00991fbe09a81788fdb0dc43f5c44f09a11fa6038866e8fcf1e9c0ff47e588121f8e2e485190ad208022a3c5ed0a8d160e2c182008fc30fb41fa80e302550bee17d82f909d514560f385148fbf11ec27547dd800e050a3edc25305151f6625e84bf057d1f5e1b384d08fab0dac26845f18bbe17c23e6c7cd0b911f4e0fe87958f2a1022138c27100991f460ac87d0835b06b4070804c8fa309d410747cf83d214523e6c1ff0f9714642b447c986e213422adc5df0ab507460e8804c8b8f17b42e347c782f204d40a147c58732031a3e1c31d065d1f0618a84aa8f7f0e7427347af8f5e0a2a2c1c7850b05155e2f485568e271c4c00647bd862a0b4a3ddc37106d21d423dcc6170e5a01323dbc31507e91ed60ef81788f67077c25445518f2e15422b7c56f0bee14ea3d8c03f05ae14a42f485988a3f0d142d7851f0a76026a2bbc51d0aed17d62fb85f48f5f14542c147ad83f61eae28e856c8f5315942f6853c8f4f16ac2b545e1824a013225cc5e1097114c60ef81130525148601f802b0a4e179c2904513807e144c29847a585420cba3d1c1e70f430544103879f8ade147c2b181f88f3b07a4273879b83f61e663c385ee8b57146c2d545cb8bee172a2c0c5810f2f17dc2b7450d800200fc28485e90a51142e000850d0a151e562b487938bbe172228ac5150aca07e23c8c1e903f11e3e0f381fa8f1b17b42d3478b80020b5c28585e30b351e261d784ea8f0f145c2b3431b863601323c2c5ed0ac9072e01f81cb0a4e179c2af4783823e044402642e785ce00323c0c2b10671) (q (ReplayFast.packedGroup 6 0x22223d6c4590939150e2a187ad0e9a0d443a547ad86a60d3c3ab45438c86191c1a6864489c314b42a187b10172138411746f7856a0b2a331c39d10d5050600381408b3f0e4c42045798cc6167a243c1e909b215e40fc44778e8211dc24386028deb1d0424084730c0501a603483828d6b0d843db46af87f2219a33dc33905421f920cec1a1033a107208ec03305a5043e08e810f0099183e37a81638c1e19ec0b186f70d6a222c35a81630dee1abc27f86e48ddb075c25246af8d5e183c33d81df0f5a008c307867b115205e40a384c10d96079c35a889102c61bdc268878f0ac61e5c10580830dda0d6c44f47ad8f5a221a456c351013d22a6307844f0cf51eb63d6889109821b2c3578699869e1a623d6c7ad0dd61bbc1b188a89157020c2f348a98c1e19ec0b186f709761be43f5888b89fe087c37247ad82c61bdc27e86b589761be2286c14d0292143234cc0830d69183e445889102c2025c0b186f70c1e1a6421584bb01261be402b889e8d331a6435747a98f5a174234cc4c10d96079c0a884131122058404b81630dee183c22484bf0dda0aec041805704161bbc2b883510f1a1ea434c86ea914f07c4294405786d60c54169803500ae016443883f311430dfc0ee489182c61bdc45086e509762242452c3711147088444c48a188921ff431c47e783ce1f9a44fc4fd0ddd227607f88969137066425548998892134244bc0a1112b20c429e489388aa12e2448c4ff0df1223e17c82b4812b019c04a440f863a0d0a0b1c40f0dca058c37784bb0a021be2421c56b0a7e026a3d0c4ab094606bc24e479583ce09643d046f18f2a1e3a207c449081d1ad604e85150a791a660a881e70dde183c1b384bb097e024c42186ed06a2020c10585710aea171c299834509661a6401182d105420ac420486f08d33079c105856f0139196e1c9831d065a196c1a1440f8d5e130436581e702c61bbc3fe8639081e0d9c1ae86eb0d6a1bb232dc78d0b61103e26086cb03ce12f4379882b097e223c33d42c987ba1e3a0b1c1630be109c6299856a82c709c4357821f0cf6091434c82470cb60b2437582210c72085436582010ad2156c2b585ab0a7e158c3cb81e7097e1bb44358163070a214a164c2710d5e103c10f867b09821b2c164863903ce12f425f86f3111f1bb40a8888d8106204e10085e30415103e1b184c10d960ebc35781e709a213ac19c84610542103c0fd86f10ad21e4c40942c9875e0d8c093822107ea1344164833884e309c4445c4bd0de509c61b5827109761be437284c10d96096426884bf0dda222c31c80830bce1aba138c443089e09c40cc814484e309c43c486ea9117088c33d87a30d5d222625c856284e313ac1c285f10dca1abc10085630f2e222431c8223043619ec36581e704e1222635782010ad616ac4358887897e1bb2442c08310fd09c625e86f3097609c440a484583ce2112441c10101351f2e1a981e70fce1f2a440c00f0b39074e0f081d290ff09642f3487d83ce0bfa43dc31505a921e6297857286370fbc1fa83d3063521de01280a090af119442b4875810201f428641f183e207cc284487388d6101a438c31506d60fd2229c22d045e114c05c85450b411f5622187d490df1a84436c2430cd11f0e1a787c290d70d3c4204869816603cc0624387816e0e1a42ec1ef00fe2172433c59b07f6142a2abc5570a512066153881890cb07bc40a45618ac20732408c8110c15218e1fd840690c31c9407b87b090bf0ae420f485d84c2082242dc745001600242e745d58e5a17522c4c47b0b11186e0e281708c27120430945bb804e03f405045898e721204005861a8a970c541f843c584d609a4294437d85de0df21d0c3ff083d0bbe19682ef065d0df628785bb07410dde18f80b707160ddc1be40f785320a5419740db81ee036c04d4377863e0ddc1964387863e0e1c1e2837c8a6b0c74190853501150aae29385290b121424190832d065e0bbc155410d8a96043242cc299053612e242bc3f9080d20ce18f838706590abe1578832886b10d42084855848e1992429c46109d520c63c282008f3f130434b46138dfe184a394c4bb09821b8a392c01500260272390c58703d60ae40fe841b0e3714bc2b4471984b60974288471787ee10b420346158d7218522dfc6d3001600242df453b8b5e14ea389c35307260cb237dc2a108111b3e1c3838f0b4119fe0a8842d0cfd1ad60fe83dd81060c741a985630ad616bc29f85ab07b919fe1fb841e87bb16641ee832c81cf039c07683828cc3091c337463d804e041c0504163869e020c060820b013a058c0c9462982fe0ffc0994621804a05b2060c34f063a020c19680c101350196190807b00c9187e0e280370325186e00485928c2f091c32b4615801600242d94613801600242dc46118f2e2052304c26303de12442fe82068b3f002c004859e8bab002c2ea45fd829a17f22f4c25f0bd1180e00580090b8118060be850c8bfb05242d345f7885605aa2f6c4bd097e1d6a2f4c1ef029a081a2f3c1e70f3e177a2f1c7850ae107ae0f581ed0a15177e0f382088bb3079c10345d580121692006c61f0019173e31485ce8b8b17f42e245c18c4a17022dfc60d0b7d16e630885b88b6718242d945a58c2e1c4a2d1c61b0b49167e30085a28b2718842cf457f8c5a164a175c6030afd0afe30a82ea853f) (ReplayFast.packedGroup 6 0x1ae22c0c0ff0b0115e61fb857903d220822bcc307061a10ac3d987410dfe00f426087ed097e1b4c32088850e6103061fb846106120b84171830705b2090435c85790c221b4c3c7856b0ad214fc2d5855b0f26102c2038741054210ac41a87ed097e0b2c1b381bb0c821cc439680c1032518462608740838310ec0e046038c061bfa220c44103be20d2301c4ff007a1d022fbc38507d917763e687168afb036404d453783ce172229ac263040d041e1b38780813f041c013809e8a5b00fc2ed450d8be2088402b44e3866e1042256c4d90f39116e2968537011511563b982590db510d623e847110b5107e2b78208882b10b41fb81e702a21ea420f43ff87260c741a6881e87fb0dbc1e1c2230fd50e1e22d8234817702ec1c142f1875213aa155c29905e10706184830d085103de07b82aa8027004c0e04377802e143219ec01510e90c6e2be831a8657138c1bb42f1802a14d202bc44900ad0aee271838683e707d4314406583e60192157c47d055d09b623d843483631d0430140938042024a0b7c0210575036e0d881b908bd00f625d80db0e1e09b4349816f0eaa12fc3b0803d0e521b240f381fd07ba1f943b5426d897612fc3b0803d0e52020c25e826d0ef1036e25d8729007a12fc3b08083097a1de406d826d82a217da0e0c027004a229a06dc729007a12ec0b78755097e1d841a78083063a12f43bc87470d92079c0fe85630ad61e5c2d7853f0416166404d809d01b6055402988810a4100f625d84bd0ef21ca437c869302a21b240f381c1007a1ca425d84bd0ef21be434986c903ce194422483ff06e210b43b9816f0eaa12fc3b0831d0c5a024c01182d105a60a8418a876b069a07e42b585ab06560e141c887df0efd00f601e8168838312ec32884490df21a4c25e877906e20bc4364872903ce1d1c315826d0382072428981f904ae18442b142f18e1e0884268426d8e5212ec25e87790df21a4c36481e702de1d540fc85630f2e20540cf83ff097e1d8418e85dd04da105444983d884db1ca425d84bf0ec21b240f384bd0ef21be4349815102de1d540fc85630f2e082c04388150ad616ac2e583ff085a1dcc224831d05e20ff425c842309aa09b419e877f08220a843ef838506550bc639484bb097e1d8436481e7097a1de437c869302a205bc3aa81f90ac61e5c1058087102a15ac2d585cb07fe10b43b98449063a0bc425c8423067a1e94136c19f0e8e18ac23d847f0efe1aac26c81c3038a09b2178c729097612f43bc86f90d261b240f3816f0eaa07e42b18797102a1e1c2f7856b0b5616bc1ff842d0ee6112432884bf0ec20c743a38727095a105c22a876b069a0f0c36785a106560a84178841109ce11ec3bf44558be20884143870e87ff12ec25e87790e521be4349815102de1d5436481e7097e1d8418e87470c561c9c41581f90ac615a43cb85cb0a322054105816d033e021c04280550a22144c2ee845507fe0ff428583d908420cf444044558b9612e420e845507b120ae25d84bd0ef21ca437c869302a221f4364481386fe0c2a37cc4bb0fda1942378c067015d069621683f70de105be25d84bd0ef21ca40d2869302a212fc3b0816f112117de364855f83ce204a28ac5150ae1016e22182b105960b4402d803482df01c40b741a5897605bc25f87610e5201c403786c90ca215fc0f38083026e07f42b187970bbe094406586f904a61c3c10f81a482df12ec39484bf0ec219cc44586c902de1dac2fb855e8faf113c41545f784460804328856b0a7e149a2afc44b0ed608042b5853f0a4e1f24328452781060d4444141a588961f5a0b7c4bb0d9220c425d816f0efe1ca425e8779097e1d84364869306ce05442ec81a504a6058c11f86ab0386112410085690a32203c3b981cd88f61fea0d2c1e702a2082c041865111461c3a0b7c4bb0e5212f43bc84bf0ec21b24349836702a2079c339888b0ed61d1c31583990a061c3c0b7889f0ac615a43c387970a32156c2f785d90416020c3288221010e07340d2826d09b2139c23584d1087a1dca0d2c151037a06940b5880f032210ac3b984610ff5073639484bb0d921a4c25e877902a2227c2b1879702de222c3b585030e1e12fc3b083670d5608dc0e685e90df1073638781e70e8e18ac2b185690f2e146410580870106149c328855f044213440e685f682df12ec339888b0ed61b2434985030e1e0e6439484bd0ef212fc3b0836702a2079c081889f0ac615ac2b487970a36146410580830ca208840638051009e05bc21584d0913f12ec364878f0e5115062a084e6911712ec364888b000e12ec3168093113e0d8c158844305a201cc05487d4913f222c00384bb0ee601cc25d889f0fda1a4a445c4bb0ce615fc44588a90d921ca40f384bb06c618b404984bf0ec2113c3f2870f00da194404180ff0132008c3de48a989761dcc34986c9113f12ec25e87790e52054421683f706c618b404981e703f215a428c879302da102401182a1062a0b32445c88b097615fc25d84bd0ef21ca43498151097e1d8403688918d921944446c1e7111920c6418857091170d8c25d862d0126111444582b102ee0b42445c44506c61342444c23b0ef5221e037866e90cf111c20847a58f4a10422e1c7ab0b85210625587ad09510ef616f83bc88bb117411a47e5889e0dac41543bd85d20ef23dbc79103d2))) (q (q (ReplayFast.packedGroup 6 0x1b820e4c4ed050a0f0c27f879d0d8d02b614284ed06c60f0c0e480ad07fa1a2a056c1c9015a12f43b640ad86c61cc405681c909da130436d84550f4507261b181c909da0a141fe83c283930d8c39880ad09fe1cb426081c9097a1a320e4c28509da0dbc276828507860ddc307882b09be07a43c885630f0e1e5c0d68585102208bc11684bd0eee1b741d785d90bbe035c0e481650fe603c43ed41c982921e442b187970bd212f439d87870b0a19ec1fc81c90fb603c443841c9838607242ab437789da0a141e184bd0eee1cec38e86dd048212fc12c81e70f1e1e24336875b0ac615a423084830f2e156c35285df0c3e070c043819300720dda396c4ff06c61cc405684ed050a0f0c1b783f709822014348872d0cf1201614283f709da0f0c1b7842d100a17c621683f70f4617c2402c2590be31b841d7867a815b13fc363828509da0f0c1d7836f012617c422487f3062a02b4169473186c61cc40bb828509da130436a83c3100a0ff4342480584b205dc3c785630f2e212c3a7c4bd0e9d1cc644386ba86df0dbc1e1436389fe193c1b1873102ee190c3cec3af0fbd0d8e27f864f06c618d432488910e620fdc0bb8643098218dc396c3af067213ac15084610e5a1e3a1b1c1770c860d8c3984131898204c222dc0d700c2116a357c0bf00ed107e20f84da854b0a94199465b8f221b122cfc5010079153e1a6859e8a4b0d343ce437d89a60df214dc29b0d5d14361a6865a89bb10b4428403180622012265c7e50a1907ae25983308263132c3ba40298a9e14940f58029097204c40b444db81fe026a1bec4db09ba12bc1be488782ee1b120f2c175095505de25e888703ca130425f81771125221e0bb888683cb1fdc0f283fd112205de0f287f7082612fc0b7836b0be205dc41a40bb874e02ea449c75b110a1b72448c4bd0c95221e25e86c285f7112c25f816f06d60c5417d82ca843308642f8487d812e21d20f2c8870fee0dac142887d0886024c18a887508f60b4c25184ab005e065c0d781e490fb1fdc193887d10e9221e3fb84ff110e193c220888b06d60c5402b82b704020d3c18e85630ad616bc2d58343065a17de1e085f6911713fc36348878fee0dbc2f88449062a024c05482d290fb024c18a836b089217c416582d3015a0ad441f887090eb024c02b42fb85f60ad224ec4a9095611cc24e4873876613aa41ac44d0f791fde2768285064e1fda22dc01508b50df61be85968fef180c3f4c5010d7d180e1e187110e0a18ec380860309821b3416487a68c07180c38247a7897e1c0a388c73507861404323871104b2130436c45838386160c145471189821b6433ec8ab0cbb12fc3ab41ed83da21ca2e8c299052a0cbc38843c3878600f43be83c382ae19741e185d08cbb0dc42e8c767106a055c1e186028b3b12fc33344f5854e1672271c2a703fa1e9c199415789c6055c38286890fd21b6412c84bd0eca1e8c35f44e38ece055e28081570a021ac430184bd0a021fa436685d10c06197443a81e70e0619f4384815109c61e3c20a85630f2e13d41a0c3410415138e38387f7087a138c3ef48758cfa1b3425e887489eb10b41fb85cb097213d4428465d897e180a2e8c7e90c061404366870110fa098c37284fd0e1a1ac40f384bf0e0609041ff865c8adb15b42e8487d8a021fa430184bd0e121ac433e87a30d9921d63d1870881130c7419080888f9f1f3c2b848738642207a428c15110a1216e0a881c0907b1e3c35d483586e2180a000c001052d0dde1038209010a0dda418c2a7081120ae12c82550d95208626c87b68fd313043f4877c903b0d343a84805889a20123f4c4c10fd1201618c82d28fe30fdc21688728fd70ac421f82ca8fd3180c3b347a980da17023d2c01500320d2239cc01b0e71155e2ab8184847b08f4377479d878e103a1a3c01500320d1c30c47838f221baa0abc4fd0e1904c609881568ee71e44307474180161d020f1c78f0dbd048e0f184aa8227048c089804c8ddb13f4327448588761bb223ac6a7090a11d40d8474988fa11c40d843bb877619ba3a3c13b0b811d163f487508e8300242e2473d875a06c239cc02f00991cd628087668e63140432343bb87560eec0d8472d8ad21e4c20547298012002c2d14727873a207a37fc38509590ace15986f9857e0024005829c8dd30ac4136468387660e940d84613903a083a2e1c5030e150f8e239861286371a0c18d41d18b860f8a060c0c103a1043e060810e83a703040e9400981820022005c0c100151b4e060883c80bb030402e46b981821fc20edc0c103b51a7606088048bc303042f0426f818209ba026c0c100991a0e06087828c8313f43bd462b89fe1dea314c23f0d4d184612380728c071404385458987520edc0d8457989fa1b822a8c8870b8114d61ae8898888312fc3af44358eea13243ae400180021652186c2390c1d0c261fd8132860f082c2a8816c85c708ec30742e1847e183a060c741061a0c1c060844909450b6601485250a2108360a8820c838307bc29a417386c20fb2060c7410182058418482e105c605cc39c8589086a12ec3a484ff0dfe13f4286873482e703040cc840302c20512060c6830182075c3a0844b1069030634187410182112c0b9883481831a7417182d901821d1424584410c0503060e0873d05c20b8c2c480c10dd2070439e84610af2) (ReplayFast.packedGroup 6 0xe2c01482890dc61b2445584bf0ec1107e18c856685eb031c17a84e687fb120443943b583ce07a4365428381c20a0a0b4c55302d10e2e263837705120e2c11341e383c61b121c5c6c511561b7a1bec81510f219fa1bdc4c70dbd0dde014803c86df1bbc12986d886c70c7c1964355829607ca1a3c39301890a2614482fb80520b8601e877c8513131c14442ad869e0cec1a3853b0e49035606a857c851300a4144803d0d8a1b7c113829b8f1e0d3c13fc083108509c60e9844b0955097618e851e84b31664138878e84ab0c04207872e844f13143ae40a383ea05fc3ff4081840e08240aa81530b4d00a6051808104ba00a41d787348053028c39a80a30d8a089c36f825d010200a41b0887f010613ac3ae831504fd089e051825d0102089c3ce8734844f028c39a80a30ede097404083af06c21e24230833905421b1410085690f26102c1fb81308103028c3a8808104ba089c33787f7076a1f7a113c0a30ea21fdc051802901fe02fc040843f04ba11ec14283150956128c15781bb032e1b1412582010ad61e1c3ef851b0b0a0e141d2828b018a06c412880b108b90206051875104ba00a404086df04b21fdc18a82270cde0ed412486a70d8a22ac3c7875d0f0e0d642c283f507da03c41e5828b0dea0952113c0a30dbe1fdc18a825d04b200a43b78097050a02fc07f86c5044a079c3c787af044e158c0dd87970b96081c0a3829b0d4e120c25584a7089a10e4246868f09ba1dd214dc315012e0a142c182550d1e1bd43ec83a50fc109fe37a84e91019089e1a58359083e020c3ae408181461d4412e873f0e3e00a427682850102089c362871107b60c5410085630ad61e1c2fa85ab0b0a09fc33783b504920fd41f686a701e20f042c1828b0d1e06ec12a844d0dea12a41e5848d0eba13dc1a7837c84ff028c3a886c5044e1dbc13f8029069e0ab212ac1bb038612ac226868e844f028c36282010052028c12e87510102095430786c5050a13b43888315048219bc2798227069e09fe266875c844f15ac2d585630b5e1d44362889d004613343ae87c3081e0a840e4c2b70599020605187510ede097439f86230e3e00a41a585010ece0d643ae831d044e1b1410085630ad61e1c0d685af0a7e16ac2c2832d065e0bbc1c282a7055a19bc1be82490d4e0204078854b07820d1403e82410c1e07a40e4822f06f60a6a040c89701360a2c040827e855b0c7401482010ad616ac19782a7065a0bbc3c385850a7e028c12e873f0c4603fc44e84db07160a2c03e808105360724307862904ff01542c181bf0a41089e05187510a021d9c1ac875d063a0c541a58029012e0a141288289050e13cc3628201112e147c2b1856b0ad2008c03c85af0b561464207832f056e0a84167842b089a1a3c113861284bb028c315405b86ce016a12dc2ad0df1079602880c6814712fc051802909821fa42808757110a1b6208dc0230b8e033e37d82d0814700a404b80a3019e110c3ea831510ea11ec0f240cf86d6028c25e825b097e05bc08d83af04ba033c438425d8052025c1428031862a00c43f0411b897a0bea051c0a309fe046a12dc87d0051028e1b58029012e0a14051888b075e0c5443a80930d6a00c406787e08373130436a41af88de119c2d0417188fa10420adc285049d046e01484c10dc209642f38083088102b61d8833900de0a72053c0bf00e5028e0bb86ba80bb0e8c39e4029815a19342768285078600a4312811b075e01b402e80330b821ad408a80a701450176056802909da0a1432683c302360ebc1b2805d0f021dba02ec0ad0c9a00a436284ed050a0f0c08d83af06ca1a3c02e86df03ce096427283150d6a17c4078877508720b843d740a3889a074c3f7405d823602b4326802909da0a141e183af00da170431283150d6a01c42f080a70146056c107827f00ba06e41258483094d00a605684ff0ef600a43a886c509da0a1432683c308f60f6c312873f0c4608042b1856b0bea146c2d5836d087e0c5420884ab09460a840d78197091a178435387f307e60e141da83c10cde0cc419984af063a13dc1aa828904ba096c2db80c7006e144a014c0ad09da0a1432683c30c4a05c43ba80290d1e10ec08d836d062a0d8c25184a90dea074c1d281150fe5046e056862a805302b40b887750ea21b1427682850c9a0f0c312873f0c461c7c27f877b0402158c2b487870a32156c2c2836d062a10e417083630946118437a8483074a1a9c3f983ed032603c408d85e107960a2c337819b0eba13bc30f8039063a1c6412c802886c7189424984990bc21a0c1fa42e18376070c25584830d4d05c6056876f0d8a13b4142864d0786104c1fb817106c61b7c1708033089a0c5443d82a10f1e15a43c9840b08c21e8416f82b486c702b427682850c9a0f0c3b7817108260d8c0198835099a05ba1b1c0ad0c9a13b4170c28506da0f0a0b8c0ad0d8a1a3c0b887950dbd05c6056864d0d8a13b414283c30d1e0db421683f7082613fc3bd82010ad214643c984090542133405686c509da0a1432683c30ea20c543ae816f063a0b34011817103861a9c17081c989be1eda056c4ed050a0d8c1b780ad0392088c22284d0839302b4398836303920a1427683c3097a13fc3ce877683930d8c39880ad09da0a141e1879d0391041e1d7810683930d8c39880ad039213fc34884c10f2a)) (q (ReplayFast.packedGroup 6 0x1d9c055868903ce0dbe40a845481571d9c0f385d9028e111410f84d103be12fc0bc87570b9202ac323434187ee079c0a8878f082a158c3cb834109710d2601483490ed505de0bb86be86930584018431b88fa117a115c0a304550b9e060829285cb1f3420642db8f9e0b6a0bbc1770ecd0b6e36c836f109505de16d874d05ca05dc17342eb82ee00f2172c76905ca0b9e25d876a85cb1c1445286470476058c25f875709820ff436c42db8ed200f4014870506ce115426086d905b61f5c34442db80521c1416cc7a304e3098c171419f82a2079c105884b01b2203c0b6819f00aa0b62048c15107ee079c2af878f082a0bfc041807f0ac615a415c85cb0a3216540ce816d004e144a001c003012109be00182708227000c08940c180060302087c003021d074e00181d283b7000c369415d80061ae2067c00303b501ce001869c809b000c137404980060132023c13502b9010615c83a08043015c2d280410b9e025c01083b900e5010602b85a50b820d9c00180570b4a025c16d82e505ce065c03983b10691008600182db05ca0b9c2e080210b72015c2d28367032d008604b8610803f126c13d84fa80370e7400281ff0ad61e1c2d585ef001b165c2734005896212dc2d44003803e189422a8005000616cc0028003008e00a42dc8625114a0c6c0f3800500060bac0a8800d0c4a0d9c02085a30042006c2e2805b0106164c10583f7085a15c42e38449019d011e00180050c4a05ec2bf400d8c4a0014001800d0b8a011c110838a808f0014001800d0b8a18941b8843a801b003400280030b46010625f8624801b001400180410092011c3dc8413001a0c6c16485b28877226431244138c4a00842658005000610ea1c5c3770b710afe209838a82b7104c0ad429d853a0afa24cc4130939125e37482be890b121415f449388261e82136c26d057d0af615e82be8917126415f447d89260afa212c425057d11c626182be88bb132415f4455897a0afa21cc439057d0576209815c82bf104c0af442988520afa221c497057d109e21382be82df104c0b7443388660afa21bc437057d110620984ce803f0014001801f087710ec2dc80290c5910ee25d8624803f1894225801f0036087c3da441f88e2128a1b1c38906c50c6e18d860c8693140c006431b8982189215fc2bf06361c244528774857f1dd432583490eca107c34682bf0fca1c2220fc161069221d43b243fd810605c2048c0330122017c3e8811280bf0d7c02f43bd83d20ffa1a4c7750d860d2437981e906361c240fc85630f2e2294260864b0bda00f436e82630a6d0d2618d870904760d221c5c319008a113425487ad083d0d263bb84fd0ef212ec3ba40f3887e1fea032c7970bd2144428580b500c9026e03f80f301350c6e1bb8774857f00a4018877880030d141a1807d00010ace0808896853b10e424984a4851302a4385428783d2137c25c422384461fc2115c4df045e1ffc05980b50c01089622487c8844711ac2a0421989fa1d520e6c2370c1d063e1d783610f120ff4239818f032f0afc0058009053a0ce20c7c361075e0c541f683cd05c1062626c84b882e70d9c1b583bc815302a4358415b80b2011418c8840815311240ad84d102e618ec05484bb01261ef41e14173897e12ec0b9814380de050a0b9c70300de1c0418a844902b6024c26082d30d9a008c34c417184c6179a0adc36706d61ac425d81438c061c3a0a0c3c70691041e3ee8072819700c4326406f8e1601bc08380cb0e0e04f6049805a820f032c383806d00e216e40bd813d0786041c12740cb80de100c0a28141032e0664224815b09da032c3e083c2819701cc124817080df01bc225870a80df1c2c0378143000e032a0a1c2230f9101be2dc806f0e16050c386824f032e0664225803d09fa1f0438241438e161ac410085630f2e16e4036863b028608fc37281e9007a130436682630b921e9a0a1c70b028611140e641718e1a01c427e870510ea1c2a0adc03d0e15032e01e863b0d6216e4039813709821b343c785630f2e1e9c04185370922094406586e482130b74174848a81bf094c432401d81be007204cc023013103fe182852d07b100c60bd8030815b210c3c74031898e00c202ec44d094900c636f84c50eba020c02b87510d1e02b4142809703ae1b1411281e7098605bc226878f0ac615ac3cb853f0416051c0bc802301fe189402e803081ff1d9c08488ac80bb113418a836107620a22018c1d7062a0d84018884900b902b626380ac81630acc0b840ad82f6056c05686a70cde1b7c05886c5098a1d74061c8950a4d02c602b87510dbe1d9c10c8789075e131437a875d079a0e0c05880c30c1e08cc27d849f02e5030e07f858104a607bc10485710a8e1534115818f0185056e0ad80ad898e05ec05686df0d8a1e3c36286df0ac61e5c12084c50c1e209c3ae40ad815a05ee276803c815b1fd4276803d0dbe0864056860f04a6179c36240ad8dbe1dec35386c50432179c0f380570ea21d9c1288287015a1dbc23581f90ad2156c0c8817b019502ee1fb82a1081502b631280bb06c20ec419c80ad01960624159427f84fe1e3a144c5e506350866041822681770f3405d405780520e2c3be80570b3e1daa02bc289071600a404b86c9097e1d841a7821904020dac18a80570ac615ac15b85af0b56103c2fb886a8513) (ReplayFast.packedGroup 6 0x454024424f831a093a1f4c317009108660928218838f0c5c1d141bf838e06fc1f44515862a0eb2289c22909e5144618a84a28a1f0da43c04205896e08141a241b78fde06da283c12705250106041807f07d20f6c2c3804083d70a9c0f588308a03145c3c744ff84aa13aa06fc7cf01bd13ce18a83a284970634125411f823e01221a4c36f0602175208bc117069202aa0f0c1e1057d06ae0d5845e89df11340ef81dc89c3113c26ec21b09a102d605a80b70939136e29784dc899f0d641d244cb819e129a264c11702520122257c31505a5086618b80aa83731aec0dc8221042a087c32186d50d0a079c10c8151095e158c3cb820b010612fc3a544c3858e124a25ec31502b70b4c0ad8034895f06e410a883d0da908660dc82150daa12ec3aa821904c6088432186bb097e1d2c11ec7cf0a6d0866375823d095e12ec10c44af8372107e10d8437062a0ecc05583a306fe0a3c0ee430783ce0c1a0dcc1b90e9d08f611d87528373229420f86430d7606e434284c10daa05440f382010ac61e5c10580830a6a1d2a0dcc2510d7612ec3aa81df08960a4c26880f103720d2c32182630dd608ec3a9827f0479107e32186bb09761d5425786850896134410d835d0e9606e429b84fd0aea107c3a9423d8e9613f411e44b18892134427e821a895f1aec3218449097e1304268874b0daa086c42585710aea1e1429f85270cca08e43c1441f8a7e149c42a43dd889a0f0a165c31507650ad618a843906b20af41d982cb074620fc15a43b38252045c1d9429b86da1e0212fc0b5018908ae23e841e821b0aa42c583ea80a707a40fd85630f2e21741ee85c905361a6412f80530219035606a822a833f03540cf409181aa0242032c0d500c906be06a81ae893b03543c5408181aa020222dc0d508b5072e06a81ca80270354009445381aa1b3a222c0d509c110ee06a8452867b035419e410d81aa04321e2c0d50789108606a87b08827035443042d781aa0b5a206c0d50a0d0ff606a850e87eb03542a443f381aa16821f8c0d50a250fbe06a8528807f035401f43ed81aa17f21f5c0d50b350fa606a851087cf035430443e581aa208a1edc0d50b4d0f5e06a852085ef0bdc1d1413f800e04fa1eac78f0bc6216a1e9c11700910f4618b812901550b2e15e83590595035606a873e879f0dfc19c43cd862e05721e5c31507490f0e18a84aa81ab035435b43b9874a0e8c071812907670124039848b09510b761b5812707450246216809081630b740584177889a05da001c21300050dce1ed837287630f6c1eb43af87b60f52055c3f301550eb61f880aa874f0fbc05543a587da02aa1d1c3f50155049609280aa825304a40554111822202aa08ac1150155045e08b80aa87170f2c055437d874e02aa1b7c3a501550db61d180aa824f049c055435986b202aa1b5c36d01550d961f580aa862f0c5c0554315862a02aa1b0c3e901550d6e1f380aa86930f44055434187a602aa188c3cd01550c161e780aa86070eb40554301876602aa17bc31101550bae1d880aa823f047c05542db87ca02aa138c365015509561d780aa847b0d6c0554121824202aa114c3610155089623e880881ab035422a421b86d602aa0c7c7910399055e3c7871b09b9035606a815701561cfc27e803c82af1cfc0ab80930995055e39f83770df9035639f80d50fda1a04182830109821b440a88157085615b421041578e7e00f43fe80290df9035606a834b0e7e1d0c31f815709a200f425f80290e5e130437e834f0da2087c3958681027a086c39b415788921cfa06ac74301aa1cac181818f04aa16d43d5873f05d6055a0c7c4bf0e7d035639f803d0e86063c39f84ed01aa0d9c39f84c10da21f5c340821b0e6e11ec079421b83ce0c04138837c831f1cfc1818305031e00a437e823b09821b9c36884df04c613dc2fc857710961f94340417783be0dba0abc6fd04761e44373414382f61a9a06ac2fb028502ae05584550ecd02ae0bb80ab01aa1d9c09e817b007a22940ab41778ec61d9c06a868902ee00f425f86bf0982134c3ab83410db102ae3b38349071619a4055823d0d7e0bdc38280d50d1208a422a822504360b6a1a4c38b0e9a02ac0c6864700ae0d221c5c38b0d7d0e860a5859110bd0e2e3a681770716191c3b382010ad612fc2d586630ead0e2e3b384bb114a0f0a1a4c86f0e090bde43680aa81ab1d9c25d86bf0ed60d2437782f70e0a035436c82630ece112c3fe867d0c8d0d2605582f7046e1c1217bc38b0ecd06de0db815e815702ac35f418983de0622055c0ab0db20356260876681571a8405580d50ecd069e0d483d881ef0be417b82d481ab05dc07b86890f1e15a43c980d5034e10f421b87f10ec5035606a817b0785069e3fe80d481ef1fb406ac2510c8e0ee421e80d506920e8206ac4030c8e079c399861d0d121e3c2b5853f0b5604f43a684bf0eae150c041831d0d3203542af8881004e069c0a480f687731d8c0f3864702ee07e42b4879304a20ee434487f108a90ee61a4844b07431c1410f81df09a20a4c07883670e9a0a6c1ae875686df087441740ab8a2a079c3b380ab07160dbc344438b86921fb432340ab8a2a1d9c38280ab043e112c26887ed06ba191c29b875681571a8428a80ab0ec6079c0fc85690f2605dc34487f10ece10dc1c587fd0c8d0e2e29b865c8157)))) (q (q (q (ReplayFast.packedGroup 6 0x9be137864c85e7077c1ee426f862a0bcc23983070ca200a431d823b0c7218d41b883750c6209bc22581df009612621bac7910ac61e5c260863704c6212a1b8c43704490c1e276803d0c990bce1b783010e810ba622a843485ab114c41982a5082500be18c802f05a909ae18a826a83e30c541b583b303b3064c1bf80aa831f054422a8067860e10ac0a8877d00521c2c03380dd03b2063c32682450ef613f418a812706d6064c45080aa831f1b14014870b03e211743ae81e70b9215c43c2818e85bb22ac21a406780ce1b120c9c31505b9053623e81b081c7134c23584e680cf054421a815108560c1c3be80670ede0ba43bd81e700521c2c38f8165029a005c179875100de038c337823b03fa183c2b1856904c6137c0d685f50ab608b427b822f003a060405b819308da123a179c3070efa00a4385806702a210ac174877b03ce059c179837107fe19821b8c315024e0dac11283a306de0cfe18081b085e71a6432642e98ede079c014870b09a611ac0fc84fd0ac61e1c18a85af0bde0ecc27383850a260e8c1d68751056a0dac1e0875d0b321932033c2e900ce0544183877d00521c2c1b882f30c1e0814307877d09a600a4385833f04ae1d4436281e703f21e1c2f787bf047219ba19fc37508061c7c233846f07d6163c21742f385e617cc3d5865a85e70c1c3be837105d2019c0a88165085605240a683ab05e600a438580dd08fe07641e142f38f2e12440d6826303de134c1ba84030e3e1ffc11786c50302035c3c885690ab60cfc237819305e6139a19fc5f507d6123c1fe840109ee16f4143833f07910eae2b1865a86e30c1c3be84fd05d10d7600e819285d3019c17481510ef61f7c362858906de0eac0f3845d07a5019e0a8835d00ce1dec23b82ca80cf0dc4183806686bb0c1c3be837109fa1dec0a88371060e10d436281e70efa0cec014835d0e150dc60a8842b06e20abc0d84371862a08aa124c24901b90a7e0058009053d0d7612383d2860f0544238409f813e1304370409f86ce13b43af80970d221c8c3138083027a11543b8816f02a210b41fb844902b60c5402d809f02370c1c08d857085f3087c26086e1089e1fb4268864f06960d9c0418753007a0f1c40085b50a3a15dc2938491061a19c20afc7ef02bd03de17c80f7084a0b321a2c341015509ae08a80aa84d307bc13187fe847f1b1402dc2690d8e016c1b386bb06ba1af418e821b09761b241e3823f0c6a00a435884c10d5a16642d8878d0e26185a134c05b043612ec1f4423f86e2016a0e6c1cd01b908de0ec80dc841b18841ed4205846e03720f8c2630399016e02d83770d61024e11f80dc80b7226410a86ad0fae19dc452863508921acc25f8455097600f404986bd02b6020c18a8351078e07c4360805b002716d428e8577002507c63598607013e15cc13484da813f10b41e3835101060544105820d040a16d428e8555013e18840f883c484d310b41e38351010605442b885730aea153428c853f0a66188404f8345096e13c4359860709fa1b1c122824701ba195c06a82e280270544105820d04d209ac009809c80b718d402d85990d750fa627e86c887a71b1433783838ea20ffc3ae424384860372085c24501b903ee07d810b07dd047e09886de8147137c11780a301690446088811e864b0cdc275406f80de091c380406f848e01ba189c0030dbd02061eb8269010105761e8815c85970ac42198410855313241d383a306820fa214dc2550596144a12bc2290535082612b820884230aa400780a083c30c54055405f82261ce402f417b82420bac289401f803e13241d64143876e13aa071c3c1078e095411483ca81bb1a9c06e86a9028605ec071415982a220a206ec1e10d2a1a9c3cf815901ba1a9c0a1878f0ad614fc2938210857f1f9c43541438d4e050c108c4bf0d3d050e35381e1028619d40f9c21f09c1050e19d86a701ba025c0b081f30d4610f410d831508aa050c0b7815a83e71a540f986970d4e115406e8605012107ce35384490d4e078410a84dc83c31a6c01481430d550566123865481bb18cc353844901b9043e1d4833881bb1a9c3fe80dd0079038e27e86aa81bb00a434d406380c6020c192401d807200dc0f780d48007131c347800302620e0c294801d021e19343a886c502b2051c10886230e3e12bc3bd8247048a08ec33786a70c1e1e442b1856b03e6146c22681e1057e12641e9829300920c4c08080e301ba209437a81b109d611441c280c7018a083e01c820e895f056410881e100ce0f4a087c32702b208442578803021e01da257c77d095e1dec0ac84fd0422132414981e183c2076a257c327048e01da1e9c52d07a60a4a107c03b0169007634785290706000c2578211041e133400e452d82520a4a257c211095d019e27e877c803b0a4c033801c895f1f640ed43838006193429684ae81cb03941c1452d83be1a3a294c0030c9a12be257870a8a43075c44d44af805200c43be408d889a0232001c68f0006085e3858029098e1df209ac31106de0eb2023c20f008e04c2016c12500590236019836b095d01b605b80b3084101ae27e86708007130400185c1026a05da001c0030eba085c036808d0d8a1d4426387d10efa044c28f84fd00d61dec337854f0b5a1eac3c882e2805b0e8c069802c8a3f00cc1b580ae8a2f1ea43a84115824a) (ReplayFast.packedGroup 6 0x188c38f801f05c2041c0ff85630ad615a40d6853f0b561e4c42b84ff0ea2016440c832b01460fd4131826504ce1b7c1f785bb00050166180800d0fbe1dbc0f481ff0ac6007c170834b04de0bdc14383f704890116116822f02fa01b200fc00d008a007c18886f4803f0164037801f079a036a02cc4e9008b0c54037815d099204d4022805905b613aa02cc06f00b2003419f801e808b01bc18a815d008a04aa0aec1d5109d04ae02484c906890116037831500b200340228129055204d419f406f80de0496180882c8223015c38540e1801a1d42037c05900de00340d8406f80de0dbc275406f80de003419486f480df0164037831101c212041f1836b0041038600684ff06d60c1c14480570ea101be18a806e81b713ec064c49f09d501be1a584c5098e016403783ad026a0e141808255054a17542df831d019101be1a5806f098a13ec144849b098e03c408a830700ae08a435d874b04fe1002037c28901b601ba064c8470c2901be0378059019209c409283490759032602c800d019210543a840c980de011402c800d09020f0c01081350222092c3a88233104901be02c800d02ba1d4412a84ff04e20eb424080e10256032403788250041057614480db80ae0dac0834059892a11cc02c84eb01b60d940ca40db892a016427d815d08e6125402c84fb08be08c406d84c70506078202cc341092a11cc16484a70356202c024805905aa0b6c23884c502de10fc15542d588e613aa164c47306b613aa0cac473094e06ac27d845f0462065409b818a85570cdc16642a586de0c043944005869e0c74002881e84bb00a43854243801a1a3a120c0730a0d082623882e083f712cc202832e83a30b5c2ac41b9861a00620cec0290511066e1d18813015506361218018801f003c0b64163889a0f2a09ec239003101c603880188237090400c40a985d6006204fc247003101fe1ce84b480d7092400c405b8452091427940418242006201ec32308410066006866e80270d6408b400d841200f400c84fd00820034193828500de109400984bf043e027c3274041801a004c10f8425027a02a402d8019084a12ec03f8455007a046c02082d90335010605484550236054402d81e7007a12fc00c815b0c321c543ac83f7085a1e3c27e806b05fe158c2b4875f0b961464085819d0c420ecc020415b8106149c2b78158823712ec009821f084a00341b38449042a12fc22a816f02b60c3c01e80a900b6006431b86db0dae04041fb842d06a20f1c33d8201070a074203fc4250026085425f86590cd60dd4035c05b001a02a4224836708aa0fdc0a8815902de10b408d400d8976058c03f8673001a006411d806a80ff08e4006c60f097610940098019042a016c05481b902c605cc0c6800d0c5e19cc2ff865f03f60d4c13185630ad6179c3cb81ad0a7e16ac03d807f0bd2070431e8833088a0fb41c782a4801b091c12187910ac61e5c408800d03371bb4328400d8f22158c0d687970bd21e1c2f7856b0b5614fc1a9885d0c7a17441f8800d0efe0f9c134818105a900364198391035e00320c6c6e30cb2091c2bc417383ce20ec1da4163884a1aba032c29900ca0aaa054c01300b6087c10a8679084a18c425d8693050a00640548327097e1a1c27e809f00de030c32940a98026087c02d82150cf2109400c81b9097e104a00cc2090152058c2248019097e05ba0b8c1710c1d058e20f80128153004c10f82088033109425d821b0979004e01e84b1031a0ddc0548425007a006422581b90026058c3248353048e19ac08084c1097e1b6c3ac8083078e09720b1c3770152115425d843d0fbe11ec2688247082205cc261401386ee02a422581b9007a1154212864f0e460d4c26084bf0dc21d7c04183c705f22004009869080330ddc0548019089606e200cc01906ee02a40b1869105f214d43af416382c6006402d83770152042c22a83770152112429a84c103360cb412382c90cb10cb61bb80a9048e16720cdc35302020e4c10088970aca15ac011853d0a3616ac4418347018e153c06b8039006e1a1c1eb81df033602420b1c01906ee02a4212864f0c62091c3eb862f069612fc322816307260c7419685ad04761eac3b9805a82c710941b386428033109400c864f084a0ddc05482470c5e226429a84c106960d9c32286370c860c741c9832d0b5a1eac3c7805a803314d402d803d06ee02a422a83f7113213041b381b900321b5c100831d0ac615ac14385ab02c6153c41d444b86ce2262212c8a504130ddc0544087810e082200dc46b0035105617881430041104e34382c90c6105e61de860e82bf0e44006409182be05e200cc41500320242010c00b0041061e0c3845e866f0cdc44744018d9a1b5402b86368043002401085c4831b086c44c40dd8a420372016c18d00590fa626580dc827f063409f43db890a0372084c18d0211033e06780dc879706343e34195832a03720e7c1cf01b9061e0c380dc879311e406e418b831a062a1e2c48901b905160c68144849b063412643c3890603720ccc19901b9075e0eb80dc8767009c30d43a784520e9a09cc13901b90eae0e280fe86eb18bc041866681130c7c044853907e50dc618a843f09550ca61b78311079500fe01f856084df12cc19487d2848b0c5421c83b2820f0c1c32880290c7609bc12287df048e041a112c4390449)) (q (ReplayFast.packedGroup 6 0x117404f801f047e00343ae811f018605fa005c00d00da120400387df013e08ec21c801f00161bdc02c845d06e501b600384ea80b30d7c124400b857a0922003c43909d2001c0ea8058800f092c21c84e900da042c11d800d0092001c0c5819b0b11001e00f824b0752117411883b709d2027c11d800d000e002c05e829d02620a3414880ef00f21b7c11d8171047d092e22e8247801a1d7404f823b003e0034123875084931d443ae82478c1e0ef411f42398c1e04d436f413f8c1e04fc36f42338872144205fc0bf049d02f605f80bc80330df400c40d181a20062069c0d30031046608c8018819b033400c423189da0eba116c4ed076108ae276830a844f13ec170422586820b8210cc28105c1085e13e82e0841f09ec170420784e60b820ffc27905c107f624d82e083f7125417041f588860b820f0c4f905c1015e26282e080031e94000405380ae014a0d0c1a10755019e1c9806682c707bc0b1410d852a04320ecc36b04d5022614c808880bf084c02f41d186d608620ddc433045506ae0068474834b00343a4419b88e60c6a0cac00d0de90646006876e830b0e7c17a417d801a188a0adc09700eb0a1403a4143801a1dea018c31105c1008601083a9078613aa010c03100420f140a14031849200641e4802905c213fc0bf8031030a11c40ad817c830b0034113417f801a19320bec4bb06f505ee006871e82cf1d441c884ac82cb07a4006801f0c9a040410085630ad60d5428d81370fbe1dbc42985dc826f1c7c31183850b1203140638451041d04ae3c7879901c502c605f824c80cf0404063404786d60c5409381d8802f10ac1588807002e03cc0d8846108f61dec02384c7098a1b7c3ae80670dbe0c9c11f878f0ac61e5c2ec882904a2020c326850f0a2e0e141c084ad026e04aa00bc2df0161005600a80171052182a0b1c253040d057612b822905620c5421f87eb100e02c414f412389b207a442c40f7860a0b82074c033043a077c0b1406587f605fc0fa8863026605940c84047847e0034032864d008e1dbc21682fb0e160b8409886df031e1e3c09a87870c1e17bc07484fd111103a600f8193040a1dec1c280e28143063c09a4065847e025c023800d0ede10b4074875105f61c2c032801f056a1dec3ae831d069e02843078821080a0572050c205003604f2032c2fb001a1c2c17084fd0ef608ec023800d0ede0b84074875106a6183c26f81e903fa158c2b585ab03f612e418e875d01d200343a88353008e1dbc17d870b0c460b8419d84fd0ef603dc101823b0c1e137c0f481fd0ac615ac29f851b0b5618f40fd84b9048e00641c988830202138c05080c510d201940b3845b03060c2207bc00d05f61c2c17086df031e04d41714047801a05ec36f818f05f61c2c023840301d20b84215842f0ba615ec14b8123086a1d4407b85250b6a15dc1e386df0a1a07040dc40f78dbe0c541b5822b032607c411f81dd0e9206c40dd84a301ee1e3c01181688247011c006817b0dbe193422e875d024608fa0bdc047026105763a8864d0ff21f0a023c00d008d048e0c7888c82430d641c580aa80db0c64091404781d20bec14482e1047e011c3bd801f0476091c30781e907a607fc26685630f2e01b2023c2fb051210ac0b0812102ba0c54093836b032602ac1bf81dd00e6075408b80ed01d61104109804682bb13f41704121847e03a43a882fb05120b84215864d02ba1d7418e834f09fa05ec30781e90f222084393881f0ac6105c00c83850b5e0d0c09083c10a2905ee100856b0b56198c09e415d847e0b84269815d0c1e13f41ac8315022e08e4039801909560e7441b415d89a61e443c385ef09fa0d6418a811700e612ac230874909ce0e2c1c283a4825708d43074125840208fa074c2fb001a1c2c170842b0256117409886df031e04943b780e909fa1dec11d860f027f08fc09ac78f0bc60702074c6230e3e0b841148245062a05ec14d8513033602ac00c877b070a0db418180e901da134c0ee81b1037608dc23e846b0946139c1c385eb0be6183c0d6855d04c60d72092c2b105c20494136877a824b0b2c158813105d21184092412b801a0b84215842d0ede1fec23d87490ef613f412b41258dbe134c11f878f0ac61e1c3cb85ef1052139c04184fd070a19341388338820f215c24e40db843e0b9a065c22d045e061405b81d080df01bc3c840bb801a097417084c5001a188c12e8075012e02ec36f80cb0d1e0b84238816f0119032e170878f0ac615a43cb851908e210b40a881a5001e067a05dc00d042d01de26382e080eb0034385825d05c2193406584c504021d742b1879706f6020c0ac847080b3122c252401f803e01d402c807681470e2c267401f848e007a02cc05906de064c00f4075803e016411d84ff08c20dbc00687df0ede08fc30787910ad21e4c1148513021e02ec122401f803e06741704059803e0b84006825d001a1bd4179800d0dea01643478075014604940d840758856007c006842d0ede0c541b8823b0fbe124c039860f047e0e1412a880703d21d4415081ff0ad616ac199833106960c7408b875c80b3091c00c805908e6003403a82f30d1d01d605f847309fe0584085813f00e9028e18a822480df158c0d6826880db216c36f4059801a1bd40d883010326003418087df0ede08fc11d860f03d2042c123801905da) (ReplayFast.packedGroup 6 0x158c2b485dd0f2e14642328159101e03640d0405d8f561e3c034405581d20082028c1df089a0144149402180420a22028c1b50121008611f815b02fe01440c8801b0042015405f823f00ba03841048161001a0c4c3c785690f260fdc0198369089a015c0b782d10542102c230832480bb0584072823f03ce00341ff801880ab0a2411f815b02fe0644028823f00aa008400d80710512058400683130f1e158c3cb805d0bb205f40bd80e1041205540a980190f1e158c3cb85df0f0e16140f3881d063a021c04284f50a1614240df80fb0515017612980d480a3008400d8055051201ac1e180e303ae00340b0817d062608fc049860f00a20384275858903f60172028c10507261e3c2b1856b0f0e1e5c28d858502c60d1c06387db02aa02cc02881ca8043008403c82888043051402a807f01c20a24010805501c20f0c17884eb076e00340d881fb030e1ea2010c0210c6901fe00d823f00fe08042b585ab0a9e003400c407f80d60152036c00d0dbd015600d800d0fea0a2200dc01f0035014e307875d047e1b7c073875080631d7411f86df057e1d4200dc0310176006c0f9877a8063015405d8031003605840f98313047e014c3c7856b0b5601fc3ae86630ea208a4036407f8176006c018835900db077c06740538036058405d803103e60c4c11f80550c46010402b875d027a183c029875101520e9a02ac055003602ec0f9864d043a049c41c40558036058405d81f306260944103860f00aa015c3ae823d047d015605d8059003600c40f981d10c9901260538750806303dc05d801b00aa07cc3ae81610626089401883c1047e09643a8822900da01240fe804280db04a418b84ef07450156112801b0176015405d801b01ee089403b805900da04a410e809480ab0154093806d83e6193202ac0c101b60a4c10e864c809b135c26a810c806b0c540264015840600542ec816b02da098402a401b801a03ac3bd807f003601a40c880bb050a01b4347846b047e04940f385630ad21e5c3c9820b031e00d200dc07f001a1dec00d80690c9a09c411f819108d61a3c05d81e70bba03b203fc00d003602ec03f8461046e08a418a84a703fa07ec26483a306060db40d8407f8d1e08fc10085690f26064438b820880db020c00c405580aa00fa01ac17b0a02101c282838d073e0fe41fa85fa803703ac006877b0ea21a3c05d823f003601b4100856b062a16ac331875d01ee0d641d280350155006e05d819108d6006c03f834b085a03b2036c0bb0c9a049c11b80ef0dbe084c03640ef817606440c983150096002c1f4848d02ae07d2075c0eb032208fc006868f0ef608042b487930fe20822076c1f5017903ae0c680ba81cf0ab402940e5801a0c4a04ac0950a3d033e18a80cf07b9038e0fa83da815f115c1ec404b809602ba03ac28900ea08fa06ac11b0c1d02ee11f80bb032100b6138802c819f002c1d240cd860613ca064c2130a0d02f618a84390466002c1dc40b1839e033c057c22503b1029e0548512814306dc252404d809a0e8a047c127015501e60ad823e80db07fc149404d801602ac253837f04560782016c5070162013418b802c806b13241078034801708fc006800b034a1dbc00280ba80170034005800504b9002e006800b00d301dc36f400b801a002c00cc0570eb9002e1bf80190016089a00cc00d06da1d4418e833b00320dfc00f877b093e07f411f81e70e4e0d2c05581150011002e006836d0ea20dfc00f877b08c2001411f80690dfe183c10c81d8800b007c006877b08c20e1418a823f0016069421f815d06fe0e04023875102fe12b4002860f0eba0d6409083d1022e13240268073095206cc11a400b803e00343bd823f08c20e140058109095a0732005c00d0ede007c3bd823f062a0bf42308385035606c422c84b5008610ac34784a9085a01cc22e82450eba002c0bf80050ea208a409280ab0f0e08942f780e280170c5417e800d036211641c28461003e1dec11f81ab096a10ac254807303aa010c34781d901da089409586df0426002a01ac361006a1322034c00d022205fa02cc217041e0122021c44d062a1eca01ac1fd044d009e093801f03b60c5c055837f01a60efc138812703fe076c13b831701561334115400b824e007c006877b05fa0e142838241046e1284047800b06fe08940d284d30ede088c098400b815603bc13880cd07020efa004c00d0eba0d3c0bf40078412001c004819509d50026004809f047610e4006800b00e612a4098803500d2009a01ac439003e003412482bd004f10a40a3813e8017001c005804b0012001c3ef809f021608ec21c80e708ba091c2758461008600d415b8059003e003411f860f0eba1a3c0bf81e906a20acc012802680d30b04162810e80b30da4089810f05860b04057828f0951010e2988058806b002421c8429028e08ec006823f026208e2005c0eb01c9002600380c908fa001c04f8439003e01b4240800b00f2028405e842706ae0cd405382cf001201a401a80430459009e0808201112e158c2b4871f0c461dbc307875d0d1e009c0d685af0ab61e4c06a814100ca099419e40bd832e029c034845d045a010c01a842705a5028603c800b00da1204230847d000e1f7c11d800d06d2065c08782a1026208fc1da876f0c1e1a3c36f80a105c901e60058439084e01641b4811c80b3))) (q (q (ReplayFast.packedGroup 6 0x2016c7eb000100ae433800080531f7c0004027855e0002010c13b0001007621f8000801f003c218401b88f6000200ac2b1000100462238000801f100c000c011033a0004013801b002a003c0704015801a0004008802905120814000801100520a240c68001002a183c00880290512049c00e86df046e032413a827706d6017c01a401d847e1c7c00e801f0ef500760c8878f073a158c25681ad08c611a40104015802200a41448001031a00440148289000208140c8801100520a24307801500560e7411f8773095a05ec0be817f0ac615ac2b4846108c611a42e585ab0f2600b4331806d006e086c10a84d1085610dc0f583f7050e0c7c190801c806f0044014828902fa05ec0c880010eba08dc22e831507ee10b42538831050e123418f8054805b07bc008826309be00043cb81ad0bd207040a480ca8057004401482890002009e0858142802b064400a839d047e1e44256856308c611a40d68123001a0c4c010c1e90022137c0008263026a09a40d1802c803b12741fa83a0801f00440ce802b024e09c40008237019a003c1098026801f00ac006801d0c4608fc04b819100da1e3c2b185690f2e14643c9802107ee10b40a8819f001e1022016c12f019500ae000818d000208fc102860f003a05fc0c882010ad21e4c28c856b0a36158c2e5817d04520a1411b8315005a0e141b6800b03ba129c2158439091a0fdc20d841d08120adc0a782a1059a00ac40d402d862a08a40b0805b0a260fdc21687170812118415084a7091a02940e4841a805721a401f80fd03c9007600e8242804f141c0ed8027038d0076008819d001a0074000807a803b00040eb800d0626193411f81e7062a08a422682f3019e002c0d5805b0a260e2c078875d02de020c04c82d2802b007c3488001062a113406e4001801a004400a84d3032211ac11f800100520a2400e802b003604943c385ef09ce1efc1c2805b0ea100861388127019a011c0a680bc803b004400a84d30322000411f802905120c4c0f3801d0ea2008427e812b070a016a010c191047e000400a801109a60c4c0f3801d0ea2090c27280290512008401c822900860bcc22c800b0212096c19c4021832208fc00884d303ce00743a881df09ca087400d802c803b11ac3cd87be802b003400a8143047e00040be817b002200a41448751003e001c11d860f003a0594010806d0ea21eec3c88191085a07a400884df07ee158c2b58569035a0d54143851b0f261c5c42b840908da0a8419c813701ea040c02284cd04ca00f43ae402187aa004200ec23f028600440148289002a08ec30781e909be064400383f7003e00040be817b0626098c010817f0f1e04042f385630ad606b4143851b04d200741178181018e02dc1cb806307d500860088029051203a412140158286003411f800102fa05ec00880290512007c003801505c6064421683f700221e4440b85630ad20a8c1538355050e0aec3c98321020d00560c8801f047e000400880290512001c1c9817b04860c4c0f3878f0ac615ac3cb853f0a3603a40bf83530136019c27182b3006e0202000c191047e00440148289002a00842358001098205cc2ee845480030004010801100520a243a8801b0082029a000c00d047e008400a803b00010026069819280030044014828900360104269819108d608042b1856b0ad21e1c2d5855b0f2617bc2738385037216bc0088029051206440bd8065032611740bf875d001214543e1831d07820a9c000403b847e0054010802b83221f8c3f84021802200a4144809f028500560088029051200340108041009208fc00a8143001a0c4c0088029051206440bd812b07120e6c0dc81e703f2158c3cb801104c6124403784870302018406b80b90a8a0fca010c0150286006e27e8010802b0044014809f0511004611f801500d601c400d81010322008401d802b039a05f40bd801b00e20644100856b0a361f141cc80c50f0e17bc2b487930ac61364256818508c601fc10483f708120044027402b801a000c015404f8b9607a405b80b507ea052c09981830bae02bc20e402b801a05ec121806d03c6158c2b587870a7e146c2f78527039a04043e28399018a079c26c825f095a02dc0c2846108c6038c1fa83fd07ee148c0c4852b06a607dc271804f0055005603c800d00ee1b7c11f803b0042073403f802100761e3c2b485190ac61e5c14285e9002a0544104407f832210b4104407b82721ea203cc02100f205fc01d8021001a08dc1218003006611341048199012207f42524079809a18c410f864c80e3050c01d810b004101ae01d818d0041015639083ea807700ec104404d843a0884347403b807608fc02a8191001a10b4311864d0402158c2b487970a321e4c1d9885700e21e8c0ab81590352036407f403b83220154010801b00d601ec006803987ee1dec326807908d60e64080856b0ad21e1c28d85ab0f2617bc063807f0816139c01c803b064e013203dc23f07ee00340bf83130ef611ac3c785630ad615a43c3853f0b561e4c2f7840b00fe0c9c04281b9031212b41bc839507c202b413f821100f616342954085827a183c26c83df09cd01fe3a8835302bd01ae02a802100d6006a03cc23f0f1e0c4a035c23f001a05fc189809f0186006202ac19100aa08fc0be824300d601c603b806c80d7079c3c781570f46) (ReplayFast.packedGroup 5 0x3c00a400b801e002c012c00d0ef6140c001c0030511004e3788012800f037c003402186d6004a00ec16f000d00061ff8000802f00cc009400b8026012c00b81d3001600f200bc013000e0c541b5808d074a03dc0b7401580260664058803c80030384000800d002a1dec00d8036802b000c2e14013800601d2007c00303390016422800680070034001801f001e08fc0018005013e133411d875102f21d72007c003001e08fc36f81e7013e001402b8382801f08fc00386df001e000c00982d90d1d004e003801d0006006c10e803303be02840bb400f800a1abc04f8002800b0054001801d003600d2001c00f00260004003800f000600140b74003801e0dac0018193062a007441f808f06fe0efa002c01d062a0d6408b807309560014051803e8027000c3578001001f00343bd8007001e05bc00980030eba08fc00b87510a9e13f402e85ac802f13f41b48015003a00dc016802f007e127c02c83cf044d004e3bd800f0006193411f875d02020d4427e827f00d1003e3bd84fd00ad000e00680028013001c36f815102d21e3a001c00f0012003c3bd823f0c9a000c0208001062a1d4410085630ad615a42d58519027a183c0f484d9002e0e14005886b002600f200bc0070b5e188c1d183ad06960d641e083630eba103c400831d00fa12e417783e5082e106431040138eba004c039400380061a3c0208001062a0bcc002803f075a0e2c09e8052801f003c3bd823f031a00843a286df002e06e4003878f0ac61e5c425815901b20e4427e87870bde025c26c84e708ce11bc0448019069a213200bc119000e1a3c019804d00a1003e0038017027a003c101818d0c461c7c3bd864d047e183c001839106a61e4442681ed0aca12b42b1831f063a14f4233846f035e0d5424e8539004a21dc04e80f90115003e003813d002e0c9c0c6871f0ef6193411f860f0dbe0e441a983b509b2059c3c880e709fa1f2c2b281ed08ce11bc2b184b3063e15c42e6840d05ae0fd40d6885d0ba6176c2c8843b0572069c20d8423031e003a00bc751002e1dec010c4fd00ed005e00380210e3e193411f86df0d1e005c0a88551025a06343c788450ac615a40de81c50f2e14641068158800f00340988209000e007c3bd8031000e0c5401c8027036100c611f80310c1e0974003843903e21b7c13182dd0c9900c612e8007087207c412e80430ea2193409e839d08ba00c2003c209000e1904104404388aa010c0224007800e0972022c209008a1dea010c0210aa1011627e800182ba0002021c4970001005e00b8000807f0694000403d86e2000201dc747000100e60dd8000806f03cc00040358822)) (q (ReplayFast.packedGroup 2 0x1dc001800f000a08fc00686df03ce007c004868f000e183c000811a8013003c002800d003e08fc36f81e70012000600080188013003c008801b00520eec06881fb0056005c40484a500760b1c0ba8012800b000c0078025001a08fc36f800b0d1e00540e18005001210ac011831500420b4c02b801c802b) (ReplayFast.packedGroup 0 0x1e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485851 : (runProg 6 (evenMask 217) (s2485851,get4 s2485851 0) p2485851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h74 h82 h94 h100 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2485851 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),Z2511,Z3898⟩,⟨Z500,Z1594,(R u120 Z2793 120),Z3988⟩,⟨Z771,(R u37 (R u7 Z1971 7) 37),(R u64 Z3274 64),Z4070⟩,⟨Z1032,(R u101 Z2311 101),Z3614,Z1032⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1439,(R Z2619 u59 59),Z3928⟩,⟨(R (R Z572 u10 10) u28 28),Z1712,(R u120 Z2901 120),Z4010⟩,⟨Z800,(R u57 Z2074 57),Z3351,(R Z4098 u60 60)⟩,⟨(R u7 Z1139 7),Z2353,Z3670,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z319 71),(R u94 Z1536 94),(R u120 Z2686 120),Z3950⟩,⟨Z667,(R u100 Z1845 100),(R u123 (R u121 Z3029 121) 123),(R Z4028 u90 90)⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),Z2185,Z3439,(R Z4127 u60 60)⟩,⟨Z1187,Z2382,Z3763,Z1187⟩⟩,⟨⟨(R u1 Z398 1),Z1565,Z2753,Z3967⟩,⟨(R u71 Z739 71),(R u101 Z1895 101),(R u57 Z3123 57),Z4048⟩,⟨Z970,(R u100 Z2260 100),Z3550,Z4146⟩,⟨(R u120 Z1227 120),(R u64 Z2451 64),Z3833,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1364 u28 28) u59 59),(R (R Z2565 u18 18) u58 58),(R Z3904 u90 90)⟩,⟨Z515,(R u64 Z1616 64),Z2799,Z3992⟩,⟨Z777,(R u101 (R u71 Z1997 71) 101),Z3319,Z4074⟩,⟨Z1067,Z2335,Z3632,Z1067⟩⟩,⟨⟨(R Z163 u36 36),Z1447,(R Z2643 u113 113),Z3936⟩,⟨(R u74 Z586 74),(R Z1734 u36 36),(R (R u120 Z2910 120) u128 128),Z4015⟩,⟨Z804,Z2119,Z3384,Z4102⟩,⟨(R u7 Z1149 7),Z2361,Z3710,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z328 71),(R u94 Z1546 94),(R u120 (R u100 Z2690 100) 120),Z3954⟩,⟨(R u94 Z681 94),(R u100 Z1856 100),(R u123 (R u121 Z3039 121) 123),(R Z4033 u90 90)⟩,⟨Z919,(R Z2195 u59 59),Z3456,Z4131⟩,⟨Z1199,Z2404,Z3780,Z1199⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1571,Z2770,Z3973⟩,⟨(R u71 Z746 71),(R u101 Z1901 101),(R u94 Z3204 94),Z4055⟩,⟨(R (R Z991 u18 18) u28 28),(R u100 Z2264 100),Z3568,Z4151⟩,⟨(R u57 Z1242 57),Z2465,Z3868,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1425,(R (R Z2588 u113 113) u122 122),Z3910⟩,⟨Z529,(R u94 Z1646 94),(R Z2830 u56 56),Z3997⟩,⟨Z788,(R u100 Z2048 100),Z3327,Z4085⟩,⟨(R (R Z1098 u18 18) u30 30),Z2341,Z3644,(R (R Z1098 u18 18) u30 30)⟩⟩,⟨⟨(R u100 Z186 100),(R u94 Z1475 94),(R (R (R Z2673 u36 36) u56 56) u60 60),Z3940⟩,⟨Z599,(R u100 Z1752 100),(R u57 Z2925 57),(R Z4019 u90 90)⟩,⟨(R u1 Z827 1),(R (R Z2142 u10 10) u58 58),Z3390,Z4117⟩,⟨(R u71 Z1169 71),Z2368,Z3718,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z337 7),Z1553,Z2700,Z3959⟩,⟨(R u94 Z694 94),(R u100 Z1868 100),(R (R Z3104 u122 122) u128 128),Z4039⟩,⟨Z926,Z2230,Z3508,(R Z4137 u60 60)⟩,⟨Z1213,Z2415,Z3792,Z1213⟩⟩,⟨⟨(R u74 Z479 74),Z1582,(R u120 Z2780 120),Z3978⟩,⟨Z758,(R u37 Z1911 37),(R u64 Z3220 64),Z4059⟩,⟨(R (R Z996 u18 18) u28 28),(R u100 Z2269 100),Z3574,Z4156⟩,⟨(R u57 Z1250 57),(R Z2485 u128 128),Z3877,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1429,Z2610,Z3923⟩,⟨(R (R Z567 u10 10) u28 28),(R u37 (R u1 Z1677 1) 37),(R u120 Z2839 120),Z4001⟩,⟨Z796,(R u120 (R u100 Z2056 100) 120),Z3335,Z4090⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2345,Z3663,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z264,(R u94 Z1529 94),(R u120 (R u100 Z2679 100) 120),Z3944⟩,⟨(R Z621 u5 5),(R Z1787 u36 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4024 u90 90)⟩,⟨(R u82 Z891 82),(R (R Z2164 u105 105) u122 122),Z3430,Z4121⟩,⟨(R u71 Z1175 71),Z2374,Z3733,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1560,(R u101 Z2729 101),Z3963⟩,⟨(R u7 Z722 7),(R u101 Z1889 101),(R u57 Z3112 57),Z4043⟩,⟨Z948,(R u100 Z2254 100),Z3524,Z4141⟩,⟨(R u120 Z1223 120),Z2434,Z3823,(R u120 Z1223 120)⟩⟩,⟨⟨Z493,Z1586,Z2788,Z3982⟩,⟨Z765,(R u101 Z1936 101),Z3257,Z4064⟩,⟨Z1021,(R u37 Z2281 37),Z3589,Z4161⟩,⟨(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R u57 Z2493 57),Z3886,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,Z2541,Z3900⟩,⟨Z503,Z1600,(R u120 Z2794 120),Z3989⟩,⟨Z773,(R u37 (R u7 Z1973 7) 37),(R u64 Z3280 64),Z4071⟩,⟨Z1034,(R (R Z2325 u105 105) u125 125),Z3615,Z1034⟩⟩,⟨⟨Z141,Z1440,(R Z2620 u59 59),(R Z3933 u60 60)⟩,⟨(R u74 Z573 74),Z1729,(R (R u120 Z2906 120) u128 128),Z4011⟩,⟨Z801,(R u57 Z2076 57),Z3352,Z4099⟩,⟨(R u7 Z1141 7),Z2356,Z3701,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1540 94),(R u100 Z2687 100),Z3951⟩,⟨(R (R Z673 u10 10) u30 30),(R u100 Z1848 100),(R u123 (R u121 Z3036 121) 123),(R Z4029 u90 90)⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R Z2191 u59 59),Z3446,Z4128⟩,⟨Z1193,Z2383,Z3764,Z1193⟩⟩,⟨⟨(R u1 Z402 1),Z1566,Z2758,Z3970⟩,⟨(R u71 Z740 71),(R u101 Z1896 101),(R u57 Z3124 57),Z4049⟩,⟨Z976,Z2261,Z3563,Z4147⟩,⟨(R u120 Z1228 120),Z2457,Z3854,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1365 u28 28) u59 59),(R (R Z2566 u18 18) u58 58),Z3905⟩,⟨Z519,(R (R Z1627 u28 28) u30 30),Z2804,Z3993⟩,⟨Z778,(R u101 (R u71 Z1999 71) 101),Z3321,(R Z4076 u60 60)⟩,⟨(R Z1070 u69 69),Z2336,Z3635,(R Z1070 u69 69)⟩⟩,⟨⟨(R Z164 u36 36),(R Z1468 u30 30),Z2647,Z3937⟩,⟨(R u74 Z587 74),(R Z1735 u36 36),(R (R u120 Z2911 120) u128 128),Z4016⟩,⟨Z805,(R Z2138 u58 58),Z3385,Z4114⟩,⟨(R u71 Z1158 71),Z2365,Z3713,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u94 (R Z1547 u90 90) 94),(R u120 Z2691 120),Z3955⟩,⟨(R u94 (R u74 Z684 74) 94),(R u100 Z1865 100),(R u123 (R u121 Z3040 121) 123),Z4034⟩,⟨Z921,Z2223,Z3469,Z4132⟩,⟨(R Z1205 u56 56),Z2409,Z3784,(R Z1205 u56 56)⟩⟩,⟨⟨(R u74 Z467 74),Z1572,Z2771,Z3974⟩,⟨(R u71 Z749 71),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4056⟩,⟨(R (R Z992 u18 18) u28 28),(R u100 Z2266 100),Z3569,Z4152⟩,⟨(R u57 Z1244 57),Z2472,Z3873,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1426,Z2594,Z3914⟩,⟨Z541,(R Z1657 u128 128),(R u120 Z2833 120),Z3998⟩,⟨Z790,(R u120 (R u100 Z2049 100) 120),Z3328,Z4086⟩,⟨(R (R Z1102 u18 18) u30 30),Z2342,Z3645,(R (R Z1102 u18 18) u30 30)⟩⟩,⟨⟨(R u100 Z187 100),(R u94 Z1476 94),(R u120 Z2674 120),Z3941⟩,⟨Z602,Z1755,(R u57 Z2926 57),(R Z4020 u90 90)⟩,⟨(R Z833 u18 18),(R (R Z2143 u10 10) u58 58),Z3401,Z4118⟩,⟨(R u71 Z1171 71),Z2369,Z3722,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1554,(R u37 Z2710 37),Z3960⟩,⟨(R u94 (R u74 Z697 74) 94),(R u100 Z1869 100),(R u57 Z3106 57),Z4040⟩,⟨Z932,Z2236,Z3512,Z4138⟩,⟨(R u120 Z1215 120),Z2418,Z3793,(R u120 Z1215 120)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1583,(R u120 Z2781 120),Z3979⟩,⟨Z759,(R u37 Z1914 37),(R u64 Z3221 64),Z4060⟩,⟨(R u82 Z997 82),Z2272,Z3577,Z4157⟩,⟨(R u57 Z1251 57),(R Z2486 u128 128),Z3879,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1430,(R Z2615 u59 59),Z3924⟩,⟨(R (R Z569 u10 10) u28 28),(R u37 (R u1 Z1678 1) 37),(R u120 Z2841 120),Z4002⟩,⟨Z797,(R u120 Z2057 120),Z3337,Z4092⟩,⟨Z1129,Z2346,Z3665,Z1129⟩⟩,⟨⟨Z267,(R u94 Z1530 94),(R u120 Z2680 120),Z3945⟩,⟨Z635,(R Z1788 u36 36),(R u123 (R u121 Z3026 121) 123),(R Z4025 u90 90)⟩,⟨(R u82 Z894 82),Z2170,Z3432,Z4122⟩,⟨Z1182,Z2375,Z3746,Z1182⟩⟩,⟨⟨(R u71 Z367 71),Z1562,(R u101 Z2736 101),Z3964⟩,⟨(R u7 Z723 7),(R u101 Z1890 101),(R u57 Z3116 57),Z4044⟩,⟨Z954,Z2255,Z3531,Z4142⟩,⟨(R u120 Z1224 120),Z2435,Z3824,(R u120 Z1224 120)⟩⟩,⟨⟨Z496,Z1588,(R u120 Z2790 120),Z3983⟩,⟨Z768,(R u101 Z1937 101),(R (R Z3261 u125 125) u128 128),Z4066⟩,⟨Z1023,(R u37 Z2285 37),Z3591,(R Z4165 u60 60)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R u57 Z2497 57),Z3888,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1353,Z2544,Z3901⟩,⟨Z509,Z1606,(R u120 Z2795 120),Z3990⟩,⟨Z774,(R u37 (R u7 Z1974 7) 37),(R u64 (R (R Z3289 u56 56) u60 60) 64),Z4072⟩,⟨(R Z1046 u5 5),Z2329,Z3616,(R Z1046 u5 5)⟩⟩,⟨⟨Z155,(R Z1443 u90 90),Z2626,(R Z3934 u60 60)⟩,⟨(R u74 Z583 74),Z1730,(R (R u120 Z2907 120) u128 128),Z4012⟩,⟨Z802,Z2086,Z3353,Z4100⟩,⟨(R u7 Z1143 7),Z2358,Z3703,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1541 94),Z2688,Z3952⟩,⟨(R (R Z675 u10 10) u30 30),(R u100 Z1849 100),(R u123 (R u121 Z3037 121) 123),(R (R Z4031 u60 60) u90 90)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R Z2193 u59 59),Z3449,Z4129⟩,⟨Z1194,Z2385,Z3769,Z1194⟩⟩,⟨⟨(R Z410 u10 10),Z1568,Z2760,Z3971⟩,⟨(R u71 Z742 71),(R u101 Z1898 101),Z3158,Z4050⟩,⟨Z977,Z2262,Z3564,Z4148⟩,⟨Z1229,Z2462,Z3861,Z1229⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z1366 u28 28) u59 59),(R (R Z2567 u18 18) u58 58),Z3906⟩,⟨Z522,(R u94 Z1634 94),Z2806,Z3994⟩,⟨Z782,(R u101 (R u71 Z2000 71) 101),Z3322,Z4077⟩,⟨Z1076,Z2339,Z3637,Z1076⟩⟩,⟨⟨Z184,(R Z1469 u30 30),Z2651,Z3938⟩,⟨Z589,(R u100 Z1749 100),(R u57 Z2923 57),(R Z4017 u90 90)⟩,⟨Z811,(R (R Z2140 u10 10) u58 58),Z3386,Z4115⟩,⟨(R u71 Z1163 71),Z2366,Z3715,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u94 (R Z1551 u90 90) 94),(R u120 (R u100 Z2692 100) 120),(R Z3957 u60 60)⟩,⟨(R u94 Z688 94),(R u100 Z1866 100),(R u123 (R u121 Z3041 121) 123),Z4035⟩,⟨Z922,Z2224,Z3477,Z4133⟩,⟨(R Z1206 u56 56),Z2411,Z3786,(R Z1206 u56 56)⟩⟩,⟨⟨(R u74 Z470 74),Z1577,Z2772,Z3975⟩,⟨(R u71 Z751 71),Z1905,Z3211,Z4057⟩,⟨(R (R Z994 u18 18) u28 28),(R u100 Z2267 100),Z3570,Z4153⟩,⟨(R u57 Z1245 57),(R Z2482 u128 128),Z3875,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1427,Z2595,Z3920⟩,⟨Z545,(R u37 (R u1 Z1666 1) 37),(R u120 Z2834 120),(R Z3999 u90 90)⟩,⟨Z791,(R u120 (R u100 Z2054 100) 120),Z3331,Z4087⟩,⟨(R u94 Z1104 94),Z2343,Z3651,(R u94 Z1104 94)⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1499 u89 89) u125 125),(R u100 Z2676 100),(R Z3942 u90 90)⟩,⟨Z605,(R Z1763 u66 66),(R u57 Z2927 57),(R Z4021 u90 90)⟩,⟨(R u82 (R u65 Z840 65) 82),(R u74 Z2158 74),Z3424,Z4119⟩,⟨(R u71 Z1172 71),Z2371,Z3724,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1557,(R u37 Z2714 37),Z3961⟩,⟨(R u7 Z713 7),(R u100 Z1870 100),(R u57 Z3110 57),Z4041⟩,⟨Z935,(R (R Z2248 u36 36) u60 60),Z3515,Z4139⟩,⟨(R u120 Z1217 120),Z2429,Z3795,(R u120 Z1217 120)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1584,(R u120 Z2783 120),Z3980⟩,⟨Z762,(R u37 Z1915 37),Z3226,(R Z4062 u60 60)⟩,⟨(R u82 Z1007 82),Z2276,Z3578,(R Z4159 u60 60)⟩,⟨(R u57 Z1253 57),(R Z2487 u128 128),Z3880,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1437,(R Z2616 u59 59),Z3925⟩,⟨(R (R Z570 u10 10) u28 28),(R u101 (R u65 Z1692 65) 101),Z2858,Z4007⟩,⟨Z798,(R u57 Z2067 57),Z3339,Z4093⟩,⟨(R u7 Z1135 7),Z2348,Z3666,(R u7 Z1135 7)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u94 Z1534 94),(R u120 Z2684 120),Z3947⟩,⟨(R Z650 u69 69),(R u100 Z1799 100),(R u123 (R u121 Z3027 121) 123),(R Z4026 u90 90)⟩,⟨(R u82 Z897 82),Z2179,Z3433,Z4123⟩,⟨Z1183,Z2377,Z3754,Z1183⟩⟩,⟨⟨(R u71 Z368 71),Z1563,(R u101 Z2742 101),Z3965⟩,⟨(R u71 Z733 71),(R u101 Z1891 101),(R u57 Z3117 57),Z4045⟩,⟨Z966,(R u100 Z2257 100),Z3534,(R Z4144 u60 60)⟩,⟨Z1225,Z2439,Z3825,Z1225⟩⟩,⟨⟨Z497,Z1589,(R u120 Z2791 120),Z3984⟩,⟨Z769,(R u101 Z1939 101),(R u64 Z3267 64),Z4068⟩,⟨Z1025,Z2299,Z3610,(R Z4166 u60 60)⟩,⟨(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),(R u57 Z2499 57),Z3896,(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1363 u28 28) u59 59),(R (R Z2563 u18 18) u58 58),(R Z3903 u90 90)⟩,⟨Z512,(R u64 Z1615 64),Z2796,Z3991⟩,⟨Z776,(R u101 (R u71 Z1988 71) 101),Z3318,Z4073⟩,⟨Z1056,Z2330,Z3620,Z1056⟩⟩,⟨⟨Z158,(R Z1446 u90 90),(R u123 Z2637 123),Z3935⟩,⟨(R u74 Z584 74),Z1732,(R (R u120 Z2909 120) u128 128),(R Z4014 u60 60)⟩,⟨Z803,Z2117,Z3382,Z4101⟩,⟨(R u7 Z1146 7),Z2359,Z3708,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z327 71),(R u94 Z1542 94),(R u100 Z2689 100),Z3953⟩,⟨(R (R Z678 u10 10) u30 30),(R u100 Z1855 100),(R u123 (R u121 Z3038 121) 123),(R Z4032 u90 90)⟩,⟨Z917,(R Z2194 u59 59),Z3452,Z4130⟩,⟨Z1196,Z2388,Z3776,Z1196⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1569,Z2762,Z3972⟩,⟨(R u71 Z745 71),(R u101 Z1899 101),(R (R Z3183 u30 30) u58 58),Z4054⟩,⟨Z980,(R u100 Z2263 100),Z3566,(R Z4150 u60 60)⟩,⟨(R u57 Z1239 57),Z2463,Z3866,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1388 u89 89),Z2579,Z3908⟩,⟨Z525,(R u94 Z1643 94),(R Z2829 u56 56),(R Z3996 u60 60)⟩,⟨Z787,Z2011,Z3324,Z4078⟩,⟨Z1079,Z2340,Z3642,Z1079⟩⟩,⟨⟨(R u100 Z185 100),(R Z1470 u30 30),(R (R (R Z2668 u36 36) u56 56) u60 60),Z3939⟩,⟨Z597,(R u100 Z1750 100),(R u57 Z2924 57),(R Z4018 u90 90)⟩,⟨(R u1 Z823 1),(R (R Z2141 u10 10) u58 58),Z3388,Z4116⟩,⟨(R u71 Z1165 71),Z2367,Z3716,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z335 7),(R u94 (R Z1552 u90 90) 94),(R u100 Z2693 100),Z3958⟩,⟨(R u94 (R u74 Z690 74) 94),(R u100 Z1867 100),(R u123 Z3050 123),Z4037⟩,⟨Z924,Z2227,Z3501,Z4135⟩,⟨(R u120 Z1212 120),Z2414,Z3789,(R u120 Z1212 120)⟩⟩,⟨⟨(R u74 Z473 74),Z1581,Z2773,(R Z3977 u60 60)⟩,⟨Z754,(R u37 Z1910 37),(R u64 Z3215 64),Z4058⟩,⟨(R Z995 u28 28),Z2268,Z3572,(R Z4155 u60 60)⟩,⟨(R u57 Z1248 57),(R Z2484 u128 128),Z3876,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1428,Z2597,Z3922⟩,⟨Z546,(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),Z4000⟩,⟨Z794,(R u100 Z2055 100),Z3333,Z4088⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2344,Z3661,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨Z261,(R u94 Z1528 94),(R u120 Z2678 120),Z3943⟩,⟨Z609,Z1765,(R u57 Z2928 57),(R Z4023 u90 90)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u74 Z2161 74),Z3427,Z4120⟩,⟨(R u71 Z1174 71),Z2372,Z3732,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1559,(R u37 Z2716 37),(R Z3962 u90 90)⟩,⟨(R u7 Z716 7),(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57),Z4042⟩,⟨Z943,(R u100 Z2251 100),Z3519,Z4140⟩,⟨(R u120 Z1221 120),Z2433,Z3820,(R u120 Z1221 120)⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1585,Z2784,(R Z3981 u90 90)⟩,⟨Z764,(R u101 Z1933 101),(R Z3237 u59 59),Z4063⟩,⟨(R u82 Z1010 82),(R u37 Z2278 37),Z3579,Z4160⟩,⟨(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),(R u57 Z2490 57),Z3881,(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1438,(R Z2618 u59 59),Z3926⟩,⟨(R Z571 u28 28),(R u101 (R u65 Z1698 65) 101),(R u120 Z2888 120),Z4009⟩,⟨Z799,(R u57 Z2070 57),Z3341,(R Z4097 u60 60)⟩,⟨(R u7 Z1137 7),Z2349,Z3668,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1535 94),(R u120 (R u100 Z2685 100) 120),Z3949⟩,⟨Z652,Z1817,(R u123 (R u121 Z3028 121) 123),(R Z4027 u90 90)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2183,Z3437,(R Z4126 u60 60)⟩,⟨Z1184,Z2380,Z3756,Z1184⟩⟩,⟨⟨Z386,Z1564,(R (R Z2748 u113 113) u125 125),Z3966⟩,⟨(R u71 Z736 71),(R u101 Z1892 101),(R u57 Z3118 57),(R Z4047 u60 60)⟩,⟨Z969,(R u100 Z2258 100),Z3545,Z4145⟩,⟨(R u120 Z1226 120),(R u64 Z2447 64),Z3830,(R u120 Z1226 120)⟩⟩,⟨⟨Z499,Z1590,(R u120 Z2792 120),Z3986⟩,⟨Z770,(R u101 Z1940 101),(R u64 Z3268 64),Z4069⟩,⟨Z1028,(R u101 Z2304 101),Z3613,Z4167⟩,⟨(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),(R u57 Z2503 57),Z3897,(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485851 ok2485851)
