import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2296210 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (lf 88521223381137) (lf 565315) (lf 7584194667)) (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 32438613270563) (lf 15906611405) (lf 2040021)) (node (lf 47830433718291) (lf 91882494582086001678942224) (lf 119311307448473) (lf 3211535)) (node (lf 981886983952621714) (lf 104466222637226) (lf 141302345490641) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 11208532131) (lf 56630687899719) (lf 1135039063399170220)) (node (node (lf 3288473613) (lf 1736899) (lf 3288473613) (lf 3288473613)) (lf 1351139265060642828) (lf 62128917192721) (lf 1024123)) (node (lf 6715326495144419672198) (lf 132503030800529) (lf 14832853147) (lf 3522841)) (node (lf 8117414155484147122316) (lf 1564735) (lf 195720318304324) (lf 3342673))) (node (node (node (lf 581639) (lf 92369177608216) (lf 581639) (lf 581639)) (lf 56628540137507) (lf 110514274869385) (lf 1076488969238724782)) (node (node (lf 1204243) (lf 2031823) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 990910679573102740) (lf 1720442135784570974)) (node (lf 119307280507029) (lf 34638307581975) (lf 123709890928845) (lf 3522857)) (node (lf 12819112095) (lf 106115691405487) (lf 130857387475110) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 109962437656616) (lf 92918464454789) (lf 92918464454789)) (lf 1333091880732508168) (lf 1925325) (lf 8892402629997261095088)) (node (node (lf 10182728842672787832836) (lf 16644882534) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1450033) (lf 1777753) (lf 3162371)) (node (lf 7969822190145161560200) (lf 136902151184567) (lf 123710025195735) (lf 3408183)) (node (lf 53328528777241) (lf 106115691421873) (lf 136904835915945) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 123705863938193) (lf 1614019) (lf 68726792478765)) (node (node (lf 9961593105864873607174) (lf 138550679928886) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082665643) (lf 647239) (lf 974935)) (node (lf 47832446984211) (lf 132503030849709) (lf 136904298930329) (lf 3326223)) (node (lf 10477894764999764770828) (lf 104466155389082) (lf 8302034753247350751392) (lf 3342663))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 95119098552483) (lf 7896134315035445444742) (lf 62129856897071)) (node (node (lf 3288604689) (lf 16107724912) (lf 3288604689) (lf 3288604689)) (lf 130303739125925) (lf 132505178579089) (lf 1007723)) (node (lf 18143619768341) (lf 417827) (lf 68725987057755) (lf 3490077)) (node (lf 2214846487) (lf 35738356211743) (lf 108203214782563847118798918) (lf 3359063))) (node (node (node (lf 1630343) (lf 117657945423896) (lf 1630343) (lf 1630343)) (lf 100616656707747) (lf 114912455598217) (lf 62129856716849)) (node (node (lf 5570256915) (lf 16107864176) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 52232641372183) (lf 1720439936224313406)) (node (lf 119307280507017) (lf 11437512780695877238806) (lf 9298167940976811344076) (lf 3440941)) (node (lf 14966579355) (lf 105015911309487) (lf 7047274537) (lf 3473761))) (node (node (node (lf 92919001391241) (lf 131952670539816) (lf 92919001391241) (lf 92919001391241)) (lf 1333122667527872520) (lf 1053962173398220994) (lf 1007735)) (node (node (lf 86321931657349) (lf 16913465468) (lf 86321931657349) (lf 86321931657349)) (lf 62125695688745) (lf 53332287234073) (lf 3285391)) (node (lf 32437539397651) (lf 106115288604825) (lf 1004422578034032798) (lf 3522871)) (node (lf 35736342700049) (lf 141300197744817) (lf 132506789159081) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 123708011454617) (lf 4899512325) (lf 8389501005)) (node (node (lf 1302663) (lf 16644522042) (lf 1302663) (lf 1302663)) (lf 129205167055019) (lf 1695943) (lf 7986667575)) (node (lf 84023517546408279781031942) (lf 106114751766697) (lf 9150593986187843141784) (lf 3211543)) (node (lf 88521223397517) (lf 103916399599773) (lf 9445746396616225063072) (lf 3490121))) (node (node (node (lf 13221601413) (lf 1736711) (lf 13221601413) (lf 13221601413)) (lf 94569074278532) (lf 44535120453701) (lf 110620845065368920025317422)) (node (node (lf 10805715085) (lf 123158724870216) (lf 10805715085) (lf 10805715085)) (lf 130303739076749) (lf 132506252353681) (lf 1711436586065690716)) (node (lf 10330320810210796666888) (lf 3691405331) (lf 53332555702301) (lf 3359011)) (node (lf 4228112411) (lf 34638576148527) (lf 131407277777095) (lf 3490135))) (node (node (node (lf 40134925950981) (lf 16644243480) (lf 40134925950981) (lf 40134925950981)) (lf 127005875314855) (lf 8560262138234951729288) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 103367511432038939215052822) (lf 141304224686273)) (node (lf 119309428007061) (lf 855785096552431766) (lf 1826911) (lf 3309873)) (node (lf 1318945) (lf 860289795624386718) (lf 7584161865) (lf 3391845))) (node (node (node (lf 6198790635083801870468) (lf 14228488236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6789194545579406164104) (lf 7315497029) (lf 1007715)) (node (lf 702645114753925252) (lf 62125695672361) (lf 119311441764505) (lf 3449251)) (node (lf 87421711769747) (lf 1116994424628641944) (lf 53332690051105) (lf 3522875)) (node (lf 87045020344130017658339344) (lf 141300197728417) (lf 7449976939) (lf 3375473)))) (node (node (node (node (lf 873787397950718084) (lf 3473789) (lf 873787397950718084) (lf 873787397950718084)) (lf 8265006124671624741008) (lf 117111747289221) (lf 132507057627309)) (node (node (lf 927837191354318982) (lf 126456722931776) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926672416811) (lf 53331750395977) (lf 16712016057)) (node (lf 118208171548823) (lf 132504104607917) (lf 6241869851) (lf 3408153)) (node (lf 121508719730837) (lf 139101174472861) (lf 6913024035) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 16107044871) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613411) (lf 99135164195684672269221896) (lf 131407411994799)) (node (node (lf 11879587985) (lf 1736783) (lf 11879587985) (lf 11879587985)) (lf 8707709974640019669132) (lf 5839151123) (lf 208915598770268)) (node (lf 10330573015638421454856) (lf 20669939732) (lf 123709890978005) (lf 3375401)) (node (lf 6375858207) (lf 4228309039) (lf 130857454854310) (lf 3277149))) (node (node (node (lf 40134926082057) (lf 131951865233436) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 876635) (lf 141303419363505)) (node (node (lf 1946329107) (lf 131956428636256) (lf 1946329107) (lf 1946329107)) (lf 12819226791) (lf 122060287959238) (lf 141303956119745)) (node (lf 7969714099905612644488) (lf 855785096552431766) (lf 6510338079) (lf 3473717)) (node (lf 53328528793625) (lf 175926223028256) (lf 136905372803303) (lf 3539301))) (node (node (node (lf 1155085) (lf 16644407340) (lf 1155085) (lf 1155085)) (lf 8560118009301034123400) (lf 14832771277) (lf 811059)) (node (lf 954848893111279748) (lf 62126769446953) (lf 119311441666201) (lf 3178761)) (node (lf 102815008776339) (lf 11585104751532957909018) (lf 12986944728738600452128) (lf 3408193)) (node (lf 123705863954589) (lf 9445602264933595545760) (lf 15906726059) (lf 3482023))))) (node (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (lf 106113677893785) (lf 581699) (lf 68727060930667)) (node (node (lf 95118293049477) (lf 126456051843126) (lf 95118293049477) (lf 95118293049477)) (lf 58827831877675) (lf 14832738445) (lf 2072789)) (node (lf 30238650343447) (lf 91882494649641645491191824) (lf 136903762026649) (lf 3244303)) (node (lf 1286173) (lf 104466222637210) (lf 123709622460577) (lf 3178821))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (lf 11476967587) (lf 98530627489893313900199942) (lf 1957999)) (node (node (lf 2214731785) (lf 14362894422) (lf 2214731785) (lf 2214731785)) (lf 97318390292645) (lf 101553901283135817486237712) (lf 8389615723)) (node (lf 7895918115861830975622) (lf 132504104607889) (lf 14967070875) (lf 3195163)) (node (lf 8117414157133615890572) (lf 35738356244527) (lf 195720318353476) (lf 3227987))) (node (node (node (lf 1122439) (lf 100065759117336) (lf 1122439) (lf 1122439)) (lf 56628540203047) (lf 128107668906183) (lf 1974385)) (node (node (lf 1543675923) (lf 14363033686) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 1761367) (lf 1720442135784570942)) (node (lf 88520954929289) (lf 65425170161703) (lf 123709890928797) (lf 3195179)) (node (lf 14966595743) (lf 106115691405471) (lf 1908841) (lf 3375457))) (node (node (node (lf 92919001325701) (lf 14228455464) (lf 92919001325701) (lf 92919001325701)) (lf 1333122667527872550) (lf 1794243) (lf 9445818464107209818288)) (node (node (lf 86321931657363) (lf 138553901154406) (lf 86321931657363) (lf 86321931657363)) (lf 26941189365801) (lf 53332287348809) (lf 3195139)) (node (lf 1269787) (lf 101717107875993) (lf 123710025162911) (lf 3424567)) (node (lf 35736342732817) (lf 106115691421857) (lf 128108608430249) (lf 3506535)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 123708011454621) (lf 1630403) (lf 8389533805)) (node (node (lf 1187975) (lf 14228602938) (lf 1187975) (lf 1187975)) (lf 102815948431523) (lf 778319) (lf 974903)) (node (lf 47832447049751) (lf 106114751783081) (lf 136903761928345) (lf 3358995)) (node (lf 10478164982626875818004) (lf 106115557187757) (lf 9445746397716005191840) (lf 3408201))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 8486430125394151096454) (lf 7584210991)) (node (node (lf 5436088337) (lf 2031683) (lf 5436088337) (lf 5436088337)) (lf 130304812884139) (lf 132506252353737) (lf 1007707)) (node (lf 13745439023113) (lf 417811) (lf 53332555816989) (lf 3522845)) (node (lf 4228128799) (lf 4362592311) (lf 108203214782563847118798886) (lf 3408215))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 8560262142083443769540) (lf 62129722499121)) (node (node (lf 82814444134824463330082835) (lf 2031828) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449600047) (lf 103367511432038939215151174) (lf 14093861976347205419070)) (node (lf 119309428007063) (lf 93696104730988573316399126) (lf 9298167940976811344028) (lf 3457325)) (node (lf 12819095703) (lf 105015911309471) (lf 62129454243913) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 16644374568) (lf 110511187435657) (lf 110511187435657)) (lf 92919941079177) (lf 1679437) (lf 974947)) (node (lf 117108525703317) (lf 62126769446959) (lf 123709622509781) (lf 3293443)) (node (lf 50031738724379) (lf 136902151184553) (lf 1843297) (lf 3359035)) (node (lf 53328528744465) (lf 141300197744801) (lf 136904835670185) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 11953832472922519257092) (lf 8389500973)) (node (node (lf 1433735) (lf 14228652096) (lf 1433735) (lf 1433735)) (lf 1053937981860438178) (lf 1827023) (lf 17249018089)) (node (lf 100615582834835) (lf 97318390276241) (lf 1794139) (lf 3227927)) (node (lf 121506840682651) (lf 139100906021021) (lf 843875) (lf 3539273))) (node (node (node (lf 11074183301) (lf 1736839) (lf 11074183301) (lf 11074183301)) (lf 94569275629700) (lf 40136939708425) (lf 132507192090855)) (node (node (lf 10805715081) (lf 131954818023496) (lf 10805715081) (lf 10805715081)) (lf 6936768500368374268044) (lf 8855446076609906966728) (lf 208915598884972)) (node (lf 84628054144109948558278664) (lf 3959840803) (lf 68725987057693) (lf 3211559)) (node (lf 6375596059) (lf 4228341815) (lf 128108608413863) (lf 3539287))) (node (node (node (lf 22541666230281) (lf 138548666662936) (lf 22541666230281) (lf 22541666230281)) (lf 127005338427555) (lf 8560262142083443769480) (lf 141303419363565)) (node (node (lf 84672462880915) (lf 131955757547606) (lf 84672462880915) (lf 84672462880915)) (lf 11745452199) (lf 103367511432038389123694614) (lf 141304224555201)) (node (lf 119307817394313) (lf 104465954168998) (lf 53332690034775) (lf 3375413)) (node (lf 18144022470681) (lf 1581121) (lf 7584161833) (lf 3424613))) (node (node (node (lf 7379382255801213173892) (lf 117659287601196) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123428) (lf 5167947789) (lf 1007699)) (node (lf 954848893111279762) (lf 35737416605713) (lf 136904298930391) (lf 3482023)) (node (lf 102815008792731) (lf 1116998273120665752) (lf 53332690018385) (lf 3277119)) (node (lf 87046200935750735069642768) (lf 141300197695649) (lf 7315742763) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (lf 1335331) (lf 918844288368394372) (lf 1135039063399416012)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (lf 1351106279510458380) (lf 62128917192781) (lf 16711884985)) (node (lf 118209782161559) (lf 132503030833297) (lf 6376087579) (lf 3424537)) (node (lf 6936696433977169445004) (lf 1135012671898730668) (lf 1603340847951921220) (lf 3293515))) (node (node (node (lf 73735) (lf 16107233392) (lf 73735) (lf 73735)) (lf 30239724216359) (lf 99135754491495030974873608) (lf 1080995317913796814)) (node (node (lf 14027071633) (lf 1736911) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488437388) (lf 12470404365078690807826) (lf 17249050861)) (node (lf 10330573015638421438472) (lf 20669939732) (lf 123709890977949) (lf 3408169)) (node (lf 86441664369572614550798358) (lf 4228309023) (lf 1071984270166769830) (lf 3342685))) (node (node (node (lf 79791760533807327459983364) (lf 16644276252) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 141303419347177)) (node (node (lf 1946361877) (lf 16644833376) (lf 1946361877) (lf 1946361877)) (lf 16040452263) (lf 122060287959190) (lf 141303419248833)) (node (lf 7969822190145161576596) (lf 104465886920854) (lf 6376087639) (lf 3506485)) (node (lf 53330676293663) (lf 1441187619047604256) (lf 132506789404873) (lf 3359079))) (node (node (node (lf 24740957921293) (lf 12214362166) (lf 24740957921293) (lf 24740957921293)) (lf 8560118009301034107016) (lf 15906513101) (lf 679987)) (node (lf 1237015) (lf 62125695639569) (lf 136903762043033) (lf 3227913)) (node (lf 120409073868947) (lf 11585104749883086422042) (lf 12986944728738332016672) (lf 3440961)) (node (lf 106113677910169) (lf 9445602264933595480224) (lf 16040943787) (lf 3506545))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938201) (lf 680003) (lf 8389501035)) (node (node (lf 112711552966797) (lf 131953610063926) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 8707854109071898083468) (lf 16913465556)) (node (lf 47830836387863) (lf 97318524526761) (lf 136904298930377) (lf 3260687)) (node (lf 15944730714125) (lf 855787295844155546) (lf 141302345375905) (lf 3211591))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (lf 11476983971) (lf 98531217821735768159698950) (lf 7584211051)) (node (node (lf 3288473609) (lf 15033172035) (lf 3288473609) (lf 3288473609)) (lf 97318390292621) (lf 132505178579145) (lf 8389615707)) (node (lf 7896026205551422750854) (lf 450611) (lf 122060556427418) (lf 3244315)) (node (lf 1302559) (lf 35738356244511) (lf 1892455) (lf 3277139))) (node (node (node (lf 1237127) (lf 102264782405656) (lf 1237127) (lf 1237127)) (lf 88858040197222780681601030) (lf 119310502125705) (lf 62129856946225)) (node (node (lf 1812111379) (lf 15034122336) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 48934106587207) (lf 1720442135784439870)) (node (lf 101715631349911) (lf 11437512784544503578662) (lf 123709890863261) (lf 3244331)) (node (lf 10671579287) (lf 106115691372719) (lf 7584161895) (lf 3408225))) (node (node (node (lf 110511187370117) (lf 117659019165736) (lf 110511187370117) (lf 110511187370117)) (lf 1333122667058085896) (lf 1925315) (lf 9445818464106941382832)) (node (node (lf 117108257235091) (lf 16644964464) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622125) (lf 53332287348761) (lf 3227907)) (node (lf 17044376608787) (lf 136901614297257) (lf 1008928926708908190) (lf 3473719)) (node (lf 53328528777233) (lf 141300197744829) (lf 136905372803273) (lf 3539303)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 106113677861009) (lf 1613893) (lf 7584194605)) (node (node (lf 1302673) (lf 117660227125306) (lf 1302673) (lf 1302673)) (lf 129204227498147) (lf 909391) (lf 7986798679)) (node (lf 84022336846697872777953286) (lf 132503030849705) (lf 9150593986187843240136) (lf 3391763)) (node (lf 10478164982626875768844) (lf 106115557187741) (lf 9445746397716005126304) (lf 3424585))) (node (node (node (lf 10000375941) (lf 10200743943) (lf 10000375941) (lf 10000375941)) (lf 94569275629730) (lf 8486466157489704943750) (lf 7449960551)) (node (node (lf 5436219409) (lf 2031811) (lf 5436219409) (lf 5436219409)) (lf 130304007577765) (lf 123709085524113) (lf 1007675)) (node (lf 48930482233365) (lf 3959873587) (lf 68725718605853) (lf 3359007)) (node (lf 6375612447) (lf 4362592303) (lf 108203214755541699262988326) (lf 3424599))) (node (node (node (lf 22541666164741) (lf 126454038577176) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 7969930299079227113608) (lf 13577312605488510992464)) (node (node (lf 10134659219) (lf 16913170556) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 103367511432038939215151126) (lf 141304224751857)) (node (lf 88520954912905) (lf 101717107859607) (lf 9298154428528259072156) (lf 3522861)) (node (lf 14966579351) (lf 864796144299262110) (lf 62129454243881) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 138549740404776) (lf 110512261177481) (lf 110512261177481)) (lf 128104447402149) (lf 6241787981) (lf 974931)) (node (lf 117108257235077) (lf 35737416605737) (lf 119311441764553) (lf 3326211)) (node (lf 50031738740763) (lf 136902151184537) (lf 53332690051161) (lf 3391803)) (node (lf 53330676293657) (lf 106115557171377) (lf 1117024664621465800) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (lf 7084274890716363292816) (lf 117111747322053) (lf 68726792233005)) (node (node (lf 1433759) (lf 117660629778496) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 1958095) (lf 17249018041)) (node (lf 118207768879251) (lf 132503030833321) (lf 6376104027) (lf 3277079)) (node (lf 86322065875085) (lf 106115557073053) (lf 876643) (lf 3195211))) (node (node (node (lf 13221666949) (lf 14362402902) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 44535120453641) (lf 132507192090799)) (node (node (lf 11879456905) (lf 16644636744) (lf 11879456905) (lf 11879456905)) (lf 8707709976289488486564) (lf 8265082710607389065360) (lf 208915598884956)) (node (lf 10330573015638421454868) (lf 2523186) (lf 68725718491165) (lf 3227943)) (node (lf 4228112407) (lf 4228341807) (lf 131407143297191) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 14228357148) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 8560262142083443753096) (lf 141303419363561)) (node (node (lf 1220629) (lf 16644751446) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 119311441649815) (lf 141303956250849)) (node (lf 119309428072601) (lf 104465954168982) (lf 6510338139) (lf 3391797)) (node (lf 35736342749213) (lf 35738356162593) (lf 7047028777) (lf 3457381))) (node (node (node (lf 7379454313395251101828) (lf 123156845821996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560081976655523119240) (lf 7315628109) (lf 1007667)) (node (lf 954846693886673028) (lf 62126769446957) (lf 123709622509721) (lf 3514795)) (node (lf 102814874558611) (lf 1531963) (lf 12986944728738600517712) (lf 3350935)) (node (lf 88521357631641) (lf 7121298999747529801888) (lf 7449960491) (lf 3441009)))) (node (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (lf 2886000675) (lf 954875284410613892) (lf 1135039063399415980)) (node (node (lf 1140957193) (lf 16644571200) (lf 1140957193) (lf 1140957193)) (lf 1351139265060642858) (lf 62128917192777) (lf 141303956185305)) (node (lf 118209782145171) (lf 106114751733905) (lf 104576584825608357357961242) (lf 3473689)) (node (lf 8117414157133615939732) (lf 1135011022429847708) (lf 195720318353506) (lf 3342667))) (node (node (node (lf 188423) (lf 2031623) (lf 188423) (lf 188423)) (lf 56628003282983) (lf 99135754527523827993837576) (lf 1080995317913600174)) (node (node (lf 14027202705) (lf 15033172047) (lf 14027202705) (lf 14027202705)) (lf 1433647) (lf 14832836821) (lf 7986733119)) (node (lf 84122774184073) (lf 2523156) (lf 139103053766869) (lf 3424553)) (node (lf 10805829787) (lf 96111964126363120197550110) (lf 127558852591782) (lf 3211615))) (node (node (node (lf 79791760605864921497911300) (lf 100066832859176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1384489) (lf 1679555) (lf 9445818464107210014928)) (node (node (lf 1677893637) (lf 138553498501216) (lf 1677893637) (lf 1677893637)) (lf 16040583343) (lf 118761685827734) (lf 1157563659344281824)) (node (lf 7969822186296669536392) (lf 106115288719529) (lf 6376054815) (lf 3522869)) (node (lf 18143888220177) (lf 1441187619047604256) (lf 132506789404841) (lf 3408231))) (node (node (node (lf 9887797112474236461060) (lf 14228570166) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1400875) (lf 15906480325) (lf 13651140118577370775602)) (node (lf 17044108140563) (lf 62126769446929) (lf 123709622493385) (lf 3178765)) (node (lf 981871590655615122) (lf 105015911211163) (lf 12986944727638820388896) (lf 3473729)) (node (lf 123705863954585) (lf 9445602264933327044768) (lf 130857723322538) (lf 3539313))))) (node (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (lf 106113677893777) (lf 811075) (lf 7315742765)) (node (node (lf 918828892453707908) (lf 16644489270) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736881380318601250) (lf 663631) (lf 974951)) (node (lf 47832447000599) (lf 106114751783085) (lf 123709622395033) (lf 3293455)) (node (lf 51129505521677) (lf 103366643761306) (lf 9445746397716005191888) (lf 3227975))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (lf 93469629776035) (lf 127008023060679) (lf 7584211047)) (node (node (lf 5435957257) (lf 16107044931) (lf 5435957257) (lf 5435957257)) (lf 103915460059301) (lf 132506252353741) (lf 8389615675)) (node (lf 1253401) (lf 483379) (lf 1810525) (lf 3326235)) (node (lf 2214846491) (lf 4362592315) (lf 61029942616135) (lf 3342675))) (node (node (node (lf 1368199) (lf 14228324376) (lf 1368199) (lf 1368199)) (lf 88859811120685952352403462) (lf 128106595147913) (lf 62129856913457)) (node (node (lf 1812127763) (lf 15436775526) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 52232641470487) (lf 1720442135247568958)) (node (lf 119307817394327) (lf 11437512784544503578646) (lf 121510330736797) (lf 3309867)) (node (lf 12819095707) (lf 106115691372703) (lf 7047274569) (lf 3440993))) (node (node (node (lf 110512261111941) (lf 126455112319016) (lf 110512261111941) (lf 110512261111941)) (lf 10920940892388331929608) (lf 1925339) (lf 9445818463007429755056)) (node (node (lf 117108525670547) (lf 138554572243056) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 48934106505241) (lf 3252619)) (node (lf 32437673631771) (lf 136901614297241) (lf 1008928926440472734) (lf 3506487)) (node (lf 53330676293661) (lf 106115691389089) (lf 136905372803241) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 5167980613) (lf 68727060930605)) (node (node (lf 1433745) (lf 131953878499386) (lf 1433745) (lf 1433745)) (lf 129205167038635) (lf 1712335) (lf 7986798647)) (node (lf 84023517438318590189256710) (lf 132504104607919) (lf 8265118743802991411352) (lf 3178773)) (node (lf 88521223397525) (lf 139101174472891) (lf 9445746397715736690848) (lf 3457353))) (node (node (node (lf 11074117765) (lf 12214255623) (lf 11074117765) (lf 11074117765)) (lf 92370051022980) (lf 1646665) (lf 7449927727)) (node (node (lf 9731940489) (lf 14228717640) (lf 9731940489) (lf 9731940489)) (lf 130304812884133) (lf 132505178546321) (lf 2072701)) (node (lf 48929945329673) (lf 3691405347) (lf 68725987057741) (lf 3178785)) (node (lf 2080595991) (lf 4362592287) (lf 108203214782563297027211302) (lf 3473751))) (node (node (node (lf 40133852209157) (lf 131951596797976) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 8560226109437932765320) (lf 13577312605488510992432)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 103367511405016791359471638) (lf 141304224751809)) (node (lf 101715094446217) (lf 105015642742935) (lf 9298167940976408625308) (lf 3178801)) (node (lf 14966841503) (lf 864796144030826654) (lf 57731273269289) (lf 3375461))) (node (node (node (lf 110512261243017) (lf 109962706092076) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824393) (lf 7315529805) (lf 974899)) (node (lf 117108525670533) (lf 26941055115281) (lf 136903762043093) (lf 3350935)) (node (lf 10404368998033204142098) (lf 136901614182553) (lf 53332690051153) (lf 3440955)) (node (lf 53330676293649) (lf 141300197728433) (lf 1925227) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (lf 8265006124671624773776) (lf 117111478853765) (lf 132507057873069)) (node (node (lf 1695903) (lf 123158187999296) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 1712209) (lf 16712016089)) (node (lf 100615985504407) (lf 106114751766673) (lf 6241869907) (lf 3375385)) (node (lf 121506572230797) (lf 139101174472877) (lf 811043) (lf 3244363))) (node (node (node (lf 13221798021) (lf 15033171975) (lf 13221798021) (lf 13221798021)) (lf 30239321546787) (lf 99135754527527676485877828) (lf 132507192058031)) (node (node (lf 14026940553) (lf 138551887888456) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486540) (lf 6107619411) (lf 1711436586065690716)) (node (lf 10330573011789929414664) (lf 20669939732) (lf 12839366271999406604316) (lf 3309863)) (node (lf 6375596055) (lf 4228341791) (lf 130857454854342) (lf 3244381))) (node (node (node (lf 40134926016521) (lf 117658213859356) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 876621) (lf 132507192074449)) (node (node (lf 1677893651) (lf 138552827412566) (lf 1677893651) (lf 1677893651)) (lf 16040452267) (lf 122609976533143) (lf 141303956250817)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 6510338135) (lf 3424565)) (node (lf 35736342749209) (lf 175926223028272) (lf 62129453998121) (lf 3506533))) (node (node (node (lf 7379454317793297612932) (lf 131952938975276) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560118005452542083208) (lf 14027432133) (lf 811091)) (node (lf 954848892909928580) (lf 35737416572945) (lf 136903762043081) (lf 3547567)) (node (lf 120409073885339) (lf 11585104751532957909034) (lf 12986944728738600517664) (lf 3375425)) (node (lf 106113677910173) (lf 9445602264933595545776) (lf 16040960235) (lf 3457393)))) (node (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (lf 10699552943005631823907) (lf 1630279) (lf 1135037413930401964)) (node (node (lf 2214731789) (lf 1736771) (lf 2214731789) (lf 2214731789)) (lf 1351139264859291660) (lf 53331750363153) (lf 1153058409375531192)) (node (lf 118209782210711) (lf 132504104607913) (lf 14967087323) (lf 3490073)) (node (lf 8117414157133615939724) (lf 1135012671898615964) (lf 195720049868868) (lf 3178833))) (node (node (node (lf 319495) (lf 2031751) (lf 319495) (lf 319495)) (lf 56628540153895) (lf 99135754527527676485877768) (lf 1080995317645164718)) (node (node (lf 7674638256168252833928) (lf 2031695) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719403) (lf 14564368533) (lf 7449862207)) (node (lf 101715094462613) (lf 1499191) (lf 121510733455517) (lf 3457321)) (node (lf 10805829783) (lf 106115691405495) (lf 1071984270166769830) (lf 3277151))) (node (node (node (lf 84122371432581) (lf 105564391079976) (lf 84122371432581) (lf 84122371432581)) (lf 57727649128487) (lf 1794253) (lf 9445818464107210014896)) (node (node (lf 1946329093) (lf 131956831289446) (lf 1946329093) (lf 1946329093)) (lf 8781505959783715651750) (lf 122060220711062) (lf 1157563658807279808)) (node (lf 7969822190145161576584) (lf 106115288719513) (lf 105784551419033653416149022) (lf 3359031)) (node (lf 35736342732825) (lf 175926222913568) (lf 136904835915977) (lf 3424615))) (node (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (lf 32438747504683) (lf 13758931085) (lf 2072825)) (node (lf 30238247673875) (lf 91880723694654925561987088) (lf 123709622493337) (lf 3162383)) (node (lf 981886983952629915) (lf 855787295844155546) (lf 123710025212113) (lf 3522881)) (node (lf 123708011454623) (lf 9445602263833815416992) (lf 1941613) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p2296210 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8442a54a8b806603da544c3a10c461b0a543c1cb01312a1628f84d8950701bc0af492f8c4624ba540c3c7078a026253fca370de20cd253ec4090816112a53dc31d12c929e608d815e94ef01a405f4a75892a123c3324a73871a0e0a3abc4670a91153e24e86508a97153c22f854a8d931d5c36486b494e303ec537c55109b529b6114828b056529ae114824b0516089a534c24f0c6e16e2533c32114cb01b413c4a63869e09e22a9c4b70aa6132a530c6a10d8929760408a5c94bf26bc4df8a5d8402068a370c80d0dc2001252dc2c106892966037827894af03ec26746fb90121bea52ac50b0bd601bc22a4a538d0222723e3c6a10d611eb62bb87c70f5925b61ae896c94a30c9406d8a48829b02cc013814d00e1293e3ed88108e731f6c39c4a4d8bce1b3434f4a4b8d4e14cc35a479d8f3a116a524c337148f1d540984a458ba609a2521c23506b5290609d8755066d28fe19283488a7b14f42924a3d8a8613f42604a3b893e10fa4b7c35706aa0b644b74a3987420d6a51bc6750cf21adc51ac7d50b3928ce28585eb00de1142518c5e50a0a1a7a517c325066928b608180ff11fd28ae2a884de92d308cc39c473f92d21cfa514c23504cd289e35989390ca12896124893e9447041c348834686ff05cc1bf4a21884216b24ffc317060e026217fc2ff0e9f1d3c044497f8d621f564bf87d492e713a44ff471f92e61c7a390c60b0d651c6e405871a8def1bdc39047018e02022250fc755027528762108a1b8b2616a250cc8fd0675285e1d083fc942b07240c046f38de61cfa509c11501a528461288352941f2404134473d90161cf2506c0fb07420d52480c9010e79282e08e83568f2f1e5c22d4a0983be0f62503c11b09b92816025826893e703444f94a0382360d52500c3a106a527fe0f08059027527f608d89fb86c60d524fcc14304e127de2f486668f7309241a947998f721ba622d86e90f3127d604282ba876308ec1d8834493e707140c049f18f9a1c7a4f7c9010e351bc63ab87590de21bcc40b87d513db1adc338859c923f07f448f49eb82360d5a4f4c68f047e0d124ccc6a707661a2c4cc86b293cf023c18b83d107f927962ce86710d65278e2e4823f04c5278611f893d8b9e09923d4c1ed127a1aca119c8210f5108b6116800b04651dce106831d06d20ff2387c7050fd61dca070c00501c21b84406870e922b161c2c881c31229277e31985b693bb045c04c49db8db608442c849d987560f5a4ebc9c7124324843b5481f903e20843a949d5861a0262032c065082e11424e9c323061e02624e8c0b905a202624e7c11b1309273619383349397164c2ce49c9885a178c21449c78d421aca4e2c3270676244c35946c99016205a16bc5f70c7a0b7416b83808d8f1b2433486c693871ab41bb49c18cde19d436249bf810226ba4dec6710cea26ee2cf89b991fa0cd24dbc2db05a209e210bc1bf042d26d618889a293671a2c1d98346936319d435a49af8e5202644d6c17307960e0a394c2890e5126ae313864c935305d406949a78f2a116a394c3c907011bd637a8728934b08a411349a3845209c24d0c28b070d0f0e1e083c2931b155c36241c1837a0e0c1c381c11319267e1828098933b09341e4835093370dbc2f5898e85370a6c15085f3050d26663628997926620424cac279044209ea4c9c3bf06a926461268098931f142c34f498d85aa02624c5c3df1313255c19e498784a209da4c2c42709b9260e35086130d65260635386b48b0b1a7c33f86de842f161410b49678542259c359497f8ff220624bec24906ad25ee00c89798812102c228497791fa167a1e1c3c3013125b6126896c92eb09241a849738f9a206a4b8c2cf12df070404c496d878a0d424b5c30b049a09e24b4c6f30eb11cae37b872a92cf20643a5c7f90e952596185809892c71fcc3e8c8150fa12586229845108ee10723e3c6f10f8d257e299818c92bb109c2de47238e22203c391495b86d621424acc36d10d5255e478877892ab1404072815c8e87203c3a148a1914200624a9c4ab08a52546285850711b5253e41988bb01312536285850111951f4e40587d292970c7c332494992661f0a4a3c557099925164818738928704d43afc75f10421c5a4a0c08908b61c044078794927f0d4c1ab81cb024524f648583de8f971f343e5493b8aee204e40988150f8924e648487f2926f24cc3f84925924a207a3efc80b0fbd1da637b8768926b058c1bc49339042207a498c6270c9d24be2a886c0925b20943b1c80b0ec524ae12885bc92532094493c80b0f592496410877692470cdc3aec6f70eb91d563aa88150e311ffe33e86b50ffe24864108810923f083c04c491d8ffe19f237cc31f03f60ff202ec08900ba1bfc40686f8923705cc1c1491981020aea384c7890ddf02243778708922f020405f491584260262489c8f5102d24461938336921f242c1ec490d87b21ad4485c77912132054409490789621632482c7cf0fb720843ed490390421d7a480c80b0ef523fe00280890dc6203c38046e7800a1b9637386e491fb1d6447dc7f90fa923e619283368eff1bdc3bf48f7800a116c37288090f2d23d6378875691e71a9c35948f1902a1d523a7c6ff101a1d3a0fcc20903f20262477c39504160fea476c5dd04a209e2232c465003118a612186290b5523ae266867b068d) (ReplayFast.packedGroup 6 0x2142424aed95da099a58dc1ed07b12c6617c83d68fc322ec3f042ef85de09a258bc05303ba04ea58ac3bb07721c02589c80b0f2d290e1d08a429623079c1ec4b0f807a00ec09c4b0d890e122c2bd4b0b83ae0e941ec43a385ce0e8c1eb47bd8f7a157a0d5c1ab035a1b12584c48d09161b02583c405080e247257bc6ad0ab22bda582c6ad076a2c0e31586c296031ab448e4aff8d0e238257ec6270d0e1b02300c60115f716542ce4af98c4a18043274af7876e1b1257ac68911a92bce49b864e8fc300343f04a09874e2822578c36107fe0fe41e389fe95df13541ab4ad587422b52576c23501f60d6a575c91111e21de4574c3a707b12b9e4ab83d895b32b6426e4ae58f361d62571c3ad075e1baa570c5930b92167256fc43d0b3e1f443c54add91f6167256dc6ad074e26324b1c9630c9d2b6608f849309b11fee3e587fa95af1ab44c64ad58d5a2b3a1a6c5bd069a1372569c6c11252132a498c7d10fe624c2568c49f093229f24c6c68913192b3e34386270d852b36347823f0b922b2e2c985ac9593188c2dc4ac78bbe16e24d7c00d135d29f62aa8559128129d602981eb027516661408599043d0136026826480f70bbc03d82a094e7014c17d82688e3b1c7409d4a698d1608ec315834514cf24b43614a5f8ef228b64788334942702243f686308e3b1e3c38e49c98bea0014391c7470509043e063816f0e46043a4e2c2ed07ad1f8600b87e08e1308ec38449af802e00543d349a784fe23fa384c23712f112262448709084922b614089c291531a2c1a248a3838a034409248a187220204159483b877e0e2c1af83f513fe045c1aa483586220da41fa4833864a1fe419b882191e21d821bec38b06fa0fa415b481580d612bc05f480f81ca284a406c17714cd202e194832b0dcd20260b983cb0709201e03080be900b0e2c183831706fd200e2aa85570f3a1ba438386ed0b2e2472400c60b10d10dfe1e1837f01311fe619283468fef0c941a2417b82f6118a3f0c0150ee91f3630887968f830adc1598617002e003411747b5872226ba3d8c6a71389025e0488096803320ec00c47a7907e1e9a3bac8331141194e41a8774892312444e4440b8092102a234c2dd0ca510b6248842c88531244214442b892210aa212c4890849108e2448422884b100c21244238806108a00bc01708d100360068468802b00542344019915200623d3c8ad00311dd6451801888c7118c00c440b8816006222ec45d0031102620480188ddb1dd437647278eea1c9a22dc7c108b502263e08088800b1f0400244bb901212ea39ac8090e691c4e40487128f0f20243c34781901e269a371c80f0dc51bfe40686fe8e831e043a0474d8f021d32396c80b0e591e36405878c8e1b20543864703902a1c0a3b6c8150ed91e963e687b08f231f343c847a38ff21fda3cdc7f90fc11e3e3fc878e8a3b208428e421f9042087a0ddc8210375032e41080ca8cfb201433e4731900e19f2396c8030cf91c36400867c8a3b1ed428e44bb8f4612ea385c7a709751c1e3d284ba88b71e6c22d421f8e62087a0ddc72d0375032e38580ca8e071c3406540898e0e022237fc6ff01111bae3818088800b1bac00246ed8dda0012329c5f70ca618f2218c4e30861279e1c88a5e93230d8c4c849bf94ea29f24bcc03d14591e5604689e6892b12343ca42d7872226fa0e0c49505ad025e04b81c092c325e44b0405d80760172314c68f0c511be61b486f894cf0efc5394a318bd2299a032c50100c9272620589c8842f02ec10b49b3865a26ca4b5c35d12d5091e01f8246848b00fc122410d807a043225dc4050975128e24384a28c631234318455f8916157a209c4010825016e01d805a884b010421244238082108a088c03d0221043e01e810e93a3177453445658daa28c225ac49513a101d6021807480e3010c0384073808601ca247c48f096912ce24784b2824701140914125808a0492090c0450241096e023825a84b3011c12c44938926159220dc409083518ee24a863a8c7b125431e463f892a18fa2b4c4930ad1159e2498566885b102c2164429881610a2320c4950c8110ae205842a80ef010c03b414d80860532562c6270b2616aa387c4270b6d1c163828088877b1b0c32782e90d82193c0dc82fb0e1e0ef2561c24f05bd2236083888c8dc71b8c0024ac180c209c255fc76d102a208a55ec14f017d2aee40e83790ee31e043b84ab986f20cd43a9876b90421daa4b8c0b912e12ade33c859c956b04741aa491d90422472184c31b0612026248bc28b07011f9e0358916851b0a3411346e582de001437287248f2b116c3188795101e1f9a53bc2dd0131120e1be82b2810f01a453b8161090600b40434ab38aa21362558c11f06a92abe2408483056d2ab6489833c9557003c0228007008603dc0ab4aa9845609c2553c099154b01140238350954701bc0b04aa187222a7e1478380953b0c8c2588662953715742ad89408e5f1cbc04444318aea10c426541f1811207c4397c6ff101a1cba3f5c6a10d691c3e38780888e0b1fac3824a998632081c48b4a8f864a27a248bc4af122d29f653e8a8e883b102420e4a9783a20fea2a6c1830a992a5630b866295271cfc1314115822a136a2dfc495092216fa4c8c35506a6045c4c84a91849a0d4a364c6a10d912a3e3328667090217dc2344a8d8406)) (q (ReplayFast.packedGroup 6 0x46c034842904f2142c4b88a8b02c109de13980b504ed0e7e2f0825112560d4c2dc82dd0b7e01241ab81cb0132111434f86810cfe23645d383bf073e0c4c535827304f200a4036840b023a10a21cfc0fb073e17ec31e86d50cb209e4025885511ba212c42381e1148d212e425889703be291a2fdc4670bf60e1c068817c888b01241ab84d5088a24fc13b82790012004c189823091b30dd412883530bc216e416e85bf125601241ab81cb01321a0433f846917821b6436b83e507d218f413c85fb015e0adc42a88d9064e237419d88f5102e292c46648dd81b6211a46cc84b10ea237446c80db0c1a1ec2618c533127530be12885e10b711116222842895a719cc36040f988421a24271855701f219c433b8ad2985b0164274813a98570b5416c82269853033c2924c278656035c19c4b458b2a2d12612c369063a0c2c540809906b3045c1ac4be7822625525e8c11b09e213723c1c52d17cd1b8619e833501b2037c33a832913621b9c359852d0a6a2f42209c6e10f06104a4c3c363130d308e1b1811702bd30861b1825104f205840ae81bf13a9307e39a86ea983b0b1416085aa98370cd433c859e852b0aec15986170529029e10380a6983318cc2dc4891974e224260bc31513e9029e0fb80988147029c051857a982b265c3614c138d161fda608c3150cbd303e5b389c6981b1a8c30486b2981707b41ef4af38b8a2bca604c6d904160ffa603c3250d161a840838a2310661d843b180db121220944e386b514c21b0c28a84750be21e62602c925163515762ae8a6098070dac36c869e91ff08ec11b88fe824307340904c01883e13725fec68f020e139c2108bfd099e19ec33b834917ff2dec2d64bfd8d1e1ecc3d787690f360d2433c85ac80e3141436a84ab0896114c0158071016602d4393858f0a3e26fa5fdc1ed131a04e437b882a97f319ec26749498d8a25242bb432f865e0d22579cacf0c4e2bca5fbc23f07561a2c3fb876111e228ba533c68b0b7a16dc11a862314ce1fda5fac16117e7035419d4bdd8d4a154c5ee86b497e3179c36b869e97df1d4c19a46f18de228ba5f6c60b138d2fae1928a5e97d314a45f3c6a50d692f9635a86b308ea14a43cb45718d421d843b18909104a1ad42b88a6097c71a3c11f89e1086616b25f0c75d145d2f7e17b81ef07bd2f7648487aa97b7188c5b74a47948e0cf25ecc0db03be287e50f833c97af0cf419a8bd581ba202a55bcab70669272e30589ca973f081c0fb8a81173d2f4e2f0892a97a318143cb4bcf8fa62f3640b89c6937b168c4de8b7097970eb41d78940979318ac3128940927724ec35a4bc7926629825e2c75d066927be1ec89ef02712f0e013803304ed17e62fc829497830b741e64bbf8c0a271a5dec60b0ba2289a527c60b143a293c4e34bbb8d62204c2ba4bb989b60d5c16c81cf07992ede2dc835706a60b7408b83cc94371714343862714352b162e28ac49273174c17c8938943b1a243138a1c976b15ac36f412d903a1dfc3ae8b2d067a0cd406e812d10162ece57183d89763149c35a4baf8a661faa487c9c70756243a5d6c62712712eae223820d02bd2ea612a835a971b2e342684ba78d02222a5d2c6a11747164c5b94ba1904624244e34b9f93fe0fda5acc49d0af5250e4a187f88ecf137426c81cd019a048237ec7670ec61e944128b5880fb1bfc37e807c973b13542de4b998d522e625cdc3ad05d60f725ccc6ab128112262ab8a7d0912103c21b4b978d561b025cac10709ca288c33d84cc97271f3c2c987db0b5125ce06d897296b31334339898c8fbf107c26840f98b521f8c3ef87a5104a132c3398b6e81e703cc00480f892cb0dac5c88b59150207dc4b283f69723081c18e83fe8ebf0d243af8136971f24743a94b8d8f4a1f8a3e4c78f0f91283e50783de87530ea45c5c1db07b12e260af815d170f080407b44a5894a12125c2c1750705275619089d497070c941d5834697031d7447c4b7f83a2162a5bec75d06792dee3cd876493bb0d7c540835306aa095c4ee4afb8c0e2bea5bcc4b7097223da198c105020223fa197c32f06621b8a5bbc39507fd24de36089370c9924e64e389390c9d2dd618c839507f52dce5b0861316e323ec40c86b296df1a242ab86c096db1acc49c864c96d7182c5b4c6b316cf244c19a4b6586c20d525b1c05913c12d86309859c84b316f42db82db04b11c9e36a84ab0a0a16422f9c379018e05be1bb83790be605bc393879c96bf04744c24b5d82ce074c0c54b5b884e16dc2de8ad905b6119c31e4b5986c22a041fc4b578c4619725aac8b1084e233a5a9c2ed0f51246618b891896872cb45a143a58aa229820d3c3a5034e0f625a8c3330b2e1c32599c2c116652d3e16482c504c5069e0d38378969b0b1424a4b4b848e09925a4c62d0b510ec619683b0968f08d41a94b458f2e165c3734b038f022c54581894096872d044a081d7075e0f625a0c2e7075a0f5a59fc7430e012cf62ed8b3b84aa16e2590cb2107e92ce617b89408ea317c44a0430381121d441818268966f044409c4b3587661b0a599c08916631d441814b2f86f60ddc0d8816e965b0bdc0f483de9657189436147998f3214da594c1af06f12c9e02c843e890f121c2458574964b121c246864c9647165c2ce4b2192322a02384c3450e120d1a58fc1e90dd52bb65768138963b) (q (ReplayFast.packedGroup 6 0x26c419b4cb987be0f6419e833505ee2b8c65bc0df101526861c88177134132d617d82e9139532ce3718733048d32c61e08384995f199423d865e9953202c5f24bd591ea205c4c14ab9864e2ae2165c6c505961b025e3c1eb00a604e25dbcba910f92a1e1b58a8697531a044434a87863e0ffa3e3c6130f8d27d60bb83828d73010c1ff83f9059e02d454346a396362f1c3bb418b913e22e4418818b0d9a1de41d683af165a1bac0d8c815103a06963ae8bd6831709740f68127113e22e441886750d4e1a8c352833511161d6c47a86f50ef6205c6058b2d05c20b9c17c82ed119221c40c589410327184429786b883170e840d281b1031621541c88aa107020e0c0bb87e1032618644fa4193851616fc0c98774831714cc46e818a83270a244a7828f0fc212a40c948158d422efc4e386b50c2214a44a045fb8bb22cec31182550b7a190c44f88b91062310436a8c57118a1a8465488630bf62ea41a980fb06ce211c0f686cd0e32208c5b788c3084e22bc274805902711b364788909067a0cd45ea8c688bf732a43218c570daa23142ec8b3b0cb21b3436b8c410c6e188c12a85bd002222ec1d08caf108e0d9c0e58357176e253c08d8429045a17ec16b8201102932be1d086a103da32b61ec87770ef224cc47886c3195719bc19a4ca98daa23142ec8b3b0cb2190c62b8c410c6e09541b287b911da08a40e583a110e2253c4c18069103a211c3bf8b1a994f072c1a9822705aa0f32397c35f06a907ce39781f2994b17541344be38b260c94347823f06921d843b287d10de61e6c5f1859e994717242c986f311f62b842cf85ff081a199c22a82e114092b962e48ae499431da43ec4b838d162e0a64fca2d0ec12b962c9868f047e23e457285ac959308d45644c9d8d0223325e2cbc51055326e14786170c6617f2633c50906de244a292c1770a492c0e1b4806902ad200e58388028c431a2c581461d8c3a118431048038916200a1decb0907792c0e5848b028a3b12dc28e4be38b9e2f8a610c5dd184131961ae8356979310046334ad189162b425cfc68918c92e561ca8b9e96f312345e448eb8d2223aa47fc03f11fd2a6e3488b94866300f41984a7d89162a6a4e5c48b14f91e361ae878c8b9b17344e544138802104a202c40516f10dfe1c6837e92df011c4b74c9989f2273a512c011144931f61ae8c7c943b171450e4c178c32305a038c5e500e11666199859895830c4c560439f86ca0e7a573c36f15cd24661ca8918812f023404b49af918226ba248c049092110b6024842c885701242154c97844a096a64ac2890701324e2c7851f0ad11cfe39f833499230a3c1c3401f803e038210bc06f02c2114c10b815c9227179c36a869e890b244c35c42a9811a01a4092815e854f10442cf42a38b26171c2ce419380fe002401b8029054e0a8c1548383017e12140c9817c991f138427484e310a2281c46a4b21872a2c82646c31d1271322e07787a699130efc1a94c879196321634188e8958308ac5604c7597da23a2221c4df0886136a5c8cc5f04e608a43d3495d84a2178c4ae478d98ea2e4454044898ba2127427486a10c161ac45dd88171032206c2ac878d0f461f2c326857d0c4a18ac0f5848899071a84305852f0a522f2449b4c818b96320263ec96b049a0c2c63e802904e5320631386a118ff182c5b64c478fa2311a49fc047127d10a6024842898fb023c039896a98f72a04558809898f309341e4835296b713dc5ad4c778c1a192a4b2c6cf0732259263ac3f707f20c2c0534c738b96189c07c4c71849616e261dcc3b10452b2e2e38aca944b004c5124c6f8466132a636c49f0af531ae1c88175034128862e38593144131a65df8be498cf103c20888f698cb155c4c686730995072e1ab81cb06a52bbe5e9825100922bbc2144c638d421b02630c65f0cca11ec05d848e8cfb24142d444cf899e1e9433e4bff8d1e2ffc1a54a198c1a2864325481389d212744094039883200e2023c045008e0d5a409c1e10a6615f440986b896e3182c5b88c4698bf09cc014827880c30c4c030822b04f5317633f88cc838b09441ab40d181a207125e0c2510b720d4c1ab81cb178130de34386270c161714579864f07421fc41a987db046a30da497c4270e1e24bc26c4c5b8d0e0eb431786c295e71a843058af298b30ecc56b447d88fa107262bc8cd0d9a232244ac89505ea21ca62ac60b179e311a629c60b0f61314644a86d711a5313e1fa82df014d3136021804704f1312e3ae891098930efc1fb4c478c16192a622c68b162a1c042ac86c48c97164c2e2859c8c8b1a842ab864b16de19243228bba8c97208c41489090f961ac43258574987f182c3508c3e958b1a1c5624c438d02211a620c8930dae232261fc6b118731a1c61c4c3d8bee190261dc909130530e631388110fb630de2c985c50b5530d642388c509ca230a619c68110f92b9e2f5806f04f524e6036827a921b07b461641c5838a048a2b9c68710321e8c40889330b8a189c4d585730d81236612a835680eb01d40af489782b6009c0af451d926608cc35086890ab614742698a61036204322fdc39f10aa17ec466853311261a840f3890c90972b9c19e45fb8c46231436a88cd1126218c464860b127116fe0048013045d0e7e2f082510b7e1a0449585b906ae0d4c02482dd0396026413b839f0226) (ReplayFast.packedGroup 6 0x200627884d88f7f230434088ba8f170bcc4a04699864a0eac454463b86ca09ca23dc9d91216271a21dc9b915c10bd6313843b10ea0bd415c443b8c4e11ec15c843b10e511ee1e982f5112a10ee639886e8573183463b85c512c50ac60e58c7901310ab61eb82539216260a0e0c253029f0e44008828b056207041568809057233ac0a7437f9262192a15cc3090c320ada0a7c39105620a2c1568809133e07042308cdf0abe18ec0a782b905d3182c46442b98d5e21b415c8ce30f15053e1df814e85732264623889a855b07042308cdf0abe0e44008828b05620ab44028a6d056e2abc30c863b029e0e841e182070346035415c886111090ae643188f90ea6240c54788c6829f0a2c1c882b100222014159822103820adc23d8aaf0abe002c0098c4f05be0dfc05380bf0346053c07a42ad8382337c1c8801105160ac415682e9087625c434c8229133e0ae40b98cee8d33004417483910562337c0e082ad087625c417083a110be21743df830902e6066c06a86988f7f0e4421d82e107422bca34cc3d70c7f255c47c443b851629b415b8619198d0ba615681c119be1abc1c8801105160ac41c28173133e217c42e83ab05d20adc30c886c85d30b841848af2855b0e4417482ad122d0ba612e81c119be157c1c8828b05620adc2ff8619198a1a62156c2e107420ab445082e8855b337c2af825d0c863314305869883830e4400889a105160ac400b8917070e05cc0e082b70bfa0c2416782ad0c7d0ba646f87bf11090ab617481c187220ac4145838702e6267c48b83a119be0ab4400843b10be07046238866887720041568391122e0e8466f843b04a6311c44c443b900200442ff839105620a2c48b83a119be157c40281c1077e10ec1e14861988e220a21dc207013610ec32588c688771f643ae87cf19a2220c66986a10875200615689a1002e185c2ff839105620a2c1c38173133e245c1d0889b10d207041df8cc511be22142c98ca10b390ab64d080170c2e0ab41c882b105160e1c0b9899f10d2337c2ff82530f17237c234cbcf15c10ab64d080170c2e0e44158828b070e05cc4cf8cdf055a094c66342ad99be17fc1c88cf484a7157c66f825308d2228467b85ff0d32174c15688848d331924349ca2f10f919263ac88f511f6205c4f2446994d6094c66f885d114229ac40082ad864a303a129c28b04a6095411382ad05d3157c5358cf710c5094e1458391038229ac66f855f13420ac43e0828b07220adc2ff8a6b10c6224c67a88c88383157c465828b05620e4400889a114d620143e082e9056e094c60481c10d3216e221dc3250ba603540d18527056e17fc3588ce5102e1d843f988230fa62c946608cdb080200943358ced068e030c36281b711fd0ba666f86a10022157c1458391056220144d08a6b0f82232467d80110abe002c009828b07220ac440289a119be1abc67e81a301ea29ac3e082b704a60ba423d843b0dba33e423486930b7110ee1fd83ff157a0f0a174ccfb0022157c005801305160e4415888051342337c3578cfd034603d441d8a6b0f820adc2ff8253002e245c2f785f707420f0c17480bf09662b1c46542e98136012c03585b90b82170c20f82e910c6231468088230f16218432488af08761004418887d081e1a2c65a86c490c31cec13442e999fe34043f9864f0c9a126c24e887b05d2218243dc82310f53406672887c90f71b0c363868b091615642aa882f10f6250267fc88119ca1a2c41186c299fb2abc2a44cfb8722004405383c1122d1d563aa813499f3002c00981a307ea0db407a4cf78abe0e44008828b0562337c15b880511422324305889319eb33ac6714cf3902e19e43e9859c99e30d846444cef8902067a676c6790cd60d12675c3a1122d2ace3ed893314362bf420f8ab299d3240c4998b8319cf29c43624cdf99be157c46642d185a218f266fc55f1995335e1b389ea999719fc46547bf93c62514547455f8d021a0c474828b05620e4466582b70bfe00444d08cd714d61f0466f8cdd0d020e8445588bf107a23942e98ce3113a0efc1e188870136081c350868b064a29a4672876110461fdc3fc86c50d8606dc31287050dde1efc2af86b1103a205c3ae87d311f2168c01280c311fd157e0db88bf1156149c28a81a30f3a03ac2978851020e157a672c8f1121223e435880d50a4e068a665c28b19ae337c1d08a6b19ba1a0c3408011100a332c0e3830919c222744728cd919c7174c58c87790fa224244f24ce18d061a044744cdf8722245a158c3910562245a66ec68110d5267e0088a6d0626267a66dc2b70bfe167266bc391122e22843408cd699b3239430588e899af1a0c1d088e911ca2384623c6a1159e311c4114cd592663332669c8f911052bce4348af310cd334649986a1159d2286145839107020e1c0e382b10022268418488a10f81333e24e8bbc999b1a844c64ccb85160e441c34cc9864a288a158c28b002226841c880850102005c1e18387038e1ed41e78c2b05ba0ac42fe48a1851600441c8822911420e1c61581c701311f0615b86190f8121b64368cc790d231544334cc5998a17242e988de998b21a42e2886699430c9465089e89987174c2ea88b29983182c2d142538442089412988a106fd262e06d81df131532fe27d850b085132f65f583d699770ecc454475788c21d5a4d8c8f11212)))) (q (q (ReplayFast.packedGroup 6 0x205c3b5875d0fa60ddc1bc891101ba036c06b885b04ee21e4309828104fe0a0c2d086e30e0205b45e4445991b623a4525898310b609dc43c444580221a2c443868711c2001c435825101e20d344748353074220f445588bf0cd209d658d86cd0ef103c600888cb04ea22444e68011000e21ac345888706ba2274465827511220e9c1a688e901e215ac45588bf0cd219bc3a988f50ed61dec40b83791412271c3f58bbf0a320c0e308879884eb004434488d501e213ac003886b069a19bc19a802b91d21a2c443868711c2094434488d50ea623d44998817138e1fac4c18cd90a4e21e42ee831514d616e431180270f4e04741814027845609d4015802709810d36008886e81e3004446d8c870022001c435868b110e0d7444e868711c21a2446a895d116a13a441e88ab117e19bc07883348607136c1ad855107421b1a13bc7bf04a2282c6328395062201145c8878d0bba1b72098c5dd19b104b6015841a81e307b43ad88f50f961dec40b8b1b075a0ebc35e8c6d1029004634580f100221a2443f84ef10f903c600886890d0e03c446884ef118d03c63df8011024e04b41b285e104a224ac2dc804706a6072c2228a7680231a2c340887d0d021a1c46387bf01e2049c344800700221a04096836517a630bc2f082510d3e011c1a981cb05ba026413b88c906ca094450585e1185e196462f85fb081504b6003868110c503c63df81270d12001c008868101e219fc431836517a630bc2f08251073e300c023835306ae2f0416e84d7056207e408f85890a4e2294466411f816e02f413c40f18f7e190c0938689000e0044340867f01e20d9461785e104a20e7c3dd869f008e16141a98a0b039629ec63e83e507d62a0413c8c5f0c7a02bc07a8757034503c6003886280231efc432836517a617841288a25009210a449f8ac706a6072c00482dd013209dc0368231062609e2003c0070a4e22944584007916222a445d88e50d121164345888711aa1a1c470812d113a20f445f866b0cd20d3445a80590baa001c27084eb097e236c38780db10b62dcc44e883d117e19bc43c8395066a19a433787530eb61d643b589f10de609a413282350582004407d835706b60e841df83e7112224d40ce4011978e04e40ec8302800f22a422c812d113a1a1c470868911aa1a2c44388bb11ca0d3445a85d500b222c4335866f118222f4093866b0cde0ce43ad875913e21bcc47d826904ca167c2ce8b6105c208d420685ff10f21304008811f0262003c00380f082631efc36d81310b8218dc32b891482631efc36d85b1153a2a041ad80fb09ae2dfc098411f8f7e1b6c2dc86670b7a18dc25880491502026408f835a80231efc36d820b11de03bc07385910f4e12c40088a80918322a422c812d113a1a1c470868911aa1a2c44388bb11ca0d3445a85d5116220f445f866b0cde236c274870f117b0354260840d13751c3e2ea80590cd619bc19c875b0eb227c437988fb14ea04dc09d826904ca2d840d48b32869b1efc27685db16be109c4c280450e1e16f41a6863704aa31ec3d384af082e112a45dc6690cde2dac458c459190a22a63408458914b19bc364c6c906690fce1f983eb06a9226e4f88136906f1d64379826488b3232c22c86ff18b91eee2ef8b5a88b304b4449868708b2231a236c4f70bca1a7a22cc68b10fa232446583610d121b5c2ec869f08b2230c23682350cde22bc02c85d50e7f1cfc132446d973a0d5a22cc4f711850f560e88134866f174c2ce412d88da232c096846d11b62264334866f066e149c2a186b510b6207406d8922866f226465588f5102e1fac3df868908da235409688db0d16221c093825d07a60dcc34388e111321abc33789c708ea116419b80d501b6216c0238335130623d41ea88790ef62ba444887b505ae0e4410481a288b313ac0258059116a109c66c85db12a50cde337833711ea1dec3ad89f10d1611b4443812704ba0f4c1b983d507b2283409843d5913223d43bd8b2d16821d643798753126611b4096868b110e049c12e83d306e61a1c41e88bf03ae077c37787bb0fde14dc22c85150dfe18c436383a107aa2d1c130446d8d0204b4462889b106e016444c866f0dfe175419a8649117220c444f88c908da23d42ff86050c221b542ec82e10ef62d0c32f86670a2618cc25387e091371a1c46348378d0e20dc34088c691031a044574837913204b4344868b0cde1bfc19a88f50ef6205c4e38bbf0c22226c4678837114a22f444088b116aa2d0c27b851315b1226e344889b11431a04461489b84ba049c3cf8681115e109c038489990f6225664e88e890f719fc437446d8cde1cfc134412d825a321c62e8ce1025b11b4334887b117e22ac41e812d0fd614bc29486cd177e1de45a1487b995623d43bd8b1b0d02062a3cfc681119111b60f6846d0cde297c1ef46ff8cd219bc5b5446d8dfe07b433783350eb623d43e5877b16361af42bb846d0af51bfe17b82f905ce07b4344868b0cde0cd43ad88f513e21f2c3bd8b0f161a2c6c1d786bd15c61bfc2bd87130f3e128c616805910eb035c59b48738cfe3272437c683119521b61b28aef0d3d1bf62ab86fc90d3035c06e86ec90cf32dc19e4861983e091a23dc60b08f51fee32887fb16b1217e06d88f890bb156c26546fb8d422dca02dc05b0df61baa016c22b005a0aea404c32d1975) (q (ReplayFast.packedGroup 6 0x2ca42f9484d823a26a2227c029006e113a402c03f10c1017e074805f09df08040ac44478fce07e2015c36304a20d42003c02b000e2bfa221c2511009001e015800710a21a2446a86df0056110c00388510d16221c1af868911aa046c223883f041a17ec397447d84a2201413c444782b6225c1ab82550f4e039446543f3841a07ec04c402b8886001c1f9802b08fa2134498888309f6046c34f80470e5e281c2fd8bab085500ae00388a10d0200ac27d884680572284003847d0d3e19fc2e185d9088e25c4015868b110900ae003847d0cfe13bc34f85c3005513be3458888888f001c427802b10a50fce00383f3088e13ec2778846888f111c281896287e7110c1e983f30d0231021f9c8a1000e11f43408c5d108e238c08d89d307e62e9c0ad80d518a5274e08d8992805700ac3058bce88fb0db41b0847c9377177460849a590f2186430b89ae86df0dbc27d869e8233056c0b0811900d202624d1c0e901c61e9a4d0c68511d9267e1b1835693232b0418989a30f4d1f9e18d82010fcd261e2a089ae92cb09542de495d9186138c457493f80be0582452c06b0131110e22188a50d16221a471c68b10f9220e343868b110522963458c3288fb1a2c4214443800e110c23e88510d0e1a241b188e111aa09444f541c586c60712337c063112e05742d8803304e111f61b2847d127e1424337811b0dfe011c424ccd7140e0934215834d15051bfe1288cd68cdf0d942848c6712621784128839f17a61a0410280490852247c1a981cb00de0b7404c898702c218f408f80330b67118420e8a5488fb0d9400385b3127e13ec08d84dd009216d4340858519ae0d5426d824d04a2073c215849301321a1423384af15ce190452a803708fa19822dac5e10bd610aa2d9c9310bc2111c2c08cbf1255160612885e106ca2f4c2c289d1009210a40e58a310131110e003866b0cde110c455883f10a2227443586870d12238446a811b109213d443788e90dfe229419a88e50a4e1d4c3ac88f5126623ec3bd8817138e2efc4c185ff0c2221e44658bd11932136c45a85510ac617542da83090b3e160420685b309820d6c07583a110b60f5c36387831699160632f85810cc116d631185b514721b1a130c3d71486098246fc5f116992126221868911aa2274435800710a2236c42488e911be1b7c321800710a21a2446a811b0d0e20fc455866f066a22943a988f50a4e14a4299852f12661dec40b88cb10b62d044c18bbf09b603ac43c84950aa20f3436383a71121237e37f88e49093110c43746df89e2232a221c4430dbe19fc424850912ca1a7c28486870d12257449888e3140e1bfc215856511bd25762ec895d12e3335c2d98a0692df10ac5034965888619fc36a8c9d0d021bfc464495d91a61bfc46b4849800e21344298689109213cc37f884f0d2b1b542ec869e888f1a2442444438d2a1b7c49f895d0d0224c427d811b0d3e1374024842b19ae0d54221844705b2096c0e7801300162e2404c495d8d0225744b1c6891185257627d811b19ae1a7c2d984dc8dbf001c1b38c428d2b001c34a86df109a24c427d811b09ba0124215868119ae0d5426d82d9039e096c04c8013001601ac5c446df8d2a19fc36f893f0d02169432188a109f6046c26e842719ae0d5426d8235074215440e784930a26218c46688c50cde229419a852f0ea61d6447a889f115e24cc37988170baa1b1c1318bbf1699228634488a0927f001c6214935840207e2498c6870d122342426c6871099248e55a87a6923f170424885b8922f039c645491587321e32485c8d50d1a2382477c53f135d02c60ce81a1037e02c410c44a3894615d2467c015002e1022015c66b0055230619184af137d22f63d380118a8e004245dc6490669112e22586670cba012425a48b180921372454c39510e11b363ab86cc90ff1d642ff8adc8f7f035420685270981048609084d885631efc15841c18f7e07020a7c7bf029d1ae63df86b890cb1efc53d47c18f7e1f0241dc7bf1641157e3df855e900b1efc61247bb8f7e25923dac7bf18f51e363df878c8eaf1efc5ca470f8f7e3082053c7bf014d1b363df8af08d7b1efc4ee46858f7e2752006c7bf001900563df80148cd31efc4ff46598f7e201200bc7bf002d195e3df883a8bf71efc54045b18f7e25c222cc7bf132111163df8aa686131efc18444198f7e25ba1e6c7bf13cd0f0e3df89d285af1efc16b434d8f7e247a0fcc7bf0f6905b63df83c281331efc04c40f18f7e07e2015c60b0b39004607784190981001e3df866b0cde1a1c3458689000e004443588e111aa221c12880f1008e0d4c0e5816d005622746448a8114f622441a688e90d0a13ac1e6844510f20cec4c1861301aa036c40b885b0fa6150c2d0840d0981111634388e10d16221c128868911aa282c4748353074219bc5c882770bba09f466c89d713850f3634588870d0e2384128835307421a2446a8a0b0cd219bc3a988f50ed6205c1bb898304fa21e413bcac1134a1e9a015c16d002203c4003886b0cde0d3419a868711c21a2c443825106a6072c34288e911ea205c4e383d30d12235434388e109d600ac66c89d1079905b63df868b0022221c07880470d0e2384003886b04a20d4c46d8445113a2a0404d8c8911220d3447483a10d1223544ae88b5107a22ac45f866b0cd219bc22c8811103a) (ReplayFast.packedGroup 6 0xc4c04c4051822e01bc1b1868504f209ec1a7844f095e1162007c10d15020434281805106c6003c0a0897d1126140c27085310aae27fc42a89e718b901162f385b0801f04342818151118e003c0a48117008a03ec08685030a1601441b184e10a62155c4578c730842232426885e70d0a1ebc13c879b046a2882136c045069e09e4167868501320c4c1d1400f821a140c007889282e30d5c11a8aca801f0434281805102a209b4463817106c60d541ab800f0a06142c2708673018e055c0e8852a818f093419f812700d202641e588af117220c444f8855018e2e9a339c4fb02e2215c0f3852a8b6322bc2d7cc73119114ae28184fb09c22bfc17ac55710aa12f462e417186c60d5c126800f04c602640b880d284db01441b1810d12fa140c0a8877500c6231c028836302ae14ac086897d0a060d5c02383550b621dd4136869704f509b6281850b09f61384115826d0a620bd42ab81d1115e232442a85c701f212f43118c5718c114c627d8afe8a570434028836312fa140c29580630ee914ae02883631472055a1edcc7300310e8e17a88d2821b043446d42458dc61ccc12241e5926608cc53088b70746235a086c89d02a2138445f88ab107a2384465894d09e222d457f84210aae043407d84d10f5608cc49389090f86209458688e90d42271c3f58a6118c6316c23a8529075e25a2086c8cb09e22bfc2ab815111c2253445a8421107e22ac45f805109c221bc47486a113ce216c086882b104620a43b889090f4a271c3f584d10aa6132c23a867b03ca22441d385f283cb0d8c0758263133a27ec1e58098821b155c3398a60818f079c2ab84210d5a0e9c56d8327129220ac41488270a6214ac3bf87710f4a1f2c3cd83db06f2134426581e502ce031c33b810d0e221c543c087050c5a0b042d749698c5a25040f78c6c8ce70e844fd43a388422e7a131c0690402055a130c3a113f9076e3398a2a80a3014444e8503112501460288a8111b5052e5c789cc80a3054443d894d09c20cfc093814b06ce13ec2818aff10c6231c46688b91062227c45785570842173c4f380f910aa18b4317805110e2055429381db11222b6c415875d1505076e51c83a282ab1a842ab87eb12762f7440d81db03de1f2c4a084990ae9052e4a684e1119623a445a84f111aa155c4f3885b0296274a028c5570d420bb457983af00a2132c268867b0972043419a871311ea205c5f240518f661eac3ae874112120cd4134805117c9052e07588e311c213c446a8c7311ca10842ab886b0b9e13840a58a39029e21e41768af307420d541a980fb046a13444b48262829703ac47188e109e2235463988e510d6173c07c862f0c5a155c41e88ab117e13840aa814b029e21e41768af304c20ebc2978529128207bc02b8a0e829f20fc0a783910f4e020c0cd81a302e605dc2a383090f820a3c4d74b218d5e3212587c85b0a062152586c6830a192bfe46a850311852bce17683d7153b1ddc3bc893311e2270419a42d387020d4c1698c96945728ac36248a587ae0f6417b81f287470e4454e41f583ea066a0d3c6ad064e2ba41d181a703e60e9c05483d6844b0894579404380862292112c35b044a0e02579c35b07020b4c12d4af18aae079c6184aef85da0f7a56ec6c30d8e1a842ab88d695b32cfc1424a01818603824c6c251140226320f2c1e518d92af617b8ae2956b07540f186ea954f0ebc5c5486790ce0cd2173c6eb15c60b9c1ee4a9d838227fc47181a301061dd2541c9cd11151b7e07589fe8c8b1f542d1439395b6208c48488cd130621c20a8c4e102a20e4c36f84f10a02235421488b50c8a275612885dd0b79191646d8557113a20f445588bf11ca12742e88c850d422ef430582fd0c8a271c6418811075e335236fc8cb072732fc5e941518dbe05441c985031126140c462850309c22754536c8c30aae21544f3c1e7097927562818c5c8727140c28589e7112623141c986a110c6230c4ea8871072226a64d48ba687270e4c5d3867f14d90e4e1c988cc93cf140c4f388c49503140c4624901892a2d044808b4e94f70b2c24a86c094ef20ac411875d0fa2306a4abc9571399279e28188930a06218c28189e7174e0c9c1d3867f14da29d64618bc5199929b64d488d6949720ac521c75d139928e60a3886093cf140c4f38c5c941b038c074865293cf140c28583670d42230c4ea8871038227fc47189e70eea1ddc3bc80831266242466686b50742149c1aa8147034527fe07180e90ee9279e0e085031062227c45c86a106ce238c3ba801b0106275c1d0835506a6045c0a38257129e068c04d852715c61ad44eec80b16cd275e3508ccd07b2208c0e889091762068a4eac8a1115d1fbe3f7877911e2242419a8c0d19511fbe1768b4107ae0f7c1d781ef0dde1bac3f7880b066a1d4c47a8933102e318c4e38c0d0c1e18c20a8c8db0dbe23542ab889d09c2054442d81e7119612f464248899622249456d44bd8d4230c20a8c4bd02a2050444444bd913a21ac46d86df190e23544a688cb116a12f44e9c89113530c9c5e28ada897b1a8441f84bd079a25c643c88a18baa2282471c113135122865b986130cf222ea130c2ed0d421ad449d8811103a07bc499877f0eba1d045308261066a2b8c028c05110151b7e27d86de9113038c07488d90f4d220e12b83c906b5218610084188be7))) (q (ReplayFast.packedGroup 6 0x2e9c13688c2826331e45d3824d149a179c186863b11860e4c1148774821b0d8c4be89ff0832056a028c00f0002053c216806500a21a041b1804712ba17ac0aa858480a30194340800f0002053c216836300ca011c098810d0bd601442c2410d801e00040328363008e053c098811701f6052c08680990402058413088c70aae03541b189ff03ca1ee43d9892707421d744128446821b093463c8ba704b60434136c55715b620a446387a503c9043646883a3021a0c14554865284b7179c12d4261822e0d8c4688a0d04921ee4086826d0bce0e8a098c36302ba25f44ff406591b62274437800106c6003c41f88e90d420194128802b133e235408b898d1196208c48489c70fd62ebc293885b01d6130448f8131092210a42208279096a0582098c1310b79019647486a111c2098421688d50aae019442d81e7175e14cc4f388111036138c49987cb116a2bf42bc806f11ca125c2f4845280cb23a446586a1107e0d8c14d8113022e14ac27188b500ca33644728573138d14ae474829b01f6232c0758557107e0d8c295816100d201bc45a845908420e842688929199914ae474829b022e044c07d88cb0aae20fc1b18201013231e44488adb104620a448487a5138e134466c842100ca22d214dc2631195098608d814f04c2216c5d7829b1021098e075836302b6098c20c44ef92aa03b4205444793820cea015c25106c6046c5038a0b005625f4337840a82ab0554028c05112c10556430815e829f0d8c0a280e3029d019603785e90d0a01940aa425b8d0a09e20f2c4d1084222ba0d3c0ed0f4d05564ca897a829f0d8c08d8145140e25f4074840a8297044c071815c827f27343a988f50ed61dec0d3409f8d420bb44c1861312ce0ab440e83af075a1dfc1ef809f03e5007e193814a8003000400f805f8d022312000c01f0d02224c00f86810001010e51084e308422e32005ca9d07b100064318043001e007c1b3800b0b4a017c46188cd0aae04fc2ef8585008e26a445c889f106213bc42a83750002111c43840018ce6260c579881d075e0eb43bf8000827f1a8446185571172227c4188429115e175409f88c90bb216dc3118c631056208c53b875d1212104419a880b18d104fe17c8cce8087003c00f83670016017c08d88d9028a218c418889f117223344ff84ef10a9002e431800f003e017c0058367027e161402380431062227c46388b9118631742c985c90d4213bc5b9885510e21f9c0fc89a880870d9c023895d1062227c46388b9118622bc466814f0b26172407c84210d4213bc5d3862d0c5e2dcc42a815510e2149c021413f803e017c1b3813f0bca231c46488cd05f230da09fc00f003e017c005813f174e053e1d3895d118e230c2ab81e50ea6273209fc95d0b8620c444f88c71172230c45788cd01f21084350862d0c5e22840aa88710a4e04fc2958854827f0d9c0238043838227fc1e6400b86ce046c0a28a07009210ac66b835509b60b640e7804304b602640af801300162e1a02fc67f003f236c44e813f10d620f445588bf1196007c42d84ef1909008e3bf875d029d007e007801f11220e9c193886f11d2008c46a8bc515ad008e08d84db0aa22f14530401f81d6060c470800f024e0dd4471868311d2017c46a8557003e21e42af83910f4e020c01183a1199a24944eb402381d6238c2af87a700220e442988a9f11de297200fc6a111c220f445588bf15e60ebc1d6867300361e9c00087770ef21dec49988f10e7a1b0400f86230b862cea000c2ed15de07bc3808743000220744c1400180021d743a68023067919ce35087ee80bf1a8407588e30236273c02f89711169017e41f81c111060e4402f87a68b6326244e245a783ea2152295c8cd03ea20745d741f58eba1dfc45c8831113e053a02fc08300be02640b981f4827f04fc46d414f90ce2d0455a83d9157a0f7a09fc89d027e003c465814f10d622441d3852b01d6216c112888911a914ae448800f028a235456d886f0b6223a2112c11b17720d520a7c8cb044a232c09f800f10de053c47442538b2617245b0414f90d620f445588bf0a5621ac0a288d50306238c0a781d1040214c443c825315dd14c641f81f8829f21ac093815b01f616c40a7429b926629bc5304145823605740ad80b3083104fe44e800f10d6232c0a288910d5a0e9c14d813f01d6216c588877712662b6c3628a6f11a90a6e44888cb001e21bc474829b11aa16c456d429b874e1ab408d84db0aa2292c362414591960514112c0d501d6216c59088e9155a2eba0a2c8cb10d620f445588bf001e049c11280fb0236044c0a288d510de23a42d884ef029f216c3508557119621ac45585a518c62bf4472814f10f2260c408881d04661d743a08335003e19ec2d384d2844b232c435883d115622fc007822511aa21bc47484ef0a61008e011829a8a63232c2ab886b0a6216c641187d112121fac29384c1081a164c2e4859e8a63232c42d88e30d4220fc43585a515fa23942c985c916e621e449a814e844b21ac41e88ab117e169434188e90d42164c2e48b7310f20894295c85b09df079c5d7881d0efe13ba189c0ad0af5007e176833504d20cf4194832b0076007a112c39112de0894458831289df1d7465c444f91e20cf2189c3cb0792026402184ee859f1cb43b7415183f222420a0c95715d104361148271060a) (q (ReplayFast.packedGroup 6 0x15944b747318a12001c000472d8baa1a8400380230fb22074398859d054e1e0c5df861116251c9e35085d316d6182c33c8a35138d053e2a3853f029d1c7e23a816e8e2b17242c9859f0faa1ad237fc5c9174519d6020803f0b59166e2f2896e8b0b18442cd448785da0ab21adc25106b50f3e41f8175170a0e1c16a828f01e20f3c0cf8581039e021461489ae83e707cc0d481ab0cea0d1a1c9c1c11346161210bc68b042d027637f809c803b00ec00e4061838201820c5c487031508061c9820084db001c1364261800e0982382c4e517f5172e2e58a4e891b0d8c246437f8b8a0dfa0edc66d03b5007e003801e88fb0d7423e44a3877229a20e5c507039504f61b1813c813b0d9c251401d813a0072346c4071689010e34680428563011c15846ab800e250a34bc007106516061c885808ce7173c5f1454587221512337c0e711c5194e3468a20829f0e440a746478dae2a1a322c20d160511fe00387f8806311fc018463f83c60f7a0f7c63f117e20f445581ef103918fe66c89c68abf0e440e0883f13ea0e045c28289051e1e9c07889af0106157a31dcc5511c1180e408881d12661dfc361864707ad16160d1817b81061e9a030cc7907220b5c0fc80f1135a241c030819f02f615a20b8c4210466295c0b844bb8bce1b541b2856510d910061d0862309750f76350860b138e20444998b09102e1f4c40e877f12061b0c1eb86230c8e16e420082350fee20bc0f7c1ef0b090bae0eb83dc83df1dfc3ae83d707b20bf417581ee8a7728bc3a989030d3208ec1d58cbd0d8a1b0c17b81b71425132635086c90d6a19e440b87d30b3d10f63c9882b087a1324530420987b208240e8853b0e4d082625585050bca1b541eb83d905c207444df8726836312ac2f286d5063608240d885270e4d16d60eb8b1e8ae7204440e89330efe15cc53044018802101c2cd45b381e2067a2c2c6a110222074499877f0d8629841eb83d90c5606b417e81f28b0305d40ce85458a7615140a7457396820f640d688a48ae31c7c09a455f8a8a068a298c5e90d0a14c412682728a6317a43428939013114ae3dc8922839713d421489d4827b094441f8357039604f44d044bb97421b0a25ac42d09290b460348160817b011c128850918ce1bfc5e9839f0bc210a4102806f158e05845e0827905a22f0c15880bd0b65128e284811b109105c63ed817087370e6c0d144958bd2254a201c403080e16a2246caa508b201a4107816087bb07a438040d3920624cc1ee8808816305d405880d283631a8433286670c4617fc0d886c2888b24a44e041b1932e1ac203ec2c10601007600e807c805b00b4449418b8dde272c3d084a2805b00044658ccb0362211c46288cd091a0eac43e83a7174e0eb41d783a11172227c418818b10c60d9463c835501f6125447a877b102e302c5d789c70fd60b8442a85ff0a4e14bc29484b510e211141c8802d019a03d225acc0d0f15111645c883110e20c041c8809b016205cc2224495875621f41d08847118a07b445c889f10622f5c19a8ae30cf6026c2228ab1186a230c2ab84cd0f6608cc37b87c30147028c09c418b83162332248c80b097624720d8cccb0002211c46288cd091a0eb41d786a11172227c418849105fa06c4571449198161ea43bc860311e224245eb8be4891b1a8445c889f10622c6c245c6a30eee1de42aa893311e2242436189c70fd617c423a8bd70f2d12162f0886c86031d3c180447b8be21e5a228c5591381111e35585550d890ea6309848480030ea4000868111b5110655f89c28753000446241ef83aa1072000c00114a60ea2063cbd506690116376870a80030ea434084410002031c44383ab11d2011446a40c78752000422080c7110e0eac19288e903ce20f445588bf07561ddc40889d9154e0f640f785710d320b0440a44418d060ea220ec8670dd50ea6449800110fa0eac66588cd064a29d4000887d11260c9466588cd11960eac45c889f106213ec20e877710220f5c1ec83a903de15c452d8814883b224c46686a104c10f7656486c2874727344484393891a122c36343138ea628ba15cc62705710c3617c847a860b182c2e9829b8c8a1ac2136c9031266339c3fc417d870205f41c34261875633a20f3c90312660d1c5388a6083cb079c0f242178ec21fe407d84da84032de45cc86c283cb0f643bc81c792122eba0bec1c702f9055611b8a00829f05d46488014829718fc1ec403792c200dc228413185ee078c1ee410d8d422bc2063c887018e0eac281804511d1031e278850311a900c6018841a80cb297c4e240518d42299a022cbe11056333201ac0a9062500ae11d849480030194000800f8d02224a000c00f00020194015803500bd00ae1b180470056160201ac0650d02003c0328001006a01bc2158a0700d2018c0288363008e031c0898117013204c402240c780de25741b1835706aa230c06388c6806b01440008065001e052c3408363021a10b401a895c82970194340805100020d8c032800f021a10b40a58035933617ac5198217006a25820a5c00106c601940078051021a01145268a6d119901162c288c3008a231a086c3630236281c0af85b50856106426d808d017202ec249827b14aa117c01b841c80a30194000800f029e0144034806f0d0225740078001029e0d8c0328047021a03ec08b809918f2) (ReplayFast.packedGroup 6 0x1fac33d8171102106b606d8bd9067a012c3a982790fb608d43294005917220c4002887d034f2fdc1864005800e0f4c016872711921b5445785d5013a016444f88b910620cfc0d388c70bb200140d68733079906b609e872711921a844508871113e22e400383d3005a15ac04e81ad0bde326c3cc88910a320e9c55c41ad800e0f4c016856b1172227c2ea813d027e1c9c46486a1114221c40d689bd14ee17fc30287990a2614543f085070d8106b642a8527113e22e4418856b081a10440d681c50a261f820e2c7990a6e16540e587b6835b129c30c8b1c800b175436484c90fd60ca41958411103a00143bf87410e6e2d045a541a7800e22bc09e83d3005a1c9c46486d50baa0164350889f117220c42b585a50b2610ac2348605038a149c0d684e109ce230c0d3813f03a9069e44f88b9106207d439681a70e6620ac07d81da835b001c41888b9113e22bc0e2852708d218142c9813d07a600b439388c90daa175402c86a10ad62f6409f81ad118613cc0eac7990a2a07545eb81cb0eb223ec15341d5917220c400383d3005a07540e885b50b22162c15e84b10ac6253a0eaca0f157a002a0e5c00717ae202c5c741c58baa1a8436484c90fd60ca419584111022207437186e712661dfc62d8b2d05d62eca0d6c5d5027a01645ec813f08d218140038421035a1e6428a84cb0f66249c3bf875d104a2cb45eb8ae314c106b62ea84c9000e1b243f58329065620445e4823310b9069e02c81df01b61cb433d8a48827f19ec45d86c90c0a145c3cc413d8baa103c30889bc817b184c5a940a98a72261a04fc0e5034d02762d38683013a001c1e98851000215ac45f883d115623a4350809f110e0eac1928a2f0d921d4c47a88f1120624cc3bd881703e6304c36183d9138e078c0ea87830a6a0b243a8409f8152027c04e885106c601bc474800707a600042d384ff107e04fc0d68495017a0894216813d0e1d02f62f4809d10a2001c1e980010b4e13fc41f81c5017906b604e88e9000e0f4c42880010ad607ba05ec09d10a20d8c00383d3017a000209fc09d10a20d8c00383d300020e8405ec4b5142218ec472409f8152027447485a7000e0f4c42880010ad622fc41e886b017a216c09f80eb112228f433784170f4e027c35f40bd813a21ac47486a1117e20f44558023103a20ac4e386b50f0611d40038bbf0dc223d43bd8b41017a2f2c4a08a61035a0f6205ec2f70c7d02a604e85a7000e0f4c42880010ad622fc41e80bd0a3a02a442d81cb110e28bc47881f28397001c000854309fe03ac260820506c6098c246816102260d3c03180690f4e0ac4653822900620e6a0e2c36307960f24342834d013201a4531815e8153147404e88e90d42001c45f883d115602a44438325145e1b243a988f50a5a14d448189330ef6205c6098b8314c21b0c1ec8bbf059206dc0f189408153027428e80bd116a23a4428800707a600042d3856b117e20f4455833f038a235405481cb03df07bc47240a98d42001c2e38421072614b429a847b177e1b843a988f512661dec5308c5b07ae0f640548a7c838b2f4408d81c50855147605e809d10a2001c1e980010b4e13fc1d083ab110e147442d80eb0919147604e88b5074202f442883ab110e27f446a83631422238421088e9107e22fc41e88ab0b8e0e4c296853508f62efc398447b8b8e164c0038811103a205c3ed875d0fa616a4433847b05450e4e3f584c90d922044207841106520cac51b880b0dc618143cb87110a3902f62af809d10d622d447486a10b4e001c1e98851000215ac45f883d115622843a788790a4e02f442d813f040a03ac4488581072502f604e88b50baa169c45f883d10a222ac1e685a517ee02f4215888717a223522afc3a7112202741d0886b116a23a43508851000e0f4c00085a7117e20f445588a110f21d3c399885b01d6157a399c5d5075a0ebc011852d0a6a20745df8b390e651d3e2ea87eb09921b2440e841106520cac3ae802301c20cf2399c7831282015c0f18a0e8a0f129c5ab41f3800e1de43b0882313b20f6460980a9058207ca25ac50706c601bc4fe8a1109691cc65e5809b08b11afe0e0887887270e441c946958d7e16a22d3c09d1195072e47085dd107e04f40e582510e1e267c031811b022610a44b287a68a771ab400f409d8d0202721eec93305950bb617682f715b103b65178821151d00660768018879b1c9c35080070046207441589c70f061b0c3088bbf120104c6076893e817b1a8400380230fb220744158ae1177e1b845308c5b0c2223d453e877b0261027662183d30e623174003809d10fa0eac45c883107a600042b580bd118e0c344318c670bc20f74464430d8d420eac0038a2f061a2f843a9881d1056240c5df853b08fd02f600383d300022fdc2d38862813b001c1b383d3000219fc466809d11860f3405e869510c61bfe39388c8879b001c1e980010cfe233446383cd0b4f319c2b9cc5511910f3600388c706ce0f4c000867f119a1a8402388b9106215ac43186ff0e4e21c44648565115e169c39988550ae604fc3f5888b0382149c36f83cc8e6717242c988cd113e22e441881f50e5a1f643f2881d096e12e42cf8653177e08e45e445a790c6231c1d083a706a6222c11a82d30ca60e442d387e4813b001c1b383d3000219fc4668047013a218c39388c90d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac0168039800e122c1ec402d803e027400288b50016236c27481ed11d222fc41e88ab024e0f4c1d0804f000e00b40fa8879017a216c0e08391079e02142a38917109a06840d187a702e60864059822b007102f625e830d0aa203ec26f835b0855013e1d0809d000a22d400588db09d223a445f883d1156049c46a8511021a216c46581f510f2004600883ce803f001447488bf107a21ac0d68005116a027443580590016236c27481ed11d21a8445f88ab067e007c44883a7009e079458d89ef09861ddc3bc877b0ed624cc484871b18d2271c3f5890d0e26184429480c30be61144088401f800a23a400588db10d622d400f80bd013a1a8445f883d115609d205ec4c3013a21ac45f883d11560eb41d783a1067e01642ea84e903da02f43bc877b12121c6c39e881505ee2bb205ec3ad075e016427481ed17be0b9c40a8713103a1bdc43a890c803f001404e88e90016236c35080bd10f222d427481ed117e22ac09388d50a22155c07c810d020a238442d88cb11ca326c00883cf135e0f2c29f85670a4900460e08547010a00441b9400b800a23a445a88bf107a22ac04e800b1122007c12e8100823b0e9c350876112061d8c3b689090eee20941bc8bbf138e1fac5048a610a360c0a080c3a70d42001c1798327004e2ba458583d703d2072c03bc301058a0afc22086c2803f002c448856b000a23a445a886b0baa02741d386a1117e20f445582f3064e04f417c89cd027e2c2c5a083d711761d4c00f86050ed6165c1768376809f22fc41e809d11aa2bd42738059074e1a841ec89ef0eee1de4499890914c22efc3f58515098e2d44080400b8ad6001447488bf11560274005888707561a2c1a6832511aa232c27581e70625002e00288e9107e22fc41e88ab013a002c0f9885b1196150c01388790722070416b872901e2245c0d1402793060ab440e82e5034a1dfc0eb83d88017001403b800b11d222d445f883d115602741d081f510f2013c470825106b629ac07d811d0f4e009c42d83cf119613ac0084027813a22ac41e88bf03ea21e409a84e1004e232a054c8f50c162f32013c09d0396262c47282e1193617740548026809f001404e88ab107a22fc474807703ea21e41d0800b04ba15ac45a85a50856232c27584dd01f60474027885b038222f41e7404f81b6077c0278a468017027400288e9116a22fc41e88ab11aa10a4465813b03e6216c2a1800b11c20f3443c839b039623921cdc251107e17741cd85bb0c6e03c21e6c00713060ab440882e5034a24cc2ae400b813a22ac41e88bf11aa232c09d81f310b6150c2c985c718aa239437d887907360744005439b83820e4418a883f079a0f3c1e583c9013212c404088070736067a1e7c391154227d44d743cd83820e440428c17033e08ac1cdc1750f4d002e35083d9001632b43bc855b0c5a23c43e88bd70f9a0a8a09dc09d115620f445f88d51196139c41f8127074207d443c813b11c20d6c07d80d1026a216c1c88543154227d41c289af051202142d9413583be036c09a844f0e3104ee04e88ab107a22fc0fa887907420974465856b18aa239409d885b0722150c55081c113ea26bc60b808504560dce3d380e718d504ee21085c70b26139c0ef80db009e04ea0fac3ad075e260c40e81a50efe1d741ef8bd70b6901de00288e9117e20f44358077035b069c4434077813a001443588e9107e049c0d6848710f21c9c0f988cb11ca216c1c8854305ae1ca40fc80f109620c6c0d180bf01de01da0d6c005116a027443580590baa22fc41e88ab024e0f4c1d083ad06e60d4c0fa823505ee09940d68ae2872715141e7410189ce01642ea83d913de1dfc0808bc908790d361d58c06861b036c2b88bae85e70be419380070d421ddc58382f285f3077c06d8aea85e70c9c1d380070d421ddc3bc876b126623c4484837914c224444e389810366146c06b871e83ab041c0ea40d38d16034a0eac90304660752175c00700590b263bf875d165a0af65eb8ae285630eac5f58b1a84c7036c34b414b83be036c0a5426181de068a0d2c98305e620740d286ea844b1864333413b800e04ec52087170cf608cc3ed86950995085e1d683af0d42001c571808917ae1fb43a988f51266205c4e38bbf0c2218c453e86c08397182c2e881c5938e33cc45d404f8b8e164c37d8c55075a0ebc350804f00aa0c04571898b17ae072c0e28648808f001c02341f5941e09a42da81ad8e7623c45eb40f98aae06b407c40239316008c17b881d0f062f2a0f9c1df01b6212a002c681000907be49989030d5a339c4d941e3806213020eacbf9144504162ea860b05f212743fd40f980b213942ab81ed0d121a842e4842101f218b431781d50932127c0f18bcb1282041438241e38aa614a43d641d58af61f2421f41ad807a00fc02140478aae1a8a002c09d07a6001c016856b1172227c466800510c6011c463806110fa0eac60388c309e628bc0b8c0070ea623c449983a5042d01862f086a1000e0f4c01683650976094446483530b72182c200404790c622bc62a88c90d42001c44f88b907a600b42b5809d008e21f41d58c07145e230c3a984f304c1011e00385930b8e1bec43883150bce0f4c01686d5113e22e42b5809d06ca244c02384e109e6230c0d6885502e2149c0308891064e14ec45d81c58c2204fa0b8c0070d92) (q (ReplayFast.packedGroup 6 0x1d644b807480a3218c1b686d7041222bc0fc887d064a01442ec88c7085619cc04e80fb118613ec26e4051864a0db436b8209115e1a7c27d8cbf11860274463867f00a2233204ec421013908262f2898e83f3218c457867f0baa1b5c0bd88c3119a07e44388215118a1424104421598763332104c6d706da1a7c2ec8ba5118d07e646686d706da0c640fc820904062dda104c6d702f6230c1b68855038e2314284821113b60ff455584b10bf507e618c86d702f60db454683ff07fa0e541e283c70a96253c28484b1192507d6309897e83e71f4438682a703d9071e66681c71045079e33f868103cd07b625c84b7080a2f242c241e786da0f4c62088c913360c7c2f38c67115e313434f836f03ce32fc46181ed195e199432f848f0bfe047c034823504f60abc30f81ef13be231a0f7c653120a0a8a0f6c36d13360c7c2f38c67189a079c462836f0c46258c4668add104624245d789c710aa07a630988a883cf0fdc1ff83f305ba31820f2c18d0676103c2088753080a31ba0efc417082a233a0ebc10704c507561168221123d072e17d826683930ecc0f741bd8d5a2cd20dbc2d50bf906ce19280c68363173c329873904c906b65298892834f07241c141a5800e164c2e4867d15c1068647c875911f61bcc2ea859315ca2784219859e831b25dc19d417b86ce13ec34f85d90b3505c60f084bc82a3155c268414b864a08fc549833482830f0464a413f876e0de40d986c4827b0e4405382891961007e3098983103a205c3ae87d3003e0cd209dc3b506ee0b1c361413588be119c30f41238d821b1c1618b98823b17545b04111837e048a086c22106a504160db847e8003083c1f980008203184c151406580ca23e2078c91b013102f63588671066d02c625789f681431a440ea40398d4e00e204ec9e916f62b3204ac2390b3101f6254831b044901de455883d117e26bc235894080cb041c3aa40478d0a011a024c3331159011e03680be80730c9c5c78910804f2c243c087bd14f5008e1a28347048609044bc401f8cf21682002c0050d060412008c41f0899001604e800b003e236c0f688e90d4222fc41e88ab00720014005809d115620f445f88e9004e21e4082801f11b60e841d380491122004442d400580160274455883d117e23a40138879020a007c46d81ed0d42001409383d309c213b446a8557008e0434032893b075e0eb442d88910a4e07041c880bd122e008c04287a70342068c00d81730432026c40a89dd15c5008e005801f11b623a4086885b0aae02740f686a1024e0f4c49d80650a4e02c4448401f8ad6041400588e9117e20f44558005013a0f4c003802710f2007c44383ab064a052c0d380a110b6008c44882f3023a0f641eb8b0b0d3207a403e4023907e07041c88917147a105c1c98408803f002c04e88ab107a22fc474802710f2001c002810509fa1a84011809503e6216c00f889105e60c9c1ec83d7161607a40888076812b008c005809d115620f445f88e9004e21e40038005020a13f439381f311ca216c2558543003e22444e681410ea6074449983a50b11007e2a1883f002207041e4891701e2007a011c00b013a22ac41e88bf11d2009c43c8005020a13f41d083a7075e0eb4448801110b6008c4c5800b10d60274455883d117e009c43c885b0202239418a80050bd212ac06d8891000e1a8409383d30602026c5be881d10561fac4e385270bfe198431186c10aa2162410a81bf037a02541ad8641051e0e22011c00b117e20f4455809d059220743f589c7177e11d4011402783ea009a082c00b119503e60b888f8817b002c1d083a7079e2242005c681001501261d683af03da04d2005c67f0092001427b813b000e2334350809d00160eac0a5885501422324104826d0eed002e0058005013a233443e8365017a15944644061820e139403040a1864a0eac350810480931a0433f804880c3155c07c4049919a04ec02488c3113e22e443e809d0ad60d32024c6810cfe2334024800b0d020182024c68118ba0014005868102760d9434088c70aca15ca005c67f193a002c024407181420632005c681013a0014005812710c604f4463842700e202f4464413d800a13dc44f88311172001404e872708d223242ff84ab0bca1b5465186670efa1d641708b2d057a0f5a005c00b00931a0409d400b8d0215ac003809d000a049c46688c310c622e4418889f069a21f439388c900e2012421685a5027a002c0f9887110aa08240d882f302a104f6393889f106222e404e83a703ea085c448887101360bdc0fc898b10a904ee1e982ea826b036c2998baf136220743bc875d0e560f7c20e80a112bd04a65d780db1559044619386a1000e041630587210c0622ea080c6a10e4220743ae877f03be07cc1ef8b9b075e0bf420e40bd8d42227c45c88310e42182c408881d12061d7405e886318aa231c030887d075611fc487812911f102f63bf82c9163101961d38064800b02f4437800481f31bf45118445153502f633f800480cb301456d404f81b6287a016c9c70fd611d428a88de803f07041c881a30b0205ea005c9c500ca2bcc2d8877906520cac2ad80dd12121bb44e386150c121e72002c005013a002c46d801f0562221a00fc01f04ba001447488b5117e20f4455809d005a0404448402d813a001400588db03da23a435088bf107a) (ReplayFast.packedGroup 6 0xcc627783308b2313bc384458f89de2c522c6c4ef1281162e277879888b713bc22d458989de1ba22c3c4ef0f011616277879c8b0713bc377458189de1c02044c4ef011115fe27787968af713bc375457189de25e202ec4ef00b915ae253853a8acf084c2214565928a2d8a245c8090692223442241fb83f6122a079c0f316ea02040b6446388c6158e1fc83ff078e117a21fc389087d158625586668387150429d81c30426157e04c83c306e619922aec951042214ea0f2c4ef03c9048e592812280471a3c01140bd8c1602f2116c6a7045904ee356813a827f1ab409f4245807e091201cc0070071018634880608ab71a2437e449186d21242049c369012507ee1af81fa817313a405c41518d120542023c08d008d11462f4845085a30da416841bd8d1606f2172c35f05c9022e1ae808a84131b5c1044001811e00022a9c56b0db914362b5850c8a9315ac2a4450f8ad6143a247c56b091d12ce2b584b2892715ac249405f8b1e017a2a5c58900bd15162c6805e8a87162c02f45418b0e017a29dc59100bd083e107805e8427084c02f41fd83fa017a0ffc1ff00bd14e62b0805e8a6f14e402f42118422017a275c4eb00bd13d627a805e8a63160c02f44b18962017a256c4ad00bd12ae255805e8a4b15fc02f44a7894e017a28ec54100bd14562a1805e840b081402f45138db6017a27fc4ff00bd1426284805e8a231b6402f44f389e6017a105c20b00bd141e369805e89fb13f402f42b1871e1b4418f82b08a0b0c7c1fd4121868e13dc09044f98a0a017a277c8bf0d0222e2228c31f08a1134631387cf0fa624cc3fa83bc81a70ecc06941678716059a12cc6a7064e2daa090c38904b2004c09042d78c16174c16b44758cb611d2248c3f3049a27e44b640938922024a0a0c38b0281053e0ba814e89970904372418f831e23ca264c3270d4e068c0cd852702c62aec4c0418980f20622168c20d05a10f261a683c8898f08341d744bb869a01bc1ee405f80be236a25ac25106ba28c4254c443083911461b48a588433114422f82a502e6086203ac11700e912561788bac83f712540fd83c2813b13b41c940498092027224fc06902bd05760ae82ed17a112662148300870705b41c1449589160fdc1e283f2892310740348442891b110c1fe448b86be0fe41ff83230885121e1b483e906b211ea166c11701310b0e12a83ab15120d4a0dac93309ee2acc1a383c88173015451d40a5877e31241fc82cd037e02e404c405b847e0c940038349151e06d44f182650586029402d41678592059c0fd845e82fb004c14581c102f912162ab817084c31a04472409782da026404b83f48117022c130448381162452079c08b01e50b9604582e4827b022c09e42c981160b22162c08b058903c604580f084cf022c13342bf81160afa158c08b0561086604582188003022c00041df8116077a0b3c08b02cd011e045804688fb022c298425b8116096a215c08b08550fce04583f28233022c08c43dd81160f7223dc08b10c911d6045883a88d7022c3dd446981161ed2232c08b0f19118e0458756814f022c05343af81160eba22fc08b0cd11026045840888bb022c231445981161192228c08b0cb1113e045845c888b022c32b4443811617ea220c08b08b10c2604583088787022c1e1416d811605b204cc08b013106ae2ac81ab0aed10fe27684d88243048426e42bd8aa21b2a058c5a5016107560ea82bc85a7169416940d381a60af221ec9df057910ce63882bc885b236415e442b88860af2213c5a51215107650882bc882b26ec15e44018b4a24c21efc96505790f7623e82bc87b3247c15e43d7958e0af21e7c48505790f3664d82bc879729ac15e43c9925e0af21cfc39f05790ed660c82bc84b3096415e43af8d7a0af21d6cb3d05790eae59d82bc874f274415e43a595860af21cdc92b05790e4e4c282bc84af095c15e424f849e0af2125c24b0579095612a82bc8713109c15e43738c6e0af21b7c63305790d9e31c82bc84a3094415e43658bba0af21adc5e105790d362f182bc868f177c15e431b8bb60af2189c5c105790c362dd82bc860716e415e43018b7a0af217ec5b705790be62d2842c85ef169432042f38b4a17b2176c5a50855024e47682bc8123176415e408b907e022c04980910d02253a175c3fb07f20c441b840a383d6028a149c0dd067107e61c4838b0525033e06781f885cf184c53f40f3834603cc10c42e580de046c07a896d07e50b5e51b864906750b564c0818f948620720a3c4a105f6194205ec81b0fae02f209ec3f3028e25b2091cb790246193a07ac4f914f103ce079813d019e05cc0ca80f50cd200cc24183fa827b063c09e42c987fe0fe418b816c858b0d8436640f1872a05b40a080f084cf0e3415f8207014e05b413342bf87f20ffc191816c84130db410442bd918e1a0447042b186d2059a0a7c14f03390ab619380c6816312bc04785e90cca30f40584275864e0dea136c007092102fe35285290d6100a601480be84cf0c3c1fb426187fe0fe41e38864805b1a84530802d0d8508b61bc89210d650896041826084330e4409e819e842f1a843f583dd1021057603784f106c6046c5e8897d09de05720fcc523142907d600383271601079e0fa825282cf0ffc1fb820d02d9027635683791386059c0b489a680a3079c3cf868100a1))) (q (ReplayFast.packedGroup 6 0x2ae0558576847708d41a087df06190826037850102c102ae055857483f3144c10883fc83e70d7418f81f30a260fda0f9c51301e107a613c824f07e62fd20e5c613038906c61ae82511911069e06e88f8830f14442ed4179870605e404c417b800e28fa0b8c0530395054e1d08a8e8297110c548846881eb199c33183650c4610845c982a2800303d408d800108310486012833c81f30c8405840238136008a079c5eb09f21a7a078c4430426022a069c16902d616d2068c3090cc502960ff82130131024600288928017001c005836d06c20dac423887d10c60c94048823f014a1d4c3ac89030fb61bcc1a480fb020e230c06888af00b224f2068c4f718022b32052c00b06c21a4a048c0a50d5a0244005836110fa0c9419a80d30ea50296005869b014a222c048800b06c221f4192836d108e1b5c33f88cd018e04a4438885506320e541e680f1040e020403e80f307f61f841d0852100c2066c46180d501f10296445800b06c221f4192836b10c60db4423869b01a222bc02c85d50e7e002c445869b01a222bc048867f119a08d418183010c460292068c0910dae0dac1b0836d024212ac2af805f0a76147c46089bf0ad205b41f681a6814b002c1b0887d064a10bc2148c9f00160dac43186d706c221f4192836d108e28b42ea8059047608dc350888b000e20c439d882304d20b840a5847f01a20e841dd8595014a21545178a510eb207440ee874b07f616041c5874310e20a1c30982e7030e0a7a0a5c0fb06820af426d40d18baa016423f83a1014a21545178a510eb2074447d83fb16c20e2c43840a5871a082c1fd400b800e1b5c321814b01221a7c2708153001613e42e084f3108e22bc21e830105fa230c11a82db02e2215446e817b1116029443e83250662041c3af81e900b2218a052c3d3077e264c05283df01a207e20bdc85511ba211c0038375064e24443a9875912061bcc245887d073e218c02c85d504c905c636b814b01221a7c0a985c1060208d4005884709f2099c445832702e221f464f880882e322bc1e7886300b2175441b89cc82a71b5c0a580910d3e19fc466815310aa099c445832717de0c9c35080d3018e15920a9c6a109c202440c18baf10222074499875d0dee054c42388dd02e2155c46184f7115e25cc431839f11f221f20a9c4fb197e230c5ed82fc82971b5c32181b100a20e840bd887d064a0ecc445826710aa052c1fb83fd071e08442ee88cc829706c40bd887d041222bc0a988630b9e0b840a5417b8362190c02883a102f60f0c08b872e82f706c436b817b11860824321805107420ff40e882110406257417a41538c8601441d082090dae0c7c2f387730df20ff434f800b0132054c4db8caf091e19920d8c1b1108e1b5c0f4886303e621f41d9888b04ce215446e823f064a001c19e87530eb2240c379834916c6041c457846d118507ce0d881e910c60e8436b81f310aa099c4458327058a21c421d8613119a0e641fb83f903ee0f0a0f9c593036207a443185c907421b5c46e85df0cfe233419e875911f62b842cf82530bfe1034438831907fa07fc0f988af0bca13e4255844a83e706c41d081e910c6237419e87590de617244238059168e09920f4c3a1108e1b5c18f85e707ee0ff434f81d103d221f45b2867f037e0d4c466824d014e026442a8129042507a627088470766222c1c6838f10aa233446e806503d2230a0d8c8470dae06c4431831f0bce1a7c0f980b109f213dc46180610dae179c34f84f9063e21f4221835307fa177c12680a710a907ce36b81b110c6211c457829910aa099c44583270cfe23340f9887d08ca0e54438833511fa04020f9c8af0b8e164c36b826711161ab419385e70d3e0c7c418833f03e6230c27986fb10e20e542ec864707ee0b7405341f38b8e164c003842119922ff43b08765048207cc3cd8b488533237436b81b110c6179c34f831f108e19fc466833110fa31f414c86650cce17dc17b43318cfe233434b88f9020e23d44618817175e13ca14cc6d70bce1a7c18f81e90a1e12c4298848c83d304a427941b1908e001c36b867f119a17242c986a10bc222bc1768059066221f40f4885511ba04a40d8833d11861d4c3ac84f312661bcc47d84d904ca09a45708551046a0b842ff86cb06a6188c22184b10cc507a646686a10dae099c4458327053207a421d45e18cfe233442386d70bca1a7c27c84f70bbe230c42a86fb00c21596438887d058b0e5416243318aca2a3a14cc32700b2001c1a2887d08c621c44e6843b0ea61d643b586f306ee0a6465241b180b2173c44f842109ce164c56f833d0362287c208875b047a08e40ee833111350d1611f832d16c625141a245618bd21582005c5090d3e144400588928bbf19fc4668129108d177629986c88bb70e2c16483f7042605b22ecc31106d61994657848f01761e541c586468b8313e42798428814b224c1b08cf1188202944c945bd8fd218c203ac08d00e916ee08d835f0422057c03584431405157e289821303fe157a2dcc6e70af513be002889c809313bc024405b89de016a0f6c4ef03d916de277880483e713bc0f945b589de23da011c4ef00450076277801c8b6713bc34641f189de07c217fc4ef05fd16c62778c688b4f13bc5e4448989de12222d2c4ef1889166e27788fe8b3313bc2f9440589de10120b7c4ef02dd) (q (ReplayFast.packedGroup 6 0x3364409805e827b06c4448835d04a20d4c35683a10c862bd41ec862310de23a466c8c1511e5044e32188e919b216743ea88f281ef0c441ae8251172209e45058353088601b424c40b190d60944472836501620c54002889d06ba12d45c88a0b08520e6a058c87910d623941b282510126214441e88ab000e232c002889d06ba06c425a831f112222d413c827318be1074193804b00e60e8404d86ad01ee282c05887a709d2086c1ef83ab083e188c089833b01ba035c373868311d216c44cb82c282271ab43a9875b0ed624cc3c889c30d9609fc14189cb15a2103c21c40f7944a08c2058c4eb06ca09441ae831f0a2607cc5058c5f083a0f8c3d3835702960f7c08f84d700bd024e435801909dd022e2148312808712b402140878cf219c41bc4051896214ea021c4b105e500be0178806806f0f1c1ac401b842213fc0b040198036010c4408019012601bc17285eb0d02142c17c80368087010c44888cb00320c9c00d88b50126014406a81d5044208a4228887914322392028c01b116a140416682d1078a1102021c043003622d400c836300a21e9c46580330a0231e41664051877e006400d88b50126088c110838108a20e3c1334043803622d4037836317ce232a00dc09306c6006c0ae811b12da02c41f9815f09f6232a00dc42f0032024c1b1833f04ba022c07d8113022e11ec02884e10292021c455883d11aa109c21085930b8e232c27f801b0f4e086c114899510f20bcc2ab815100861eac3d787d10f1e1e6c2ce8101054e083c2d4860711d218bc20286d109060ac41228b0f11220cac06c81690e05006e0438019045621e400d80510126022c07d84e111aa232c27f8421107a22ac09e811708f60d8c639815111ca1ecc3d587710fa2040447486d109060ac41fe8b0f11220e84221832701360122043c3630116045c028813d029203dc04985090a0616bc04340f788f61b5c12d834f07f9021e57f805187320144106837480a3022c08b842f0032024c1b181610066021c221809904d625ac0f282f30f72014407b408780320d8c0b080330116045c23d8113085e024c04381e504de1e9c179899484df021c0f2836302c2024c07b80eb08d609ba07bc0190066022c089868101ed07961b1816117e2024c200801900660354045811708f6044c07d842f05da0d8c19f825d115620f446a8c8f0f4e108410d89950aae05442e187ab0f5e164c02187d10f36167415385a90be218bc0f2832b0489021e1b181610116045c23d811304d60d3c13c827b03e6144c2f384b1132214ec0cc808684f710bc04982f30d0219fc137c573119909ae1b1811708f6024c18481f90a0e1444133c8e518aa23a2045c36312da0fcc058815f01160c34045836312da0fcc0588157085e12fc286408b8a06022c28440b180320d8c135806908860d42045c00b012616bc4614051941a038c1ed401986c6099c1cf801902be014457f8363073e099c00c815f02ae0bd412484fb03a9014600c836304ce0e7c0af80510691006617a826700320d8c034826f09190146049801904ce022c1b1827b00a2266c05883fd063e2392058c44307c202c4472405184f6130c1cf826706c60c741e783a1088601a40af80510a190f3e1cf89fa863b0c7417a439f85ea093400c839e85eb0064133808b06c60bd423d83e106b10c7600c868104ce0d8c1268249013e0c740318157073f045c1a7877301310c7613d826700320d8c47287a702260c7c322848c84f70064049827b0d02266c63988ae84f7099c00c8363063a0ff413d8442863b099c23d811706c6006404583e106a209bc0ab8c2312ea130c04f894d0a19099e133849086130d8c1f483fc84f7024c63988b500de00641b1820d063a1dcc138834f129a057a00cc27b073e092412682cd003214440ea401984f60e7c124824d059a006436781d48033225413d839f0492093416686a1061207541e986d700323102184c27b073e08d4124824d059a0fcc1e783dd0aae024c3218c7315fa154c413879b061201bc57383e9984611ea1eec09307a6235450686cf18a2144442b88d70a6630fa1e7c3630236127c0a542cd87e60d8c16882cd02b50e7e1b1848704e20e66034837588861102190c51311c909ee4a683630642110c1f4806904e209ec124834f0d3a075432243218692024c1b18a03064208d44fd80fb022e052423d827b0d3a22d4270847b04f61a7446a842106ea1f8c3d2815086eb11ec13d869d0ca623521a4c50906190c861b1848706a205241384309958a22ca0eac09f1195024e1b182510856024c0ea82708127024c0eac069075d024e1d7820d07ba0d6c128836313d60c8411481d50c46232c34183dd06b6170c0d884bb06c6024c045839d01d6058427f830918ea23a440c87a30c16193424e88b481270f741ad842b012606c41b1855309fe058406a8331912223a466c87b0864309441b189eb06ae044c1d7820d011e0f741ad842b012612ec1908033005e201c0b083310c7a1184259830c866309441ec432188b218f41ec430d89fe232a184c42b0126239217ac36304e21244034848c841f11c4237843683fb083c0fe809881cb08d407d817a8033039400c42e789fa0b6e255853a858b144c28242bd92a22a8a14cc4ab0cb9086642c88770432223a084c4b9021213320f8c0ab03e215da133c30b07e5) (ReplayFast.packedGroup 6 0x10e053804283ab0754021414f829e010a068c0d10085061e0c3804282cf059c021417d82fa010a155c56300850a961e58042852f0f340214295882a010a147c2eb00850a3616480428283050402141c18382010a145c7c100850a2666d804285070a54021427d906a010a13dc45f008509e61be804284ef2abc0214273888a010a137ca9f008509ae394804284cf26d402140818102010a03fc07f0085096e152804284a30c1c021424d851e010a041c083008509261458042848b0c440214231856e010a042c085008508ae15a804284530aec0214227852e0e72112c6170085088e114804284430c540214215862e010a107c395008508361c8804283ff014c17740238742008c0b641fd91ca07ce0b88681039107be1448042820b06e408241ed8566010a0f2c6a9165502364518125011a0e0a066c15f019a0582044c0891661078622183f683b712ac18d855e826b12ac09a40a78282029a0eac31907160fea0e6c15d0a3e017a0e4c00b119106fe0a4801682e30014007414f8382245c112814f0f4d005e4e682d50a52005a0aec4ab0ab905461b789ae82970ed44d74149864a177200bc8f5102e1d4c3b58903064a1a841d9898111e626cc2978598802b183c5b4400d802e003400a840a81cb13dc1c4834707260394180413d889e11742a4413583fa017a000c11b06be1cbc000806b088504ce19683b31385047e34583bb0b1e166c19741138c16153a088c319008504361c58042809b0d040b8804d0ae101f603e804281f3182c35383d304ba164c2e280f90e42204440c87db12661e8c31386870d862c1433a83b700f103e62e28ba481ef0e5c02140f581b60cf2078c555172d02c60588886817f13ac0e4408b84aa0eb404540bb87420efc0308886815b00bc44340978cee07b203cc64f00f21932049c51307f20fdc0ff83c2811f144c2b0407789da01da03cc0ad05fd019e305806680ef0e241c9806d09b101ce11f85cd120a2b12036c1cd0925019e61385d30fa2019c19b85a31646104c33c829280cf182c2eb88f10fa224246138b230b46180405f85a6808f0b8450b404390f21a04438402f90d6024c03b808f09de010c42880f51196011c64285931196093411a835d005e22d41768067021a02cc0394067846a144c05283fd069e110c1df84b11122019c42d80db00da03c446a406d8ca6312c3f24067872a145443c853b0c2613ac0f788d4805f0d74033802f0a2602941fe402f80ce01b4017885a80cf110c1f280f8805f026c46a85e906ba019c07c8c8d095e14ac1f8802e80db0e341ca8891055a21e2033c35d0136052c46a404791960924126823506ba07cc34188e901ee04442f4806d10b6036c04d81e1175e235440e84ed0eba1cac4af8079008e0fd42958067082e115448880bb012e2242023c44307d612bc023406d86ba029c1fa83c7088611f403684af005e2a6411841118b26232c45a80b310f2043442d80a7122e0fd41d08443077e02042648890821b22d427482ed000e036c04d853303c212f45d788d50aa2204440e881b09be1f6c37b87cb01f62b2c09984350af903de0f986a10b26001c1ae83f7189211941d0834f0886224442d81c701f20c9c5d7853311aa0bb440887ff1266076a07ac0770086232c11a8c85016e2392078c4eb09b902de61c8bec80e701cc43c40438086232a059c5c70df501ce1ca885a8087321443584ef06ba023c03b809310a201cc43c80b307420f1c22183c5077e224407a80b7042603dc078839510b6010c2a280db0a7613ac27e88d50ad222d423382f7021a09cc2e182f30b26198c43f8910821b0abc06885cb11c9010e021811e81ef1a841df88910d5e144c4728ad51046242466c86b2816f21e4357835d016e14cc42d839508c6081c04085530346039c48b8b91045211d205bc891064e1a8405b887881eb0efc44883270d420d7443c84430742149c07a80b7930220443b5893306ee2b5c13e80b711a903d629386a1077e224422183a1000e147429b89af130220444998ad50d862394311851309622a5205bca0b04ed026e272848480e7001c1ae8851107a22ac2c9861300e6322444883270d4e026c3e787d90fa61dac48e875d102e244435b80db01ba035c28b826d0e161c944348281165d026e2c9829706ba0a8c2ce88b50b8609cc62f809b021a08c2039c07301660e8410a40b386ba0d4a039c0b30986184c14b86af000e0d7462a88e503e601cc1e38443077e0f8c51884b1073a22d428a85c70a8a03d409a856880e70d741a883fd0222084c0df8009002608c4138847d00e502ce2898c5511c9023e27782e100ee21ac18f831111ca0ae443c407789de02c4321886b0126023c05988b500ee21bc30e40b386ba02be128834d083a026e1ae83c7088611ec532407790d6024c05888cb011e21e4428835d083a06c4448844301360e842e8860d000e0c9c05789cd0ea61ab43b5893306ee0de409d813f0d861b1413e828302c6188c2a8851b0a7a17f403b40af91220c9c0038643107a22ac4748113138e0cc42cb881101ba035c3b589330dce04ec09f857a811f0d74254864301ee0d3445a831106ba0944428808f15820d5c1a9813d14161e9c4c88229051a02cc05780b7044e18f418984d709aa052415586b90d76186c2a984810a95052632189190576216c1cb83e511d2)))) (q (q (ReplayFast.packedGroup 6 0x38c09e41e3849204f2018c2cd09fe03ac01840a58556159c05241e185ca02140d1418b855607dc103827b03c102961fb83f904a20292055c0ab031501fe47285d1116900a603f848108f200a41144199801e23a20bfc3d507e9051616684eb041604d60f181a28063089c01881a2820323d40804131903a205c3ae81018fa62ada058c1b5001623a40a281c90bfe149c32184ef00c622d40f8810114fe17540584063801604c400581b511d2149c32181c900c60a0446582cd075203d2031c4ab0a26120400589af0bee149c2ff81b511d2072453f85c30cca0f0c187806310d604d40e781f1110e0d7c1784145801604c629b88ca824b14dc4d7410191d222d43e387d50201018e2f484ab0a26252a019c00900c609c4019816102ae13d4092405f8a2607ec10881b508860f1c258805f0a3e15a40a281990a9a13fc108851308860f1c1df84b1026205fc02f85690596281c4f5880f05da095420542f1836a002c474852703f2044419186a103ce0eba177c36904060ffa15cc081033d0a6618d8298847726e42d1422781d60b3426040798c4e204440c87db12661e8c3148afd00f22b3a0bdc9330466001c083855709ca05ec266862315a505ee1198903020e155c030823b02f501b603684dc8307060c113417f830605fa0cdc19b0571067e0cf82b8833b067415c41f783ee0ae2040c0810571020e04182b881d303a415c40ef81de0ae20ccc1990571081e10382b88407080c15c42eb871a0ae2071c0e30571039e07382b8810b021415c42e58a8e0ae20bbc177057106560ca82b8832f065c15c417382e60ae20c8c191057105d60ba82b8855b19b415640bf8d1602fa05dc0bb09dd08ee1a1823a85b71a3c1a2413592a204d210cc1110431023e18f808e82131a4408442cb92a216ea146c10d0519072600589a4806f0d7c01b409183920242163c2c713910b2645a800b11650a7641e800b10710a06428800b109d097e455800b114d08361b483f309e2027c08c41f1875228ba0e6c35f145e221a01fc1f112a212ac10881cc807b00f401f817b105d06be10682b8821f06bc087403b807600fc13241ed845e07b42fc8228843f165c14083331646087c12f829c8347068c15c41db8a26076a107c129057214fc021880d031f063c44840438572221c4558017029e010c448414f82920ae44558017041e053c44842a99986002c2ea88b4851f14fc15c428586be04c41d7420583de029414740f786ee0de4142816b01ed04ce09989cc83e3002c28984ee83d3230c083887c836f18d40db41b986be0512099c7530ed604ca0dac00b10dd057e0f9886a824705b41c24113878607e207cc2cb0b7903de22d8746819b081415c40b3835607c2034c069019a0aa2053c8a3070d003e0078872811b091407b83fe801f002c350800f0a16140c27d8cbf0a1222bc4648aff12c612742ab8c7305d2174449b8623011a218c1ad82fc811b0014007850311261424005850b115e232427d82e9113e20c41b6800b0d422fb415b811302462242007c005011a003a03cc1b900f1023634080a7011a14441b6869f03e6218c4cd835b115e03e42c988910166061a053c72703e50236340808d00160014464889306da1a7c0538891022a218c07c835a822b002c37f40a7800a224c1b6869f0b86002c46481670c1e271c40b87d3014e218c24a8114814f002c4648c7706b50236357800b176a1a040538891036a0014620801910fa0c9412e800710620db400586a105d22fb4408881d102e20643ed89330eba1f4c3d181e9011a0d6c457849d0ba2193431182fd060610a412783f317e60462046c36d003217ac03783c911862dbc31183d70866093c1f98161019a057c36f8a8b011a0fbc57341e98c4e17142c98afd18ee18a42ac8078836b1abc0058bb50d02001462080a71122315408ac863000e227c418836d00161a8417485d317da204440e8817022608cc499875d0fa622bc2ce83470cee06d44618557199a2dbc1d0862305fa107c26980fb0e5e1a4a089c49d0ba6001c40888171032206c49987d30f461f2c30085a30592044c207810d05c232d453083a107ea074410182db0af1029e002868118821abc0058bb505ca03e400286811882029c457849d0d5e002c5da82e5003221f4193836d0d420d6c1748bed0ba22ef44cc8b6d103a0b842a885570c461d7446182fd086607a408a80630815029e34086af00162ed4172801910fa001c0028c410d420ba45f689991022155c05342e58d02218c00286810e4e310216dc533057103ae07582b885a3083c15c418786d6061a010c02104c907060e082b8859b145415c4015864e1a9c00a42c985e2183c16441db89fa076c16d420b84160ae2164c5d70a9d0ae615c885a855f144c05281d48127144c157809282730a1413a405d80ba04e215fc37303de0e920aec51302b90aee47887d112120ce42d187bf0d61061e122818685731a0442a412399862574203866b0cf21a9c4648831115e230c1748bed093a155c4088819144e2eec3b589330f460bec2978529027e048a15bc60b0e421f5419b42b5898e09ca0b8c51309d614dc29c8543014a136417683a6801705c4340800a81db0ecc07642b3864a2eda158c3b311210abe0b68213057d0ab62c985c90cea108432985a9047217c4202406581b60192053c1b51185) (q (ReplayFast.packedGroup 6 0xde201cc5c70b260c94350801505a2043403180db11221d4c3ac80390766240c3b588fb04c6304c1bc82a7008b03fc120816b0089026e2e38593064a1a2c350801509ce041c2108bfd099e090403a806503c60e8466480a10eca1d4c3e7879b052616a4316809680cb019416581d680eb0054168810d0562075a030c4eb00c101b6289851d094e070a031c85f05a101863b3814480bb2a1403684d880ab218c03a8005035a232c0f9860b00aa21f402e85d100c206c4448813111e501761b588af015e001c30586a10c4e01744618ba116dd01762e284c300c5015646581f3002a012400281ad00ea211c44f88310c160dac12286a100ba174424e806106b61224294852f00aa037406b85b318fe18942bf859d0f9e05ec13640559062227c244852f0a5213a42e880c50986026c31586250b0a161c3c2842500aa163c2c181d902061aaa02ac4e900aa07ac38e80b8813712742e8860b0c9a2e043fe4061893a320202ec33f119600540248005035a01d4423836b048a1a8445785eb016a030c06081e91186031404d80610aae05ec06e82d107420eec1dc87170f860fd405181d100b9030600384f70181031619f801503d2230c04d806102f60b441d0871702fd030e00386a109c2139446180c181ca24b41e440b583e60054418860b0d4200142c985c500f301e439040958496099a045c55b0695018e2c986270c960dfc3e787d30fb624cc3fa8a1b080619d460e80f11356108c24d84a100c5021e185824f05220d9c16f401b8d16163c5304015810e1a0444c80150e4e006a00ac89900361a843908b71103a1d744318005035a00545178891036221f2043c01b11321c9c0d9889880f721ac14c88510406082203acc5d1195018e3c287890b0e160c354855915f9012600788ca808f14d4207829a806f144c10582cd05cd00ae0ae8063011d00961ff83f7040e05b200ec07704ee10fa00dc1f305561a84309801b053a097c00281ad11ca009400e803700560a0407a87530eb223d448186f30e9623ec40b807b0d6e149c29685351196076c16482a900b22c8c57d85a304ca32942d3857f05c61cd42c6824703a60eec082810302ca06ea015c005035a239400d82ab004a00dc289801d0d5e0a7412f8211008e084c0f885271196076c27f82a90055011e28981fb022e0efc0c1402b8d42184c0038a2f0de204043a987590a4e14b429a8749104a240c47d854300f62bec2a885870b1e304c01586ca807f144c27f8211025a00fc0a880b4806f00744728613000a06b45d78533103a205c3ae87d301ea28bc42882130bba19e451b83af0b42170c154806b095e10344a68454803b097447286a10c260a7412f8005035a094c0f3801d0fb2149c29988910eba232c07a8a2f10a2084c0ae821109fe073403a402583660aaa00fc9330b2a165c2d988030dce03e4078401d95c2007462587d8803b036406f83270d5a2b843e787d90ed602543a681850dce01ec13f8049076e15ea00dc1f30556184c0da829d04be00140d688e5119600741058513059a0b9c16482a900360a0402c801f067e009401b8679064e047444887d9077e1d0411482e1194900de3098a7f00b208ec19a8411081e1d4c3ac86f311f607fc1328ca5023a2bec59182e30cee162c2db8cb30a3203f406b80ca804b184c129843b0fb20c9c3a08891194a0efc1708228803f0a0402c825d0c26001c12f821305660dc4517823b0ea61d6420889030de607fc65280470b21006e27f801b044e0acc0cf401d8c260a7412f8983103a1d743a6801d0502309c5eb80c7003e072c4e68745065204842ea841308ae11cc150829f05c60a1a00ec983103a1d745178213102e1f4c1298811126608cc46588e50d42184c003829d04be00140d6812706be080c07582f305920aa408e85a30cee103c00e8b230cf2104419d80e10182030c012828502b61e9c08d82c30caa022a012c4e109e2251c46a401d8c26260c40b87d30b46080c1af8127103a1d043a6881112661dac00381fb05d6224419387b115ee087c09d802501c2031404383a107fa0b841e182a1006e007451442f3919603ac101835f129a0584178c06b075d0aae43d82aa8123024446541b5836a0aac0f981b3836602b20dac1b503f909de1478523033906460c8838481df03bc3d342518c16174c3f887fd0fe6240c3ae8215007a14bc033421592121f444f6417985a2085413d825102e605e413b819a85330a644ad884082ab304c0aa847e83170b440c542ef85a2091417742cb87422a5a12ac3a107ce09541bc42ab91d2002c473429986d22562104c0eb0411061614f818506f509de04187a684e3235400588d284b705dc4d74213910e002c44241e3848a078a034c21309fe01a2067c0810572033c0d1425582c60672114c20b05d60fea034c36900d1078e10582d107f504b628e856a80370b3410584ff01d60d7c113853b003611dc224812c83170d7c0c541578956055c2b041af86360c0a0cfc40d0475044e00281ac80eb01d41df811281e714441b580f282af02c42a0411786be07ec0898183022e264a05ac4ab06360a6405881c2805306bc0408029033602d40b0815709f6228a09ec2d106c2062a074c20703ee050404c40298102068c0cd817702ea152413b802903c5038e10182d107ea09ec0b983850492096c0cd819f01d2) (ReplayFast.packedGroup 6 0x3c421401b800a155c0088015000e06fc448801b0502011c025800f05ca0a3c4728037852e26ba00dc005064a155c35080070ba600dc30584a3093a2eec49b85290a5e18942c3804f003616342c7882b1052042c3b487a511d5013e2e9800505f6051c02b87fd0e822912025c007000a0054023800f0085011e1018005002a232c1b680e3074205b45308029105603545c040378ba60c94350860b094600dc01fc84700731a044284037806e003c45a40378d420054192800707a600144a6800f1196010c15d85270f8a208c059403194e61602008c19910a5001600888cb10e6004400a88cb000a06b400582e90062218c0c3888b11e620743ae83a280630044015c1151195009e0d1819d010605d40bb817d0f4d008e12b8373035d00862da86e303ca2be417d858e8023044c00a801109fe08440078021059a0b44075802b00720574670889104b22392010c011001e084427f8023002a3384393804f11ca0444096802106be00c2010c011001e008c670872711ca20f40938213145e1d4c3ac89030de623ec013842f007e164c2e4823f00b600842cf402780460054008800f19c213fc1088727042628bc3a9876b12060c9402788e5025a1a8400388ab055222d401680270a4e14dc53f89af0c0a00dc44883b3026620241d8821d01ed00de0ea8153052d009e517875312661dac48183250d42001c00a85430a761544258802711220ecc099880907621b2c10e85f501ed00b63088046804f05b40ea4011804e004401b805f04c1004602f8261002a009c016805f00962244011828101b60cf43ac88fb0de61d6c37a87530fb6013c14e800709fa0f4c08884ab0022149c29b80b1137e198c2e1831b0c46164c2d485ab0b3e107c11e840d089a018c50240118956001c27e825d03b60b9c2c985c915c2167c2ff840d0cc61304311814d002216a2025c04f021a0efc052836111ca0504157402d804e008c02f8281042600b444883b301da098c34080fb020e027446a402d802a0434011805f0095009e00a8027059a0b44105805f005a013c09e88e502220fec1df84430962033c2a2404f8a220c82016c02300be0a04164805904be001c1548ce10426013c44889cd07660b6c3a9875911ea24cc3798817005a09a2027c05f004e005416880230097097403040418c4e1f3c3e981a512661fd402083bc804f008c1548ce10d420f4c00a805f04be0a7414082c901b6016419e87530eb61d6447a876b12661bd437988fb102e09a41328235058201440258891009e139c03185350a5a009c2c982a304720a9c30280d308b61c8c13a4027864e001c013406396ba02240ee8070804f1a844f28bbf0f0604fc3088026809f036c19e875b13e2005458b804f026e06a4044404b821a0efc678804b11c90146011805f05020b2406d833d0ea6084c0d0806300a22242031c02304ba005408680618d020dc404988e480bf008c3938ce080a324cc4818809017e06f411a84290c460c4a025c26b055d00e60e0804a80473374011803900a2003c277806f001e00541088369057a338404f809504ce08d405b4051822600e427e8023002a03cc42880ad19c2182c02882cd0416063c08681c1008a012a028c0a910bd012e0d184c1033a020c0ba8408807300e400784ef0046190c01c800f00fe005410883690056012c66c883d015a22d447483250d422fb4408881712661f4c0288891076608b40b4816b0662011c2ce80df0b65014600a821106d2012c00788e90d420064086827d07420f040b68acf00d20a94106404b8a0e023201cc00519c200e40d6404581ce03ba01cc01500462fb4408881d0fb61d741d18187021a02b442888b511f2217c06a82cd0416068c0f08145033a020446a817702e605b404c8a1d010e26ba019c681005d008e011815e806307e4221805f00a100ae00a82d10055008e0f9802309dd00ae0668030804700540fe8221055607cc289802309fe08441b4801902ce0ff4096802b04be0a7405682c90072011409280328073144c00a82ef06d2059c448832d0056088410883fd0742006400384ff025a1a842c985c705da00e446a842100961f3c40882a70066149c35b86050c2201843298bff0fba03ec386815b012e086c04f4061865a090c12080f7080a0b3a019c4ff002a150c0e783d105b200cc20d84c1013e088c615404b8842171c2c9832d0d4200543b587db123a270c32985a9097212dc2fa8241058e169c06f818c807300ac28984ff042204b41b4801504420ff40b3801902e207244d78039100200540e7852507a20b740684045844a011201cc543039e06dc1e8402383fa144c00a8221055607cc056802f10a20c9401184ab006e13f42f4808f02ae036c05881c903b60b9c29c81d111aa0be4083845300962922011c32510a20a7412f8513002a088435082c900460d9401c806111aa139c03282cd03c6082c1d083ff19921d84478876d00c6224414b816d057201f412d40639222035412a406186ca144c00a84eb00da05c40e489af008b0dbc14a403986ca0054086806300ea22443a988d50766240c2758c1300da08d40b8814a80470c94428868b0a26005411086a10b26171c176809b11aa00e4030885f01b61d4c3ad875912061dac48e86f511f60a9c022889100460b1410281d1070a0a240b18188808b0ecc4d98809008a))) (q (ReplayFast.packedGroup 6 0x29ec25b88d509e206e2007c0150226000c15a8891064e00145d7881d0eba0cec06a835f129a0bc40b0802307e50036001800502523382005c00b0006232c43e8005029221ca005cba919c2000c0a480048007044c001800991561a0444f400390f62254006833f00120f4c350800f0026004400182d50016182c4bf85cc801722441e9833f0022097400a80170bfe002a00bc3bf05a2005c1b082d28023172434386a11062024430585cd04b21342001c00f0026172434386a1001a0cfc1e980030c16173412c80408007003c00985c900060712005c01100160982008c015000a239410781c9002d000e14e8015001a001429785290a4e003c00985c90d0e164c350800905a217fc3028003112208641df8011002e0d841fa40038afe2f5c3ac86f30eb61f2c3a989330ed6116c3a38589000a005457b8327027607d42c680030e0e014c2ab826909ca00d200bc2d1077e09bc00b4013801e00ac009800f000a1a84006833f00120f4c00382d50032182c2e980bd05ae1ac410a87cb01ae037440b873b0fe6208c3e9803b077a2c8c31586e3196600c4132812f035500664488015000a00642ff82610016083c0e44019802a0b441df826f0d02005e00882d111ca005c088804504920e140ca8230802700140048019003a004c27484e50ada006c3058681000a005401088b480370054002829d0592006c3408021841e01dc46a401d8122182c0e24013801e1c9c00780090032071414e80050a5e14a4302801b0afe2f5c2ab856f00261e1c3ad82c9084a1e445934019800a14bc2948527001e1a8400480150552174c048829d000e004c34088e5003600642f7829714f6292c448401b800e001429785290d4218142bf8a7b103e2f5a00cc5d301220aa4002801511ca083c0e489af03be02142524013812200142a88557087e09c2007c00d005e00143408054801b00240068ce1001200345d48005002a0024006800f000e0f4c009801903e607f400d82d10382011400e81f7040e004404c816d039207bc0bb8384803b04441688027002e089412682310102065c09140198b26171400c803d16f619d200cc5c50c16164c350801500f1004e0048015001a003c002801303e607f40af8019003706fc448401982220b4414b82a5008a007400bc02703c20a3c4d74013801200340078681000a21ac00980171121004e00a8245000a190c2a982a5008a03a4004801505a2001401383fb002602ec46a400f801200346708009001a003c5db800500e606fc448868104ba0054168800500862394172828f022200da009c83d000a149c147848900ee22d2007c009001a1a04007401185a207dc103827b02da02640f781910461003e004800504ba0034093801505a2221c1b88043037e0b941478891135e0a5c2a9828d004a07dc13d400d800a20c443e88cd0122015434586a10c16174c19282510946051c00685290a5e003c03381a711f2309c3b0873b104600842c8811f046e04ac132400f800a1d4c3ac893311f616943008586801b1a8419284a30ba6182c34582d70d62085406b80dd102e1d8439d87d30b22047c591804c801321ec004803e8007000c06481388013004400a82d1000a062c101835f003209cc006800f01d6154c08883f5078a110c1e380810346066c14781810012004c0f6400d801a233462a8090802321ec00680290072003401480eb001e080c00a82d1000a0044028801b0d420c94023807b10d622d4177827d0aa60e8402488910096149c0ce813502c613c457f8379157e3162025c5c7064a001435086870b2626043ff8811102e240c3b589330fa60de457b8c59088e0a9c08780c909960d2a024c0eb001e080c168802702da0a3c04081c904f2066a023c005002a080c16880eb03c2003c12e8073008623940df828f0222224401bc9af039209340be822b0516020c117402990fa2334002809100e60152006c87b001a00a401c801505a200140c5820306be006407582b5001e154c08883f5078a110c1e380810346066c14789f3030210b42df828280530124423400d90f6003200ec1f7040e02640b682be801b0034003800500aa014401c80150532004400280550406003c075807b10d60bbc2a9801d11aa13c41d38118803b005407582d1040609f41d0800f116a0c9400286a10986155c2718ccd085220ac41188290ee224243d28109003a08d404580fb021619140b6889111e62fa40c9816e803b0d94180400d801a006e41e800f1059003600a8051064a0044350800705a200140df8891003600fc101801d006e17542708029001e03ac0a788d503c20174293828f001a0a5c0be88e519b2154c0bc82d7060a0aec1fd84110ec20e840aa40298122182c0278028806f005400281bf11220b44101801d008e024400780eb029e23940f0828f006d011e10186a1002a0b4400285d30c1612740278029001e03ac0a781e10a4e0a3c1828215177626bc20788230aaa15642f7862080530c9435084a30406005400281bf1122232c023836d0aaa156407183a102da00a406a82d711f214bc3a9893304010076101801505a20014024800f01d622d400e88d4803700440028051037e2244261855700361384271803f000e005416880050406011c025800f01d60b9414788b5135e0a5c0be824d0aa605e405383fb02b201ac0b64051910e) (q (ReplayFast.packedGroup 3 0x140018baf102e1f4c57086110c0a206c3e5881112661f6c29986a10e2a10342c982b7107a1724003842f0002235417c8557038e085c1d0801106a609cc11a88910b5a2bdc0fa84c5015500464a6811306be00140e88579092e11340a18354801f000c0948004801b1a0467080150226002c001800d10a20ad444883270d5a20f40198007000a2ebc408881d10321dac499875d0f4604ec57b833b01be036400785d3056e182c2cb81470b71003e00a81130016000c019800d10a20ad44488327000a2ebc40e875d0676036406f80d5102e1f4c40889330d5a20f400388e5001e22d4154802d003e16740fa86051006) (ReplayFast.packedGroup 2 0x90002232c62e8001000a00ac02a40018d02321c006800b0066001c00180050d4214cc5d787151022205c40d82330fb61f4c3e58ae10c22003c4288001116a0bb42088bd111aa155c15684308003044c00580150066003c428835f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296210 : (runProg 6 (evenMask 217) (s2296210,get4 s2296210 0) p2296210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h18 h26 h28 h30 h42 h50 h60 h63 h64 h122
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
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
  have good : Claims4 f s2296210 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,Z795,(R u37 (R u1 Z1666 1) 37),(R u50 Z2754 50)⟩,⟨⟨Z287,Z4043,Z287,Z287⟩,Z1028,(R u101 Z1939 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z497,Z1205,Z2264,Z3384⟩,⟨(R Z651 u69 69),(R (R Z1495 u89 89) u125 125),Z2469,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z840 65),Z1773,(R Z2805 u114 114)⟩,⟨⟨(R u7 Z337 7),(R Z4086 u42 42),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1102 u18 18) u30 30),Z2031,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z540,Z1227,(R u101 Z2311 101),Z3439⟩,⟨Z703,Z1553,(R (R u50 (R Z2566 u18 18) 50) u58 58),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3940,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z932,Z1848,(R Z2858 u127 127)⟩,⟨⟨Z387,(R Z4127 u60 60),Z387,Z387⟩,(R u7 Z1135 7),(R Z2165 u105 105),(R (R u63 Z3232 63) u64 64)⟩,⟨Z576,Z1358,Z2366,Z3515⟩,⟨(R u71 Z739 71),Z1581,(R (R Z2646 u113 113) u123 123),Z3756⟩⟩,⟨⟨⟨Z179,Z3987,Z179,Z179⟩,(R (R Z991 u18 18) u28 28),(R u101 Z1892 101),Z2908⟩,⟨⟨(R Z462 u42 42),(R Z4159 u60 60),(R Z462 u42 42),(R Z462 u42 42)⟩,Z1182,Z2223,Z3317⟩,⟨Z598,Z1427,Z2409,Z3574⟩,⟨Z771,Z1634,Z2682,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,Z799,(R u101 (R u65 Z1692 65) 101),Z2762⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4048,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),(R u63 (R u57 Z3011 57) 63)⟩,⟨Z509,Z1212,Z2268,Z3390⟩,⟨(R Z673 u30 30),(R (R Z1499 u89 89) u125 125),Z2483,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,Z891,Z1813,Z2813⟩,⟨⟨(R u7 Z342 7),Z4096,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1109,Z2053,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z547,(R u57 (R u26 Z1244 26) 57),Z2332,Z3456⟩,⟨(R u7 Z710 7),Z1559,Z2615,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3952,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z945,Z1857,Z2869⟩,⟨⟨(R u1 Z405 1),(R Z4136 u42 42),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1148 7),Z2188,(R (R u63 Z3236 63) u64 64)⟩,⟨Z581,(R Z1365 u28 28),Z2376,Z3530⟩,⟨(R u71 Z746 71),Z1590,(R u50 Z2651 50),Z3761⟩⟩,⟨⟨⟨Z184,Z3995,Z184,Z184⟩,(R (R Z996 u18 18) u28 28),(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57)⟩,⟨⟨Z477,(R Z4165 u60 60),Z477,Z477⟩,Z1189,Z2241,Z3324⟩,⟨Z605,Z1437,(R Z2434 u127 127),Z3579⟩,⟨Z775,Z1641,Z2692,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,Z803,(R u50 Z1728 50),(R u50 Z2770 50)⟩,⟨⟨(R u71 Z327 71),(R Z4062 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1064,(R u101 (R u71 Z1997 71) 101),(R u57 Z3015 57)⟩,⟨Z519,Z1219,Z2274,Z3424⟩,⟨Z680,Z1534,Z2487,Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3921 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z915 u90 90) u114 114),Z1819,Z2829⟩,⟨⟨(R u71 Z362 71),Z4107,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1121,Z2057,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z567 u28 28),(R u57 Z1251 57),Z2344,Z3477⟩,⟨(R u7 Z719 7),Z1564,Z2626,Z3722⟩⟩,⟨⟨⟨Z157,(R Z3957 u60 60),Z157,Z157⟩,Z952,Z1868,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4142,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),Z2195,Z3305⟩,⟨Z588,(R Z1388 u89 89),Z2382,Z3550⟩,⟨Z758,(R Z1605 u127 127),(R u50 Z2659 50),Z3776⟩⟩,⟨⟨⟨Z188,(R Z4008 u42 42),Z188,Z188⟩,Z1017,(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨(R Z487 u90 90),Z1195,Z2253,Z3333⟩,⟨Z626,(R Z1444 u90 90),Z2439,Z3596⟩,⟨Z779,Z1648,(R u37 Z2703 37),Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3877,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z809,Z1756,Z2795⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4074,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1080,Z2022,(R u122 Z3093 122)⟩,⟨Z526,Z1223,(R u37 Z2285 37),Z3433⟩,⟨Z697,Z1542,(R u57 Z2503 57),Z3666⟩⟩,⟨⟨⟨Z87,Z3931,Z87,Z87⟩,Z921,Z1840,Z2845⟩,⟨⟨(R u71 Z368 71),(R Z4114 u42 42),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1127,(R u57 Z2080 57),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R Z571 u28 28),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z2356,Z3508⟩,⟨(R u7 Z725 7),(R u63 Z1571 63),(R (R Z2642 u113 113) u123 123),Z3746⟩⟩,⟨⟨⟨Z161,Z3976,Z161,Z161⟩,Z964,(R u37 Z1885 37),Z2894⟩,⟨⟨(R u26 Z446 26),Z4149,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1172 71),(R (R Z2217 u105 105) u123 123),Z3309⟩,⟨Z594,(R Z1392 u123 123),(R u63 Z2392 63),Z3568⟩,⟨Z765,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2678,Z3783⟩⟩,⟨⟨⟨Z247,(R Z4014 u60 60),Z247,Z247⟩,Z1021,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨(R Z492 u90 90),Z1200,Z2258,Z3351⟩,⟨Z637,(R Z1470 u30 30),(R Z2459 u64 64),Z3615⟩,⟨Z788,Z1655,(R u101 Z2736 101),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,Z796,(R u37 (R u1 Z1672 1) 37),Z2755⟩,⟨⟨Z290,Z4045,Z290,Z290⟩,Z1032,(R u101 Z1940 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z499,Z1206,Z2265,Z3385⟩,⟨Z652,(R (R Z1496 u89 89) u125 125),Z2479,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z843 65),Z1787,Z2806⟩,⟨⟨(R u7 Z339 7),Z4088,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1103,Z2034,(R u57 Z3110 57)⟩,⟨Z541,Z1228,(R u101 Z2317 101),Z3443⟩,⟨Z704,Z1555,(R (R u50 (R Z2567 u18 18) 50) u58 58),Z3701⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3943,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z935,Z1852,Z2859⟩,⟨⟨(R u1 Z389 1),(R Z4132 u42 42),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1137 7),Z2170,(R (R u63 Z3233 63) u64 64)⟩,⟨Z577,Z1359,Z2368,Z3519⟩,⟨(R u71 Z740 71),Z1582,Z2647,Z3758⟩⟩,⟨⟨⟨Z181,(R Z3990 u42 42),Z181,Z181⟩,(R (R Z992 u18 18) u28 28),(R u101 Z1898 101),Z2909⟩,⟨⟨Z467,Z4160,Z467,Z467⟩,Z1183,Z2228,Z3319⟩,⟨Z599,Z1428,Z2415,Z3575⟩,⟨Z772,Z1635,Z2683,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,Z800,(R u101 (R u65 Z1698 65) 101),(R u50 Z2764 50)⟩,⟨⟨(R u71 Z319 71),(R Z4056 u42 42),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R u63 (R u57 Z3012 57) 63)⟩,⟨Z512,Z1213,Z2269,Z3401⟩,⟨(R Z675 u30 30),Z1528,Z2484,Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,Z1814,(R u63 Z2815 63)⟩,⟨⟨(R u7 Z343 7),(R Z4097 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1111,Z2054,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z548,(R u57 (R u26 Z1245 26) 57),Z2333,Z3458⟩,⟨(R u7 Z713 7),(R u63 Z1560 63),Z2616,Z3718⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,Z947,Z1865,Z2875⟩,⟨⟨Z410,(R (R Z4137 u42 42) u60 60),Z410,Z410⟩,(R u7 Z1149 7),Z2191,(R u63 Z3237 63)⟩,⟨Z582,Z1367,Z2378,Z3531⟩,⟨(R u71 Z748 71),Z1591,Z2653,Z3762⟩⟩,⟨⟨⟨Z185,(R Z3996 u60 60),Z185,Z185⟩,Z999,Z1905,(R u57 Z2920 57)⟩,⟨Z479,Z1191,Z2250,Z3325⟩,⟨Z609,Z1438,Z2435,Z3589⟩,⟨Z776,Z1642,Z2693,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,(R Z1734 u42 42),(R u50 Z2771 50)⟩,⟨⟨(R u71 Z328 71),(R Z4070 u42 42),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),(R u122 Z3089 122)⟩,⟨Z522,Z1220,Z2276,Z3425⟩,⟨Z682,Z1536,(R u57 (R u50 Z2490 50) 57),Z3660⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3922 u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z916 u90 90) u114 114),Z1822,Z2833⟩,⟨⟨(R u71 Z365 71),Z4110,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1123,Z2058,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z568,(R u57 Z1253 57),Z2345,Z3500⟩,⟨(R u7 Z720 7),(R u63 Z1566 63),Z2630,Z3724⟩⟩,⟨⟨⟨Z158,Z3958,Z158,Z158⟩,Z956,Z1869,Z2887⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4143,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1167 71),Z2196,Z3306⟩,⟨Z590,(R (R Z1389 u89 89) u123 123),Z2383,Z3563⟩,⟨Z759,Z1606,(R u50 Z2660 50),Z3778⟩⟩,⟨⟨⟨Z189,Z4009,Z189,Z189⟩,Z1018,(R u37 Z1912 37),(R u57 Z2924 57)⟩,⟨(R Z489 u90 90),Z1196,Z2255,Z3335⟩,⟨Z628,(R Z1446 u90 90),Z2440,Z3610⟩,⟨Z780,Z1651,(R u37 Z2710 37),Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,Z3878,Z35,Z35⟩,Z811,(R Z1761 u114 114),(R Z2800 u114 114)⟩,⟨⟨Z334,Z4075,Z334,Z334⟩,(R (R Z1097 u18 18) u30 30),Z2025,(R u122 Z3094 122)⟩,⟨Z529,Z1224,(R u37 Z2291 37),Z3434⟩,⟨Z699,(R Z1548 u90 90),(R (R u50 Z2562 50) u58 58),Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3932,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z922,Z1841,(R Z2853 u127 127)⟩,⟨⟨(R u71 Z369 71),(R Z4115 u42 42),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1128,(R Z2086 u42 42),(R u122 Z3195 122)⟩,⟨(R Z572 u28 28),(R (R (R u26 (R Z1313 u18 18) 26) u30 30) u58 58),Z2359,Z3509⟩,⟨Z728,(R u63 Z1572 63),(R Z2643 u113 113),Z3749⟩⟩,⟨⟨⟨Z163,(R Z3977 u60 60),Z163,Z163⟩,Z966,(R u37 (R Z1888 u5 5) 37),Z2896⟩,⟨⟨(R u26 Z452 26),(R Z4150 u60 60),(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1174 71),(R (R Z2219 u105 105) u123 123),Z3310⟩,⟨Z595,(R (R Z1393 u89 89) u123 123),(R u63 Z2394 63),Z3569⟩,⟨Z768,(R (R Z1630 u30 30) u64 64),Z2679,Z3784⟩⟩,⟨⟨⟨Z261,Z4036,Z261,Z261⟩,Z1022,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨Z493,Z1201,Z2259,Z3353⟩,⟨Z644,(R Z1472 u30 30),(R Z2460 u64 64),Z3616⟩,⟨Z790,Z1656,(R u101 Z2742 101),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z797,(R u37 (R u1 Z1677 1) 37),(R u50 Z2758 50)⟩,⟨⟨Z293,Z4046,Z293,Z293⟩,(R Z1046 u5 5),Z1957,(R u122 (R (R Z2998 u90 90) u114 114) 122)⟩,⟨Z500,Z1209,Z2266,Z3386⟩,⟨Z657,(R Z1497 u125 125),Z2481,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z849 65),Z1791,(R u63 Z2808 63)⟩,⟨⟨(R u7 Z340 7),Z4089,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1105,Z2049,(R u57 Z3111 57)⟩,⟨Z545,(R u57 (R u26 Z1239 26) 57),(R (R Z2325 u105 105) u125 125),Z3445⟩,⟨Z705,Z1556,Z2594,Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3944,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z938,Z1853,Z2863⟩,⟨⟨(R u1 Z392 1),(R Z4133 u42 42),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1139 7),Z2172,(R (R u63 Z3234 63) u64 64)⟩,⟨Z578,(R Z1363 u28 28),Z2370,Z3521⟩,⟨(R u71 Z742 71),Z1584,(R u50 Z2648 50),Z3759⟩⟩,⟨⟨⟨Z182,Z3991,Z182,Z182⟩,(R (R Z994 u18 18) u28 28),(R u101 Z1899 101),Z2910⟩,⟨⟨Z470,(R Z4162 u60 60),Z470,Z470⟩,Z1184,Z2230,Z3321⟩,⟨Z600,Z1429,(R Z2432 u127 127),Z3577⟩,⟨Z773,Z1636,Z2690,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z801,Z1712,(R u50 Z2766 50)⟩,⟨⟨(R u71 Z320 71),Z4057,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1056,(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57)⟩,⟨Z514,Z1215,Z2270,Z3403⟩,⟨(R Z678 u30 30),Z1529,Z2485,Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z912 u90 90) u114 114),Z1817,(R u63 Z2817 63)⟩,⟨⟨(R u7 Z344 7),(R Z4098 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1115,Z2055,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z559,(R u57 Z1248 57),Z2339,Z3460⟩,⟨(R u7 Z714 7),(R u63 Z1562 63),Z2618,Z3719⟩⟩,⟨⟨⟨Z155,Z3955,Z155,Z155⟩,Z948,Z1866,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4138 u42 42),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1161 71),Z2193,Z3301⟩,⟨Z583,Z1375,Z2380,Z3534⟩,⟨(R u71 Z749 71),(R Z1603 u127 127),Z2654,Z3763⟩⟩,⟨⟨⟨Z186,Z3997,Z186,Z186⟩,Z1000,(R u37 Z1907 37),(R u57 Z2921 57)⟩,⟨Z481,Z1193,Z2251,Z3327⟩,⟨Z615,Z1439,Z2436,Z3591⟩,⟨Z777,Z1643,(R Z2694 u114 114),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,Z805,Z1749,Z2773⟩,⟨⟨(R u71 Z330 71),Z4071,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),(R u122 Z3091 122)⟩,⟨Z523,Z1221,(R u37 Z2278 37),Z3427⟩,⟨Z683,Z1540,(R u57 (R u50 Z2493 50) 57),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3924,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,Z1825,Z2836⟩,⟨⟨(R u71 Z366 71),(R Z4111 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1124,Z2059,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R Z569 u28 28),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z2349,Z3501⟩,⟨(R u7 Z722 7),(R u63 Z1568 63),Z2639,Z3733⟩⟩,⟨⟨⟨Z159,(R Z3971 u42 42),Z159,Z159⟩,Z958,Z1870,Z2890⟩,⟨⟨Z440,(R Z4144 u60 60),Z440,Z440⟩,(R u71 Z1169 71),Z2205,Z3307⟩,⟨Z591,(R (R Z1390 u89 89) u123 123),(R u63 Z2385 63),Z3564⟩,⟨Z761,Z1614,(R u50 Z2663 50),Z3780⟩⟩,⟨⟨⟨Z190,Z4010,Z190,Z190⟩,Z1019,(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨(R Z490 u90 90),Z1197,Z2256,Z3337⟩,⟨Z631,Z1447,(R Z2456 u64 64),Z3613⟩,⟨Z785,Z1653,(R u37 Z2716 37),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z823 1),(R Z1763 u114 114),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z335 7),(R Z4076 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1098 u18 18) u30 30),Z2028,Z3095⟩,⟨Z535,Z1225,Z2299,Z3436⟩,⟨Z701,(R Z1551 u90 90),(R (R u50 (R Z2563 u18 18) 50) u58 58),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3933 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z924,Z1842,(R Z2856 u127 127)⟩,⟨⟨(R u71 Z370 71),Z4118,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1129,(R u122 Z2155 122),(R u63 Z3230 63)⟩,⟨Z574,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z2361,Z3510⟩,⟨(R u71 Z733 71),Z1574,(R (R Z2644 u113 113) u123 123),Z3752⟩⟩,⟨⟨⟨Z164,Z3982,Z164,Z164⟩,Z970,(R u101 Z1890 101),Z2906⟩,⟨⟨(R u26 Z454 26),Z4151,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1175 71),(R (R Z2220 u105 105) u123 123),(R Z3311 u127 127)⟩,⟨Z596,Z1425,(R u63 Z2401 63),Z3570⟩,⟨Z769,(R (R Z1631 u28 28) u64 64),Z2680,Z3786⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4041 u42 42),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1023,(R u101 Z1937 101),(R (R u57 Z2929 57) u58 58)⟩,⟨Z494,Z1202,Z2260,Z3372⟩,⟨(R Z647 u69 69),Z1487,(R Z2461 u64 64),Z3617⟩,⟨Z791,Z1657,(R (R Z2748 u113 113) u125 125),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,Z798,(R u37 (R u1 Z1678 1) 37),(R u50 Z2760 50)⟩,⟨⟨(R Z298 u69 69),(R Z4047 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3010 57) 63)⟩,⟨Z503,Z1210,Z2267,Z3388⟩,⟨Z667,(R (R Z1498 u89 89) u125 125),Z2482,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z859 u89 89) u113 113),Z1799,(R u63 Z2811 63)⟩,⟨⟨(R u7 Z341 7),Z4095,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1107,Z2051,(R u57 Z3112 57)⟩,⟨Z546,(R u57 (R u26 Z1242 26) 57),Z2329,Z3449⟩,⟨(R u7 Z707 7),(R u63 Z1557 63),Z2600,Z3706⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3951 u42 42),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z943,Z1854,Z2866⟩,⟨⟨(R u1 Z398 1),(R Z4135 u42 42),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),Z2183,(R (R u63 Z3235 63) u64 64)⟩,⟨Z579,(R Z1364 u28 28),Z2373,Z3524⟩,⟨(R u71 Z745 71),Z1585,(R u50 Z2650 50),Z3760⟩⟩,⟨⟨⟨Z183,Z3994,Z183,Z183⟩,(R Z995 u28 28),(R u101 Z1901 101),Z2911⟩,⟨⟨Z473,Z4163,Z473,Z473⟩,Z1187,Z2232,Z3322⟩,⟨Z602,Z1430,(R Z2433 u127 127),Z3578⟩,⟨Z774,Z1638,Z2691,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z802,(R u50 Z1724 50),Z2768⟩,⟨⟨(R u71 Z321 71),Z4061,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1058,(R u101 (R u71 Z1988 71) 101),(R u57 Z3014 57)⟩,⟨Z515,Z1217,Z2271,Z3412⟩,⟨Z679,Z1530,Z2486,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3905,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z914 u90 90) u114 114),Z1818,(R u63 Z2824 63)⟩,⟨⟨(R u71 Z361 71),(R Z4105 u42 42),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1120,Z2056,Z3158⟩,⟨Z561,(R u57 Z1250 57),Z2343,Z3469⟩,⟨(R u7 Z716 7),(R u63 Z1563 63),Z2620,Z3721⟩⟩,⟨⟨⟨Z156,Z3956,Z156,Z156⟩,Z950,Z1867,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z418 65),Z4140,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1163 71),Z2194,Z3303⟩,⟨Z586,Z1384,Z2381,Z3545⟩,⟨(R u71 Z751 71),(R Z1604 u127 127),Z2657,Z3775⟩⟩,⟨⟨⟨Z187,Z4005,Z187,Z187⟩,Z1002,(R u37 Z1908 37),(R u57 Z2922 57)⟩,⟨Z484,Z1194,Z2252,Z3328⟩,⟨(R Z621 u5 5),Z1440,Z2437,Z3593⟩,⟨Z778,Z1647,Z2700,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,Z808,Z1753,Z2783⟩,⟨⟨(R u71 Z331 71),Z4072,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1076,Z2011,(R u122 Z3092 122)⟩,⟨Z525,Z1222,(R u37 Z2281 37),Z3432⟩,⟨Z687,Z1541,(R u57 (R u50 Z2497 50) 57),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3925,(R u65 Z71 65),(R u65 Z71 65)⟩,Z919,Z1839,Z2839⟩,⟨⟨(R u71 Z367 71),Z4112,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1126,(R u57 Z2076 57),(R (R Z3183 u30 30) u58 58)⟩,⟨(R Z570 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z2351 u42 42),Z3505⟩,⟨(R u7 Z723 7),(R u63 Z1569 63),(R (R Z2641 u113 113) u123 123),Z3745⟩⟩,⟨⟨⟨Z160,Z3972,Z160,Z160⟩,Z961,(R u37 Z1876 37),Z2891⟩,⟨⟨(R u26 Z443 26),Z4145,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1171 71),Z2214,Z3308⟩,⟨Z593,(R (R Z1391 u89 89) u123 123),(R u63 Z2388 63),Z3566⟩,⟨Z764,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2666,Z3782⟩⟩,⟨⟨⟨Z191,Z4013,Z191,Z191⟩,Z1020,(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨(R Z491 u90 90),Z1199,Z2257,Z3339⟩,⟨Z635,(R Z1469 u30 30),(R Z2458 u64 64),Z3614⟩,⟨Z787,Z1654,(R u101 Z2729 101),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z833 u18 18),Z1765,(R Z2804 u114 114)⟩,⟨⟨(R u7 Z336 7),(R Z4085 u42 42),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1101 u18 18) u30 30),Z2029,(R Z3103 u123 123)⟩,⟨Z538,Z1226,(R u101 Z2304 101),Z3437⟩,⟨Z702,(R Z1552 u90 90),(R (R u50 (R Z2565 u18 18) 50) u58 58),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3934 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z926,Z1843,(R Z2857 u127 127)⟩,⟨⟨Z386,(R Z4126 u60 60),Z386,Z386⟩,(R u7 Z1132 7),(R u122 Z2159 122),(R u63 Z3231 63)⟩,⟨Z575,Z1341,Z2362,Z3512⟩,⟨(R u71 Z736 71),Z1580,(R Z2645 u123 123),Z3754⟩⟩,⟨⟨⟨Z178,Z3984,Z178,Z178⟩,Z977,(R u101 Z1891 101),Z2907⟩,⟨⟨(R u26 Z457 26),Z4158,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1177,(R (R Z2222 u105 105) u123 123),(R Z3314 u127 127)⟩,⟨Z597,Z1426,Z2404,Z3572⟩,⟨Z770,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2681,Z3787⟩⟩,⟨⟨⟨Z285,Z4042,Z285,Z285⟩,Z1025,(R u101 Z1938 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z496,Z1203,Z2262,Z3382⟩,⟨(R Z649 u69 69),(R Z1494 u89 89),Z2463,Z3619⟩,⟨Z794,Z1658,Z2753,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296210 ok2296210)
