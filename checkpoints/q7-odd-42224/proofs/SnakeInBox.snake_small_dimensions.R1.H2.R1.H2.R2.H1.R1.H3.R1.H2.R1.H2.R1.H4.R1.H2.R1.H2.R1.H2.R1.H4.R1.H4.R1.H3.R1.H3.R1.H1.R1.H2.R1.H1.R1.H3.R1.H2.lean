import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2477328 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (lf 1026915284114751620) (lf 7315529805) (lf 62129454243941)) (node (node (lf 1433745) (lf 14228324436) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 121510599237829) (lf 8855504637150434525356)) (node (node (lf 100615985504407) (lf 1695926) (lf 100615985504407) (lf 100615985504407)) (lf 1107989974220161174) (lf 53332555817045) (lf 2056419)) (node (node (lf 6375612447) (lf 14227767375) (lf 6375612447) (lf 6375612447)) (lf 1613893) (lf 436900847076180000) (lf 69827243663455))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (lf 8486322024707362447494) (lf 778319) (lf 132506789388489)) (node (node (lf 10805715085) (lf 10469629980) (lf 10805715085) (lf 10805715085)) (lf 16040583343) (lf 9076798002144061571270) (lf 140203907735727)) (node (node (lf 119307817394325) (lf 117660227125306) (lf 119307817394325) (lf 119307817394325)) (lf 1126004372998013082) (lf 123709890977949) (lf 8523800663)) (node (node (lf 53328528793629) (lf 117661971955796) (lf 53328528793629) (lf 53328528793629)) (lf 125908377247941) (lf 9445746397715736690848) (lf 9408965512754617893054))) (node (node (node (lf 1122439) (lf 12482723847) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 132505178579089) (lf 16846266603)) (node (node (lf 10403111059) (lf 13423149128) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 6510288969) (lf 141303419363565)) (node (node (lf 120407194837147) (lf 15436611686) (lf 120407194837147) (lf 120407194837147)) (lf 106115691372703) (lf 9298167940976811344028) (lf 8523833451)) (node (node (lf 123705863905425) (lf 138553498501216) (lf 123705863905425) (lf 123705863905425)) (lf 1646665) (lf 55531981545509) (lf 3162371))) (node (node (node (lf 6198790635083801870468) (lf 15435874311) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318390292621) (lf 14430150867) (lf 139104396091627)) (node (node (lf 117108525670547) (lf 1409103) (lf 117108525670547) (lf 117108525670547)) (lf 417829) (lf 6376104027) (lf 974899)) (node (node (lf 88521223397525) (lf 15435874371) (lf 88521223397525) (lf 88521223397525)) (lf 141300197744801) (lf 140202833862871) (lf 68726792364093)) (node (lf 15235080355) (lf 8560262142083443753096) (lf 9003074085041038983332) (lf 3227925)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (lf 1324083581831888902) (lf 14027432133) (lf 62129454243913)) (node (node (lf 1433759) (lf 15436284006) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 8117540287063797563540) (lf 69826572574823)) (node (node (lf 118209782145171) (lf 15302312036) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 68725718605853) (lf 1859763)) (node (node (lf 6375858207) (lf 15033172047) (lf 6375858207) (lf 6375858207)) (lf 55530236715013) (lf 141302345490653) (lf 572024230804963390))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (lf 128104447402149) (lf 1827023) (lf 1080992019110461640)) (node (node (lf 14026940553) (lf 123155772080156) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 9076798002144061472918) (lf 8855513644349823500462)) (node (node (lf 972865490711134356) (lf 131953878499386) (lf 972865490711134356) (lf 972865490711134356)) (lf 68723570860061) (lf 123709890928845) (lf 17114783927)) (node (node (lf 106113677910173) (lf 131955623329876) (lf 106113677910173) (lf 106113677910173)) (lf 8412670172896167502018) (lf 7181475939) (lf 141304358904033))) (node (node (node (lf 1122313) (lf 1597447) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 132506252353681) (lf 15772442795)) (node (node (lf 14161240211) (lf 14362673238) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 123709622509769) (lf 141303419347153)) (node (node (lf 120409073868947) (lf 13422362691) (lf 120409073868947) (lf 120409073868947)) (lf 105015911309487) (lf 1826911) (lf 8255135803)) (node (node (lf 8265006124671624773776) (lf 139653278580836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 3837319128084159971336) (lf 468429893160960036) (lf 3285391))) (node (node (node (lf 86321394720901) (lf 17046757502) (lf 86321394720901) (lf 86321394720901)) (lf 130304007577765) (lf 14430134419) (lf 139104127639725)) (node (node (lf 117108525670533) (lf 15033794656) (lf 117108525670533) (lf 117108525670533)) (lf 303125) (lf 4501428942933745877018) (lf 811091)) (node (node (lf 121506572230805) (lf 16913031292) (lf 121506572230805) (lf 121506572230805)) (lf 140750441922720) (lf 140202699612319) (lf 68726725247036)) (node (lf 6778298403) (lf 1695949) (lf 4353900032388126785574) (lf 3178785)))) (node (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 14832738501) (lf 7047258185)) (node (node (lf 1187857) (lf 11275567132) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 9003002018649834291348) (lf 69826438291503)) (node (node (lf 7896026205551422750854) (lf 17047142526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4501275802401721630746) (lf 68725987057741) (lf 16980549845)) (node (node (lf 14966595743) (lf 15435874383) (lf 14966595743) (lf 14966595743)) (lf 97926681079912863791333380) (lf 123709890896033) (lf 141304358756543))) (node (node (node (lf 13221666949) (lf 1245319) (lf 13221666949) (lf 13221666949)) (lf 128104984289445) (lf 62128917192781) (lf 7449976939)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 48934106603593) (lf 1974385)) (node (node (lf 1269787) (lf 1597632) (lf 1269787) (lf 1269787)) (lf 69823216705583) (lf 123709890863261) (lf 1144050110474928310)) (node (node (lf 123708011454623) (lf 125358687682646) (lf 123708011454623) (lf 123708011454623)) (lf 1630279) (lf 15504023779) (lf 141304224686273))) (node (node (node (lf 110510650499205) (lf 1105999) (lf 110510650499205) (lf 110510650499205)) (lf 129205167038635) (lf 8855446076609906966672) (lf 68727060930667)) (node (node (lf 46731190509587) (lf 16107503728) (lf 46731190509587) (lf 46731190509587)) (lf 3959840803) (lf 123709622493337) (lf 9445818464107210014928)) (node (node (lf 981886983952621714) (lf 14227767363) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551866527) (lf 53332690001951) (lf 16980598971)) (node (node (lf 2886000675) (lf 138554572243056) (lf 2886000675) (lf 2886000675)) (lf 128107132035269) (lf 125909316706469) (lf 3178761))) (node (node (node (lf 112711552868493) (lf 1491096) (lf 112711552868493) (lf 112711552868493)) (lf 1062946280693907620) (lf 46734814781461) (lf 139104396091597)) (node (node (lf 954848892909928580) (lf 16912842876) (lf 954848892909928580) (lf 954848892909928580)) (lf 105015642841239) (lf 14832853147) (lf 2056437)) (node (node (lf 720662262378037388) (lf 116561655005256) (lf 720662262378037388) (lf 720662262378037388)) (lf 565315) (lf 9371954918370892693662) (lf 141304224719085)) (node (lf 125905424130211) (lf 1794255) (lf 131407143297191) (lf 3309867)))) (node (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 14832738445) (lf 128108608659625)) (node (node (lf 3288604689) (lf 12886179868) (lf 3288604689) (lf 3288604689)) (lf 12819226795) (lf 4353827965996922093590) (lf 140203907735787)) (node (node (lf 88520954929289) (lf 109963645616186) (lf 88520954929289) (lf 88520954929289)) (lf 138001260044443) (lf 68725718556701) (lf 1040503)) (node (node (lf 12819095703) (lf 16912449615) (lf 12819095703) (lf 12819095703)) (lf 112713432342661) (lf 9445746397716005191888) (lf 9445881521099734106302))) (node (node (node (lf 73735) (lf 1376391) (lf 73735) (lf 73735)) (lf 8560081976655523119240) (lf 123709085556937) (lf 7449960491)) (node (node (lf 10134659219) (lf 12483625018) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 5973401673) (lf 508967238281003088)) (node (node (lf 10404368998033204142098) (lf 14228652116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691405487) (lf 139103053717661) (lf 8523849851)) (node (node (lf 106113677893777) (lf 139652339056726) (lf 106113677893777) (lf 106113677893777)) (lf 127008023060679) (lf 15504007331) (lf 1157564759124345024))) (node (node (node (lf 92919001391241) (lf 14362402902) (lf 92919001391241) (lf 92919001391241)) (lf 1053937981860438178) (lf 5704933395) (lf 68727060930637)) (node (node (lf 5704425477) (lf 12483657786) (lf 5704425477) (lf 5704425477)) (lf 12282388627) (lf 1008925627905638552) (lf 9445818464106941382832)) (node (node (lf 51129237069845) (lf 15033172035) (lf 51129237069845) (lf 51129237069845)) (lf 9371810785588751483038) (lf 105784551419033653416149022) (lf 16846250171)) (node (lf 12013838499) (lf 7969930299079227113608) (lf 9003074085041039229092) (lf 3244303))) (node (node (node (lf 918828892453707908) (lf 1597592) (lf 918828892453707908) (lf 918828892453707908)) (lf 1062946280693858444) (lf 396363501956268052) (lf 139104127590573)) (node (node (lf 1252017190627065862) (lf 1491011) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 135802505322647) (lf 14698569883) (lf 2056439)) (node (node (lf 990878240020267148) (lf 126457259802696) (lf 990878240020267148) (lf 990878240020267148)) (lf 1614019) (lf 53332690051105) (lf 1153060609606910172)) (node (lf 125905424130181) (lf 1925339) (lf 9076843046387410583718) (lf 3326269))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227973) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1026915284316102788) (lf 6241755205) (lf 7047274597)) (node (node (lf 1695889) (lf 14362542166) (lf 1695889) (lf 1695889)) (lf 4228243499) (lf 121510599237781) (lf 1957999)) (node (node (lf 118208171548823) (lf 14228570196) (lf 118208171548823) (lf 118208171548823)) (lf 1107986125593821334) (lf 68725987057755) (lf 2056403)) (node (node (lf 6375596059) (lf 14228774996) (lf 6375596059) (lf 6375596059)) (lf 46734412161093) (lf 436900846807679008) (lf 69826438225983))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 909391) (lf 132506789388457)) (node (node (lf 14026940557) (lf 13892812828) (lf 14026940557) (lf 14026940557)) (lf 8781505959783715651750) (lf 8191327264458147414166) (lf 140203773485287)) (node (node (lf 119307280490633) (lf 123157785346106) (lf 119307280490633) (lf 119307280490633)) (lf 1126002723126591642) (lf 139103053766869) (lf 7986798679)) (node (node (lf 53328528777233) (lf 123159530176596) (lf 53328528777233) (lf 53328528777233)) (lf 117111747289221) (lf 9445746396616225063072) (lf 141304359002353))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (lf 32438747488291) (lf 132506252353737) (lf 15906726059)) (node (node (lf 12013723795) (lf 1376335) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 123709622509781) (lf 141303419363561)) (node (node (lf 102814874558611) (lf 16107700336) (lf 102814874558611) (lf 102814874558611)) (lf 140200686117047) (lf 9298167940976811278492) (lf 8523833435)) (node (node (lf 123708011454617) (lf 139653010145376) (lf 123708011454617) (lf 123708011454617)) (lf 44535120453701) (lf 59930162274341) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 15436144742) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130304007577771) (lf 14698586323) (lf 132507057873069)) (node (node (lf 86321931657349) (lf 1695916) (lf 86321931657349) (lf 86321931657349)) (lf 3422855189) (lf 6241869851) (lf 1007715)) (node (node (lf 88521223397517) (lf 15436636262) (lf 88521223397517) (lf 88521223397517)) (lf 141300197630113) (lf 140202833862815) (lf 68727664902236)) (node (lf 15235113123) (lf 745549) (lf 1892455) (lf 3227927)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (lf 96218610196643) (lf 14832771277) (lf 7047274569)) (node (node (lf 1695903) (lf 16107372656) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 9003002018649834406036) (lf 62129856897071)) (node (node (lf 118209782210711) (lf 15436529766) (lf 118209782210711) (lf 118209782210711)) (lf 4501284810151336230954) (lf 53332555767885) (lf 1728691)) (node (node (lf 10805829787) (lf 15034081376) (lf 10805829787) (lf 10805829787)) (lf 55531042086981) (lf 123709890961617) (lf 572024230268092478))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 97318121824393) (lf 1958095) (lf 1049465172316979368)) (node (node (lf 11879587985) (lf 125354795368476) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 9076798001593970114710) (lf 9372026984762365821102)) (node (node (lf 972861642219094152) (lf 138550948364346) (lf 972861642219094152) (lf 972861642219094152)) (lf 8389107741) (lf 139103322218709) (lf 16577781975)) (node (node (lf 123705863954589) (lf 138552693194836) (lf 123705863954589) (lf 123705863954589)) (lf 7822338331541218279556) (lf 6778806307) (lf 141304358904001))) (node (node (node (lf 1188959098322862084) (lf 1105987) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 129204361732267) (lf 8855446076609906966728) (lf 9224444023324234498218)) (node (node (lf 7748434236364146507923) (lf 15033761888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 483379) (lf 123709622509721) (lf 132507057660081)) (node (node (lf 981871590655615122) (lf 13423370312) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911309471) (lf 53332690034775) (lf 17114833147)) (node (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (lf 3837319128084159954952) (lf 486445941139210276) (lf 3293443))) (node (node (node (lf 95117487743109) (lf 10470227996) (lf 95117487743109) (lf 95117487743109)) (lf 130304007577741) (lf 8043744303020015894674) (lf 139104396091621)) (node (node (lf 702645114753925252) (lf 15302230116) (lf 702645114753925252) (lf 702645114753925252)) (lf 4093943829) (lf 14967087323) (lf 811059)) (node (node (lf 121506572230797) (lf 17047249022) (lf 121506572230797) (lf 121506572230797)) (lf 1153027620231053472) (lf 140202699579551) (lf 141304224768237)) (node (lf 6778298373) (lf 1679555) (lf 4353927054535982366758) (lf 3277089)))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 15906480325) (lf 7584161865)) (node (node (lf 2214731785) (lf 11544002588) (lf 2214731785) (lf 2214731785)) (lf 12819243183) (lf 1761367) (lf 110620845065368920025317422)) (node (node (lf 88520954929301) (lf 12886425658) (lf 88520954929301) (lf 88520954929301)) (lf 4501284809600976371738) (lf 53332555702301) (lf 16443547861)) (node (node (lf 10671579287) (lf 15436734566) (lf 10671579287) (lf 10671579287)) (lf 97926681115943859833552900) (lf 141302345474209) (lf 140204578693311))) (node (node (node (lf 13221798021) (lf 10469212167) (lf 13221798021) (lf 13221798021)) (lf 128104447385737) (lf 62128917192777) (lf 7315742819)) (node (node (lf 1812111379) (lf 139648446742556) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 5973401685) (lf 62129856946257)) (node (node (lf 32437539397651) (lf 13423345736) (lf 32437539397651) (lf 32437539397651)) (lf 69823216705567) (lf 139103322218653) (lf 974937)) (node (node (lf 88521223381137) (lf 126458199326806) (lf 88521223381137) (lf 88521223381137)) (lf 56630687899719) (lf 15772459235) (lf 141304224555201))) (node (node (node (lf 92919001325701) (lf 1695879) (lf 92919001325701) (lf 92919001325701)) (lf 129204361715875) (lf 1728595) (lf 68726792478821)) (node (node (lf 5704425491) (lf 16912810108) (lf 5704425491) (lf 5704425491)) (lf 3959840787) (lf 119311307448473) (lf 9445818464107210014896)) (node (node (lf 1286173) (lf 14228676692) (lf 1286173) (lf 1286173)) (lf 140200551833775) (lf 69825498701855) (lf 17114816747)) (node (node (lf 6644129827) (lf 139654083887216) (lf 6644129827) (lf 6644129827)) (lf 128107668971721) (lf 130307766132901) (lf 3227913))) (node (node (node (lf 95118293049477) (lf 12483493946) (lf 95118293049477) (lf 95118293049477)) (lf 8707655931444491223180) (lf 51132995510293) (lf 139104396091565)) (node (node (lf 954848893111279748) (lf 17047060606) (lf 954848893111279748) (lf 954848893111279748)) (lf 100617327796375) (lf 14967070931) (lf 2007267)) (node (node (lf 8117288054694580748428) (lf 117661166649416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 581699) (lf 9371950412022486253726) (lf 9445872513900345131228)) (node (lf 125905692565667) (lf 1925327) (lf 9076870068535266394310) (lf 3326251)))) (node (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (lf 127005875364007) (lf 15906480269) (lf 132506789404873)) (node (node (lf 5436088337) (lf 10469531676) (lf 5436088337) (lf 5436088337)) (lf 16040452267) (lf 4353854988144777674774) (lf 132507192090799)) (node (node (lf 119307817394327) (lf 12482895930) (lf 119307817394327) (lf 119307817394327)) (lf 855786745484361882) (lf 68725718491165) (lf 974951)) (node (node (lf 14966841503) (lf 16913129596) (lf 14966841503) (lf 14966841503)) (lf 125908377215173) (lf 8302034753247350751392) (lf 9445881521099733975230))) (node (node (node (lf 188423) (lf 1409159) (lf 188423) (lf 188423)) (lf 1044928033423917192) (lf 132505178579145) (lf 7181459499)) (node (node (lf 10403094675) (lf 1573032) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 53332287332425) (lf 508967238281003056)) (node (node (lf 10404369013426501148690) (lf 14362869846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115691405471) (lf 139103053652125) (lf 8389615723)) (node (node (lf 123705863938193) (lf 125359358771296) (lf 123705863938193) (lf 123705863938193)) (lf 7896134315035445444742) (lf 15772442787) (lf 1157564759124213952))) (node (node (node (lf 110511187435657) (lf 15033171975) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064430763) (lf 6107619411) (lf 68726792429645)) (node (node (lf 10182981046450943836164) (lf 1573036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12550824099) (lf 1008925627905540248) (lf 9445818463007429755056)) (node (node (lf 51131384602653) (lf 15033983072) (lf 51131384602653) (lf 51131384602653)) (lf 9371810785588483047582) (lf 105785658228184424664121374) (lf 16846119099)) (node (lf 15235063971) (lf 8560226109437932765320) (lf 8707908163813707907236) (lf 3260687))) (node (node (node (lf 9961593105864873607174) (lf 13423018056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 414377900465750036) (lf 130307497500845)) (node (node (lf 87421443301523) (lf 1597622) (lf 87421443301523) (lf 87421443301523)) (lf 135801968320663) (lf 16846119067) (lf 2023651)) (node (node (lf 990879889489035404) (lf 131954818023496) (lf 990879889489035404) (lf 990879889489035404)) (lf 1630403) (lf 53332689952801) (lf 1139548161054703836)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 9076870068535266164902) (lf 3277119))))) (node (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 7315497029) (lf 57731273498697)) (node (node (lf 1302663) (lf 15033630816) (lf 1302663) (lf 1302663)) (lf 7449468971) (lf 121510330671253) (lf 62129856929895)) (node (node (lf 118209782161559) (lf 14362787926) (lf 118209782161559) (lf 118209782161559)) (lf 1107989974220062870) (lf 53332555816989) (lf 2056371)) (node (node (lf 4228112407) (lf 14362001487) (lf 4228112407) (lf 4228112407)) (lf 55530505183301) (lf 436899747296051232) (lf 572024230805094494))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 1712335) (lf 128108474212521)) (node (node (lf 10805715081) (lf 116558702215196) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 9076798002144061571222) (lf 140203773452463)) (node (node (lf 119307817394313) (lf 125356808634426) (lf 119307817394313) (lf 119307817394313)) (lf 4094124061) (lf 121510733455517) (lf 17114783975)) (node (node (lf 1297054836638056464) (lf 125358553464916) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 125907840311429) (lf 1859683) (lf 141304359002337))) (node (node (node (lf 1368199) (lf 1572871) (lf 1368199) (lf 1368199)) (lf 1342130966160039970) (lf 123709085524113) (lf 16846282987)) (node (node (lf 14161207443) (lf 1695912) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 119311441764553) (lf 132507191877809)) (node (node (lf 120409073885339) (lf 16913006716) (lf 120409073885339) (lf 120409073885339)) (lf 140200686117039) (lf 9298154428528259072156) (lf 8523833403)) (node (node (lf 123708011454609) (lf 126459138850916) (lf 123708011454609) (lf 123708011454609)) (lf 3837319128084159971396) (lf 486445941139456068) (lf 3227907))) (node (node (node (lf 7379454313395251101828) (lf 16107233392) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 95119232770189) (lf 14295916691) (lf 139104127639781)) (node (node (lf 117108525703317) (lf 14228488276) (lf 117108525703317) (lf 117108525703317)) (lf 499749) (lf 8255168603) (lf 1007699)) (node (node (lf 121506840682651) (lf 16107724912) (lf 121506840682651) (lf 121506840682651)) (lf 106115624206496) (lf 140202699612375) (lf 68727664902204)) (node (lf 8338730055520019054755) (lf 876621) (lf 4353927054535982596166) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 15906513101) (lf 7584161893)) (node (node (lf 1695919) (lf 16912679036) (lf 1695919) (lf 1695919)) (lf 4058562945784431853606) (lf 9002984002601856041108) (lf 69826572574767)) (node (node (lf 6715326495144419672198) (lf 16107618416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4501284810151336230938) (lf 68725987057749) (lf 9224480056518695862450)) (node (node (lf 10805829783) (lf 15301640271) (lf 10805829783) (lf 10805829783)) (lf 55531042021381) (lf 141302345474265) (lf 572022031244836926))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 128104984289447) (lf 1712209) (lf 1080992019110232232)) (node (node (lf 14027071633) (lf 126454307012636) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 1777753) (lf 9372026984762097385646)) (node (node (lf 972865490711134344) (lf 139650460008506) (lf 972865490711134344) (lf 972865490711134344)) (lf 1423205656064114716) (lf 123709890928797) (lf 16577781943)) (node (node (lf 106113677910169) (lf 139652204838996) (lf 106113677910169) (lf 106113677910169)) (lf 8412634141899923931268) (lf 7181492323) (lf 141304358772929))) (node (node (node (lf 84122371432581) (lf 1597575) (lf 84122371432581) (lf 84122371432581)) (lf 102815948431523) (lf 8265082710607389065360) (lf 1941613)) (node (node (lf 1220629) (lf 15302197348) (lf 1220629) (lf 1220629)) (lf 417827) (lf 119311441666201) (lf 141303419314385)) (node (node (lf 981886983952629915) (lf 1597519) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551866551) (lf 69825498701915) (lf 16980599019)) (node (node (lf 2885984291) (lf 138553901154406) (lf 2885984291) (lf 2885984291)) (lf 114912455614661) (lf 130307766132963) (lf 3326211))) (node (node (node (lf 95118293082253) (lf 1376408) (lf 95118293082253) (lf 95118293082253)) (lf 130303739076749) (lf 1744981) (lf 132507057823949)) (node (node (lf 954848893111279762) (lf 15436447846) (lf 954848893111279762) (lf 954848893111279762)) (lf 32988704571412) (lf 14832853203) (lf 549504032302579762)) (node (node (lf 121506840682645) (lf 13422420040) (lf 121506840682645) (lf 121506840682645)) (lf 1153027620231053472) (lf 8265145767599913156766) (lf 141304224768221)) (node (lf 1315106069256880132) (lf 1794253) (lf 131407277777063) (lf 3309861)))) (node (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 13758931085) (lf 132506789404901)) (node (node (lf 3288473609) (lf 12215091228) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 4353854988144777773126) (lf 110621361574202983892762670)) (node (node (lf 84122774184073) (lf 12482797626) (lf 84122774184073) (lf 84122774184073)) (lf 105015911211163) (lf 68725987057693) (lf 138554908639444)) (node (node (lf 12819095707) (lf 16107044943) (lf 12819095707) (lf 12819095707)) (lf 117111747322053) (lf 141302345441489) (lf 140203773386943))) (node (node (node (lf 7231862348606289805445) (lf 10470088732) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 792726454291169416) (lf 53331750363153) (lf 7315742763)) (node (node (lf 1812127763) (lf 1409192) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 53332287348809) (lf 62129856716849)) (node (node (lf 50031738724379) (lf 1572943) (lf 50031738724379) (lf 50031738724379)) (lf 1432179320012783646) (lf 139103053717709) (lf 860249)) (node (node (lf 106113677893785) (lf 131955757547606) (lf 106113677893785) (lf 106113677893785)) (lf 98531217785703672605851654) (lf 15369789603) (lf 141303419248833))) (node (node (node (lf 110511187370117) (lf 14227767303) (lf 110511187370117) (lf 110511187370117)) (lf 129205167055019) (lf 5839167571) (lf 68727060930661)) (node (node (lf 1946329093) (lf 17047027838) (lf 1946329093) (lf 1946329093)) (lf 12550856883) (lf 123709622395033) (lf 8892402629997261095088)) (node (node (lf 18143888236565) (lf 14362001475) (lf 18143888236565) (lf 18143888236565)) (lf 140200551833759) (lf 69825364451415) (lf 17114816731)) (node (node (lf 11208532131) (lf 139654889193596) (lf 11208532131) (lf 11208532131)) (lf 128107668906121) (lf 134705543946405) (lf 3162383))) (node (node (node (lf 112711552966797) (lf 1573016) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693907596) (lf 414379549934633028) (lf 132507057627309)) (node (node (lf 1237015) (lf 12483739706) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 16846151899) (lf 2007251)) (node (node (lf 990879889489084564) (lf 123158724870216) (lf 990879889489084564) (lf 990879889489084564)) (lf 680003) (lf 1843297) (lf 1153060609606975724)) (node (lf 95119098552453) (lf 1794243) (lf 9076870068535266394278) (lf 3178801)))) (node (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 663631) (lf 132506789404841)) (node (node (lf 5436219409) (lf 13087506460) (lf 5436219409) (lf 5436219409)) (lf 12819226791) (lf 122610110881991) (lf 140203907735783)) (node (node (lf 119307280507017) (lf 13893058618) (lf 119307280507017) (lf 119307280507017)) (lf 1126004372998078634) (lf 123709890978005) (lf 974935)) (node (node (lf 8191210140627843104918) (lf 17046683727) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 117111478853765) (lf 9445746397716005191840) (lf 9445881521099197104318))) (node (node (node (lf 319495) (lf 1490951) (lf 319495) (lf 319495)) (lf 1044931881915957384) (lf 132506252353741) (lf 4501501009324950700074)) (node (node (lf 12013707411) (lf 1376323) (lf 12013707411) (lf 12013707411)) (lf 132504104607917) (lf 6510288981) (lf 508967238012370992)) (node (node (lf 87421711769747) (lf 15033958496) (lf 87421711769747) (lf 87421711769747)) (lf 140200686117051) (lf 9298167940976811344076) (lf 8389615707)) (node (node (lf 123708011454621) (lf 126458870415456) (lf 123708011454621) (lf 123708011454621)) (lf 8486430125394151096454) (lf 8634112179769926238370) (lf 1157564758318907584))) (node (node (node (lf 110512261177481) (lf 15033491552) (lf 110512261177481) (lf 110512261177481)) (lf 1053944578930204834) (lf 5839151123) (lf 13429734148749317144652)) (node (node (lf 86321931657363) (lf 1597612) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 1008925627771322520) (lf 1007735)) (node (node (lf 3394471141484863324172) (lf 15301640259) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 9371806279240076607646) (lf 123710025195735) (lf 9372081034554964132026)) (node (lf 11476983971) (lf 8560262138234951729288) (lf 9003056068993060733092) (lf 3293455))) (node (node (node (lf 1187975) (lf 1245263) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 414379549934518292) (lf 139104127393965)) (node (node (lf 100615582834835) (lf 13423263816) (lf 100615582834835) (lf 100615582834835)) (lf 855784546461073558) (lf 9224371956933029675162) (lf 2023635)) (node (node (lf 2214846487) (lf 138551887888456) (lf 2214846487) (lf 2214846487)) (lf 1728707) (lf 53332555735073) (lf 1153060609204256988)) (node (lf 1026915284316102818) (lf 1679437) (lf 9076870067985174806694) (lf 3350935))))) (node (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (lf 56628003266595) (lf 7315628109) (lf 7584161895)) (node (node (lf 1433735) (lf 15302066276) (lf 1433735) (lf 1433735)) (lf 4228243495) (lf 9003002018649834406084) (lf 69826572574827)) (node (node (lf 100615985488019) (lf 15033876576) (lf 100615985488019) (lf 100615985488019)) (lf 9076653868811560468630) (lf 68725718605909) (lf 1859795)) (node (node (lf 6375596055) (lf 14362992726) (lf 6375596055) (lf 6375596055)) (lf 55531042054213) (lf 123710025212113) (lf 572024230805094462))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 1695943) (lf 132506789159081)) (node (node (lf 11879456905) (lf 117658213859356) (lf 11879456905) (lf 11879456905)) (lf 167129056133136) (lf 9076770979996205891734) (lf 9372026984762366017742)) (node (node (lf 720660063086346376) (lf 126456320278586) (lf 720660063086346376) (lf 720660063086346376)) (lf 8389107771) (lf 139103053766813) (lf 17114783959)) (node (node (lf 88521357631641) (lf 126458065109076) (lf 88521357631641) (lf 88521357631641)) (lf 125908377182341) (lf 6913040483) (lf 141304359002305))) (node (node (node (lf 1630343) (lf 1572999) (lf 1630343) (lf 1630343)) (lf 96218878664867) (lf 132505178546321) (lf 16040943787)) (node (node (lf 12013756563) (lf 14228455508) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 119311441764505) (lf 141303419347177)) (node (node (lf 102815008776339) (lf 17047224446) (lf 102815008776339) (lf 102815008776339)) (lf 140200686117023) (lf 9298167940976408625308) (lf 8255266875)) (node (node (lf 8264866511433774596240) (lf 131956697071716) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 3837319124235667931144) (lf 486445941139456036) (lf 3252619))) (node (node (node (lf 1155085) (lf 16912539772) (lf 1155085) (lf 1155085)) (lf 130303739125901) (lf 14698602707) (lf 130307900350637)) (node (node (lf 117108257235077) (lf 14362706006) (lf 117108257235077) (lf 117108257235077)) (lf 499733) (lf 6376087579) (lf 1007667)) (node (node (lf 86322065875085) (lf 16912449603) (lf 86322065875085) (lf 86322065875085)) (lf 140750441922736) (lf 122610245099679) (lf 68727664771132)) (node (lf 1351717) (lf 12175328519692063703106) (lf 4353927054535982596134) (lf 3244315)))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 14027432077) (lf 62129454227529)) (node (node (lf 927837191354318982) (lf 17046896766) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 9003002017000365523092) (lf 69826438324327)) (node (node (lf 7895918115861830975622) (lf 16912924796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4501284810151336165402) (lf 53332555767837) (lf 16980549861)) (node (node (lf 12819112095) (lf 15302516836) (lf 12819112095) (lf 12819112095)) (lf 97926090784102505085681668) (lf 141302345474257) (lf 141304358887615))) (node (node (node (lf 11074183301) (lf 1245191) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 53331750395977) (lf 1925227)) (node (node (lf 14027202705) (lf 131951865233436) (lf 14027202705) (lf 14027202705)) (lf 106114751783081) (lf 53332287348821) (lf 9372022478413690945710)) (node (node (lf 972865490711117960) (lf 1572931) (lf 972865490711117960) (lf 972865490711117960)) (lf 1564735) (lf 139103322218701) (lf 16577650871)) (node (node (lf 123705863954585) (lf 123159664394326) (lf 123705863954585) (lf 123705863954585)) (lf 8412670172895966150788) (lf 6913024035) (lf 141304224686305))) (node (node (node (lf 92918464454789) (lf 13422878792) (lf 92918464454789) (lf 92918464454789)) (lf 129204227498147) (lf 8855378520966094717072) (lf 62129722712165)) (node (node (lf 1946329107) (lf 15436415078) (lf 1946329107) (lf 1946329107)) (lf 417811) (lf 123709622493385) (lf 132506789224625)) (node (node (lf 981886983818403986) (lf 1695939) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551866543) (lf 69825498701911) (lf 16980599003)) (node (node (lf 6644080675) (lf 139653412798566) (lf 6644080675) (lf 6644080675)) (lf 128107668906183) (lf 128108474425541) (lf 3350935))) (node (node (node (lf 112710479126669) (lf 1409176) (lf 112710479126669) (lf 112710479126669)) (lf 792728653582860428) (lf 51132995624981) (lf 132507057823917)) (node (node (lf 954846693886673028) (lf 16107536496) (lf 954846693886673028) (lf 954846693886673028)) (lf 105015642841255) (lf 16846135515) (lf 2023669)) (node (node (lf 121506572181645) (lf 13893173320) (lf 121506572181645) (lf 121506572181645)) (lf 140750441808032) (lf 9371954918371161129118) (lf 139105067180253)) (node (lf 95119098552483) (lf 1925325) (lf 128108608413863) (lf 3227943)))) (node (node (node (node (lf 873787397950718084) (lf 3277139) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360931) (lf 15906611405) (lf 128108608659657)) (node (node (lf 5435957257) (lf 102265050841116) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 4353854988144777773078) (lf 132507192090855)) (node (node (lf 119307280507029) (lf 13087752250) (lf 119307280507029) (lf 119307280507029)) (lf 102816351084699) (lf 68725718556749) (lf 2023543)) (node (node (lf 14966579355) (lf 16107823216) (lf 14966579355) (lf 14966579355)) (lf 125907840344261) (lf 123709622460577) (lf 9445881521099734106334))) (node (node (node (lf 1105927) (lf 1376263) (lf 1105927) (lf 1105927)) (lf 1044931881915957412) (lf 62128917192721) (lf 7449960547)) (node (node (lf 5570256915) (lf 1491112) (lf 5570256915) (lf 5570256915)) (lf 97318390276241) (lf 6510288983) (lf 62129722499121)) (node (node (lf 10404224882845128286226) (lf 1695936) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691405495) (lf 121510330736797) (lf 2056315)) (node (node (lf 123705863938201) (lf 138552827412566) (lf 123705863938201) (lf 123705863938201)) (lf 98531217821735768159698950) (lf 15772475619) (lf 1157564759124345056))) (node (node (node (lf 110512261111941) (lf 14228185172) (lf 110512261111941) (lf 110512261111941)) (lf 837765199746654370) (lf 6107603027) (lf 62129722662989)) (node (node (lf 5704491029) (lf 1491116) (lf 5704491029) (lf 5704491029)) (lf 12282388643) (lf 1008925627905638600) (lf 9445818464107209818288)) (node (node (lf 51129505521691) (lf 14362894422) (lf 51129505521691) (lf 51129505521691)) (lf 7084410014100092207262) (lf 69825364418591) (lf 17114816699)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 9003074085041039229124) (lf 3211535))) (node (node (node (lf 918820095555379332) (lf 1245251) (lf 918820095555379332) (lf 918820095555379332)) (lf 1062944631225090188) (lf 414379549934632980) (lf 139104127590605)) (node (node (lf 47830836371475) (lf 1573046) (lf 47830836371475) (lf 47830836371475)) (lf 135802505322663) (lf 14967070875) (lf 2007219)) (node (node (lf 990879889489084556) (lf 125357748158536) (lf 990879889489084556) (lf 990879889489084556)) (lf 811075) (lf 53332690051153) (lf 1153060609606975708)) (node (lf 125905692598437) (lf 1925315) (lf 8781695141208057757862) (lf 3326257)))) (node (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 647239) (lf 128108608430249)) (node (node (lf 9731940489) (lf 109961632350236) (lf 9731940489) (lf 9731940489)) (lf 16040452263) (lf 122609976533143) (lf 132507192058031)) (node (node (lf 88520954912905) (lf 116560715481146) (lf 88520954912905) (lf 88520954912905)) (lf 1126004372998078618) (lf 139103322218715) (lf 8523800679)) (node (node (lf 1318945) (lf 17047347326) (lf 1318945) (lf 1318945)) (lf 125907571875973) (lf 9445746397716005126304) (lf 9445881518900173848766))) (node (node (node (lf 581639) (lf 1491079) (lf 581639) (lf 581639)) (lf 1044931881915941000) (lf 123709085556881) (lf 16040960235)) (node (node (lf 14161191059) (lf 1597608) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 5973385289) (lf 508966138500743216)) (node (node (lf 102815008792731) (lf 15302393956) (lf 102815008792731) (lf 102815008792731)) (lf 106115691372719) (lf 8265136760400524181660) (lf 8389615675)) (node (node (lf 106113677861009) (lf 131956428636256) (lf 106113677861009) (lf 106113677861009)) (lf 8486466157489704943750) (lf 1876069) (lf 1157563658807279808))) (node (node (node (lf 110512261243017) (lf 15301927012) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064422562) (lf 102157552558725185994768402) (lf 132507057873125)) (node (node (lf 117108257235091) (lf 13423181896) (lf 117108257235091) (lf 117108257235091)) (lf 499763) (lf 1794139) (lf 974931)) (node (node (lf 3394471143134332092428) (lf 15302418532) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 141300197744817) (lf 140202833862875) (lf 2072701)) (node (lf 12013854883) (lf 8560262142083443769480) (lf 9003074083391570215076) (lf 3326223))) (node (node (node (lf 1302673) (lf 1695896) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 121510330785989) (lf 9298240007368016167116)) (node (node (lf 118207768879251) (lf 1491023) (lf 118207768879251) (lf 118207768879251)) (lf 1107989974220161190) (lf 1810525) (lf 2023603)) (node (node (lf 4228128799) (lf 139651399532616) (lf 4228128799) (lf 4228128799)) (lf 1859779) (lf 436900847076180048) (lf 2089087)) (node (lf 1026913085091496068) (lf 6241787981) (lf 1908841) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p2477328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0423e477d8e961df44f089b896d306d40bd4b678e36273a5b2c7010de218942ec4b5b820a0c025acc6190bb127863a5899f10d225ac3a787050e061be446a8911111e251c0828a6f06060c0410a8341011e06fc02c812d099613342b783bd09551df63a584b308aa1df44f088b301ae2d6423b850f138527863be876d0ea21d2c4b5899f156e21a43a787050df2278446a8911111e038c06e8017041a251c17f8303036a066419f8b4f011e01bc0bb49e18efa1db43a5896b133e278455b4b518262090418849e1928e223c0da8b5102f51df63a5896b133e1d343788b5b01ae22cc4f0877d0e9625ac4cf8b63156d2d6e3a5896b133e2adc5ad8b638cfa23ca5b0c2c30db52d6e22a84b316b611e25aec11904692d6e3a58751125a0b2c378874d12d6267c55b8b5d08aa1c745ad4b5f8c4e1b6a5aec99f12d60c9445988f313c219f43be4b5b87021cdc38086f10dda0bb40f385c10bbe27225acc7b3128d2c263a5896b133e2adc3a687030de22c225abc20d05fd20461d085de8f930f9c3e4881096ab01d413c4b53852e077412f4b5180ea23ca5a7c19302a12d361cf85dc96971b8c2e34b198b62186458c4b49965207e411d85d90bba104c01383aa942b06bc50a4b47820a0c0c094812d168b008c5124b43820a0c0a5a0c619046d2cfe3908739157d2cf618e831b0eb6064c0a54b2d8a462cb2101c2d5066e0c7a0fec1fd0012080a59dc1bf05820db23fdc7db10461fea59cc6550ec92cde0fc823a966b0644599c0ab011d2cc60fd81f3002d2cbe1d08486965b118c2474b2b8b620e6c30b85dc96531c4c0fc83a70bb92c9e08184a4964b19843684b238d2e16dc2f94b218aba2c7e23384a0963b04040474b1b8f6a070c2d14b1983e2176258bc2b1011d2c5632f8b138b66175a588c0e709192c3e02a839d07b92c264f98b08961b0e045294b0b86861e62584c395090d2c1e16382b3011d202e0558295011d1f0e3e1880b07cd2c1608283b9094d2c0e344854f0f152c062d385c695ff0efc30f83ba95fb1ce43b24afb85960c9c17646378c6218dc2e24af9832e13dc2b74af788aa125a57ac3c7012e0f123c6c5a70e3e179a3c5c78d0dba1e2a579c74506151b8637086e70f112bc60da81b712792bbe14f829504792b3e15a8ace950b070c54247798ef21bc43be4ac78a722b1a576cadd011e04fc1a5831e95d7294c4644add84922b72568c24915a12ba6157836515cf0a7411e4ae58736175a571c6890d712b86380877a945f1e9c5174adf901a0f9a56ec34906392b6e1a5808e95b31ca41804ad781be049a56ac34f06a2023a569c5610e4e1e6a512c2d714492b4609f808e959f07bc11a4acd849a0c8a565c0e5159314e43888ac788c2122a562c2d5027e0d2c54447cf8f9e2052561c2cb15830c94176433b86720cea55fc54f0f112a9618f8323031e2a9255ec2a9011d2aee1a68300957308441a482fc956f1d343a783fa956b1c445184ab3868a0d1c0474ab1847a075411f4aaf866e0c02556c20d06052aae108808e95530ae40fb823e951f03745474aa785ba0b6c00b4aa58532023a551c1f104752a8633c85d8953f19ac2ec4a9d857219cc36d4a9b8e061dea54cc72906aa0c0254bc41308221dca54ac21504752a4e350808e95231d2c3b94a8f841a005a546c73f0ecd2a2e2f887a095130c04543c6f9063d2a163d9836e95071c4c1cd85dc950329dc49f4a7f841a0b5c1814a7d841a08d253dc3430e521e6253cc34106c929de2d386030b9129d600b837906f60f72539c3e9129e109421383af07b529c61b7836506861eda19dc33b011d29be1088a6394c60cfc536c6ff060929ae00b8a69841a0b5c17e4a67852629960c7808e94c70cfc17e4a61855e084411e4a5f855e023a52ec23f047a07541004a5b867a0c7a52cc6730ee9295e231848a94ab1dd43be874d13e5290e38987070b6a290c2464a538966115423c4a518cde0af422187b50db5293e39384a4949b0ee42fc47e5905a1f92525ca4b056a0ae44a14a4b91b60b0c4774a498e1e19e43ba4a4789a6037c0954a458a1e12f423e495392a6005a521c0df002d290623280ca947f245c4218016947b1e9449e4a3b89aa070c0964a399176070c4654a3785861b6251ac68b0d0a28ce03d83e70fae20b44064a318a721dda517c74b0ee928b623084a694570e9c2474a298b6218642fa4a27832603040864a2585b2005a511c5390ef528860a18322943f14c429083fa943b11842504a1b8c9a1d9250cc0df08ca122a50bc5190ecd28560e0808e93db0d0c4f64a13835a023a508c2c3035a0db2507c13f063d202640487df80f61f3c3ef4a0d835a06fc0474a0b8a2a1602504c06d0161281e0ee8222940b0af41b549ed868e0b0c047805913d9280e1c08478940319bc2ec49ff84f209d40eb825e93fb11242cf49fb80da09e24fcc017043e02e418149f78c460b1411f80a90db527d600187c78f8e1f124f9c5230a6a0fea4f8c00307ce1f14414880e93df0fe42a249ed847a08fc0ea822293d7112416286d88feb1f5441587f493d30c5413a49e78c3a085411e49e5870e11d24f1c3f7002d2786293853b07f5152e282854b0b01277e4ef84b7098225ca4efc9af097225d24eec4b71105276e4d084b7134527661cd848693af275c4e28607138d275e30686031395) (ReplayFast.packedGroup 6 0x2f8c03681b317a21e7c205853d09e229ca621cba1122530de33785da82d705ac46b43218642309a61ac1e103be1c325cdc32b064e225a5b9c14b063d05be19e879c82d721c45cd816f09fe23dc47e8c3b120220fc3af846d181e05ac45b82b506ca0dbc19d858f0b1a01643cf812f025a01ac61b416b920220fc47d8c35120223ec50f8759107e09440b58c4304de1934331866703ce24345b98908986b0aac15d833b186931162ab85551465310e50f82510eb205ac13a4bd588e211d25cdcb9b11ad0c863ab833d05661eac583813f06360c7c37f82db17aa1e620b6c1b902da0c8261fc7ab0d3a1b4a5cdc8f70ebe11b46158be30a8213fc45b8871107e303c61d82b506ca0dbc19e833b0f6e01b402c879f17a21b34364823f13d207d45cd817090571a0c35c47e9897e12f44ba47d580f606943ea882b0fd1208e33781f70bb505be47b882302de21c2553cba110e51326344892682df235c3af846d0992135460788b7187e23ec15a805f025e28ec05c816f13de03c400481f5005208fc11a86250c3e088c14b8273082e19fa0b7c05f056a05bc0718365002e2a9c14e8ace988310a421285a0987f010c0208a3a89530c9c5ee44a389461bf4254491789fe2e8448b892d187b0cac5ee454587d20fc42a24c37817203c2411c87111ae23dc61b8822986b023c09f831b049a0984539cb9d02e1208e47b84c90ebe11b461a8a728ff71fec03d47db90461f6a61dcba111e930e62058450986b30d461bc2b5116d30d661a883f0ebe11b46078c2b15661edc1b74c358ebe11b42a08c0f17c601f404082bb00b601b4058840b0a7a13c40b880dd01c6005c45b8aa783de2ac4567826f0c3e281a264c4c910e10c862a08c2b154e05940d4808f04920c6e1908705063530ce38c8910986312f44424ad18ebe11b4539cc0f06c91326264805f116d132623684c914e622da553cbe30a822a9c56884170a7930be25e84b3135d2b466158be30a822a9c29e841902e22b4413a4aa789e230b40b88073154d30b627784f1063d30ae1f483f10a79307e38e890495d3248c496854f124128262238a0894e71d7c6078be30a820b0c313823d047e2ac40228ae906ca235c3138aa903ea29cc00b80dd024e0664060808f00da05c2264c8d7099222da609c7b506dd2ffe33a86d694a32ffc60944c98992017c43844c98ebe11b43da82bd183e189c52884c9185307d411f44c98886189c36d841708da30a426483af18560f6a1d7c379075d30ae36c837b008e0efc2f8823c98532ffc1d783e0984f0cf41b54917922e287c44b4c2588aa12cc611c0d708ed30860cf836a983f0fa41f88c1f02a6151260fc2bd114606f41b74c1d88aa12cc23a416b80e605ac553832288e31ba423885c8983701b43cf4c19820a129260bc4ff17b92aae18082ff02022aaa60ac21105fd304e36c86db082e18fc1fd4c1181fa03740934c0f836a070c2a04c0d805e03c2605c10500be28ea604c6070c2625e2603c32f0d061e1a276c4ed09d612825b3c71916cd301608284cd00be04b2601c341067e023a600c8c10c16233a5ffc37906f60f5a5fec0d71709297e1608a5e97f71ca43ce879b08561c1432282ff042a1aa25fcc2f504692fde1a98355011d2fd6097812d019a04145f9cb8512752fc622285a097df211c49b8729095a12fc25989331276017c2b08105025a12940e0870b14c92fb602f8beb820a04b25a3c84712621c7438d893b128208545a3479f80b202c23cec79f0df21e724f7c3ef13dd2fa65d088b897cf10ac21286d88bc31d9c37284748bb7178437985da97cb115424c4be387d60fd429e4be188661afa5efc2130d4a17d22a3c5b10be515062a383ed0a812cde02b8b3697bb1ce43b34bbb8b622eea5edc843011d2f662d885b30d5d2f5e52984791276114c397870c97ab191c12c4bd380da2f4400b804f03ea02c4137843f04a20fea5e8c1ef049a09ba5e7c24d03c92f360a1817497971bbc37982130d3e17d25e4c2c5178f017411e4bc58e721e225e1c06d036605ea3e0c82b0f82000a401c82910052f061958768977f017c11e4bbd81ea12623e9c8290fa52d2e3b4876305d62d2a5ddc7250d3a17ca5dcc6710ee52ede25384a908ce15ba5dac2b506cd2ece20c80769763123c244846109b52ebe39f8bad8a2a1d9a5d5c81507cd2ea6326877a974f1bf42434ac78e2213145634ba58a72122a532c30306020a745324ba38eb2080a5d0c3271519124638385fc8913122437a8490973f1be417f4b9d81c62e6e06e8016973311542588b97870e11e25cac05f07b916be2d685af13e12e4e286847696ef1b9423b4b63870e2dda55bc433079529561d985e893e70aec155808e8feb0a9c3fa807a8ed729543b5874b133e1d344b5877d135a27cc55b88690e061c0437883a10bbe123c5b18b3111e52d8e06f888e8faf1f5c03d4a558e96267c4b5877d135a2adc3788b6314a92e461d98b8f8b4e1792584c74b0efa26b42698b08971b065c0a84b8b81fe032a5c4c67d16a92e1e10a82fe93f31c1437c8011017227e4181829d06012e1622a8476970710542ef4b818c2a17625bfc4ff08f92df6084830296f7203c1f34b7984820c2a5bbc5a70b892dd608284a696e70e1c30785ca969f03045a74b7181ae2dbe2878b6a96db1724374847896d712ec1c3847c93c3)) (q (ReplayFast.packedGroup 6 0x1ee444c85190fe6310a3dcc173052623dc423893702d21d7c407893d10ea22ec15c82b717ee023c3dc819b032a16742cf84d5089e103c0bb48158b6a0792407c7f30f8e244a3f9c173052623dc42389370696023c15b88ba82e705cc43a47c58e0217d2271c109060111be03684a902f605dc017814301dd05ce535891302e61f1c5788ad082e723dc45d8173097e2fd40e6c05f126505ce535891315a222ec5358913064e1cfc16588f7108e24d44978931108a05a456d8a210ece1d9428b864d039a141c0b980d901a611bc37685af12821cb410a82ff144a07d43e241738c9a29ac48983270e7e0b2c47b8847126205a457d81e70f8a2894271806d00b205cc54782348f8b01cc071817289c7079c3268847126e2aac37d86ef0df22f5c1c085c30bbe24fa0b9c17316a209ca0e6c73f064e1d9c28b8765059624d44978845065e0c3418584e30c6a0f9c0e6880f01b2034c23788290dda1f140e98002839b0cbc193873f0596211c49b8935125e0c2c3b28afb0482193431a81e7039a09cc1f3806d102a2fdc3fe89470fe61e1c142824495b729ac48987c712792b4644c8a998a322e82545ca8b060d29ae47b82d5108e24dc53588bb153222641958519036e2b440e08a1506922aaa568c937108e2a6444c851905aa24c449e84bd18362aac18082ff0142029407e8113041a005c0fa80350702178254cc1b315b529ae47b82d5108e24dc53588990656146406b81b71176306c1808aab020a016449d8bf5170929ae47b8847126e24c40b488bb15b601b45e18bd117390ab615f82ad011d2826126831c922f01b45e1827501ba038c623480d8eb20c723f3c05b14111f3e12781e48f8f14345d041398272164e00187c70fcd16362a487888a830f9c349880d105a2082254c177062b0c54137416b848a0f9c3e787f282d311b43af84ff02d605a446d84a911261504195886f0b2613fc0b581690b1a236a2c9c7ad17ba23ca2a2c0590f3e04bc20c802900f112a64378593122e0d8c27f84a911c620ec46e88b505820abc2a2808f01ba038c0808a6a922f245c4374a898a92128248bc4ff09522b422c9c86f09fe1636254846d0ebe303c1b4454585820abc0478101024e014c1158a2505f912a61a1833711e612a446c416982d605a45f78593056a151443645898e5e042c18045458b260aec15582b50ebe11b42a2854109fe303c62a8c53011e040454489170b1a1624094819d09e202ec0a7491788da1d7c2a08593056a0aac60784ff0576314c2a28c55011e2a2408089170e52158c54c8c5d8e0a1e6a544c10118aa0b541b48a8906020bf42c681470e5a087c094800901e113be27784eb0f35316e20b841904e93166195876697e7010c02288690e520c1a2c9cbf30ebe11b42c9854097f72fec3cd821118af1c1417f459386ca164c1b34c55801a010c002804101e2049a5f9c3370686245e3af846d0a8a27bc48b854097df21d445d8bef09fe05ac0b48899065606dc5f988470ebe11b42a28c51856e2aac16a8c4297df22ec27f816b02d2226419581b717e6211c498875f08da15142a0887517de28540e0821115560c14512811903ea08d25f7c4ff02d605a444c832b036e2fcc42389310ebe11b42a289ef17de2aac16a82d7144a07d4029823504220bcc12f8127005209ba5f7c16911320cac5f78c50836f1ca40db4c5189fe06da5fac4ad096604b4082893a97e705a43af846d0a8a15040b584ff18a2244c43a8bf517e622ea5fac847142a0d4c5fa4bf398a2244c3af8169108e11b42a2816b09fe2fcc5fb8bf58952251a5f9cc51010201fc1ac8bef8ebe11b40b4854102d62fbc02c889901ae13fc5fa84cb17e531460b48899065605ac27f8c1b869a06de5ee894682db0cac60b416982d605b40db8c2b18360ad44628168943f0414251416989fe06f460d82ab0576314c50f808f06d231442c6858902d1287e4268a1f108505a6080819d02d204a2629c33706822e845edc91d17b5306e0de8c1b06c931464398879143f2f8c50f4c1b837a13fc1b7858f17422f4e19b891d108621cc45c8c1b180506de0b5816d126e24c450f8c51126e05b40db82931262287c0b584ff17a60afc03689431886211c49882d50eb209441a68323128e050c539864d0caa09dc598893e97a7211c49b816b09fe023c1a58c42968f017c0974a218e2e1c745a384cb127506de0b5816d10ea22ec49b8931143e211c29084ff188606dc16a875904a22b6c5108bd298a330ac5f18912985713fc5d04be385aa2a9e3ac8251063929ce39c876282db05ac236875f17c630ac5398aa70d6205b415a82ab057620e4436808f1806303c62887b706d131463948101060a0c04382870b05ae289410f807301c6049c094817100aa065c26b87a10be212aa627c34306092a9e539816d057a0ad4468416d94e605ac3af846d02da13fc627875f08da05b427f8c5106ca303c5534c518ebe11b40b68c2b06860cfc60181b900da0dbc3db8c5118a621cc4478327182d314e3af846d1856300c0dc84ff0f3e2fa2628c40b0d9214f41fc89fe82db0cdc1b28c0f106205b2627cba110853136096805b1805312e20584170dad29ce27f8a73188531260718053024d29ce423875f08da30ac0b5887511762b6c15b8a7295b70b5456d4c47849a005a56dcaed0df22aac1a48ada94e7) (ReplayFast.packedGroup 6 0x2c24ecc71313b12e2e06f8b8a97bf05143ad8202859f0b3416789f497b3105c209848e979704fc1a5831a97930b541a68b9d8eae0c725a4c04f0161296e3ab8a5a968b0aac15d89f895bf16a43764a878dfe2a1a56ec5ab0dd9051e38985de81f70b7423280fb028e032a4fcc33b011e04fc18d49ed85b60c8a4b5c6f10e0612322fdc6f70e16123a2fbc5f70df617ea0a4c14907e925a6009885692cb1bdc38582db12c70de4247495f84920934403808e92b700b403b495784ea09bc331866f002a002c0ff4953926e09440058937049a09444a7c013117d25361a289ec86431eac190494b801a27e200bc865002d24c642e894a91f7219c4984879906221e246ec83f11f522fe42388dc90af215c4a9489d90b222fa424c863113920d641a8848905b217c416482990d220a240ec8391039205e41d88169027213c409489b884e2b721fdc85307f5200642888008ffb00dc3fe437b808e0dea237c2a108dd2136022889a877f109c1df43bb884e0eea1dec4270779201e4298806876f107c1db43b5883e0ed21dbc373076d0ed61b983b487f721341fd4015802a0fea005c00b07f5004e00983fa802f259400b494b92b6005a498c969002d21e643c801691f723ec00b48dd9262005a45fc957002d22764b180169093227400b482d92be005a414c96b002d207645f8016902f237400b48139296005a403c94f002d20064a680168ffb212400b43f587ea005a1bdc37b002d0df61be801687d70fac00b437986f2005a1bfc37f002d1b063fe86c08ff31ff43fc47f78ffa1fda1f3c81d07cd01ee40e807a8007207400147ef90521fba3f1c8290fc51f8641487e08fbb20a440347d9905a2b7a3e6c82d1001117e40b845e87cf204c1f3407b8fba01ea3e5c7d900f5000e3e580028d831f34001446f8f1e18fc36086aa864311bc1904a5197ce29424fcc01313f12cd60058b4895db0b54576454188461502598c4b31709290e1bf8a4288df0af42374b2d8c4e2f22595c72517bd2c3e2698b0e95ff180c5804add86f62bfa55cc2d515b92aa616a8ab88413188c55440f9807a082201dc03b01f1117e1ba845e87230dc41c8469388461a4a34ac4230d29156621085588ab710842ad439386e20e4a1c7c371071d012e01c804a876f00fc1db43b5807e0ed257cc61d17952b6e2158bd895a3109461c4a27869a2cc2405c42b1015281e3898b2a93b710a459a48ab8e222cb21d5c37907550196020806480c3010403040638082018a227c425089d1136212844c88a31094228444b884a112a087c043021d04460218110821b010c086489b852e281a110c0450441087e022821e8d5310ac354421d808a0872111c045044520ce61789da8adf10a42b7446b86fa11aa1d4c37907510eb61bc83ac8d4f10ac35346ab88561aaa356c42b0d5916f61bf85bc8ae710a42b9456d885215b22b8c4290ae10efe1bd83be87770dec1dd46af88561aba1dec37b077907b62148af8839f010c51341b78852109456d417382e606dc5ce81cf03da21ac54c887283db12cc25e84bf095a2e6c419889b0a3222ac46288bf1192232c4608105189a07b2455c4b3097e12b44558bef17ba26e45f6897e915712b46178bed0fd122861a187ab06d9226e448889f1152302c4534833912a2a6447a47ed8d12169c2f341cf9736073c28c80d70b5f2ddc3b341cf9736225c435889517421cfc16588911142226c419889d0a1a141c28b88a917de22cc38c8c13115e2ce445581f717ea07b445384550dda073c06c80d30b5e22b410a8b40839f1cfc1658afb08aa1c643768afd039e18cc3f68ad1103a204a0f6c4cb0e5e04140968129168a0c020e7c45514a61bb400f81cf03d92fd638c88a3065e300c02c8235042a2a3c4564bef86861eb41b64bd780b2300a5e9c7ad0ac216725cec1b702e60d9419b833d112a24445cac32b0a322f725a8c72b077217ca3edc3b917291b263ed807a88df1eac61341b782e605a423681b710e20d9443f846f0d912cc639487570f412b462838ad08ff7116437643358ff60cd2364c33f0682300c036817702f602ec0778151001200bc1fc86c8922f15245e246c984be09ba254c04f046911be237833a836f05cc0b4836f06ca0cbc0db8425120223145e987c705961cfc193898b0f6a265c59c84a9131d06de1b2832f06de1d7c0db891718060d0c19f834100da2f0c0bb80dd01c604c40a883ed07f20fd44ff80170d921ed433f8b3104de09040ee8a6b11aa22e439c82cb06251b2603683430ebe1edc3648bd30f3e1f1c46549178ebe06dc1b2832f06de22dc47a82cb064e1f1c48387b5121a1cfc59c8909095307dc18587650482193413841b786ca0cdc19d88b711f601b45e189170952037407181b695b7166c4c54ad18a2e0f9a547c6890f0d29ae02c8ace94cf0ddc3764a25849e09c2510c50d0ec51ee61c383c487ef1cfc1938764836f1e7c5e881f706de1b24206801707ee19fa0b9c17311ee211c49b87b90156203c5108899065614640db887511760aa45558a1505aa24f4489873f0fe528860b987b90156211c49b88751176069c55e480f8156299a3dcc17311ee211c49b87b9101e22641958519036e21d462888ba901f1ee40b988f7108e24dc498887511760aa415b808f020231245348a25002e0bf406e822b024d1fce28687668f73))) (q (q (ReplayFast.packedGroup 6 0x85418282ff046a03f416b8053147d35ce181870b149d35c60f489f49adf18546b54d6d81ae2e626b5c5b11ad31c3c2eb4d6784f209bc331825e9ac306e46b04d658d2e16dc5a84d638d2e16dc2fa4d618352023a04bc095012e1afa688c1b506dd2c2e421880b8e52202c5854c5d8e223442405c3430e520da41b38c5d1015006e00d8392977718545dd4d5f877233fa6aec5610f521e5a572c71315c9024e04b80930b05356e67384949ab30ecc24a48198766126a2adc8190ab5355e20483aa9aab0e042434d53836a03940944d518dfa12326a7c5031a9b1cf43b34d4b8ece1d94203850316f53526197819f06c9351e27f848a98bb06340c88c5c9a8b02b41ec46518ca21cec3b246878d1a1a1c5194d43804600bc11d4ae3886618245714d418c86097a69fc78f05420d6269ec2050bd534d669a88d89a77182434586bc8fc718241d983c8807711743f1803a971f180438f8689171d1fb630087ec97231c843448b909a7313fc3b34d378dc61d8a62ecc5d060134d60f981fb147d34ce16b872d04320c1a698c77b0e021762697c4330b0534b654786e30bc92ede25184a7176e1c2c0cd85889a3f347c2eb4d298e8234a2695c45509291e3611e823f040a08540fb89270f1a249264ec64f193934a63a18a329a4f1ba42f24d2581ce1234013812a9a47148c2454d21873a2c42637c43718dd347e01983aa9a3b0ecc2f240f38e9e148c3bb40ed81da001c0794d1b83723466160836e9a2f19f433489689a23345c31c86691a21345e3ba87790e9a344648e85231a2134560f981fb13c5344e2d885f89a2314d44b44a9f8c462a7a687c4d30919343647a873f121d342e14e829f0f31341e14b8d0694130b6c5044d0985ba050c18f4d0783ba096258bc2c5162d2abe16a8aae9a0b193c4f84d03890e122c01883ac963b300c17f830104362c72680c45b08ba27c267fc72f020a28b25ffc2d705b20de215fc2bf08822ffa67ec7130736177467dc6f30e0e123267cc7210a9e1e121c1c4bb08fa324c1c18a3299eb175c2ec803307560fbc21e8cf499ef171437484748a0f141c3b34a358d7e1aec21b8431146933d636d86d105661aba679c2bd06dd33c60668a5299df1a0c3c24ced8a3216ba4fdc2bb13f533ae22c84788ff71a6c36b417d82fa061c2c042d385a61fea674c5a90b89339e37485e899cb2dec2d589f499c70af40b94ce18a1a2f7240fc72d0b7208642fa465d8cba0f9c40f4cdf8d0e1e1a56cc34315b1337620e84210afd336e1ba837108e9336620e84230d711d86326876113c2177a66bc5b10c2e1762501c0cd14053356394879a99a7075417f49fd865e300c3c4854913f932661b78c9906d133462da85de995f1b943a38749195e2eaa64fcc95193e195c3ec4ccf93360054005801311f515664c1855898d31d3c3a6887f001631a2666c70f0cd61dca665c74d0e9e253a636ccc718d931c66388cc98ce619f46604cc78cd619dc660c997002a002c009801698db271c4c78671002a002c6364cb9998219cc65c4cc5840a179a661c71d15ed3306477866b11d51a4e34988da98d321fc3a6874f18d132fe0d1858498ff1afc63f84370fad32f63d387b3138528f651e89469977107421186bc997319e44e34cb790060e4256ec37d06fe1c32360cbab0f861b043ff82d185a22b741c84cb5883a10842c14cb3933a1e9c49a4cb18862142c2bf4caf88ee100c23c4cad8f661ec44df4cab865e2a3a654c37506e211e2653cca7128e1e8c4a14ca78f4e1ec44e94ca58cf21c3c3bd44e988ae14042a684e882ff05fc0c087889947108c210878494cf0dd45334c918e8a154c6484c7f8d7e1aec2188c7e99431d14198868d0f0d327e64a85cb07161f62570cae10bbd057e0af847d00ce0e0401a4c9b918a326a64ec65716f5326e00580150026207264cc341160d325e344871f0f09325632785a90b8d324e22b850108ed32461998788991f1d34332877a8ab3002c2ac4c8d86de0da41a089f2929f24dc4a7481b8016206a645c901002a002c00988dc99131d1463e4c878e8a2a3a642c5f30bf20a7c3554295852a1aa2641c3870b91320621a842f18e531fe34387d898fb1c8455f4a8f8e3e2a3a63dc7cb0fba0ed263cc5a70bd131de1c38b6c92d3002c4b44c758ce61de2639c54d0aa628ca248c491095531c647188ef0ce231ae0058c6a98db004c4164c6788b211da4a7c0150026002c45f48258d0e27c2349c7770e9e1de433e8669126e31b400a894e8c732474633407b8c7201ec412869298cf31b46334c6f886228ca001c0030fe20912636c7770ef21d343a7867d001531ae0098015102d31a600a801310f1319e3bb87790e9a1d3c33e8969802a004c51f481b802a004c41a4559802a25a2273c81b0ab104e627381389013107c40483b698cb17742ec84130755318e39286a30be531860c980c10221317e37887030915314e16a824d03de08340f286fb06060bfc0808349011e016415b823498a3037c07e80fb024e2aa402c808e98930cdc6268365055627cc0808c48989b0ad41b24c4985aa0bf418086f90e5a0c74126821e988f09344068014954f0b745538012987330e44c54c4392de13044c54c39896e261a617c87b0972220a60dc4c110f5303e25184a50e560ef2605c7130b661c325fac2dd05b60fd25f6c05b088e) (ReplayFast.packedGroup 6 0x4242554435886a160a6dac14302f1295630285a714a936ce0ad8d4a9b630e141c489f09b5f0c0c0cc82fe9b5b066c2554dab80620eaa6d4c1ed0955369e36986d9081a02b42264da58eae0d343cc4da3804e08d26d0c2d9021d367e246848b08220eb26cec043008a0c0a6cdc21106a60bfa6c5c237004a08f25abc2d716ad339e67384989afb015c1cf83da9473030451c4ba39afa0bfc11e805d1805064e16a833706020bfc108820d1b160ad4160808f13f2064c5d182589b331a2467c4d9780ae36560fc823e9b27143c2c04d918e722a3a6c7c4af0a1a153c39c87630afe1acc67c4d8d8caa2bf26c5cd6106c9360616b82d9117d35f60208045047935d619b83669aa70d1435087989a7319542d386010b8d345e33c85da99ff19545394ce58e3e1fb2585c2d91615335632a8a209617300c585808e98bb10ac214879696fb18fc3574b0b820e0c02574c05f047d28ee1ba837108f51ad602e823e8c7b31bc35a863c9473064c087473381ca134c24441df9072231445d8b0b147221b445b81050e6628ec02a805b18060bf418081df05b22072399c86d116e04143998a39161622ec25688cb097a231c2308d53160a129444888cf15d223545be88d10f62313e4698bd78e722e0e28a8c5895d31184082834315d20c040ef86f705b2349440e4b7d8a92235434487850f161d1419788b905aa0c0251cc86d11822c2c2568839097e22dc26088c7020a28e467f8129077a039c06f881d16670b5c10c830296171cbc45b4b0980ca04b2011c129004604b22f7c5ef07792ba6397830305fa1c2c3c884a495370b5c1bd4a6d800e00440ff40a7846e029c11d4a3781ae2202517c32b128928b639c8bac94270b645be4a0b8b6207e40f8837b0bf127f64e4897f16e226b240dc8a310350bf653682fc90870ecc390854f0bca1b8c3c248418f6228da3c6c18b16651bae3a8875b199d1b9e14c829d03c9164e33c8a2e8993106c5c1447996ee1d8a0adc73b0ca61d92067c479016b1ba42e2406790e622e448988d9056a282c49589fd1246247442188f500ce017c067815b0b2624a4264861f124e169c05a44c9847a1e3410a84c88b270ad43d886730c4e1b6c2238c0306cd02d605a82b50d12179c1028235159e07d451f82d901fa0bf4181832f0e5e2c0c490415b925624b458487a71615033e2ff8603047a08544934067922622e44fe892311ea35f40338a0b125624640678b71123d033e48c88d91246210c62e87a70f6224a4219859309fe056c37380cf1a5e15245748105181d164e49185930afe1524574872f08c23062373c711123a1c0c2318d170ef5164e49184ad098e134c57489190a0b10cc2bf40cf924612b426384d315d234bc48c40679172244c4398067016a23d2033c8b9122621cc505892b13fa248c033850f123e1c4427f88f51426033c28282ed05921b9c37585c70b9219341c088d90b261dec49387030df2085424784870c73045c18145938e2218e4517877b0f6224b438189290d12121c67c84c71241141645c8913141624ac2df81e711b20ad431c87a70f6224b449485050b26249a282c91d108608543968d7517ae08d2067c9fd1246143c48f85130a0a13fc505892b1226210448a891b019a033c06a82e9145a24a43d88a9b0b5316a46724a138c22180c48c8a13124d2a6e38885c70b9219341c087730e06123a516c7111082245448d860d192a2dec4fa85ab0b8e172432683811536123a182c2c1055e300c04781010609284e10a891d1086187c02f84d314c208f41608a131b15283607e8a468dc3041439784c71459164e2d386890bce081411b823502bb017c31440679172244c47a887300ce02d638b871b0e3a1c644938921125a08540828c4e80cf244c45c89fd124623d4439891d1086019c05a81050e5e29bc534830105b228fc0298a0d1b0102d648988b913fa248c47a88731afa019c505892b016a067c2c0854915d21e9c3a58cd4816b244c45c80671a7202d209dc0cd05d902d61b2891280cf244c45c89fd124623d44398d7d123a210c4208915065e300c1a182c1037e01644968d8112422ba463e85810dc215fc3728743034210b424b879f01ea019c09380cd05da05740f481eb016a164c09d4d81820a049c09680cd099a131c48c8b6b123d35f648e8843095a130425e84b71232247c490805f020a35f2505c8b91226282c69cc2b511b1282e4fe89230a2a0cac5058929152719543b44a0b9172244c4fe892310e614541958a930c4e246426087670e6e1ce449687ab11ea22841a18729033e1e6c2a48a0a952734e428a832b123a210c3b487670c9a1ce449687ab129a1b4c59d8a11152535f66be812d037e300a69cc515065618743b487670c9a1ce461f892c93fb22e448988f510e63604495832b038636346c58bef125a1ce438c891d10862ce449487b506da34e44fe4d8d895a13542688919123e0e1c28c85e09b03244c43981c311ea247442187b31b01362e48e884305820abc601808f020235ec534812900a608ac51f80bd05f935fe3928d7e9a9b14246a64a85856a2a126c4c4ff0ef1361e282854d0afd2c763968b1c9b0b1a6453d4c5d98ba23626c1c32b15f9360664688d89aff1a941a287989afb017c26981050256291c53480e7147d35ee080812c9af304bc0c6812a9aef0a0413e85e69aeb)) (q (ReplayFast.packedGroup 6 0x27b409f8abd1c2e271c4a18b451c3609bc70a89cb03ce2c02717ce2d0443233446782210dcf079c69c4221865e093416d81e50dce08845e48e1e9c5b386c56a88ba9c5705a449c4e1b849a003c408895715aa2d1470d8173118d38a60b488c68a7b386c007881100120044126826d168a2b344ab875f0a7a05ec0778c4902e6240a713c38711f914f662d853c9c37003c1268b4515aa09b44088957037a06d46b0833914121cdc44282750c9a28844634dc7882e05da544cb8f192e0ec45444c61899a31824abc957049a09b416d89450ea20c741918195179f2af445d4957801e0024566824d04da2d145e882751c32234a408c26d10222b544ab426d801e0024566807504da2cda56ac20f179d255e007824d1c4a0b6c126881104de075445d88b70e5a371a408c24d001e00245668ad5166e0c6c03a813f157a38940078009159a2b5459b8075049a0c6c09f8abd14121bc438088111c36255a55ec00f17a20adc55e4e1d84ea09bc32681e70b8d2b561368e1b15aa003c0048acd049a385c4ab8ad5001e09347124e1b8e22386a56ac26d001e2f4415b880f0526387456a4e25968a22ea4abc26f12ae079c7114ab58ea22ad2711c8cd11a6234469c88ce9c4314b42cd4e1f91a223546c888ce9c2f07cc1ad8276902307cc33d881095ab09340078009159a05dc4f6853700290d6e3338e1684db09340078009159a0b6c03a806d002a0cec56a85bb13da1d640ca8aed06b61b9c150826d0c9538760ca808e9c37003c0048acd0ea214e43bd8e198cfa19a400a495784ea19d44ab4e178cf6005270ac8cd11a218044674e138caa172a707c39d01d21232706c775082e1dda705c5230a6a322a566c1450eb62fd45664b9d867a2e72704c3390635354e22984769a1b1c146a942559c1609524f4c6d9081a1b4a12ac8d7057a0d9468688d7057a095441f8901067601b40bb89e9028a19d43318c8a9a1b095470481750262235c47a8def121e0c9c1658d0d057a0d94197830c9c13095446b8def121e0af441f8173120603944384df78c220e1c25f80ce987719843bc4c13837a304a4fcc07304f11a6e3c4828b0f090c861b78369058e2aca12ac2551c1a382212ace0f1c1213fc41f890104aa0c8461d42559c1e09547048e050d3620fc480832711ea235c15e8a050cc609446fb833a84ab382441f890102d2240c70282551c260c9c47a88d7057a198c128827500da27e2709ce090f561a6e60b891084ab38240b489031c0a1eac488873909fe1d9c34d8081107e240419388f511ae1d6419d8255063a198c384864a9c1f382441f89011ac205940dc84ff1c1e30ec19d8e1184aa0c6a707ce091c0a38360b489029c133824705c1b510e1382648787b1116e0b0c1b749ed8eb227b2703c65f0bb1381629b85251915380e124826e9c031d6c0a2831e901b190c4064dff837201a40bd4dfd8cb637ee28887689bf31ce40ad8afd0ece196c2818a329bef01b413a475d95ba278c1fa875c9beb19ec2ef4bcf85b616e40f78bce9be719d43318cce9be305140bc4cfb8e2633ec2eb4dd38e22148c3b94db780b2049a4f7c08113dd31460068c5098a7003c6294b058e5e2c1265dc7570ea61d544b44a3b884e10ac2fb46c186e21b0231ec41d0c790e0e51d838293df011c4f74a35997628d267ac7b519e936c61b88db099031084640468788461a1a637c41d18dd31162108c4498e710846394d018e1e374a585c00d1615311e1ba8d00966f0b6c6234a659b3a299259acb3716692c162668b04941718645054d3186522eba5c8c60117212d8e3878d308a0f1cf42834ae18e1e2b824b2c2dd12c9252e003894a944b199c51244a9856e12a2589c71316250bce37f82f28c0b18145b14d7d8c4a35f26cbc6251b2d354e3d58d529b371ca46cd4d5d8e4e35725bac72f16e92e062d88b80953f1c3c54f44e98e8613a2661c4b31985202601f8808971711a45c54a138e5e284a6b7c72f1b6d359630d8d64999319ac6b74c8f8e1e323a663c669199132f63328cc6947b32f451e4def8f6231d2631c5b718c531ae4718c6a92d324744b440fb81be03ea2f7c0450bdd1bae3ac86ea92b710544ad489b808e226a1dfc047077d0ef602383bc944b07cc5124ded83ba087a6f5c2490639320e2d386051905319637786fb18c937a66bc811080cb02940324de784a20c8a6f2c39b0919378e33487749bc310cc30483c49bbf0ecc4bf46b7871207ac2e4463d8d6e18f26eec409089d27be35483bd088a16842cc81bb13dd349e2d386050b8d126630483b31a4e12626edc6fb0dde17626ecc2150e5a344a6ebc2c10d69375633c82789b9f0cdc16a82fe895307d42544ba38e5e28e2526c61f0e5a08541dc8a4d0bf20b041578dce879f12ac1e784a4949b085430f8ba314992cde3128b3697471c2437d82150c3e2e8a6dfc22506c92c4e1cd86251625346e6df8d1b1805374e1d385df15c216cc29185350015344e30c8d129ba30cbc64442f38e160bcc2554dcf8e12372a6e6ca6104220abc6e68025046d0eee02383ba9b9b02040318a609b97300c2c4808e9b93029c031823a9b8f0cdc17f4dc585aa08441a482fe9b87009c11f4cc5998a0bfa6e0c53b0ef1013e160804f047d36fe1b38369055e35826dec6090d12210a63cc60518f136ee1d6848e9b730e042ee4db788d2) (ReplayFast.packedGroup 6 0x47c041899b04c60a9435d86bd0c9a10cc3ba87b31315098e462823500a621fa0dbc8c50b4e238c15a81f51c3a008411a4111918a109c215821505fe1c242fe4083836e04444c1811f126e2314041873f064e21fc3b38b390eca03940da84ff131e193447182b503ee31341388175065e0904098830e8107020c4cf842b0852098a0dbc1b71316020c4cf84290856228c6988263923a289c48041b78222260c041899f126e1eb443f816f89a2099a088c083133e24dc30281b70106267c49b808b0df21ca4393898708aa12cc131891d02de0cf43d6898b1726033443f811101ae228a088c1b51a12044409441b788da020c4cf8937036e098c48e83f102de1c9c3d684d88c0b098c1f843e9918a109c21583e884c72a644518ba10106267c49b8425085213fc286898b0f5a098a0dbc083133e047c49b81b7131e195430289930e4a0fc439f8a210ec6262c27f87ad166d181608f81b7131e12b432a8d390c0a25bc26a898b0a1a1da417584788a8f2314566871b0e3a264c4c38901020a12420dbc1b7131614342368083133e24dc4628ba107e21bec3778727130e135c70a8c1d0c4a36e20dbc083133e24dc3d68169166d020e08f89370ebe1ac4462842508521dfc2a387b7010621fc0e181b7130605a42cd84cb09aa261c4b78df31602264a0dbc937023e1ac43bf875f0a8e1edc43f81c30aea109421484d11c4206dc0b688a287d316c430c85f28107047c358877f0ebe151c3db8937118a214c1f9842508520fa44c7867f0caa2bf4539832b064e13fc47188a3123a0ad40de859b02e6260c26184cf130e25bc6f9899315aa2af4039808301c22f325f3c2b502e5287e1958b388a8f151c08f893702d2287c4c38d8f131621fc59bc4250852070c2cf4a1f8a8e24dc480887f0e5e287c08284cb155e262c3e3891c8a8f260c4808dfb130e2cdc4c78739023e24dc21384290e5e2f9c2a38a1d131613144b784331c2e264c3448a8f0d7a0cbc1528366966f047c39c8937166e23126fdc739023e24dc4628dfb1326385c4c78b3796720cac47188a3056a344459b88709c2f2314580c6191601385646281f711c537ee6f9896f023e1a2439c8425085233e44c584cf0b3213fc2968bdd0656228a6f9c11f0d12181c38c873909720ecc24c85eb151e03d4102832f05fa24022a3c11f084e10ac2ff86070a8e264a51dc8c5042a28ea32cc6591bf532ee32c876892d3196428d876887e30fcc1f883e912d210a42158cbb067a1e82248c427085210ac2484dc7886e35260d1858297470bfc5d182fc99a706d41b24c5d8a9e2bda50fc4270852287a4f6c42908561d2c39487a0932f1b9464b42df81ea126a08fc99705be047c212842b13da1b52621c0fd0605310637185e698731cbc5ad46c78d8e21fa5f3c4270852130c5e74bcb8a1a0e1c2f049ed918a0ae447142df823e265c212842b126e2314311861d0c4e0b0c4c789930dae1c6c2d387ab0f6a1ec44cf898b1886266c213890110fe0b7c5ee850d13061b845e542df8e72109c21482df13da1bb44c384530e5e041425549f983ea27e24afc1f5005209e2041c8530116020c403895f03de09c25e8c6ef0ee92f2e4c389ed8e7231f41978bcb13da0d925e5c54f18fa35242c046c7884e10a42568a1f1871099e0e18c40823f265c46288e307e2331c6f9811f1202099c4c9866f131e0ae43268bcb0d8e2bfc0f3823697970ae45e54b3787e20fcc1f48327166e25a208fc99711c60fc46638df3118a0ae4326811f12022f2e5e5893710fe1d8c4f6836e97971cdc39c8bcb133d2f3e3978a1c959b1c6c566411f932e238c337898f07e2331c6f988c50572047c32683f307d22f3c4cf8afd064e0cac4b489371036240410a833713260d9418d85a70c06058c70e4bcf8f5624da566cacd13252f2e3948c5c823f0fc41f98c71023d099e30e8a3a823f047c4714263837a167a08fc997023e266c32683f107e60fa4126826304ce2f2c5f389370f561ed44cf898b0e7228844c18afd0ec60cac27f881b157a27b443f4bcb932e2f2c08f416f885210ac0b74bcb8d8e098c4808b379aea24da580c8c514762b3610a8900957b05dc0bd814301d2201a248c72b092127b61f883f307d2070c0da898b0a2a206a08fc08d07e6097c12d800903ae07741318937023e264c51d861d1189047e33788c5131e19341f8808307d208d411b86270d8e25bc1d6806306de34440e1811f024a150c2448605130518f635d863d0d71255e3d981bd0a66167a373c7a70f390ab60f881ef0d0109b62998776844338b4007824d04da08845e58abd1c4a003c126826d0dce08845e582ad12ae0cbc50486f905b6334c13742ad855a19d413a495784da09341108bcb157a2f244ab800f00122b3470b875f1c46079c4f6826e84431b9c4ab800f00122b34126826d1c2e08845a2827504de19d40f3890d1c2a2422110c6e712ae003c0048acd049a09b470b8b010442203c45b81ef157a09dc09f8dc6844309345e8827504de19d40ed822111a12c06126826d063604fc5e749ed855a387a373c24d001e0024566801513da04fc13686e704ea0ab455e85bb166e255c70b8e2f11a11b9e136824d001e0024566801513da04fc55e89571c2e2c0446688bb168a386c13786e7119d385669c890a9603003c0048acd002a198c326826d049a)))) (q (q (q (ReplayFast.packedGroup 6 0x298c38b8e4f020a395c45d821514260c0c16b88bf000a25bc25488da9a03041426386e11a4a0dea59ac6f70e12085459a8d009caf391c72781051ca222ea727c71d1275391e531886d197321d43d38343176a21ba5f9c5351c652f7e0718816918b041426386e100462a6a29ec343064e0cac439886b10de1d5c16a8bdf040614f45f18e4715722fcc719813f10f22314513899302e632e444040af8e1e02ba71cc0310bb9202e1a18b07101538ce00580151c7138667198902986702a436a43cd8f460f32057c66b015d2c463898b1094c71c7438c87171866223c43489b9020a386446a82151ca2284c181880f05ae20a4029823503ea23ca10dce430436298a70cc719111e1c744dc8c33020a21a438b8e4f11aa08547268e5114260c0c4c182d700b236dc70c88289cab0c9c3f94e538f66279270ec2151c3a344c54d83029ca3085417e4b11874e2c42727c719128d393610a83048ad715ac0474e4b858e1b6a724c215060a08f2723c7571a1139161d381fb028d390e0df81ad011d390648488fd10a6240a71fc105155d38f602d812e893b1e5c24e85f29c771d542b28796815f16c430a8cc916a21b443698a97015e1132550c70f03ee2a82565c4c7159538e600988789c6f04a4097810300b2023a71ac00b002600544164e338dba1fca5f8c7050e060c043c984a4977727cc4f34b0b8d4a17d24f7c1050996158425183bd094a118438189ef1616110c0e085a0920324045f847e783661f9a5adc0af0da50f365dd866b19920eec1e68b5a9c6319e42ef4e2f843217e2716cd9d12de2532551c20d1545072604081c89c4b302c6294e238a921e72429c4bb10a5388671084af097625ca710c9a1096a25c2026c04d025d387e02d808e9c3b014c10a82fd060635846a1880f024d2cd630c8b349c37014c011812b101e386601782349c2f037445f4e1586562252702c2151426293430c84911416373405386f71549315e10a834318ae1e6a44dc74b0f4a1e5a3e2c69d0c3a1f122fac5fd113617d26aec61307891f163e28d5c9bf72514193891290171e9c3a5880a9be726dc19389209b97244c19288988327064c0228dce9b932ed44764db98cca177a6bec71b0e3a26ca56ac83f064e2b5447a88d701d20ad40fa807304de09441248e05144e05ea56ac32711ea235c3ab833d15aa342446e4d618e1208542fc8d8b1535346e29a8c8c9a03085454d8d12997f08440474a9b85b22a6a65cc0e90a6e37fa64cc00b0026005444e4c8d8026002c00a893084ab09544864c858e3a307c62489b498a70e9c1d083fb18a3004c00a837898931eac34e8a7a983b004c00a800b109128c63d38a30980716d43864bf7874219ec2ed43a38a6e0e8a5e6c69d1ab92aee16a8aba976f1c3c335877496b71a7430d86d0968b0e742444b37802a204a58ec3a1091d2c5e338843b0da12c2e4b7879b0f3215ac350808e960f010c02282fc960307dc4764aed8b6207dc2ee4acd840a2af619782fc93df011c2b08ad30f2e27bc4b74a018a6a253a1f9c1f70b622802110c46107e5020e04182208a7b020c29e4a4d8106293252fc08314bd2ace0418e1886b7020c1ad432181060c82408c08310211e36041878c9557020c680430581060c120c9c08303252a9e0418b0a954b020c6e54a658106346a51dc083176d289e0418d60942b020c58e49f381062c5a4f6c083193127960418c8c8017020c00540138106004a4cfc083154d266e0418c509327020c4f9498f8106314a4c5c083168900560418014930f020c62449838106300a407c083101d25be0418bf692af020c559494d81062aaa49bc08314c924760418b069203020c50a48e381062a92462c08315d90cee041833a9147020c4a6408f8106023a43fc5b10cde2b92429c6df0a1a2792403c17102f613c40a846e78caa171a1d1c0e907461222363ca2f113118165058b40892318642484547890e00c424544f58c9e28ca248c5b114162cd46e4442b8b62323c6424429815202bc11e442789ea1c32212c32716710ffe1b0830087e713144ec426787f2148c13343f1997223c433789d087d30e6c244430f8b020ffc2c14267935622c429b8525199d098e29c85230a6a206a12fc0f502df0b5418140838106151c43f4083810624da08fc3b31bc1044639782d516b502363a2830c81070444041899f06862402045c437197d020e088832f118a047c046808b0efe020c4c3816f123a0d746438993042a1244082887e82df097c0884083823e044419788c504c6240419b891d190e264c3968a3b07d2187c4c7896f0106266c214842512ae228c3d98d6d10fe05bc4c1426382220cbc4c58c89123a097e19b8900822321fc12f899f0222020c4cd88c512021cbc39689871326098c54288e284c7047c344860713161b1c2a78cf90dc61b942f38497040a03d417e425f8106266c214842b0dcd06de0da8c4c82232404041899b023e27b44cf81111326181c34481b70e0a1cdc17f8c97040a097c2f541b7823e020c4cd89ed133e04444c986890c0e06dc10285e70bd61b8c64b825f90fe04444c98083133627b44cf825f130e153c1d9898b12de1ecc26a826684bf109c214810505e60c020dbc11f0106266c4f6899f118a04444c986890c0e2d5c213808d07e610946e782ff04be1bdc16c8807036e263c6be81f912de) (ReplayFast.packedGroup 6 0x1140428087160e05bc1ac4d9d81fa03740954acd8c160ecc5664d7f9b7a204a6bec5b30c952b3616f8acc9ae703946854d5b888e0f7a51dc105147534ae07e8a409403148c500446b89f211aa642c72f020a28ec68c812b1a560ef20f0c7510e220b54397810508c205bc6ce8add03c23212699c39b0c420f5a695c055153534663978105025604a40528936945b1b1c5164d0b8e2214e462f877a997f28bc5164c858ea21c443864c7b813a160a62bc7131bc930fe3858a9b16e9307e2d38bfd8c0617a2471c70f0bb91bae37588e283db07b44a34bd583de08d415482b7011d2f4e06e88488393063c0e48358955b36f400b4a5d800a014c61182a903ea2066108823483db07b449e438381c6037449841ed91762ab42568847070615242a7893b0e5e041426384cd14fe24e41de84ab1ade1c2c229837d03da2ff21c1caad128212b41c180f5020a24ec52e893909a620644994a5d998624ea1c1caad128212b452e8899070624ec5e9893909a624cc30583b3159b125437286e90f122b342f44bd3927612b45454ac583ce0bb21c1c4c7070624e252ec847155a250445d84ad14ba24e426384d317a624ec49989130c160ecc644832f05fa08146ad4a5d955a250445d846d070624ec26b805f0fce0cbc53482fd0422211c61188bf01ba307a3f3c05f108e32243c58b03178a244c3418943128a2aa43138c23158a27cc04787e714ba111c33586d487072ab44a08845126a22ec256872f099a29fc4998bd5065e044458382fd0602244c10882d90e8a324419888bf0f0a1a3c61188990a1e035c21a83829847014c0718c1f979a049c0d3808e97ab2ab426683bd0e5e22ec25687890dba1d144898bd517fb22642878c2297ab1cbc16a8d9d155204441a5808f14fe2f340f68e1697a703945e68aa917a60d2c0474bd3979a2b145dd43c787660f1a4b1c37d12c52f3602c81b3024d07b607181ec97772c1c65f82fc8dbb114c372858d8b1a12aa0f6c1050e5e367418083030dba07b4106829d024e014c02c837d1b5a023a5b3c0cd1aa612aa599c2d5063a0bfc595c2971bd92c9e07a8af692ab0dcc1ba89550a9e125258fc50f1849227e1d9889e86930d2417e829706392c660208e1e960b19e46684807900e06540b84ad58a9e330a556c4ad1176251c49e8aad11322b5412f4a8b8a1e2ff212fc93b0a9e08543968a8b0dca1d1424b825f12252b5610a872d020a131c2668303127224cc59a8ad38a1e035c5b5893e955b24f44a388bb15a624ec55689130e8a2a2a556c93d128e22ec569893b0a9e085439682d502de367417f8daf01ea04741978bbb0f7a2ab42698cc312712b4e10a81051426394444d88bf000a038c0298127101e08d40fa88da956b24cc1dd86111a2624fa556c93b127a135c55a8b3f12892a2e2a782150e5a31f43c2832f0d060bfc38485f4886b068c21a4a638a9e34aa4f7c41f18f51fce20887f2920315bc255489b8e5a2cca429c38717aa2daa3f9ccc90cd60eac0198b808f8b1d443ba45418d3615043c246dd82361b7238bc0dd01c6227236ec1b3126d07b62348109019607b46b7453d8b7238ba24ec7170e3612746be8b671112242c08286dd137a158426584a3008e0ef43e289ef0f5a14f23e2c561020a132c25287030946011c3d2889b15a60a84480896e8dbb12746be871b121622240828b670dba1c5c29e83431c7e0c0458389270dee1c1438582d905ae34044d387f314de1f1463147f38e36127448588891afa041429e871716ce0d0c18086f70e160b6416b8d01134e1c1471f892705fa1b7410f8d0b0f8b1e9c72a89cc8f53041426386e1077a017c523812b01ce2a6c55688488a7b1c6c4a0849d8e2e298c24e853d183e21c445b883f0ac2132c58f87a90fe61eb40e18bd30b42102c68c844e8f53132c2b0869d0c3a1ea45e687c513d61e74381829d164e023a3f9c8f70a7b127453187170a7a085464285610fe604142658d728fe71c5c531849d0a7a32142b088750f5a315a29ec49d14c61c7438b886d119204142b084cb0946293c385870315160d0c45d449d94c61c5c29e8c1f10e222dc41f8b1f0fe6214c56a890d0f561a74161861d187e27a46d386d91c76322c1b6844d01521d4c2db8663068a08fc52e849d005e38da56ac53d0e2e298c60f8871116e2c7c42989090fe6241c6bf890f0dba390432a876515aa3852429ca630a7a21c445b8d7f121e1fcc41f86190b622cac7218b05120e214c70c4b05864e2c1419e88f4960b313446b48538a7a298c60f8871116e1fcc41f86190b622cac7218d7f121e1b74263846116221c4c71b80e501be225446e832b14362c623f9c8f70a7b32146bf8a630e321b7438b87f3042a214c1a182fd160e0bfc0828e050e0a22344438c490a7a2ce444548538fe608546428d7f0e2e21d40828a1306061bdc38582d7166a2c14680893d128a24fc499885312711fce6428d7f14c61b7438b886d11a6232c08288bb068638fc1808d3311721bdc38582d9064e34043f988c69c8f0f1c57a804a990b35fc531871d0dba1c5c4db88c9042a393c1a18dcf05fe37cc3828b35190a2ce44d84d7f9c8e1c5c5318c1f10e222dc41f874b11ee1e9c6bf8e4318c60d1c52f836e98c72cec2b5c56b0f352c7e26683b900be187c3ed8c6307be10246458565163d391e531880b1c8e)) (q (ReplayFast.packedGroup 6 0x3c40b4c71998e31c433088ee9a6f34dc2e34ebd871a27c275dc44716bd3ae640780a504790f3e25583cf07793ad675a87729cc3142c7304cbd997a31b433089c69d6f01741ed4e59869a0bfa54bca970cee35aa323ce591d0d0a6e323829b0d513ad627f8b309d0f0fec0098e868a6322c429889c09d671ca45ab4cbb8a2e32ea758cca30e722662757c5a90b913a963ac8ea49bcf1d646f346eb82f205d403a806d0dd500b620a802c9a3f347c2ec4ead81ba05ea755c08310913aa6006800510f1346e47680831a362122753c4830eed3a9632183229d231c0c3a6874f1d213a8e3a68c7a9d4319b42eb4e9f8eb6314a74ec6310b5b16b42f24e9b840a339274cce99091500fe074817a807300fc01c83c89d33121c2a380e106f11386270845b092938ee1028a549c0f16cc7034cfd873618945418e3b19f93a5e3a8877a9d2b189c4f98ab0968b039c5a24b81874e039c244453d8b6218545c085d70a7a3a4e01983789d23314c243404d81ce0132747c0e101d221e2559cab30ef5367e02f80531b3d3a36013812e807b00fc01e85e89d17196c2e24e89936e0414446495d86e20ddc4ae860d0b9119260a1884883c719240f185bc88d703242354e878016005456e40b58716195c05a4e858c323a125a1c2150e5a1c043828b430be9214e25d88529c931cb47244e1d8e5a3872531c4af14c538b63948e2c8fb7187c3ed47e783e61f9a71fc72f1c7d28c63a58a308b271c3c2c94da9881610343bc4c639c3236a2551c4d315451b7e3938c628dbb1b7c36e41ed8e3e07b2696c71f1a5916a61bb85a89c37001470d4d0188c2340270ec6191c392f2e25d8bca89331c8c24c4c23800a308a531c72114c52f560078bd486930b541a44e4d8e5a39326b0c6ff1ac12fc63948bf08fb713343ed47a98e5e1ea2190c7ab0641041e16c810689631c8c25849ef807e27ba690c4d31a41356e02e8d5a94ab1c8c52a4d5f898a357a59ac6ff16690fce30a83f294631c445184aed8c322bb243fc61510fd36de0df8db69c8315d47204c7b8a5631ea6dcc70f1b712aee3948aba8a7b1cb429e43f18b7e0fc2133c46d04cd2e9620a8ba49d0b16c45504e8380b208d2740c0f517c939fe3978b428fdf19cc3e240f98fde03e273ec67718d52cde009800b166d39ee33e8c8a9cf3050c0ba85210a62346e68d8759002539de36c86db0cc21aba09ec62713e61ad41088236820f041c09e80ca8d6b189c4f986b5011d11ee0a680ca816b02d423d4e7580b204ba739c7390f0d39c654788ee896311542588d589cdf2b3430583b30f0617aa59ec29716792dce68383f90eb22dca5c3c72d170d00b601683aa98b719bc36d46538ca61d8a625cc5b0832312c14d89fe9cdb19c43bc4287850e179a735c67d129d39a634186d496c719e45b14e67839221d2732c7510eed0e3e401838e8fe733343f98cc89cc719a412882709cc30e2c23e4e5f8a1610c42c24e5d828a38ca72dc5b30bb1396629d8e578cfa1dea727c7430a9a1e22720cc3111013176381875b0eb2317271dc0e7148534b63448d2c9b7316cc6dc4d238e22118c6914e2f921a24146de88fc9c3f12f4308885299d7034c6754e19884610843c54e0583f2381270bc1f503de237270ac1f71bb507260e488f69c070aa47014e0583e2237251dc0df147520462a784b50a090e8e408870b0e06118c232837d063a0e8c128800a9b3b0c746ce83229bcb148c62945db873e176a0f6c68903d936a63438d290f0d319e0698c669b3b06540a54d938cc2156268dc2dd0286379c0094c85876217a263dc5231a353176629848e974b00b41d64b2781c6385a582c09918f52a2e2348da9019528b66cf80330919265e64189c8839307244a347e78e1e2c120f6c5e70dc6325a0e4c1c9127907864cb8496839322ec0f681c9108e07844a287e7145a22623f3c9410e72211c45d81ed15160efc49d854f096e1f9c56680f501fa04044998b2712722a8c5d24b27896e3172545c72f1bc9097e52380e706f5072645d81ed108e07240f0ce05127612dc12f41c9908e22ec0f6894103920efc49d854f096e2b3449981e111322a2c37786fd163e24e46908c8500be211c0968a47117e29a4197818f16062a8c4a14a8b8a9e12dc5668933108e2a2c49c8b27190b03d407e8101092e2a8c3728ba5992e250a593c05f14fe04ac5238a3b81ce22fa0f0c54f096e2b3449981e10dde1bf45d28939164e1f9e2a784b7159a24cc02f812d0366069c5dd832f0fcd078602f81e101ea330c24b893908a61c445d241e19b3a29fc09580e3117d07264a081ed0e5e04146428a3b1bca0ef444c805f025a067c0e486f50e22129449c8549097a364a0e4c72f020a07b402f812d0392081451d83b103c2307e60f893e952b0854396861914162a52702c2150e5a041451d8a131ca229fc70d837a9bcb321406e8de49547017c31389f3161e2a8a6f6c05f1b5b0e6c31283dc974b03945d24d5b8c4e356a551cab114e907260b781c905f90f7e02f862515460f7c1ee839f14ea2ffc07e812d015a24da0f0c05f020a04b46d68e050392203c6f68d97148e0782702c05f020a04b418082fd0e1630fc10884a513b6365a6f6c62500be041409682d50ea2044449b880f015a365c11f83e101e2174405f870c9bcb04146428a3b14fe038c1bd4dad8086) (ReplayFast.packedGroup 6 0x267c77e49eb89a633f24cfc9cf0ed622863d38a7a82af10cc19287450a9e204418881570b05057606682ed03ce23b415a8acf02ba08da2a5c54b11d9192616d833715de080a31bc2db093a08346f581c9066e29a4080811314be0d922a5c54b0c9218dc42489eb01d5192607388888c6f037c444456b8e223a5a2a5c0e901c23aaa2a0c08302ea00fc32441838dee0cec4cf8a0e80f701ec46741258e4e255c2b5407b921601ec44440fb888e020431386d916fa3aea03dc94101f60d0c4e78337124e1d1409288ad064a0b2c431898301220cbc358849d132221841858285030601ec3c340fb9282218c18789cf01f6218c4a082c300be189c5308e4306c90c3e16187ab11421ca459d8e431a1a38b207dc0fb12f218442608125115a250416186b1093a26444b0886116e2269c3d489b317a6249c1878739139a1ec46ba430f8a9e10d463e8cf90d360cd40d081850b06152c187849b0a820f0c31b4bd3928234c44e687b11b9104964a082c3036a266c4508927139e1d140928627077a334c24e832f067e31f43c489b30a921cbc0828d6f14fe346a092c9410586218c0928a61156208f4684898305ea36dc6118bd29a1325041618cd2824b2504161886300b2260c66940fb9282218c4e288cf0586188c4858de101f622240da8c1100be014c02c884905b203f406e8129024a260c4a64c119bc208fc0fc8c111091266e19b8cd281f725044e28d09119e188c48582c31bc23be44e688631dfe249c19b888901f608fc53081f91c862124450899b139e33844d340fb85aa014c02c88491c5a03f44e78bbb19c203ec4d34eff915a25044e28ef91dfb34c44e64ef990c6242c46788890586188c56d8de1109236560298d949bc308346f04adb8f620b0c33586230da61c3c07e8a6f1c8622841b686af15b6260c1f78db71d76037c68f4d09928234244e6866b0f621c3c77c87c5115a0c944934d099282218c1958327115a23b449380831dfa2b5e036807300ea0cec4248ad71a113bf643189410cde0af477d808304f207ec424814302e203840b989a69df7289c704824902c609d277cc66b0f621c3c6e08eed0ee93bde23084c709150c4616583108d9f1eac15e86ce94471c445114ef58caa11e2779c7a315213bc639e85030ec53bbe0a48c1c8d9f0dac51386a10da61b5c3ce8549085a1b3c61085829ddb1d3c3a68c1c9dd71cfc39c8927067a273a67fc51919fd3ba615a88ec9d0706842c04e79932623b2701c36f06d20d0452f4dc38a322cc25c2c4ff1709369e53f88489a37308c4244cf585ae08347418e2c99a303f416c8bcd1c59323e0a28d1a96ab27341958327128223b44568927037a14b4041803f1092038473c403f80e600fa580c7b30ef12bbe1068ba2942338240bb4319919e218c1958327128223b4456892701062b5c03a831903ea284442489a701c2050c29b8178863301d415a8b551c0609bc20b8a27063205da56bc75b0eb23072508c32b115a23b419389270eb61d6460e80751282218c50881b5111128460b4817302ee0c644c549eb919e263c48548a3991e0e9c455800a8cbf146462c435b86b6334217dcca511d9049637786fb10c60b0c4518b010e5e049426b81c319ea1ed432f836d067e260c35789ea824b0b0c37d886316520bec02c812513060d9217dc863156208f4530884905f6390c56b48a38586228c3d58a1116760db404781c3024a2bbc6d34b0185861bbc37d8731098e2c046328dc30bb9183e32a860f0b893b9e30d86970da531763898c5c964f37ec46d8083164e020c0bd817500e6050c45f4ee580be187c11d4b598b622d6212fc05f098e1cbc08286e114fe097c0954b21893a119c2508b210aca07222edc6250bb52e3627b8b8c9dc7127416587450dd9013e0fc804e9d1718746b08b86894f11a407f84a69b630dbc1b381bf06752c260118b0897eb1bb435b845d08b6311c6d88e8a8dd705140bc86eb00e62fd21c7c01f071d2e9e3778ba69dc31c2c7434c51873a0e546284edf99fa18946f68b2903e20dea0fec1fd03aa17d276ec5a70c021712735ce6b11b50fee1fd80150016004c1bc837d090d078639081e0977b1c2c2298bbd06053b6e33d8667129d369634e8da493f319344fc4e6b8cd239aa74fc7591d3d194e39d86529d3b111c36c4e59810621ba24dc54f09352ec61d38bb0950f2e8c5434deb8e523962203c7650ece101c74e865c933f1bc437b83391bd5258e041807500da01cc19d896312ca38044cf418386660c340c187889db30f6c21686bc9daf1c3c25684bf1d2222025f9c52317e51a163b4851116f516b634285ac9c13289c1248e089dab14e43bc4ed3805e22ec7698874850b0cc418582850f0d3b4e06f8ed1917e07bc46d4d2983ee236a3c5c7850f1609fc6944c5b841a2f52183c62318b50b7e39487990e0a0b7c1834853870e12ec3088b6d01a6036466388529bd337a40954b0b84262c2a767c18d021d17462e8870c9d9b070472181c89d971c741d9860b0bd13b2620185c49d8f19b436d4df18a4a37c272dc6671cb53b1638287a089c70b642714ec383ee36e2760c62703ee0e6c61b4ea198a63a8275fc229142537860f8823692931494660437386e60dc44a48de112c13abe5bd873d1a9535c60f58d70998f142c28084731d5d283e507808e93e727cc15c800d000a))) (q (q (ReplayFast.packedGroup 6 0x275c4e2808d0262142c05a41318126271403d89d701de22b44e58125139a068c046813103d207ac649899112c221840c180cf19d634120c1c0ef115a273424e85750efe399c0f38093138a23b446782b5171207a40f580ed10c60e1c2e185c112f2060c3348c1d0dd6249c7718455111209ac4d9418381de22b424e85750efe399c5c48eed00f6024c4eb89cb1322258443188610ef627ec13881830482249c3a28ca119220b4c412863c84d706d402f84cd025d04c624e807b1396324c2ba877f1cce26444b08b6d193e0e1c40283b50632298c4d9408d80f6272c04989c513ae04944e680ef115a068c24e85750efe399c076899112c2218c43080d301b222240da817502f604c4274808d192a11c46638475071627c42d482cd0b8e1bb4771864d0e6e249c3bd88ed1786060a046c13105d60b8c47688cf00e601d40db8c8f065e023449341258a1a19545a581248347250444489cf01de22b407681b50f4e05ec3bc88ed04d63442092c50d1de903be03d809313ae27144e580ed01de273414189a7097a143c06b894118ce2cc45b88c9308ee02d44d9897908a60e4c4e7877d1112271403d89d701de27343d384cd024a16042a48a4f020a242a092c4cd138a01ec4e5899112c2218c430819f0342068c1db827b1c7a04921dbc7cb0a9628ca1c9c4bd01ae143c24e807b139611dc2298b7112f22cc44d980b519262ddc4c8896110c2222426683930342068c2be86870af61af43c386b904fe13d21c9c5810a92242c3978c188507222424e807b1396024c4eb80ed138a03bc4e687111dee26cc25b899112c2218414184d312f210cc4a0890b05f6273c3a587a7175220ac53d42fb8866361c408854f0a26160c21a81a10d0e1e2c35e4283812603b44e280ef139a1c4462f8d2311da1dec334867d183903be03d89cb0caa14545e0409385f6273404988ad065603bc5d7892681df0bec4e68093115a0cac4a080ef134e1c4c076886318ba0a0c24783a7074225945d687391dd623b44e78b9d14b628241288eee85071c4c383870b08c611944768d9d049a09444248c1d18a607ec6fa409381de269c049839b0e662222049c94105f6273407789a70b7e01ec4e580ed0aea26444b0886310c225e46048433098223b42a0892705962e84193873f0a22140c3288d4b17561f6440187dd0fee007c1e583c5076e024c13d8a2702ea04c418682830621024e41083270ca21f9c35e8695167e0ccc3c180930fad007e1c9801d003e0bb23f3c095054d1506389886312c636d43898541010606d45d888488f8f07dc718457983e229f22bbce43023629ba1c8c4d31bd90bee07680ef134e0bec3898703163a3bb2077c8cf01da11b40778391115910de5f388ec872315d443188891282242c0da81570722017c02c84d7130604a40808a5f19a50e460ab81b510c6049c097810109ae297c3128c1081df03bc476415790c61cbc0828db714fe29bc7218aa7024e014c42440ef919e250406b850f097a01ec4e5886301de17fc31289790866324c5bb847d0b0a067c0d081a317ce2fac4e68593139d03be0fb80d70a1e12f45bb847d0cbe0e0468b89cc81db01ec4e5815711da03bc2ff894113ae302446781f7056a0e4457480ec872301ec07788cf11da275c0fb8157134e25042ff886316c627345f387c7141e249a077c8cf01de273c0ab89a7072222b40768b1f128226cc21b89271c7e242a21bcd31139a202c485439181de273c0ab89a7097a23b40668391136611545c989cd1112250415a87a71a2103be0ab89a7097a2bbc2a789b30af203bc2c2850f115a233c1c8c8891216041406e80e30e5e369a18ccb6d12160e1c4bc88cf111206d460240ef82ae12742ba877f1cce23b403d89cb134e12f45be857901de273472f8aef0a9e26cc0668c93132225844308433086e15dc23e8c6707020c644938ca118de1f2c48588030a9627141c88ca50cf21f9c570801903ee252c424454b9ae2325218cc90b1c7e2222077c9a7097a01ec24e85750efe399c06688630ebe14342d78ba10f6e152c18c892701de080c485457982ae269c25e849d00f6272c0668aef0af211f41c08c670af62df464988ed132225844308889196222b40ae80e301ba249c4248ca11742072c3ea89cd01321f9c63f86bd138a18c42028ebc9963055c4d384bd019a1274577857908fa2ddc0cf8b7d0aea1dfc7338c9311da068c5f5c49d00f6272c4c8896110c2233c626832f0f0e1a3434387f5080a31fa577cb7d02ae12742ba877f1cce269c25e80cd00f6272c64988ed132225844308cb115de067c2be8889119e2fac0d188ac97d712740ae89270e8a1e241978c4c8afb1a1c3c2878b16ee15f435e4aef80f6272c0ab89a7097a12746588b7d0aea1dfc73380cd192626444b088610b02160c286850f086e27344568aef0d0e19343c287370e8a1dec49386ef1216064c4674b7d82ae12744d384bd11da32442a9892716fa22b40ae888897a735c45bd4b7d8a1e3a0a577ccb10d0e1e2c35d4315899a2faa077c0ed141e02ec09f816701de264c017831506d5283e0b08e08933f0dbc1b482bb0675152e193832b124e23b4456815d81ba038c75541578a96249c165807b1396218c44480e501be039c4568849064a2504467890b0f52083416b89b3096e05740f8881504820a6c4f5897902ae) (ReplayFast.packedGroup 6 0x1ea1dfc6a500f50ef6351807a876b1a5c03d43938b7201ea10ac21500f50d66392807a86331cac03d430d8c3a01ea185c61900f50bae30f807a85c7178c31542d38e5a01ea166c61700f50a1630d807a8507178c426421f8bc6087a140c5e30d51088e2f1822284db17f403d42418bee01ea0e9c5f900f5068e2f9807a82d7178c353415d8bc6275a0abc69d00f504d62f186ac8267178c2de40d58b6e01ea049c5b100f5021e2f183be810b178c357407d8bc618a2023c5e3077901164f3807a8087185403d40378bc618b2007c5e30e610036207844e800b20fc043807d0612011c3948085000a0d645834005907e011c396807b00fa1ca443487450086011417e832f151e2194002872f10b231f442e8c13057a20ea002c07d001e00140068835064a0014006800f006e20d2020c6f90dde1ec452c4037907201f441f8043008a0bf419780470e5221a43a282cb061a04d40998af30e5a01ec3978859151e2194020884b10a200dc161823d046a188c31381e710be213c1768a7714aa349c06a838503a218d44f84047907e003c002800d02ba011c4148343160d011e03e874502ba024c41f8157008a003c021830305fa1c24382816b0f620d844328ea9065e1c4402380450082010c093812d09061dec547846f0bfa218a0b5c043008a0bf418187050e221274023804110621b8442c816b024e3a9c096416b865e003c002800d03862afc4984157801e3aa441f8043008a057403e82fd06061c2c38286f701260cbc0b58c550386055a0b5c1570f6609b20abc745093a003c002800d1262055c63e885882af011c021858c812701f44338847012620fc022804305fa0cbc1a18869064e216439f8041001e0014021800d02ae068c0968b3f10ba134442b84550a0e1d9c28b83270596127439f884b10a23b8c185828503a618ec0b541a3801e001400681c30345055e0078ea88127219c0078005001a22fc24e883f008e0114021830305fa1c2c1978343012612aa03ec83f010a01f40438bdb001e00140068157066e22fa0d1cb3f12610576007800d000a22fa0abcb07107d024e48b8868811b02ec5c6407b80f626f44a0815d119e024c4e5888900f626f44a087b5011a055c58d84490586068a046c07b137a22244a081c30126272c3da84ff139a02345ee8ba1139e249c47682bd184d024e04989a702ae01ec4de88891282070c35882810482242c46787a9077e0a0c06f80e710920b4c1b68a69059a04542c780ed156215e41ec862885a708344a0888910c6260c53588ec859b222404989a701ce037c424820d139a055c5348b57022a2e9c11a8ab10af20e040f385ff1c262712141c9cd00f626f44a08281048222240e1890b17de273c39c8093134e233c046815710c604a409780fd00b2014c424898316ae1bbc37e8d470ecd0a06485807f0126269c0ab807b137a22244a081c310c6260c08080230252037c4248a69119d024e04989cc848325044318e78834701ec4de88891282070c431836d1306242a049c8ed00f626f444489410386218c5f388ce811b01ec4de8093139a2d5404689a682bb1ecc0ae88ce811b05a4195832711da22b4046892682bb22244a0807b137a070c774836e82af250403d89bd1112233c26889a710c6070c04984371399024e03d89bd1112242c43189410386394c476408d80f626f4444894103860574049817a80f72224485808d09fe01ec4e588631282233c0ab89cd02d2269c3d483bf136612dc0d1839112f210cc5d08585124e067c4c388ec834701ec4e5808d09fe27144eb86551a6e0b943b441579282055c40589ce82af218c4a088cf02ae25e40c189b3096e01ec4e5808d09fe12744b088610a9e068c07a8cc3134e14e429a8523115a307431784970afe1604372845b03421a6c63741a390c6250446781831366017c04684ff14de390c093812d019a120c59889a68307017c082831514de390a0abc8cf128201ec4e5808d09fe0f0421984c1077a15fc2a48181139e153c4d986e1020a055c3978b67134d0606394874b06861e9c3cd41318ea2261c55c8e4281df390c4c340ed8902121409740b583f6177a04ac33705aa0c72049c08310c62b5a046c0ed01de22b404684b7098222244d98979119e09ac4a0408d80f603bc4568575011a1d7c4a08889119e242c0da88ed056a29c2046c08d134e03bc45689cd0126273c5188940812702344d38711016a01ec04989d701de22b44e280ed0efe04c404a8381115617ec24786fd0e0623b438886470cd2288a098c71101de22b4076807b0aea1934476856b1daa342c51187bd0e0a1c0c37c8eed0e9e123c03a839502f605e41de81b5035205445a78a8b09b5025603d89cb093a26444b0886119d2171446786e311da04c421983cb0d7e1ae404a828118e634bc0bf87f482631dfc2ba849d12f22b1c4d98c7d065e22240db81c8816b02344d3849d00f6272c04989d701de22b44e280ed1322218c43083fd0862195c35f86b9050202d42888403139a3bb44768a230cd230743758d23124e250451889cf19221fd404a8b050796153c4bc84c5136502d604989c500f6272c32b89d708621afc35c828107ca02344d380ef115a03b44c888610afe16140c080990fbe209c34a854f0f0226cc404876308c227343888ac9091e13141c083c512f1023603d89cb0126)) (q (ReplayFast.packedGroup 6 0xb4c16b870c80d724f43a6806b04a20254483406b8cd21d3451188a90e221dec1fc830f11960ad449182cb064a241c442824b189a1e041a08059029a316c0768ec3079a09e411f823500d6085417a8931148e01f21e6c1e703ea0bb449880cd05b234aa125c2b5107206fc125827104ea07d45d9425f84be011c370430f8e221ec43398def1d461dd20ccc30f127902be0ab80af079904360868199031a0daa2f3c33b063d0c3e2f3888511961abc483884f12460b2c68888a9061e268c06b8901137e242c1b6832f0686270c64386ac921720e4537821102322b1411a4901920e0b0c476c80906ce0cfc41c48338c7601643c047e98f020db2189c83303061fa2187c325109e248a09cc343061d000e16580d901ae034c00181390625179e46588850bce241a357c2b511d1179e49e89c1147a32b435689a3093a1abc4d7883308aa22244ba805f0bce228c11e86251376169c77188e90262248a451c35f1056226e08082fc8bcf127435789af111225d434486071382081467285e7137616943128aa111d122263448607076634f424c46af9c7e060c0828923008e1d146438c97065e152461c82f305f91ab649e86ad120e0b5c16c82150bf224c4029823503ea23a2356c93d1346241c24b82d3042a06fc02c83030b7a041418582eb135e135c4dd8975025e0e1c67846a786ca0c7c09f882a8cff085431e46438202023a237c21908de190660382fe8b5333ac06c85a88c6f06d459e883888370da4148818d0156023a12cc869109e06b43f940ef85821e7a05dc011049a020c6ce40699252250c0778069083609644e987510e2219fc2ba8719121a222c46883370406025471f8629017626d400b84b70a9e2b3431b81d710ce25ea05dc0c9017518de388890d1116234419b81310c6e2d5c34086fd17b102ee00880bb0406243205dc017029202ec353441b87f231c44e889d30e72096475286430c820fe420d864d028622bc19587648837005c3578d9c84b30b6c16e801680d3250c12c841b00d119fe38889bf195a14ac732441b8c82106a034c2591286228c034867f01d2226a33fc31b0cfe1ab437b870b0bf62f642788cc08d5b0c7437887030d5901a619d8889115e03a40348dff1be2105c66048a38ea2106e04a890c84b3250c321841b0ea222b448682d5066e080c12c88ed11461a04098888a91db039c44542598c86002400383ed0cfa341c12c8089051e052c467ccd3174522b629a85231981106e32189431136106c20b8948883703a4321867f1bfe17ec19d8e011982106c0bd8821049223ba33fc3a7082619fa44dc8af1113274c4e8864d1b0503be0778928800b0014671487f800a380a0c1c005030504c600281308aef00142bb4869800a267a433c00513d518de0028636861f0014187469d800a1a72432c0051df51b3e00286ce90c700145084861800a3b32375c0050dd5217e0028e0890bb00146284859800a3a4a428c0051dbd213e0028db0909b00145f3484b800a3ae2424c0051d31211e0028cfc907f001474a46b5800a1ad229ec0050a7904f6002813c874700141d143df800a0f7a41dc005154517e600285f8907300147214831800a38da10dc00504351b7e00286de8b7b00142de45b9800a16e22bec0050af920ae0028a5e8ebb00143ae4321800a0c823c6c0050f190c160028304904f00145524825800a2992410c005144d207e0028bfe901f001468a4497800a125a406c00515b9202600289ec900b00144f24149800a05223f9c00513251f9e002896486f300141bc437f800a0dfa1fac00507e91f760028a748fb700144f1437d800a0df23d4c00513150fae00283ea8f1700146074783800a261a0b9c00502e51e0600289828efb00144074733800a25ba398c00512ad1cb6002894c8e57001448e4725800a276a19dc00506751b960028a42811f001404746af810623ba356cbd9198219fc6168a2a8d530a4410e46a797b23302077c943067a24344a1888b000a0b546f5880d1792341c14b80ee804730fc08280228d4b0ecc723425591ee095444a417f8aa605fc2c046a38e5e2dd408284cb12011a7e31384471d6d12661d9860b0d12126407a8abd1a59178e18682d3042a074a16fce2305bd0a6e14d831c81f7178c07d469d8bc62b6a14ac5e30529078e2f181e28537178c14d407b9dce01ea34bcda500f51a56585807a83fb07f403d464796b201ea31ecee500f518ee745807a879f178c1e743738bc60dca31aca9700f518be591807a8c5b178c73b453d8a7a01ea315cb4300f518a65c3807a8c3f376403d461d9d0a01ea30dc7f300f5186655a807a8c2f178c5994615952a01ea302cd5f00f517f644d807a8bf3393403d45f7945201ea2facb3500f502be057807a8be7358403d43f387e601ea2f8ce5100f5086e10d807a879b0f3403d45ed989201ea2e3caed00f517063ed807a8b7b392403d45b99c3a01ea2dbc5f500f516c62f18b2a8b1b181403d442b885601ea2c1c87f00f51246248807a8afb293403d457b9a2601ea2bcca0b00f5152e5a8807a8a8335ac03d45179aca01ea289cd6300f513d6664807a892f285403d448399ae01ea237c81f00f510de57c807a886b178c6004431940e01ea207cb4100f5084e109807a880717c403d420f841e01ea10cc21900f50ee61dc807a87fb1a7c03d43e58bda) (q (ReplayFast.packedGroup 6 0x230c20f88fe88431ec4161884e883f10bc057896d05d624d4480887c883b0c641dc81d2815f230c057801f126a21f420e8999150a238220ec935015e007c43e81c3083a2604461884d11c1107620f864d0d66107220fc935083a184c057801f118610bc66c8421131a107c47044218caa26642958b00883f1c4c0fb8646883b2654461842f10fa23fc49a85f90c1102be461849d0aea1304057877f064210744ca82c31d62386465a87b1065e308220ec4c10842107c20e86130d6619347588ca3078a15fc39b84ff0ef61c3c388898d070e2602057c4c1083e10742118381015e35744ca40af884626742ba88c3078210bc2e38611131a02bc4cc85eb13020e9c36a88e08b8f108c1c084c1083e10741e24423918610bc34e89810846263438985c711c11ace3098cd88847267434e898109821084211841d0c221acc4ca857f0d7213fc326865513321c446598a908d67267446186b311fd1a76260841f083a1a744c686110f711ace49a813910f91a76461842f061617ac34e89988bd713042f5469d8126108c20e84f51ad2265432686130d7117ae2868cdc885f1a744ce842f0b4e263437485a5093a230c43e88ff126a04e43948343132a2d5c3598bfb167638b437b82d9100207e4493896d0bd6007c0e1856310562fba2f5c6070842108c20f84c11ab217ac4c28205020a0bf2359c8c3126a21f434e899d11fe0d0c21786e90dc612743d687a7003e266435989850222097c48d8e5513011ace210841f096e125234ec42f0dc610842118685893a1e12217c49d0d0a2634301842e8d0b127434289950c0e10ba342c49d1186188c43e88ff126a0b0c09c8de1133a3654400869d1d6118de1618bbe8b5b12e46ac442f883e108c2f243cd82b61a121d1c083074621221e3c42f0a2216121c1c2db117d0c8624e8e6685c32f4c32e42b78736134c37242898dde35420e8c5490339072643481a910421fcc19c836682b31eac190401f91962214483893d003e22a4474849d03a207240ac81b513360d9440387811262083453541c981fa03745e68cd1011e2eec19f81c883a3056400f88a911d2127404481a70202308c0e889310706334453c81c883a304040f78a6919ea0d040e4415991d20ad449e406b856e0aa4047401f920e2214474806b0ebe24f415a8159137607dc189801f03a208d411b80590c461e043db836c83a301ac00f89c3120e2214474893d056a05644dd81f706261e0c24e8153042a21344d1886704be0f344df866f1299007e4428907127a23a415a8159137607dc189849d00d60a244c4895902720b844df81d112461cfc165884d1346219c38989750c261d9c28d85090eca19443268b7b0c8e200c12f801f135e0f1c1d98049078a08d43598d3c862720e41088b5d14dd07461a1831282b32214035890711d20ad40ac89bf03a2270c1a182e116721cfc491831385aa2aec3c1895b0b590b86195806a83a326fc035875f0efe36343db83291aea248a0acc31312ea241c442896511d20ad424e806b1312256442d813913861ce45ca89a306561d9c57e8d4d02b613fc28d8b7b0c12169c12f82e10d6e26bc1c085c3059e3b2c1768bf5019a05640e88489062215dc3c189228c1320cc02242e1910a1274483896500d626241898975172a268c195815b0e72216c2d38a7704be0b840f48bf5135d0c4e47482b5120e2214035805f062626fc3138957156229840fa88391262001450689a28627241c442805f11d201ac32a83131346283419583f71b1a248c4e1833705aa2aec3c185ad8c6e37aa189c8ed00d50a2625683131346221449e89070512097c4ef808700be16b40d68d7a8b5b017c50688e918b620ec49880e7073a2d143988ad107b10a2625682891216277a144c21505a604145098a7f05fa386c49840f98b4e18242d68c790bca2dec14480f8862711b4618893d0626241a4b2c5ff0c061844480897492c7193457e4961985605ea403c00701c601cc40346d58cde188c0fb8c370572055c1f986d50e26355a1e3c9750c1626bc4ef83c692b703f455d49578c4e2ba24a6c2b90e2608243118e0700b230dc11b895b12972d4c139494985b2310a4a0c2d31b9d249e3128b4c8e6306fc73a432186420d9c0df8730923b2dcc04a4917837e125a485c2eb1203017c2de4847842a0b0c59687810c750e461cd871300be211c1c881f103f2021c3ee846101be1232431c0930e191ea63d487f304c204fc43148ed865614643b4485182022c223c6c8ed035a1caa357c70904d91ab61dc84a6815f1d2c3d180ae8c7b0c34120406b80d623a223dc7511aea0cdc1018369055e1e321eac74d01aa0ed432543cd935e25d44ef8888875b1994589430f861a1ec41618661076a1b4a125c7810e5906de2698850833320e409641238f622ee2035c93d13820664388830f11960ad40358c7b110a092c38087050e061d3c3a88c8d0cfa06dc247848712be037c09184d307d62b3c55881ef041e177c03e41b7856a105413a827913fe07bc42c80890532286406f8365036e046c23d424b927a232c0358c7b0e221dec652867d191a118c12581f503de24c450c80df09a636ea125c8cb120e118c388877b0cfa193465282b5061e26fc1d688ab090e037c073824b12610eb64dd83811dba085431e823500a60eb2125c20d046a08dc1ea807d0726) (ReplayFast.packedGroup 6 0x19a473d406f9dee28646f4403780de00dc69488ba879b107c1e64833883e3aba170c41f05c103e620f80f88b53107c2d442fb883e0bea1dbc41f076d208e20f8c9c880f107c20347f5883e331a3efc41f13e10cd620f83348fab107c3ea47d9883e1fd23ebc41f1bf11f2e20f8db28f93107c62347c3883e32ba3dfc41f18fd1e3620f8a328d83107c360465d883e19723b7c41f193d0f9e20f83e68edb107c3e1476b883e1f22364c41f0fb1191e20f8baa8bdf107c3ef44c9883e1b22215c41f0fad105620f8b7a8813107c3e543cf98720d0435140e183aa087a037c06f01c10e5e30f821514260eea156c2150bed038641180370ed61d3c3a687370df21c14380870f0026005464d88590bae0c2c311822919822a3c19782ff1c0901be037803703ee03844728823055a1dac01b81f903e20fac0fb87370df21c0c38287010856033406b83cf1ad2105420883970812235c41d8dcd10d620840bd43cf83ee0c2c3128623099223bc64b85491c5e21c407f83ce885700dc41181f903e20fac0fb876b0e6e1be4382870111ae10ac19084c91ad21054204883b10dd1326185822906060bfc07e832f151e222a215c03703f207c41f588230e021c3c3bc8da909fe104420c8b310bae20ec75f888280df208c070803703ce1d4445c88c7059601bc6e0889101ae2b02037c03703ce0384463875111720b2c436874f0df21c143b6842b05da01bc45b442b864a224445a81b503e607ec03a8ead07d501be06680d7112206d40bd817500de2d3c1d2c78106010ab626787be84c707143c040378e9e1d34380870f006e004c00a800b06f21e342ef403784c603843a787510df21c14380870f0cee13242ef840908220e9401b80cd055a10ac51b883310d510ae066883b10a6231c0df80d702f62242156c0cd10e22da43b74037855a10ac131870f0e02132433b85df081210441cb8843109e0e942ec80e10ed61cdc37c8705006e21b454f864711162a3c19787b516ae0c04441810907d510ae15688d6806f0e043a5874f0e9a1d4437c87030e0a20ec4638853010201fc12d8037060617bc3518aea806f214c0df807f0e0a1c0407e837903ca08642158321006d214e37c87050f020bfc180810101fa023c10b8378909f038425f8ed7118e20ec481484391fa21ec460883b81de1f1a419cdc102f205ec5a783fe8f8f1be4382824a8edf225406b89028857086417a80370e560db2156c7010e1e19dc26482630e9a1d4437c870504f209dc15a87f316a636bc45b426391761c0454f80e10ed61d3c3a687370df21c3c4a78939128619dc2ef8b650c8e0e9449988f7097e2a3c19787b516ae24ec27183ea81c3098c387874d0e9e314c38087c701c20ab431288de855b1d343a78c530e02208c6b440e18e9a1d3c629874b0df21c0c380870f106635a42ee8b290cee19ac3b782ad0026123c1bd80e1085503ae0a980ea90671d343a78c530e061c04387830b0c4620cc2ef86770ede004c00a800b091e038641d80eb02a60382419c62306161d340fc81f1045208c4419883b10862802419c8750bfe098c185874d0e9e314c3808833028e07e40f882290462210e1318623061603840a9874d0e9e314c3b586f90e061c143878843091e20ec07580b9060621c2421c74d0e6e1db44568cab06cd20ee3a6874f18a61dac381870f1d22123c26884c701be2ab444e48338ed61d3c3a6870f0b7e19dc636876f18d21a2474884d1098e210c64c42639066038641d870f0e9a1d3c629870304c6123c07280e110d920ee44880e18e1e1d343a78c530e021f1c449870f0e9a1d3c629870304c6123c38087c701c239f42ef40e181c203a40f8881690671d343a78c530ea21c0c380870f1172326c16583250cee14d40a3848f03ce04ea411c74f0e9a19dc3c6c67918d513ee3c6880889e711141ec442789e6109a27cc4f909f61c322d7c4bd0a1a16ba403c445038a007a401c1c302512006166809315c91efe29787788f7b110c36d47bb89aa070c2d147b98e3e39ba3dbc71f15991ed638f8888815f02bc42944258e7e10922d6c7230b591ece1f68ea08723134c1c847218e46356224dc721093518de31386368d5b133435640ef837e03ba3d7c08110c11eb631188228f4b134c5a243218f620c822bac5750f6d1e8e2ba87ba89af15d426b44dd8aea137226cc57509b1071e2ba81c68a8715d42a1453f8aea14fa26dc57509b51b562ba87bc8b4315d43df444d8aea1132228c57508a1112e2ba844a8adf15d42b7456d8aea15b22b8c5750ae1007e2d0801e8b37166c00f459f8b3e007a2cec59d003d16662cc801e8b47168c00f41c18382007a0e2c1c5003d06ae0d5801e835f06bc00f41b18362007a2aec55d003d1486290801e8a3f147c00f451d8a3a007a0e1c1c3003d130e261801e8997132c00f44d589aa007a2c7c58f003d16462c8801e8b17162c00f45978b2e007a21fc43f003d1126224801e8b2b165400f4445888a007a221c443003d161e2c3801e8ac7158c00f455f8abe007a2b0c561003d10f621e801e8a5314a400f452f8a5e007a21cc439003d14b6296801e837706ec00f45338a66007a359c7b5003d1346268801e8a5714ac00f469d8f5e007a2f5c7a5003d171e3d6801e837b06f400f44cf8f66007a217c4cf003d108e1da8b2486431e8c3d78320883f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22cc69688ae855f26d44dc8c87124108ce6e1889e83fb04cc26784d109aa1acc2e384cb0aee12b40fe80d510560b04451835f02021cb4102822d0456049c11986fb0dde03341578e3918c90abe06a824b081e16f46e18b99089e2722099c57703fa0354157813310560b0445181011c5a248c106822b024e135c0738426826704cc06a82af008e15dc0fe83650f020d041a180590aea08d411f820d05ea0bdc03e8127006e1c3c0ac880d017e1c342e685cf15c2037c26b84670d45056601880291692112c206840b15c104ce15780d50aee07f4161897502b21ec43c08341066e016411a823f041a0bd417b86230d9a049c3cf80290266109e02386e1087d04ce02384d70e2a1d7405f8d6f0d460fe40998426855f0abc1618956855f03540c1808709a6017c2bb84ad03fa1824152882b055e0b04451835f020238b43968205041a08b409386fb0dde03342c589b51372268438b86070d12229c76c850f13c1162e066810101aa162c303815d13522c342ee458b8c02162c2a78c2301ba07b400b460989a6060c02f80d50aee0d945748235065e1e041a1833705ea17fc3128205041a36dc2ba85bd0c02162c5818c8902a6225a300c9ad11fe18022dec9b50b7a26e2300cb1f116517e62c589b50b7b33944d8458b8a9e07b44d48b1f115d113e06a871b07661ed45f288af01ea29bc1808a6918461bf40838016887f037c182440f92f625dc672897e860b227440988a910510bc6275856c846730e42568ad905fa15d410284d1135a26ac4b889a913421ce43dc8a8e83fb07f4119823506260bbc1b2424b93a227544be87b5136d08ce0fe82d705b21c1437f86f70e1203544158305035a0d04080822d1af6049c11982f10bba092a178c031103d092e15a8bdf0496039c40b424b81e200c4157882b056a0a9452588eb0c0212b4472824b0dbe1e6c3cc80870ac61a0c76c84d68497171c3d3812511e108ce41581ad03fa040409386ff060a08b415a86f70e12035411980310bba23cc38f86ff060a081415a8a4b11d61fb406a4233856a0b5c16c881683fb1bfc08e822b0609047602c878106260d9206ac90b05a608542fc860901aa08d4207831300a6016424b87810e121bdc38582d905ae17c441687db10260fd41f580f50202041408a811d1932113c0478d9f09721a5442b824b0ae60e1c22a847515aa264a06ac5f901aa016411985f3092d035630a821505a60bc43148e7f065e0d0c06a81ef072607f4341893d087d035610a82f11cfe18a41a182d3060603f419788c5037e02040f385f90c1224f442c88ef005e00ac0fa8b4901aa1a0c21fc49d11e6076e3c3874511b103560df812f0c2a17e4304821505a6242c31585b70b4a1bcc06a843f0d02112c26885950b161dcc24e85bd0bfe185449e81db11d61b9e37389d51d1226ac495874508aa0b2c376443f8e0e1bcc205843f091e135a477c7db06fe1aac2db42f1918a06fc03f870b05b20b5c17881050be2049c1a1802f15360fd435142f185ae0b6438488c5037e02042fc8609042a0b4c2db88ef06860bc43558127005e1f6a477c8c5037e17e41b248c583ce17e416984970f021c2437b870b05b20b5c2f88859020204140478695118a0d920edc5f90c12242c0ed48c5820a03d42de85ff0c2a17e4304890b038606d40898577091a076c24e895d118a27f445948c59c42231442a88a512e20bec4d048c595aa229c4b98b711361076e4bd849d05a6085449e85f9125223144da88ef0c52125c181832f0686016407e89d3046a1d1464487870d060b2c2db85a503b61bb41bf8455005e26a4268873091df17e410a82d905ae005c029823503ea23ba462c2151cfe041450988c505ae17d4537821b1352005c4e380231846132c5b888ae918b39fc082821b118910162448ddd015204ba200c40508020f124cec1c1035e023a4ccc0870c292656232837c932713fc2cd49918a3222ba4c6c1c1088a007a4c5c465073a0df24c4c393041e10724c3c00511bd2616193888c930713442958a18930313545a3497990e621ac72c8e8e87870f0c2bf497585860d924b7c2af1071249e0fc89268137026c2c04897917221cc4898929112e0b0c3d88d1092db017c269812e92cb19ac3bd409b813615fa4adc6b303860db24acc3210fdd2226267887f111206c44158366929b0b0c4a686b306cd2536359888889cf1dac27349418d6e012a49ec215128124d61c587de919f0cdc46782028c67189454146318c6618c447049318d062382491c72f0f02305441345978d66165a148c2910445033e3068655019d246e3598cf2920f189c22183e092030c5408287af126d23a618682150a25041e07e80dd179a041c047424b91d2092a47fc0e301ba20a2476c7110a561dca474c2d705b220a230ac5b901fa1852470c60b1a39232e0808126837706ec04748c386760c7207dc2c501f513b631382c314a1119e397851f09d6119c27684ab020a1372454c4b90a9e1eda449c1c506dd22263c081c510fd221615c8b5e90c3063c430487d836207140474869806e3332433c6711b251fa6224801e8b2f11242cb87e890c30a6404747bd8c4e1ef2156c2d30559216e28f852f129d214603f885090a713dc2b7484f88c614744ec4843806e2eda04fc09f046920ee388874b0f4e1ddc6f18e0a849f093c3348270883f) (ReplayFast.packedGroup 6 0xbc0cc80fd01aa021c0768229105601e40f38859022e20b4641881307b211142074117823a00bc07e86a2802f03b4114882b047a17fc03c80d5023a12b408b801705b203f44a48a6f0b9a0bf456c86fb0dde1be406680dd065e0cdc0ea813503fa135403e81f70ba6095c3258225049608cc1574225899e0a520fec1d501da045c00b80fd05fa0cdc19785cd01ba033416c8ad900f211b406a8439055e2c0c30041d581da01e423681d4822f03b403c846d022e075631b84d71299045e08e81f103de15dc0768229105608f406a807d09aa0d941978343066e0abc4798c89160624a200bc57701da08a4415823d00f211b406a811d002e103c0fc81d507a6135c224807c802f22742bb84ad01da08a4415823d0bfe01e406a871b023a07f407a811717ca0ecc40986270c4a260400b8201105a049456a88fb10521e9c40241fd913a035417e832f06860cdc4148a3f1912321c4a6801681db04741088225107208ac07641d580562d22076c21110720834102807908da047406a85cd025a033401780ed065e1e041a182ef10fe075406e88ff10b20dec3ed83f507d60df41af83cf1982253434f84d683ab0cdc1a1832f023a081406a823103ee07f417c87b103a90be606a8205065e0cdc0fe835f05f20c4c4e8435f8e36162a189cb9b0e722f74547899085f30cbc1a1833703fa253417c8b9b19c10be608e823103ee23c20fec337068604740f381fc8463084441c811d044a083410281e7040205cc11881fd01aa1c6c3d8815d08ce10e214ac7730a5e147c009423191622b0c49541fd91662b0c49641d58e3607542c5892883ab1d1473840ed823a084441c8dbe80f301e4530883903aa03b40fe885701fa173406680dd114a0a5411882fc852b04740f383371586247a118cdbf023907f603c80ed14c220e408e80d5006600bc01585cd05ee0404082882b011e021c11e8b4905ea2cec2ca84d70d3e1512076c1d5023a035412f80ed03fa00bc0fa85cd01ea0404415823d040a239c1af88de83ab04740ea8ab1105608a61a0889a83fb07f426880ed0b9e035412f811d0fb6227411482c30582089414a80170f8e228c53d844e845303b40fe84d114c220e411e820514f2173c06a825f113a0fd43ed88130ada0d7c07a85cd084e04e41a1872915b20a0476241fd81da173c06a825f14c220e40cc8d7b01ea20ac558823d10262274102835e81db035412f80870b9e298441c84d3161e35ec3ee882b156101e606a811d046208a417c81830c4e021c2a2831309a6283403c83d9033203d41ca80ed07a2102c44e801703fa20a2205c73101ca033408e80d503de102c19783370872076c4794439823a079c4948ac3115d076e38d868903b5102e0df836487a31e0422883eb08162e9c5ab439581aa060c04384d307b228340e1844508721e0421f858f174e2d5c17f87db07ea1bdc1fd40ed86861ca417e8b5705fe04043ed83f507d60df437b868107f612343d380e50a8501e650684d30c4a189c0c1811d045208c41c08859103e0f441ca81d703de03b403c83431d6501e60c180d5023a079c03c81bf10721f1c3c082a30d060c7453b89c9136224943a28cf880f325b4072807901de103a076c0d5038618246bd80ed01ca168c2cd80790b8e15cc07783f90f02023c0b582a28627035408e82f90306189c3128545045226844d489a50b2e0c4a315c5730b35165e08e81e701aa34e44d588e5026207bc48f8857101603f44d68dd105f90c4e06a811d05f2060c313854503860c4c07e862a8a8b021c019802f03ea239424cc4d30f4a182439883d90816114217cc11d045208c406a82f90932151436681f9005e00ac03e85cd027204144d689a11152070c4ad812f0f02165c3cf46cd823a18ae42b81ef11c9151606a82d901fa284c17e8ad913420cbc19b89ad123e22a43a2894d151e26a224cc0d5023a173c31584990a8a20a409c807d0d4707dc40b46818e520d0c09c8bfb06da15b40e1454581aa04740f781f100fa04e447944998c56173c06a80470dc20be408e8499113a07bc47344998efe173c06a80470dc20474114823109721a040e184d10c1235ec072854507ea15cc34a8499002d1a560e1895b0d661fa43c045458386047411880d503de07c403e895b0d661e0422485450b451a0645480d48c570be408e802f0c12035408e81f900fa04e40fa88f301aa04740fa80470dc222a447346098386134409742f9823a25c42e78609102607e417c4609823a07c417c45cf81fa037c2e642f9823a08c42e786ef0dfa18242e68a2d05f215dc1b24609805e037c30445cf823a08a44a485cf0c13204c0f788de8b9f04740fa88de833329bc0cc45cd94de20e40934227823a089c02c878105f9162e30384678d123104547431380be1354096411d823a0c4c43f444f9afe20a20f6c54f03d90c4e4b78312887f0db46bd882a86bf12e41d9860b0e36339a115c2f506c904ce02c840e823b04cc08e821110720d7c09680590456103e3c0836486bf0474108883902020bd4415836485ef20e4398864302510476451811d046907f625b854f03c104ce2bb84ad01aa04cc26585c70d66135426884cf0b2a07f41b2832f0f020cdc02c879f046a08fc10682f50bfe049c066802904960abc17b823312e226a43da89ac85ef23fc06e8739151e005a119cdc30466)) (q (ReplayFast.packedGroup 6 0x1ac452586270da5095e23084c30915092e217884e8467181c51a423188c2131c3c5422f8ca61d8c32d8646839f073c3c5422d8e761cf420a409d8d76027435c422b8d66089e0e1836e82b3056446b414d806e05320fec6b306d207f41b340b188aa1354040805b0162280c097422588360d9a0fec1b10e55076e04a82d506c6208414b88ce81ef085417580f6813b02743ec41d985ae300a0ebc6291d360bfa0eac7ab0ea636120d7c3210ee906664c58488830715242a7852b085e1a74221859882df0bac4c4416b8b6a18ca0acc86f116a005c46d414d8e1e218a09cc105098e1b843978461008e34942528a9b187239fc480829d03362c6209ac4d1100504862e3812082670c84434862d0a6a1132090c87d06d9044638586fd08ca11847678300813f07dc04f8dd4820f00cc6d140f786821e044158bc6809b134c1ce8d450099035615c895681970eec13640b1811e2c640e084f3025a0ec474040ab8aa203dc66140718e161bf439640538d92156a018c4b90f6900a609981110e5e041453f801700e2033406588bf01c600bc01880e7113224e4055893301aa132c0908053008e00a42d78c3905fa251438486f705e62dc449f8db911c62a7c2ef822d02b219dc5dd8567129d014e00b810680530cbc00b813300e21cbc0828a7f019622fc071889901ce24e406a84cb0a1e048425680ab126600a402980cd093a011c09a84ab0a922ddc3c4857f128e10b4219873312860b140584135802e132c03880cd1132143c2568d5281ab005c099872f020a29fc06588bf015624cc03880e71272038c44c8053019a04b406a8e1b031e084410a808f008e07045ba84bb0a1e354a06ac105187217c4385804716e902ae0388031005e014c0828017062a133406a893f1b2e18942ed877d01560f845dd86cb081a11440d740d580a60c5403880310b821334017849d020a169c06a8c3905fa1c2c1028b7507622ff206ac0531c361df40c78205042208fc04785ff015a32141ec40cb8266005c24e872f020a0b64509846909c6081410a80cb00be0c542668901126e1df42538bf1015a0ec460f8625047e0f842ea85d08197005c099807101be24e406e889914260854102872f08d20b64066849d02220414499804716ea12ac25684cb0a92143c06a85af128a2dc449f870f006e1c342d285e907862912038c72f020a29fc00b8071117e0b6450984e31a32084410a84cd008e032a038c017108a044439781050032014c093812b095a132c26684c7126624e403880810112084449b8bbb05920a4c11a823d03ce07e42ff893f070e387c176811d99d61fd2038c017020a014c09584c71272133449984cb1846226403881078b722b4a038c017020a308c44c810705aa1c2c029812b098e24e406b84cd0996049c24e81110e5e011c25585af03221c944a2808f0f5e02842b2811d00e20bf208ec017093a1ebc38286f700a60bbc3c8884b046a07e43ba8e0d00fa19844a74107802e0414029812b098e24e406b84cd0996049c24e81110e5e39fc61c89370efa1ebc0508abb00e301c40fc803507022912038c91305960bb40f3803511b601c41d440cb9a32132c0828469020e032c6b7819509ee214c55d814c82231cbc0828017093a047448982d502222aec6e2816f06960cbc4a38205042a023c12f80590f5e24e44808127025a011c49980cd095a132c1af89430dba2e5c5c98477127e251427f870f006e259208ec72f020a29fc00b83091b96236c08e8a5d117d01c61f7841300e2252a099c0171275047616c8e7f08d20844083411785522062076c053185103563058017126501e616b820d03e220546f0828f13e60ae40808daf05fa1bbc1a58e0704b5005e08e8017045e089c08c8132802f047406a80ed0452005c0c181050e5e39fc50980470b9a066417e8a7f0e1612ac01784cb06860fd42b7401781da08a44158079023a005c0cc80f501fa045c25e81d5026a033401783f5113a115456a8b93105223ec3d38680826b075403c8117002e066407e811d025e06d409a81f9113a2c7c41a4135802e075403c8117033203f407a80ed01aa04740f3816b0c6e04e418281f5026a239a0b5c0170e621f1c09781b5033e0bdc08e819901fa075442c8079022e12f406a808701da08a4415823d00fa0f64216845107da0fbc1f5814b03ea05ac34087a70b0a143c28688b082d70cfc0b582a304ba0b542f341d5822e005c06a808701da08a4415823d00f211b408e800903ae07640f881d50c4e076c17b8731067e366c151816b07de0ebc22883d883b703b4114882b047a0754313811d03de01e408b8017033203f407a846d01aa044c606836513360cbc1a188f303b62b544da41d5823a07c40eb8079022e12f400b819901ea03b4114882b047a17fc06a871b03ce01f409c81d50d8607f409780cd044a2f9456a8dde844b26c463b897283fb20e41b082a283ab03b4114882b047a04740f880d509f601f209ac1351152265a09acad512fd045e00b80ed045220ac11e811d01aa070c08b81f1026a01f409c869512b61acc2b984eb0f0211242d14135823a005c08b81ef03aa04d447341d5838621fa09ac07908aa03b4114882b047a189c08e81c3025e066407e846d181a266c0f881ef0bfe035438d81e7099e171c47585a711e61b9c7718928822f047400b81c3025e) (ReplayFast.packedGroup 6 0x20bc43b849d10ea013c4408e41014a222c436806910e600840508111012a223c3a28ca119220ab44438019065e1e0472780910ede10aa00cc49d055a221c4178b570c52080416c887b10f20e1c70f8019023a2db204ac04f110221d4436802100d221cc3d388250129028643a886d0142029444583d3009e2204303802110ea21b40348873093a32846488689034a321c441832f09c62d5c43c806910e620bc0ae809590d6035c561402190ea21b4034887307a60294445804f1102390424e882f03ce025430380a11942324434481a5190e220c19784e316ae21e40ac809d056a19340ae836512be09e4435819f0042143c06b832502bd0256034887307a60254088874501f50446309860d10f60b8c44340fb842a079c24e82ad110e056415a8237046a0bac024887b070e2ada052c86d0222221c43a87b1009e22041e9849d00d20b0c412887310d6143c43f880b06ce223c19787810e8a03ec052878910f6137402285490a9e387c023888303ce2fe4251411190ea1ec44214097932a0b64386404f90da1c4443a83d3012e00dc0eb887b072a076444582c30f62188c43481211b9a04cc0888bf3009e11fc40f8c0a83b30f4c43a809703ae21ec24e8613098200dc03488730e22116c44787450d120b7c5478ae308c20cbc32681d909c621e41d381f9028e16943848cc483af00dc1d684ee834b153c3a28c9682231c443d88869162a2fca04bc87500d221cc38883d3110e32e44478745012e21ec0eb878116ae08041608211154e21e402b839d034a222c16187b10c4e0db4316823f033e0444216802f091e123427f84ad0b090b063a2878104022d5c17f82d910f20b040d2888a85830b0c3138d8a8403127410a857d0c52220c384854f19de16da0ebc09710f621d4160805d03ae0854175823c83af21d465c809710f603ec445806910e6223c3a283d3110e0696344849d151e1e14197854f03ae220c38584c5151103ee3d880fb108d025e43a806910e632e4447874507a6221c24e84c10c22025c44582c30f6220940d2809107920854187830d17e617cc6c5823708de37bc10043c987a632443a28875105e21dc2d381c7065e393c3c487870d221a3c64084090f1a1f4c1c289410795071e5da8158834b0b0c1e0878106da18ec08881c7008e22a40c681910956220a04bc49d1972223c1e9887500d221cc44386110982324441788771942056404b864d0cae193c0d28091079208146728214834b10cc2648c730f1a1fac6978d8703490f2615a878103ae0bf41b28705031a288c0e3409788662b8c04e86bf042a1a0c3ec8091012e1e041e481d707621aba277cbf309c907160ac8805036207143f984918f020d9a1e9c87110ea222443642e381ee0f8216fc88310f60eec3da861e857f19a40ac41d59bc60562090c729068607540908e3309de06066f78158824319c42488dc110d628dc44081210e9638343878b6f110d04860c081d5057e0f0424e85490ac2157c2b18883185e38cc395843d0242221c33686d707a624c2090c3b306860f042df85a7126227a416f82e30422048215fc72902ae1a5c4398543111a15143a987551c660afc2a5855b8cea05622a5c7930ea61d54719887502b20af436b843d098234c4367886a857f1e7415f87328a8b17b443a454382ae1d2c4508874857f0afc0ac4531850a152a289c42f13b113d633e815889e725640ac44e5994a056226dc61d02b112ee3378158895f31d40ac44a58ce60562248c7110a6a3bca23dc6231c2907de31281f715d111d60b48a210f521934432817280370f2400d83c488d30e3c36d44678b06056222dc59302b1113e27a870f10d237941d7443f88861eea21cc7750dde144a0f9c1f302b110a600a800b00260dea213c39306fd107e4b8850d12f9106e01b8a48883307dc0ac40a98db227a42268429010202a4111cab10445103e1d9893a881b10342978530881b333c299881a88171c6c62043e18bea18a2156c2ad05a608542fa864087b3184c5f043d38dd216b21e8c1050dde1bdc1808ad91202016c3c043cf97c605621e6c69b013610aa1e1cc3702b10ebe01b861a816b02d40ac43a9900a05621cac397042a12421c7c2bd02b1048e29a8122869712bc23a4309920603940ac8d731a46107a0f6c86b002e22520f1c4cf03b70dbc0c5c2b502b105760ac809d056a27e2050c017012b202c44740698ea201a40c5815880d3056423d87b1002e0cdc16a875104062e8c102880b127a0574444809503c602842de81db06122f8c1a585f903da22b4034856a8143005c19b82d50ea2080c5d1821108f6076c32488270e5e162416084e306ca052c48e80a1029213e40fa877104f10d2e00b888e8317329415a81f71baa106452482d5066e080c0ed8e63185a0d940c5801302950c4e22d86ed09ca1c82182cccb11d90be62618a1c85ef232443686e1118d0bce280847485df234c464886d11222b2c463428b88ea116422b87de850f0a2c14341bb806e14cc65241ab835606ea164c80f02b10b1633c81588097025c02542af96b61132032c12900ca04aa14bc8fd002e23020f8c7110e061d343a7885d091d05ae0f8816a83b7076c19b82d50d4d0a3e247828f09110a561098234851f118426d425f84262efa0cbc4f7032e15b212ec6550b4e34e43b48ef10b8a14441c783cc84b7))) (q (q (ReplayFast.packedGroup 6 0x4822c7c5c1120914b62d285a70bc50a4e349852f0a3e332c735877483572bc40f6415f918236f446440339bf600cc36340e589fe1454244808381ca07b201fc1ed132a2122019c52d0106057c424899501d201cc01f8489035600cc14944e5806e13920dbc713073606dc06f84651a1d05be266831902dd03de169821505d603dc17f818b0be50e5630f83bb092600a41ca40b189aa017c0584507911e23544888017128d014e5f28cbb0a0e014a25ac52d03d90f7e014849309aa017c4cc83de848f2674097812900b2190a035cd7b00d5085e10b82471029047e25a811e8b1712f406b8c92837706ec0f641bd837a07b22c4c197063d160e26788ec86230cbc6c84245848a0c420f6c1ed1131160621984c1079507de0c581f682df0bac02f816f0d5a1f722adc1c3058106b60d686c689d31d1c56f443f8dc61d2449a85c8881b1d7c3bb87750a3e0afc2064187855a1ef2058cd7b0162023a029c18700a50ce6359843e83db07b444842bd875220e419f82ab06cd06b619586b1173606b41608254835b0cac5cd86b1107206b40fa833906360af40a582dd01820c7437c830104a90af65cd883906561ac43ad82bd04a912a61c78327000a06d42748873056a156c72e84a889d306d427488728afb0b0416a891681f71c4407d412183e6048221ec43d1d8d15de0fa8270845b1f2c6fe822c8adf12ec1e185d719f600bc372456780522412111c22304791596417883d108a005c41b445984a62342209c6231c0d034622c80d108ed0a2e64a85cb16da172432b87f50b560a2a14cc2bf140106660cc848a85270a6414980b283ab1d340ea41598826105c24340218042056223dc47b02b107de0fb815888eb11d40ac40ed81da056204fc09f02b1045e08b815881ab03540ac454d9baa05620ddc1bb02b1152e62581588a8b395c0ac4543910a0562127c24f02b113be722815884b309640ac40bb81760562035c06b02b104c6098815889d321940ac4005800a0562020c04102b100fe01f815889c71bac0ac44c99db60562256cc5b02b112a642f8158893f2acc0ac426b84d60562183c30702b11266761815888df396c0ac445b8f5a0562215cec102b1106e6f3815887e7385c0ac43e39cc605621e6cbf702b10f26550815887730fcc0ac4083810605621d1ca2502b10e765048158872312a40ac435b9ace0562192ccf302b10c264a9815885df31340ac42df8fe60562168c98f02b10b063c1815882e705cc0ac42bd95720562104c20902b10aee54e815884cb09940ac4247848e0562130c26102b10aae155815885530aa40ac426984d2056215cc66702b101ce0398158849b09340ac427784ee0562139c27302b109d613a815880eb01d40ac42b78cf60562138c27102b109e613c8158856b198c0ac41ef83de05620fdc1fb02b10ab615c8158853f0aec0ac429d959e0562137c2a1050109ae2dd87ce84a7094c445406d80da056212ec84d02b1094e48680171285082e2dd820b04a60792124c089035a20c20fac24902b1064e11a823700be01f209cc625072104b606f8289094d02ce137815880df12dc26084bd095a127405981c90212241448188fd116e017c03783b906320bac0b786ad161e1f72037c49d095a12f426084b70166072408488b711fa017c481890508c201bc0968d21073a039c58886ef0de21c44097812b1af224244878839105605640fa823501aa0a7c14e890d0932363424f87a1122104b624e84ad097a130425b80b303920424482890311fa22dc02f806f0e6a04b408180ff11ba04e448881c9021223f402f882b15621894484883f121a23e4481815910760974487413991fa20ac46e8ab10c4a242441f890d02b23a6c5ea412d80be04b45238839035a2374105810b97aa0562084c029118e23244608461020a18141e88d25027230fc56c40b380de130443d887513ba21c4436872f00322234059887303262abc19b8dc510d6042c0848b570a2a20ac43c8d97110e077c35a8a931115077e0fa8158816721c44ee872f00322234260887b097a220425680b31a6221aa059c8710e5e0064446887510da056423080b31d1e077c49181b900da25820efc6f705b2383c1bc848c81671cbc16b8b57041a248c1a0805d17a901be25b84c1097a12b4059806f111a277443881558e5e0062037c1c900de0c94177802903da0c24487406f839204dc4828903121e0c2447e88b711ea1184388805f08423484486815910760ad412c891103ee242403780df1c2e237411a8e9b02dd01be388812f00de348c0958d7906c220e470580ff0296384209bc029119238fc45c40b3896e1304193832b0166056409b8155039323dc01488ba82ab055401481ed120a23f4072826a82ab224446481df039222e209bc32b064e21d44ee887110e621b4435872f032502ce25b84bd123e24e472089a11c7e240a04dc4570a9a1d0c1f187190f0a1a34274817f079a324c17982ad0136160420487cd0fca00740aa80b313ea0b4409b42ad89821412128c74119bd057e0af81588403348c73541f9940a05620ecc41b02b1075e09680b9025d057e29683a282bb1c4c3838d21056d04ce0e1891b02b104861ad8158823b1f5472f41118a3a253a07dc7ef02b10296128815881431be4027409585a60062027c01910e1008633e87b1057a312c6f7401987a6) (ReplayFast.packedGroup 6 0xdaa0c1c0fb01460a140c387b1191613ec2f184d907ae0f74223806081f7028c3d8871101f6060c3ba86611c1613ec5f941838f62028c07d86f90e9a382c3d884fb009d03ee0798711050a30ec3bc877710ba19c438087030df21cdc2438429034613143418c9903061a12079c71101e5028e3d880a30e2203ec0c081d50042148c71984fb1c150abe0c38037089e19ac02185c1076a0aba051c4a507de028c3a783ed0f6215643d8838f0eea0ebc06b8a37118e10dc41c836e875f0e3c0c387b1075e19cc33788cc8ce70e3c0c387b116de231c337c2bb089a02b6056836e8ab30e7c3bc43ef91821ec405182c3061a061c1f6836f06ce0fbc04082a1089a21021f7c83910f50c3e0da836e8147028c18788c101460c3c46387b1075e028c18788cd0f62061c051866107de0ed46c48e1f03ce06041c7827902a61b5c036844c85770c345b040a381462cdc3d88671071e36a436d830d1181028e3d880a30ab2219c1c78da90db60c3446340a38f620ebc35880a3197a38d46d487b1071e1b6c18688cc8147061c3d8866f002a004c00587fd19360c3416180af03ce129415d827901461132337c1870f6219c45b8853b0ef1172e1428e9c841b0b0c31d41e59da607240738a3b1b020834085811512660c0c2fe84b90ba61ed445481e50707250c0c3894483cb28ec10680e71b021d7c0418a2f1da60b44489873f0596045417e8303065e1bec5bc81e4822b040408a84ac82170834269805f021608d40808d7b0efa0bf2067c93f070e12fc32a8611019e0ba42e5417780da05da05ec7e7017a0e0a130c17704c20c6a336cba502f519a62688083096a122a333c34d079d19960418ef68cc7193420c85d88ca70c1452b464f823e24ea324c34d0c11114604184b509110a6e1a6829b0c910c8e1ee83d700ba1142126c24d0176051419146498ba20d342834643893e265214cc69305321dd2320c143117d18c629d86308837050c20d446b88d61c321a5c455069511ae235831e8c6f07bc31ac1df117d18ce03a827884df186c13786128c630e7c4a7462d81c6037445f453f8dde1bdc396838986a6023a09dc13b0e7e1ce448988750dde1bdc0e488bb11ee0d343148e3b05fd04ee195861102b635341e086f3125e21145d68b390ece1d944a184ff0a3610543e9887509a2072445d88f70276124c1dd852d0bc61adc352413b87020e242e18489059e04ea0f6c2b5129d054e0a9853e81e3054c078407782a601da0a5c1530295053e0a9814e82e305c40f6417782ee07b20bcc17903d914ce29981ec8a4314840f641a7834e07b20d4c1a903d901b603681ec80e701cc0f640e381c607b2074c0e903d905860b081ec837306e40f641b3836607b20dac1b503d914e629c81ec81bb03740f645378a6e07b229dc53b03d905160a281ec82cb05940f6416782ce07b20a0c14103d904fe09f81ec82c7058c0f64143828607b2315c77f0da915d63bf85748c3f1dfc3d1435d8efe0d72007c77f001d15c63bf8570810b1dfc042461d8efe1aaa2b9c77f0ae5141e3d085068c371e5c28346138f36141a304c7990a0d18063ce85068ac7158c28345c78b8e141a1dec3bd0a0d15a62b48506869f0d3c283435186a2141a1a3c3470a0d0d161a2850686a70d4c283435586aa141a1dfc3bf0a0d0cf619e850686870d0c28345f98d42141a2fac6990a0d055e0ab85068be31e3c28345ed8f2a141a1a6c34d0a0d17ae3d585068bd31e9c283435986b2141a2f0c7550a0d176e3a985068bab1c9c28345d38e52141a2e8c7570a0d173e3a5850689c712e43db426784ce138a28fc51f0b450c4e39183128a970fbc2a545cd8dfa2ef2032c00700c9164e39185928adf1c4c2b7409f8316027a2e4c71d0c61160639188e0824b12f40924457964e1b1a179c6130b01014622b82f2809b014402645c18e1e18d21d7c70f075d0486389812082471c44091421783e6085a010c3ef004102ee16d80ba825b131c09640798c4601e22dec4d513190c1e15683068b77005c6e645ab8e9a16aa257c5b3095d11ee25d847a8b731c444c145ad85a623a21eac66107a90036051800c8b5719946be41b782ba06da2ccc0290c3e124c1dd406581be01922afc55f0a0d151638885350a89138e0f6887312f2138a2c8c71307de1eca139c28304e51586156830d01d914be389824b085e0e6c22186211a662c5421487b30e0e089a24ec49d0e7e0b2c53345278ac2141a00ec50d0bc2194432c8833003a32da115c2c30455149603181168a031c145cf44758e722f5c23a409b8a02026a28fc5eb0c5511d623a81ec83ff07fc0598d4104f10abe15786d084c7118c268851d091505ee0bd81ec82eb05d40f641fd8d66202413181fc8953111c72541ad8ebe12a40d644af857213ba1cfc52703d901d603a81ec860b14940f641cf8aba073c27e42278e2614a459740b5873e02d20c3c69d030e147c25741878d3a210c29786610d3a089c1828187117514be113869d0a5d0c1634e8227060a14be4a7885b1cd90c1634e83ef0cc20c1449f8939126612fc1c3869d0a5e07b406b8b7f0ef114be34e8533095d089e113838f0cc21a743bc836f10fa16443fd438b870e0e2c1c686c0844f089c2978180844f326c34e82c3044e0f4a2cbc33b03f1165671589448b270ecc673406581fa0192090c39b0496)) (q (ReplayFast.packedGroup 6 0x396269805f0c4e255c50680e5017b2ac442c400b9496094c2e8800b0a6e0c144a78309056a17d413a864b00da1c240b1400b81060d3c00580bc8233251435885a10caa1ac447b85d307ee244c0c18dc5069a199c16a8280806b251401a832b01ae16ba01ac94507aa292c0b981b3034e023c47b821106a6033c17e8d810226046403981df020e00d21eac60d02490e2627a83ee86f7174c00c436b8bea182430d83550ad90bc63b98a010bea182430d835505e10a66388829886a30b541ce86670c5a18c41a7c34f06a10d5e1ce808309a60d5c37b870b05ba348440e4357869e38f40b140cb8e0e1184065434f8366058a1a3c06d17d90bfe17f8da105f90a4e16d860d08b105660ac8d02801b0a4c00685c706f50c7e0c5826e811b01b40bb808d02f50c060fe8b38852700342e3834702de0b7c449421f820208a410f82d7060109be0de836a815b125c2b18705015908062e381c307a907f619388b88383158c0ce419585aa059431440b1933a02c40144163863e07f404740cf8ba60d3a006c8bb019e25142e78a3d11ee21d4006893911da07942688200801b033c4a28a3d11ee174c43a83450b9e22ec16d81631266003430985bd06aa0e22006c0cf128a28f443a82db117623dc1a281631266135400680d70966124c2e785630abe39ac5c287730a7e0704222851e82c735b4006c187147a173c29981ab05261de437b86ef0dea39ac15f855f09fa09bc30d86130b3a167c0a28195077e1354006835702f6085431c40cf90ea033c45d84d111ee174c0f2824701020224154821106a614fc17f807102c636021a7c211069d033e49c8403019d105e38e81c8880714646128344819f24e445d806b91ee21d40d5806b149605ca035c0cf126605cc26a805f00d50fbe15f8c9a87a70f4c446416182c2023a1f6c4bf070e18446fb85a90b89060e2e88182873b17441264351863e07f41ae817a850b17ac14285cb00f727a403d41b1802e0cdc17781d510f9043e087818b0461043e1a185c7002e174c0d8887d042229bc17f850105b202b4293810e86370efc28341658ba60b541a6835105fe03d4102859282c7041c24641618ba20e740fa81fd06360b740b2816302c217ec42c80b287ab0dbc1b4c369068e0b7a130c13f04c1068e25a84d10106068a140c2810c510b6e1ea893e823b0cbc3c08091023a318a126c2db04990fae27a863287bb062c18743db8e9e374a1eac909119a005c44343b5836a05ec0938171073e2d3a00fc01f0b4501d629b807502f50ebe2f3813f011d0ca61cc832917590e661d481a903720b7c248437d8372023a1bdc36706d20aac43e43518ba60d34180434f86a60bfa18fc5d106a20c7a0fec5d1069e07f218fc13f063d0d76036808e868b072443a402b84ea09c40158076845f155c2aa8c450bde196c764822e864b176c30943178686174c30442a188fe0e9c40f8e24812f16cc0f984ef012e0b2203dc35902ae05bc03d82a08237046c0d9893685eb04bc6bc81b30a7d002e03980e90e161bdc0ef82ad04f202cc5ec82b5062e002c182817885770b1c2f5836c8543055c2f5860885232c7c4d5425f802e234a118c3430b8e0db2112c07301c605ea10ec88d136e3a2411841ed83da243a0fec1f5063907b64a28017111900260048d43052236520eec25f1071075616a8211150e37120e9c1b906c9068e3368450832318ac388819083371c440418d23093d06463a885450f8a03cc15f894e81f712146d5401f81f6007c36b84eb0ae617b20c7c5270baa0be20c1c5d30c9104ce15080850446044602c816e81f704cc43880fb030e105c15a811082df0d1c1a2808e822308ac088859482a70c3410a8236826703ec4a684170266061c2ca41338a3a07b207dc0fb021b04cc45d40fb917607f443840ad8ba60d0c30940a38d6606f4192407b86b21c042f085db0852068a00ac7b10042055c1ac85cf0c3600542758180802b1ec4010815706b2173c30483470e560d14047807b0686028c00584290026005421381a304da0c3410e40a380420d643d885cf02ae18241a3872b068a023c33080ad0dad01ee33884410dad018640f84968043028c010874f050a1ec425284a90ef21dd427886f70dde179c03d82c30e5622dc404893700c236ba03dc6d306de0d9c1fe818f0f020d72030c2f50449008605182850f62008407d800700f60434009843b0ce22c5c254877905760ff420883db00c213ec10e81530eea1c0437c81d282a71bcc37781d2821b1d343308bd10c5d01ee05182850f6204342018b17085219841c7807a821b008407d80a3050a1ec40cd81530025008605187b1050a00840b7819b021905be14281dd08060f5458b8014804300841c980a3050a1ec40b782410346077437783d51c1a00520b7c0a3050a1ec41da810d82a60052010c7510e9a008400a40fb81f6028c3d88285021a060c0c8816f03371d34330843883230a143d881910876002c1da8661071e1b4a0c8c285030e1ec4211800b0ce20e6415d86db0da21aa420184fb09b20f5a0c1c0a30f620a1428b816f8016054e21d867108d1043607d80a30f620a141be87db084e0dec1bc83eb03060c64298841d07fa054c10e869f058605bc047810d0956066c0c8836a82a70ff414281870f6213ec2f184a509521de43c08061011e054c1ed81a90d8a) (ReplayFast.packedGroup 6 0x274014816105b6042c32a875f001a02ac0a18dfb15f9050e055805f085e050c0f282d1141a091c45f81df022d050e05588f6821702ac4a2852b0b721e9445f81ef021623da055c0ab02c6003439c8a1f05b504ee0bd848902ea01cc0a18378805302740b0813b05b6056400687390ebe134449988f7005207945c8824705a62ce46e28dfa82b323dc00689450a5613440ac856b0e2224cc16d802903ca2e44123848b18be0b4c10a8081011201c44768d3f019505663888e6b08c6056209dc09d02c20b6c09d81630caa360c00641638386078c0ca416187a6027416d865510e221d40d883f710e504360bd817500e6190204ec161013a043422c416190da027604e816111ed04ee0d581a2817b06ac22b409d82c6134422c82ad013a189c02f80d5141a02f4483409d82c6058422c809d05b600a424983bb0a5a134449981e5048e09ec108813b061a0ff4120413b801a0b6c25c8611108a24bc26887190e720ecc27185e50b9a1a3c1178af50702123409d845082c721d40b0c459045611640abc94d10e1027622c81870706234c115818711190146028804f013a14340068ba108ea21ca04ec051009e116400681ad19c1014602784591176292c43a850d001a1ce43af82db02e601444998bcb1c3e28841958dfb03ce19342bb80da80a3067c006875f0c3e143425e800d14e61614326842d0a85013e22c804f135624e4463888100570e3c252802a809f116402788d310da22ec3d882bd116d013e22c82db009e2dc4028887504aa0e64190888c80a30b6c5b8838708b21594028864d013a005c12a409d928a07241908d890695013e52584590042013c43a4021801a055c00b890f11fa1ec401081c700be189c04e4157801a0b6c4a2893311ee0724252832100be189c2a7825b008a08f43418603040a102c342405185b61844028404f911a0104027400399d600343a282db000639845b681eb0fbd052e107829c805706043d884210a960f740e381db037e2184015414185ae2072092c58f116d02ae0da80aa823707540c141078f6213ea077c30509ee05d203dc3430ba6062c2e88aaf05aa24f41018365031a0a6c27b80c1029500d607c810701120c5c0a08600801b058c01a800d05b601ec28a80ef10da0cac0c58a9308b217ac5c1873f00ce0cf41b340ef82c600d400682db0a2a0cac54984590bd60964546806680f7058c01a800d05b601ec08d85eb08b203bc440886d031604942128872824b0cf4092836481df116432a8425036a11640ab80ef11720cf41ab836511820a941ec40ef836a03ba0abc8c7123e0cf417740ef85de020c055816f00ea112c03680ee824b0cf40d481b902c101ee16d8163006a003403d811b0bd6049422c407b82c600d416d85ff0c061844149807b02ae261a08dc1cd0236062c43641cd823606d41b441cb85d62ba20d9c31b011d058e01a8163034e22320b1c163006a17a415e88b70bd2076c0e381bf02dd069e4698195802e243a0abc157071e0a12097c4c7145a367c124812f10560a5441c413f80be0bac09f812e830706a41be407b82ae17ac0d481b90e5601ea0bec8c7002e240a0b1c37b10e1050638285e1187215b209fcd791056077208dc36706de06e40b74119867a17442e98dc504060b5409f83af1056074a08ac2b306d9041e2fc80f98686174c41c82bb043e023a055c08312d90276573822280fb1f6c16e841a80a312f41c3805119ee142c1f6404d834e05040ba4035806a22ec006804d10ea094c2528ca70b9e23dc0e485d3092601f458f89390e220bc203ec5d3094a173c3bc8631073e0daa026c09d12721ac401a88bb001a0b6c43a8345092602ac04388f70ba607940838913059601f449984d300be35e45068163011e12b402688be80fb23dc16d85a7096e105c358892f078210cc189811f07663b2c3f1838500fa081402480f9047625240e58634820f174c2e782d5069a162414d40ab892621d449c87110c1a173c1ac88f703ca08540578949126610cc05585b70d060ef435e86b914020a9432687730be218a46c081070bf502ae10a83590e120e4c1bf80cf1b5e0e44047409d801a12f416d860d125e211401a85cf117621d420b88f70392174c22a8b1f009624cc02f80af0b4e0d4448982cb09d21bb43a480e5022a058c0be809d03d2046c57f8a8105da195c2398119015505f61c681eb14ed058e067811703be360208dc2870d16081c1218d77051904660be855115ed02ae3c68c6f01221614047819f1195027622a84bd0c1a169c16586ed0e9213a42e9811903ce0ba408b8e6114a61f0c3ef85c30fee02ac1198d77054e02740488b050d06023c2a483550a0d046616582ed01a610fa08ac5d30b9e0b9c1728b3115fe13fc326877b0dee0bd4067811b024e05ec080835c81cb18b408a8a7e81b706cc0d3808e815f08544a486370cfd012e5cc80d9097a18341c380af19d6014417981e91ae21f0441187d1009500d600682db117621d401a8939128a04641298a4b01b6145419588f7068a01bc07284930ba61d9c39f8913069a0b5431d81950e5a021c49984d31ab5036e08c8a4b04a621d401a8939128a002c4898dfb05961cfc47b834501b603963018611039a011206dc493127221d420b892f108a1d9c288822d02b61f840728933077614b437686b70f9211740f480db05d9)))) (q (q (q (ReplayFast.packedGroup 6 0x131c302810500ca17f4680402b805623da020c71100520104006402b803200a400682db00de22dc0c58011121e1c440158459009e003438c802900560a4c388883d0316000402288fd05f6241423084c7025e039c06f83f311ba052c12780491c163554179404f99ca2e3c10283b10326079c1f98a7701be11941c08d0f025a38ba022c4d3027604fc06f83f2803321c400c8874808313cc0c8401985b60004014800d10da00444468069012a006403380410e5e026c22c4011805200345eb80018006000449c8029001a004429c87110d260c843154011808a003400089450e72004401482db1176013c57f81e710ea07242a788a9192e24cc06a8942809f000401488bb001a251439c8011000624e41698215009e020c0e480af0926153c49983bb0d0a1a0c2db863d0196169437980731285013e0008874808b00044a282db0caa250c326800d0e7200a430f80111176011443a81c90a9e22a434289330d06096a022c00111760ab41698215061a21d42b0823712923b42008c8f70003000c000895106ee0dc41ba800d05b6004429c818105261714326856b1dc62452008c00112ce22f400080d3002e004424e8914804b0d940d482fe80230cdc08d82ee8003000c014800d004a034c000875f0022220400c80a10a721c44020872f0a8a1dec4458883057e06941338e328023000c06d817c8003034c00680250e3e0b6c2d3800300520044440882f111a1ce4436818b073215d43588045130a2f7427f85030a223b8c0558c9107ee056c3eb876b07ce02443f8878105de06a45dd808f00020b8422f8afb019a013a000c001016e0912027c2110052003424988a919f228e443d868302f204f413282a2808b21cc4bc8337008a046c028401181a600a40068399036a005c160804f010615d41c78365067e1e041a0806d02f605c41828151000e00440ff404f81a606d41608399001a009438f8003005221544d5891f0aea0e3c1b2832f0f0202440368bed12e213040558c911ce62f143ea868f078e31ca022c18b07f20ad43ac80a5013a09c413a81df00da21e416e88c2804b000c06982d3004a006400b80db118d009606982d30052003406c80e310da062c10a83990aea01140a985ad061a083401281ef009e17cc3c0836110f20c0c060817681c700a40068399036a005c041857d0aea0e3c1b2833f0f020d04036817b02e20c145a781510bfa29b41ad40d980060562069c0d301b221c406dc7110a7206d4041817b044a036c5d288ab091e1c0c32140db81061c4429c84d303e2066c0cc40d98006240a069c0d310e10146027807500a205d2069c00d0052095445b80d187ba1ac42ba407385b6195400687390ec613fc24783810c1d01460a28e32809f14dc1828e32800700a423680510006013a025c1bf126d000e006871905b600a425e860d0006143c0458cdb01a2162c06b8b1f1cc211dc5bb86e902fe012c2b28687076e1e1c650828700ce0d1409b893d10d9012e16d860d000600a40068719097a143c06b8b7702fe11f41c084770dd2398458f8b710b16022c66d80d10aca1a1c1db8787050e21c409288fc8007000c00682db005201442b28073125e22ec43a89450392012c56a893301ea017c0698913034a0b4c05740d38ea20b441a4862d01b6049a039c003005201440068073111a21b404a801900d21cbc439809b834a220a039c003001a159438c82db005212f430686b1073206d400b8575058222f445c80d301363284648811d06ca0a9414f82df05561efc114864d040a3394169849704322a9c37b8705103a1dec03980e309fe0ed45b580551181000e47b800d0e320b6c01484bd0c1a159407287451942324447c809b01b2079c0f48871116e06d4177832f190e09443c4813b1c4e000a06cc00d05b600a425e860d0aca039447c80d3116e2db44388381070e06d41778297065e321c644858e81a700a425e82db0c1a003404d87450e32034c06c82e9192a11c41c5828a81cb159407280f3021a079c47a88b703160f8c1f58c8b073e051443881b505de05dc19d410d85b600a425e860d192639846548051192a2db420a8647071a0b3c3fc832d05d903ce2b282e910e206d416d8029097a18344ae80d901a6033414588b7070e0bbc47e88f5067601b43988db718c205c2072c90f00a3003439c846d00520b6c66a805080d7098416f4029805201ac044c159127101ae04480f3117601ac00680f31176022438c82db128a14cc43a88f7068a06ac086849308aa244c3a28ee30b4a169c10a82d301ca16dc0bd868300e601b43c38d81065e1cb2086c751049a18b408640f38112003416d81bd01e61ce40b181c50d66116412e886d0ab60c020b1c0f3011206f412e88b681e702240de814302c20f4a044c0f3011200a40acc17d110103ce0798b95001903ce1e9815901120b6c07984590d66096454c806682b302240ac81618386005c46984cf075105660e18143916e078c487413b8316072a044c8bb001a21d401489390e320b6c47b81c901ae12cc5cc893300be02c40448117095a079c0ef8ac3117e244c07e8aa881e7003467f82da81571c6419886911ce502763ac80ba805300a445d809d05b600a407981c30156234c32a88b705820fdc45c413581be03f409a410b98be093409d40f3805221b2055c4cf0a5603cc1c487788053) (ReplayFast.packedGroup 6 0x2b416f40a7812e0134010801711a61ce41958011142e05f204bc04d0042097c008817d02d206d4112801705a605cc155829f092e2a9c0a0407f802205f2026c87500fe0134010407f80420b4c43681b1032208540c6878101ca029a026c0f710d90086010807f0099023e0eb80f0811b133c01b8065081901fe0ef88bb00d7133c0ec404d809a22da00ac0690029013648788f70022008443881c304ba240a022c1bd0b8e16740de85c70ac6023416f816f04dd00ee2658103161100ae0b48173053e0cec035401f8d66165c00f81f8805300dc032877b00ca0044049817f082204ea010c8f7116e00840148871107206340c581f305de044411f402986b20efc0264021804200a200ec2650039009e01b80650eea1dec0088093012a00b420883ab01f6068c013836300560b7a014c02911ed00ae081812680530044481890f19c20c9c23a88f4802b035401682788023004401480e90022078c0cd802900560b4c01b80150082024c1178045038e160c27f85230a6a08b404a8097115a32644088b3680570c841134029802200860ef88b6802300440148021117500460148011002a0d0c01584d10b8e070c1b68015004201fc01d402b8052005412f8029002200542be802103fa0d0c01080150afa0104022835911721cfc3b38bad09fe020c0da802b02ea01d464d8197077a176c283407f802a134c0cd8163039a07ec134899506ca0714089821a809b084c0c0402b802a06d404183590bc20c1402680ef02f601b40b781b28053004447b88b706b200540208093031a032c0f9818b015e08fc11b84630bc20164109820f0e1a05bc047883907ea031c06185690339008600a81b7041900460108015002200a410688ba805300540db88ba803f01fc3598449058e007a010c011002a005c46980290c9a004400a8041008a00840ff8d83001900a6008801500820114010857d002e024c0cd81db077622e40148135103a0b5c0e6802a83ff15d411940e9806e0b4c02081c703c6148c500822d012e04b200ac871008221d400a886c80330274074801880570b4c049809506f207fc10c802a84672f5c1cc422f8bd20762115c539038d06a60f1803700821dea033c06704a502de02080d3091a25ac05b8ee0802323dc008890e801b134404184b502b60032008c1a910e2024c02088b708b206340db822b11fa08bc6c18010845f15d41ec8a73054a145418740af808202bc0a2811a835301040d488b68013258c069400180120002116c2a1000108ae3318000844f0abc0004097812e00020ddc1bb0001088e1138000844312bc00042178a5e000205ac0b5000100762d580008007000c00e420d8b320002104c413000106de0db8000840f15bc0004205887a0002101c3df00010486090800083ff085c00041fb83f600020fbc499000107ce20c800083e30eb400041eb83ee00020aec15d000107a6164800083c70b1400041df89b600020ecc1d90001006e001801a83bb11ec00041db89de00020e9c3cd000107360f980008397144c00041c789ca00020e2cc57000106c61f0800083530ee4000409f813e000203cc079000105ae0b5800083471534000414d829a00020cdc801000100de01b80008333092c00041958c2a00020c9c927000104e609c800083230e5c000418d861600020c0c5f70001024e049800082ff15040004179890600020bbc2cd0001058e218800082b70fa400041599ad200020a9c4c90001054674f80008297000c2034147860e00020a2c46f000104fe22d8000827b10ac000413b9a3e000209bcb81000104be6d68000825b36e400041259622000208ec3c90001046e6298000821b0884000410b87e20002084cb13000103fe1d1800081eb376c00040f395560002073ca83000103962bc800081c7365c00040df9a6a000206dc76100010366001865c81ab0f0c00040d3828e0002065cb29000103061048000816f0ae400040af8bba0002055c6210001029615b800081430e84000409d874e000204dc5d9000102562ef8000812316d400040738b660002034c4bb0001019e311800080cb1c3c000405187360002027c6250001010e4fb800080831c4c000403b90a20b7a015c26b0c3a09b2014c73f0aea0ca2010c00105a6024c38980430b22119c25d85d7077613bc29e881f0c5e037c07e8a4109f2004a00cc0010e260a3a00ac00105a60b8c1ca4011800206dc049830b16521c4c33480110dfa26541dd820f0af500460008319098e020c0da8249025220c441580ff04261632006c001038613443898083096a05d450c810b171a10142cd40038b7e0006000892f000621dc00b88bc800723e4000c003003200040be893880030064014800d0056004400080150ebe010448988bb039222a40d2894314960082000c011003200ac4228029001a1c6400082d3002a010448988bb03921d1410a80af092612dc2a789330776186434286830c7a0bec4a14015801a00040148cbf1289004601580190052003416d8001002e004400a803b02620af4033832111921d146cc84588077005c014800d189e000200ac00d0e32000c24984c70dc2011c1e081088023006401580170052003438c82db000215f403385650022234c3888015008a0a4c22c88c9096e153c644833106660bec6e3800d0052153c4f78409093600ec24a4045802e)) (q (ReplayFast.packedGroup 6 0x24340078011116e001c2f5800100ce0b0c00a80a90bf220e200ac0070bd6000403382c306da02a42fa813280230074445800f110217ac43680690002019c0f981470086074c226400980120052007c00f0036004401081c709fe011400384bd0c0e1a24219850500721af42c2855301321f64003827d04fe0d7a022c001052d00fe13881f510710086007800110e2001c01f887a80230044007c0450d6215d4010804d11a6003c1ee404d803601143588575004214345eb81b507ba0292022c01b0042011400b88d30a1a07fc0d68bdc808b11b445b802d800e00041298067058607cc09f8069046e00b4139402190e201143588575004221b2022c01b003b11b4436801580020054129401b803605f4022401b803a006c02280070002011c370801702be001c00080470dc20134454810713690136000810712f5011600e801b000e00f401fc8a902aa220a01ec00110f5007600e88c7003600f40038001008e1b8401f8bd712fa22a44db403f800e000402386e1036a020c1cc82c10aea0e3c1b2832f0f020d04036857102f613fc01f897d1152087201fcbdd167e37ca01ec01d10d900ae020803e804702440e6809a803b00040118253003a005616180148047006c35885750043003c1cc401d8002006c00b825300ce0b0c2dd8007008207cc09f80c100d2082404e8063010a30ca00dc01b116e240c003803703c608ac2a2818b03e6068c079827100ee0a0c04f401b803622da00ac1f304a6019c00a401b801e21c4068825480270ecc00d400f97ae07b2004c00705860004034813f03e609e404e827100da0a0c0318238800300040358001045e004c004800f002e0004098801d000207640f18065099a008c082872f07fe1c2405a8c3e803b001c46481a51171004e000801183b21ec422c400f812a0026000806b000208bc003800f0022002438f8e411106153c0098607034a325c37187410e86078401e895516060614143833518de3522009c00103b21ec4445400f802221c40038001001e222c0e3808d073e14ec44181a50099004643881550001003e00087b103b1002643680510002013c0048011003a001c007804f006e01940e38545023a148c014401183e2013c028810d098a148c29a84290645002601b80650f621294091815907b60182000c00900020112004c88d0003004c0048021038600ac0008021005611b40cc809703860d0c09a823105820042004c0130042070c0158009000300040be8519002e0b045f44001800e135445b804f00be2604000808e80130574028802100560484195800917ba07ec27f89950395004e0108013009721c4087886c8027004c61e802a8027004c015802f8a322202009c0070096021c010802b005e01d443680210a52171c217819900a200ac027816b025e0f5c02e80570b0e05bc4ca8601038a03ac009863f021101d621780410396056c383846501d6064c436402f804200ac39c802f09fe3162017c739085e01440e5815b0e0e1194075802f01a60cac50d404b804200ac025816d0219012e2178461044606642e3818f0a4e1754403842902de0c92010c075009626dc015829100ea0084003813911a5024e00383430ba6174430b405589a6014402a4075800e00ac0108075002e0cac5eb85d306862eb439b873f11720b546e785b1063901d645b81eb0041012e010804b034d015605582068097008402580070e36133401581eb116e008c397810507a206fc49b8709187e015409580cd005e05f425e80ac80971334230812500ea008c3978105187e012a03ac007027222da010c88d10da00ac0108881065628dc2d7402b8056024c022c1eb11a500ae0538093000e02fc22c84d5037a07ac03a88c702e600ac0b482ab053e0b7c45c8045064e1cfc57e88b70c9a1e0411481010b6203840948277192e059c0e840bf89aa085c19c84430d6614842768e2880b7001c1a1801701f217ac08a40238e5e041418a84cd00b6008c1d240a7812607ac45b8007012607ac0da8399014e15d42e98343016f0d94155821f05bd029e0da838f06ca0d1c3c040a580562fa203ac1b500e9025e45b81b7120501d6020805109a6020c0ae81c512d60a2403a86530e16119474381e9016d02560f588b6812721c4436808d809e062c0f982371bae08443c0818305dd01fe19b811903aa060c43f89750ae9018637d8028809b326c45c8337079d00a6380870900e63a1a013c041091e1bf4020848f0bf61c1c3818463132a076c11080a51d0d0086438801d82d6013c0c581f301c608dc0738dd706fe084437d8aa680230b7c0a781010381001e0038021009a029c45d40078042013404b800700520194169809303c601ac0e384ff00fe12f406b847708fa114c1c0814d012a0b640f38ac301bd001e010804d014e025c00e81b5011a071c003853b002207340fd881c8023078c03280110126009c04a84d7075636ac7464029806e0194169801101260b5471f833708d500760bb80650126078c098817f02f202d403081cd10b201b402d80dd0769001e0e3853b073e078c01481d905a6004400382d900260eac0a6812d018a032405f830307fe05c41f2801c815f0e0409640ad8a3211e406d8cec812f008402680a7012e22ea053c20d00be065204bc04d0042025c053825f065600440be80d70b5e171c0e18231053e) (ReplayFast.packedGroup 5 0x41008001001e012a002c0070062006a000c00f001a00440e180050056001c0008025118212e43da88b6800b01ac22c800911a6001c0008459001223041d984b9117a10d40e184930e361ce400288c709a2007c45c8327174213840a54009800e0e3c03486b300ce051c004801703e603b41028449046e01dc1394011801a004443880070002124c61787b510f50046003800f000200342498c2f08b2005400c832b0022230445e8bdd15fa1724284851b01b100460078156801b003c0088021001a159c464400d838600ac006832b005a22f400d402d8386009200dc0070e721a2438d8e73192e35343288969003500360e1800d005705840a1400d8d6200340e18001004a231c0b9829f00760b7a012c00706220bba010c8830042003c0358025111a1ce4195802f0ecd0096010800f00d600444468007001e0004023832b000e1ce423084c300821a2434287670a9213fc25182570a8e02e40754021801e21b4035800103160084446818b037a05cc4404021800e011c02084c308c212d41118547005603fc1fd855d05f22f3c37c81ce803706242734011800e003c22c86b3030e01a41c7801b038600844db88c902e6019c0f9801713421b4c008836c8043001c0e18459071e1acc0c38001008e132c01088d302e60bdc45b4021800e0e3c0348001008e019c09f81dd03e6005c36980ed094e00b41b6823702660de402084610c8a30d200dc00708b20e3c00786b30002011c00d8c2f10f621b425f806703ba07cc440820500820be4104855d1c6500660038459030e00044be88d30c16006200dc007001e116401e860b10da0066359813f028e0e0421683cb0092030200ac459001e028a008c13300820822004c6b3028e112403383dd063e1e04004400f801e08bc00a800f0022006400d809311a634c445c401b8ba60d0c00381b5016d00664368011802a0044358800f002e00640f6807b1a6221ca00cc0110002005400b8c1b001e006c0038433002e174c1a18001008e07cc0c58365033e06e40c185851a5e033c108811709fe1524385802500c6128400c84dc8037005400b807f0002003c1a1897d123207cc0c58ba106ca13fc20f81b9030600642924015801e08bc008800f10e222dc000801b0aca005400ec00709821c6c1b984330c0e07b419585150cb219446a78bad0116161437181a10f1a35dc69d401b800225f400081f303160054698832b0a2a24643b4833d0c9a00fc1774015800e062c0f981b505de05bc02c806d046a0a0c05940118022003c1174011801e004400a8017003600744e88d31012624a200ec0070686005c2f58034803706d402d8458802b))) (q (q (ReplayFast.packedGroup 4 0x1c00088bb0272011c0058945006e005c21984c10d6206a414c84ff140218ac2bf81f70a920e0424080150c9d00360008943001a001c008800112860154023800b02160104469897d00ce077409f81f30982026c0508029001e26dc2638b208017002c00880011176004e0f288f680170004008800b096e0722005c00b00020044003875f108a22ec00b8139003a00040038017086622ec0f9892f0c0e1d7c23680190ca219646a7876d068a1ffc0094019800e00046fd8019127636f408f839d0702009c29b830502a6253c03980d280330044000804108c2131c77b848d024a194c29b8151129e02ec03e400b80de002a00bc0010022001c45d81391265003e00383b30c1601a403382ad027e07cc1c0809b078a16942168e690b01002e0088001001e116445d84170022000400381391266182c033892f0ebe0104034813f03e6074c0a28023013a026c4a788bf0e12137c00585151a6228bc5d6876912261cec0a480d91716103c200400b8022000400381f300ce01040a281d3129e137c09c8933125e1d7c0058305122637ec332873f081e052a007c00108b21d7c30f8001001e22ea00ac5d5143900460008874801f001c3588067008201a40a3813f03e60ab409e80a104121b4c2268081010900360328037001312940d74001801e) (ReplayFast.packedGroup 3 0x400489451b1e0722004c001001a019401b80091285003600088bb000200444a2800f1286003407e82d90016004415681dd018205cc02c8936802700040088a2f0179003e0008943001a22ec0088067055a04fc03c80ed06f1003600088f680170224002c00b000a14ac0e340058022000445d80130002004400584d1008200cc4a28017117624bc00688f7048e0204007800506a6033c03881251b01003e00080111176002c26888f7048e010401989451286019c03c82b101da22fc6c08a19182e033a006c0110002002c020826309a222ec33484b508a21c2c232813702360de40f7820b048e23da005c00d0022)) (q (ReplayFast.packedGroup 2 0x4003800b001225142ca892f0e36000c009800d068a23dc25985d3040624cc1d984b10ca2014a006c0070002004400580030012251438d8739068a23dc32f84b30f6a06ac4998173055202c2001c001128a003400080070016002428684bd1742244c4978607068a23dc598816505ce000a006c00b0022) (q (ReplayFast.packedGroup 1 0x35c1a288f70966003449987b5147a3ad2006c011009e03d410140058002002c0f9800303c600dc0328345163e1dec27f8631015e0d2a001c0050022) (ReplayFast.packedGroup 0 0x222ec00380010016000c01b80650012078c0f980050376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477328 : (runProg 6 (evenMask 217) (s2477328,get4 s2477328 0) p2477328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h26 h28 h58 h60 h64 h90 h94 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u28 (R u26 Z1398 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1407 26) 28) 60)
  have u20 := (R u60 (R u28 (R u26 Z1409 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1410 26) 28) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2477328 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z915 u90 90),(R u37 Z1908 37),Z2648⟩,⟨⟨(R u71 Z321 71),(R Z3951 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),Z2154,Z2802⟩,⟨⟨Z525,(R Z4040 u27 27),Z525,Z525⟩,(R Z1390 u92 92),Z2330,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z714 7),Z4114,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1712,(R (R Z2458 u64 64) u176 176),Z3225⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,(R u37 (R u7 Z1973 7) 37),Z2685⟩,⟨⟨(R u71 Z362 71),Z3969,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1175 71),Z2217,Z2841⟩,⟨⟨Z585,Z4057,Z585,Z585⟩,(R Z1497 u94 94),Z2359,(R u57 Z3011 57)⟩,⟨⟨Z762,Z4132,Z762,Z762⟩,Z1755,Z2486,Z3263⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3907,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1023,Z2053,(R u101 Z2734 101)⟩,⟨⟨(R u65 Z424 65),(R Z3987 u20 20),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1225,(R u60 Z2240 60),Z2887⟩,⟨⟨Z629,(R Z4074 u32 32),Z629,Z629⟩,Z1585,Z2378,(R u57 Z3116 57)⟩,⟨⟨Z802,Z4151,Z802,Z802⟩,Z1818,Z2551,Z3317⟩⟩,⟨⟨⟨Z188,Z3929,Z188,Z188⟩,Z1105,(R u121 Z2093 121),Z2781⟩,⟨⟨Z473,(R Z4006 u22 22),Z473,Z473⟩,(R u28 (R u26 Z1290 26) 28),(R u37 Z2278 37),(R u57 Z2922 57)⟩,⟨⟨Z679,Z4093,Z679,Z679⟩,Z1642,Z2414,Z3178⟩,⟨(R u65 Z853 65),Z1870,Z2593,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z938 u20 20) u27 27),(R u101 Z1932 101),Z2653⟩,⟨⟨(R u71 Z330 71),(R Z3955 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),Z2165,Z2811⟩,⟨⟨Z535,(R Z4044 u27 27),Z535,Z535⟩,Z1447,Z2339,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z725 7),Z4118,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1728,Z2464,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1000,(R u101 (R u71 Z1999 71) 101),(R Z2694 u124 124)⟩,⟨⟨(R u71 Z367 71),Z3973,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,Z2221,Z2855⟩,⟨⟨(R Z595 u92 92),Z4061,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1510,Z2366,(R u121 Z3038 121)⟩,⟨⟨Z787,Z4136,Z787,Z787⟩,Z1759,(R u57 Z2493 57),Z3298⟩⟩,⟨⟨⟨Z141,Z3912,Z141,Z141⟩,Z1051,Z2057,(R u101 Z2745 101)⟩,⟨⟨(R u65 Z431 65),(R Z3991 u20 20),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1235,Z2254,Z2899⟩,⟨⟨Z644,Z4079,Z644,Z644⟩,Z1590,Z2382,(R u57 Z3124 57)⟩,⟨⟨Z808,Z4157,Z808,Z808⟩,(R Z1843 u164 164),(R (R Z2565 u58 58) u178 178),Z3324⟩⟩,⟨⟨⟨Z284,Z3938,Z284,Z284⟩,Z1115,(R u121 Z2106 121),Z2788⟩,⟨⟨Z484,(R Z4010 u22 22),Z484,Z484⟩,(R u28 (R u26 Z1302 26) 28),(R Z2299 u173 173),(R u57 Z2926 57)⟩,⟨⟨Z685,Z4100,Z685,Z685⟩,(R (R Z1655 u92 92) u94 94),Z2424,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u26 Z873 26),(R u101 Z1889 101),(R Z2618 u179 179),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R u101 Z1936 101),(R u60 Z2661 60)⟩,⟨⟨Z334,(R Z3960 u20 20),Z334,Z334⟩,(R u71 Z1161 71),Z2169,Z2824⟩,⟨⟨Z545,(R Z4049 u27 27),Z545,Z545⟩,(R Z1472 u157 157),Z2343,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z740 71),Z4122,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1735,Z2476,Z3247⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3896 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1009,Z2025,(R u37 Z2703 37)⟩,⟨⟨Z386,Z3978,Z386,Z386⟩,Z1215,Z2225,Z2859⟩,⟨⟨Z599,(R Z4066 u32 32),Z599,Z599⟩,Z1568,Z2370,(R Z3050 u124 124)⟩,⟨⟨Z794,Z4141,Z794,Z794⟩,Z1765,(R u121 Z2516 121),Z3305⟩⟩,⟨⟨⟨Z180,Z3919,Z180,Z180⟩,Z1058,Z2061,Z2755⟩,⟨⟨Z447,(R Z3995 u20 20),Z447,Z447⟩,(R u57 Z1253 57),Z2262,Z2906⟩,⟨⟨(R Z651 u69 69),Z4085,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1595,Z2389,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z823 1),Z4163,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1856,Z2577,Z3351⟩⟩,⟨⟨⟨Z289,(R (R Z3943 u12 12) u27 27),Z289,Z289⟩,(R Z1124 u94 94),Z2126,Z2793⟩,⟨⟨(R Z491 u90 90),(R Z4015 u22 22),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1379,(R u101 Z2311 101),(R u121 Z2931 121)⟩,⟨⟨(R Z699 u94 94),Z4105,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u37 (R u1 Z1666 1) 37),Z2433,Z3195⟩,⟨Z894,(R u101 Z1895 101),Z2639,Z3524⟩⟩⟩,⟨⟨⟨⟨Z35,Z3752,Z35,Z35⟩,Z958,(R u101 Z1940 101),Z2677⟩,⟨⟨(R u7 Z342 7),(R Z3965 u32 32),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1169 71),(R Z2194 u171 171),Z2834⟩,⟨⟨Z577,Z4053,Z577,Z577⟩,Z1493,Z2348,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z748 71),Z4128,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1751,Z2482,Z3259⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3900 u20 20),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1019,Z2048,(R u37 Z2716 37)⟩,⟨⟨(R u65 Z415 65),(R Z3983 u20 20),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1221,(R u60 Z2231 60),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z621 u5 5),(R Z4070 u32 32),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1581,Z2374,(R u57 Z3106 57)⟩,⟨⟨Z798,Z4146,Z798,Z798⟩,Z1799,(R u121 Z2529 121),(R Z3312 u124 124)⟩⟩,⟨⟨⟨Z184,Z3924,Z184,Z184⟩,(R Z1072 u69 69),(R u57 Z2074 57),Z2767⟩,⟨⟨(R u26 Z460 26),(R Z4001 u22 22),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u121 Z1277 121),(R Z2272 u124 124),Z2910⟩,⟨⟨Z659,Z4089,Z659,Z659⟩,Z1603,Z2404,(R u121 Z3149 121)⟩,⟨(R u65 Z845 65),Z1866,Z2589,Z3385⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3947 u12 12),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1128 u94 94),(R (R Z2141 u58 58) u170 170),Z2797⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4036 u27 27),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,Z1386,(R u101 Z2320 101),(R u121 Z2935 121)⟩,⟨⟨(R Z703 u94 94),Z4109,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u101 (R u65 Z1692 65) 101),Z2439,(R Z3208 u94 94)⟩,⟨Z906,(R u101 Z1901 101),Z2644,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3635,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z916 u90 90),(R u37 Z1910 37),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z322 71),(R Z3952 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1143 7),Z2156,Z2806⟩,⟨⟨Z526,(R Z4041 u27 27),Z526,Z526⟩,(R Z1391 u92 92),Z2332,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z720 7),Z4115,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1723,(R (R Z2460 u64 64) u176 176),Z3231⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u37 (R u7 Z1974 7) 37),Z2686⟩,⟨⟨(R u71 Z364 71),Z3970,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1177,Z2218,Z2843⟩,⟨⟨Z587,Z4058,Z587,Z587⟩,(R Z1498 u94 94),Z2361,(R u57 Z3013 57)⟩,⟨⟨Z773,Z4133,Z773,Z773⟩,Z1756,Z2487,Z3292⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1034,Z2054,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z427 65),(R Z3988 u20 20),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1226,Z2250,Z2890⟩,⟨⟨Z631,(R Z4075 u32 32),Z631,Z631⟩,Z1586,Z2379,(R u57 Z3117 57)⟩,⟨⟨Z803,Z4152,Z803,Z803⟩,Z1819,Z2560,Z3318⟩⟩,⟨⟨⟨Z189,Z3930,Z189,Z189⟩,Z1106,(R u121 Z2096 121),Z2783⟩,⟨⟨Z477,(R Z4007 u22 22),Z477,Z477⟩,(R u26 Z1296 26),(R u37 Z2285 37),(R u57 Z2923 57)⟩,⟨⟨Z680,Z4094,Z680,Z680⟩,Z1652,Z2418,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z856 65),(R u37 Z1875 37),Z2594,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,(R u101 Z1933 101),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z331 71),(R Z3956 u12 12),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1149 7),Z2166,Z2813⟩,⟨⟨Z538,(R Z4045 u27 27),Z538,Z538⟩,(R Z1469 u157 157),Z2340,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z733 71),Z4119,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1729,Z2472,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1002,(R u101 (R u71 Z2000 71) 101),(R Z2697 u124 124)⟩,⟨⟨(R u71 Z368 71),Z3974,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,Z2222,Z2856⟩,⟨⟨(R Z596 u92 92),Z4063,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u26 Z1519 26),Z2367,(R u121 Z3039 121)⟩,⟨⟨Z788,Z4138,Z788,Z788⟩,Z1760,(R u57 Z2497 57),Z3299⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3913,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1053,Z2058,Z2748⟩,⟨⟨Z436,(R Z3992 u20 20),Z436,Z436⟩,(R u57 (R u26 Z1242 26) 57),Z2256,Z2901⟩,⟨⟨(R Z647 u69 69),Z4080,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1591,Z2383,(R u121 Z3132 121)⟩,⟨⟨Z811,Z4158,Z811,Z811⟩,(R Z1844 u164 164),(R (R Z2567 u58 58) u178 178),Z3325⟩⟩,⟨⟨⟨Z285,(R Z3939 u12 12),Z285,Z285⟩,Z1118,Z2112,Z2790⟩,⟨⟨(R Z487 u90 90),(R Z4011 u22 22),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u26 Z1305 26),(R u101 Z2304 101),(R u57 Z2927 57)⟩,⟨⟨Z687,Z4102,Z687,Z687⟩,(R Z1656 u94 94),Z2427,Z3186⟩,⟨(R u26 Z884 26),(R u101 Z1890 101),(R Z2619 u179 179),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R u101 Z1937 101),(R u60 Z2664 60)⟩,⟨⟨(R u7 Z339 7),(R Z3961 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1163 71),Z2170,Z2829⟩,⟨⟨Z573,(R Z4050 u32 32),Z573,Z573⟩,(R Z1473 u157 157),Z2344,(R u121 Z2980 121)⟩,⟨⟨(R u71 Z742 71),Z4123,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1737,Z2477,Z3253⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3897,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1012,Z2028,(R u37 Z2706 37)⟩,⟨⟨(R u1 Z392 1),Z3979,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1217,(R u60 Z2226 60),Z2862⟩,⟨⟨Z605,(R Z4067 u32 32),Z605,Z605⟩,Z1569,Z2371,(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨Z795,Z4142,Z795,Z795⟩,Z1773,(R u121 Z2519 121),Z3306⟩⟩,⟨⟨⟨Z181,Z3920,Z181,Z181⟩,Z1062,Z2064,Z2758⟩,⟨⟨(R u26 Z450 26),(R Z3997 u20 20),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u57 Z1254 57),Z2264,Z2907⟩,⟨⟨Z652,Z4086,Z652,Z652⟩,Z1597,Z2392,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z830 1),Z4164,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1861,Z2580,Z3353⟩⟩,⟨⟨⟨Z290,(R Z3944 u12 12),Z290,Z290⟩,Z1125,Z2135,Z2794⟩,⟨⟨(R Z492 u90 90),(R Z4016 u22 22),(R Z492 u90 90),(R Z492 u90 90)⟩,Z1381,(R u101 Z2313 101),(R u121 Z2932 121)⟩,⟨⟨Z700,Z4106,Z700,Z700⟩,(R u37 (R u1 Z1672 1) 37),Z2434,Z3205⟩,⟨Z897,(R u101 Z1896 101),Z2641,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,Z961,(R u101 Z1941 101),Z2679⟩,⟨⟨(R u7 Z343 7),Z3966,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1171 71),(R Z2195 u171 171),Z2836⟩,⟨⟨Z579,Z4054,Z579,Z579⟩,(R Z1494 u94 94),Z2349,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z751 71),Z4129,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1752,Z2483,Z3260⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3902 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1020 u92 92),Z2049,(R u37 Z2719 37)⟩,⟨⟨(R u65 Z418 65),(R (R Z3984 u20 20) u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1222,Z2234,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z625 u5 5),(R Z4071 u32 32),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1582,Z2375,(R u57 Z3110 57)⟩,⟨⟨Z799,Z4147,Z799,Z799⟩,Z1813,(R u121 Z2532 121),(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z185,Z3925,Z185,Z185⟩,(R Z1073 u69 69),(R u57 Z2076 57),Z2770⟩,⟨⟨(R Z462 u12 12),(R (R Z4002 u22 22) u32 32),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u121 Z1279 121),(R Z2274 u124 124),Z2911⟩,⟨⟨Z668,Z4090,Z668,Z668⟩,Z1604,Z2406,(R u121 Z3150 121)⟩,⟨(R u65 Z847 65),Z1867,Z2590,Z3386⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3948 u12 12),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1129,(R (R Z2142 u58 58) u170 170),Z2798⟩,⟨⟨Z520,(R Z4037 u27 27),Z520,Z520⟩,Z1387,(R u101 Z2322 101),(R u121 Z2936 121)⟩,⟨⟨(R Z704 u94 94),Z4110,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u101 (R u65 Z1698 65) 101),Z2444,(R Z3209 u94 94)⟩,⟨Z909,(R u101 (R Z1904 u69 69) 101),Z2645,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,(R u37 Z1911 37),Z2650⟩,⟨⟨(R u71 Z327 71),(R Z3953 u12 12),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1145 7),Z2161,Z2807⟩,⟨⟨Z529,(R Z4042 u27 27),Z529,Z529⟩,(R Z1392 u92 92),Z2333,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z722 7),Z4116,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1724,(R (R Z2461 u64 64) u176 176),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,Z997,(R u101 (R u71 Z1988 71) 101),Z2689⟩,⟨⟨(R u71 Z365 71),Z3971,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,Z2219,Z2850⟩,⟨⟨Z590,Z4059,Z590,Z590⟩,(R u26 Z1506 26),Z2362,(R u121 Z3036 121)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4134,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1757,Z2488,Z3293⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3909 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1046 u5 5) u22 22),Z2055,(R u101 Z2740 101)⟩,⟨⟨(R u65 Z428 65),(R Z3989 u20 20),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1227,Z2251,Z2895⟩,⟨⟨Z635,(R Z4077 u32 32),Z635,Z635⟩,Z1588,Z2380,(R u57 Z3118 57)⟩,⟨⟨Z804,Z4153,Z804,Z804⟩,(R Z1839 u164 164),(R (R Z2562 u58 58) u178 178),Z3321⟩⟩,⟨⟨⟨Z190,Z3932,Z190,Z190⟩,Z1108,(R u121 Z2100 121),Z2784⟩,⟨⟨Z479,(R Z4008 u22 22),Z479,Z479⟩,(R u28 (R u26 Z1299 26) 28),(R u37 Z2290 37),(R u57 Z2924 57)⟩,⟨⟨Z682,Z4096,Z682,Z682⟩,(R (R Z1653 u92 92) u94 94),Z2420,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z859,(R u37 Z1876 37),(R Z2615 u179 179),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R u101 Z1934 101),(R u60 Z2658 60)⟩,⟨⟨(R u71 Z332 71),(R Z3958 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1151 u151 151),Z2167,Z2815⟩,⟨⟨Z540,(R Z4046 u27 27),Z540,Z540⟩,(R Z1470 u157 157),Z2341,(R u121 Z2945 121)⟩,⟨⟨(R u71 Z736 71),Z4120,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1732,Z2473,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1003,Z2011,(R Z2698 u124 124)⟩,⟨⟨(R u71 Z369 71),Z3975,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,Z2223,Z2857⟩,⟨⟨(R Z597 u92 92),Z4064,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1524 u22 22) u32 32),Z2368,(R u121 Z3040 121)⟩,⟨⟨Z790,Z4139,Z790,Z790⟩,Z1761,(R u57 Z2499 57),Z3300⟩⟩,⟨⟨⟨Z178,Z3914,Z178,Z178⟩,Z1054,Z2059,Z2753⟩,⟨⟨Z440,(R Z3993 u20 20),Z440,Z440⟩,(R u57 (R u26 Z1244 26) 57),Z2258,Z2902⟩,⟨⟨(R Z649 u69 69),Z4083,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1592,Z2385,(R u121 Z3136 121)⟩,⟨⟨(R u1 Z817 1),Z4160,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1845,Z2568,Z3327⟩⟩,⟨⟨⟨Z287,(R (R Z3940 u12 12) u20 20),Z287,Z287⟩,Z1121,Z2117,Z2791⟩,⟨⟨(R Z489 u90 90),(R Z4012 u22 22),(R Z489 u90 90),(R Z489 u90 90)⟩,(R (R (R u26 Z1313 26) u58 58) u154 154),(R u101 Z2307 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z691,Z4103,Z691,Z691⟩,(R Z1657 u92 92),Z2430,Z3187⟩,⟨(R (R Z887 u20 20) u22 22),(R u101 Z1891 101),Z2627,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,(R u101 Z1938 101),Z2674⟩,⟨⟨(R u7 Z340 7),(R Z3963 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),(R Z2191 u171 171),Z2832⟩,⟨⟨Z574,Z4051,Z574,Z574⟩,Z1487,Z2345,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R u71 Z745 71),Z4124,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1749,Z2478,Z3257⟩⟩,⟨⟨⟨Z87,Z3898,Z87,Z87⟩,(R Z1017 u92 92),Z2029,(R u37 Z2710 37)⟩,⟨⟨(R u1 Z398 1),(R (R Z3980 u20 20) u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1219,Z2228,Z2869⟩,⟨⟨Z609,(R Z4068 u32 32),Z609,Z609⟩,(R (R Z1574 u27 27) u32 32),Z2372,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z796,Z4143,Z796,Z796⟩,Z1788,(R u121 Z2523 121),Z3310⟩⟩,⟨⟨⟨Z182,Z3921,Z182,Z182⟩,Z1064,(R u57 Z2067 57),Z2764⟩,⟨⟨(R u26 Z457 26),(R Z3998 u20 20),(R u26 Z457 26),(R u26 Z457 26)⟩,(R u121 Z1274 121),Z2267,Z2908⟩,⟨⟨Z653,Z4087,Z653,Z653⟩,Z1598,Z2394,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z840 65),Z4167,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1864,Z2587,Z3382⟩⟩,⟨⟨⟨Z293,(R (R Z3945 u12 12) u32 32),Z293,Z293⟩,(R Z1126 u94 94),(R (R Z2138 u58 58) u170 170),Z2795⟩,⟨⟨Z493,(R Z4034 u27 27),Z493,Z493⟩,Z1384,(R u101 Z2316 101),(R u121 Z2933 121)⟩,⟨⟨(R Z701 u94 94),Z4107,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u37 (R u1 Z1677 1) 37),Z2435,(R Z3206 u94 94)⟩,⟨Z902,(R u101 Z1898 101),Z2642,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,Z964,(R u37 (R u7 Z1962 7) 37),Z2680⟩,⟨⟨(R u7 Z344 7),Z3967,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1172 71),Z2201,Z2837⟩,⟨⟨Z581,Z4055,Z581,Z581⟩,(R Z1495 u94 94),Z2356,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z754,Z4130,Z754,Z754⟩,Z1753,Z2484,Z3261⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3905 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1021 u92 92),Z2051,(R Z2722 u181 181)⟩,⟨⟨(R u65 Z421 65),(R Z3985 u20 20),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1223,(R u60 Z2235 60),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z626,(R Z4072 u32 32),Z626,Z626⟩,Z1583,Z2376,(R u57 Z3111 57)⟩,⟨⟨Z800,Z4148,Z800,Z800⟩,Z1814,Z2537,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z186,Z3926,Z186,Z186⟩,(R Z1074 u69 69),(R u57 Z2080 57),(R Z2776 u22 22)⟩,⟨⟨Z467,(R Z4004 u22 22),Z467,Z467⟩,(R u121 Z1280 121),(R Z2275 u124 124),(R u57 Z2919 57)⟩,⟨⟨(R Z677 u142 142),Z4091,(R Z677 u142 142),(R Z677 u142 142)⟩,Z1605,Z2409,Z3155⟩,⟨(R u65 Z849 65),Z1868,Z2591,Z3388⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3949 u12 12),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),(R (R Z2143 u58 58) u170 170),Z2799⟩,⟨⟨Z522,(R Z4038 u27 27),Z522,Z522⟩,(R Z1388 u92 92),Z2325,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z710 7),Z4112,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2450,(R Z3210 u94 94)⟩,⟨(R Z912 u90 90),Z1905,Z2646,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,Z930,(R u37 Z1913 37),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z328 71),(R Z3954 u12 12),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1146 7),Z2164,Z2808⟩,⟨⟨Z531,(R Z4043 u27 27),Z531,Z531⟩,Z1393,Z2335,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z723 7),Z4117,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1726,Z2463,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,Z999,(R u101 (R u71 Z1997 71) 101),Z2692⟩,⟨⟨(R u71 Z366 71),Z3972,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1203 u20 20) u22 22) u32 32),Z2220,Z2853⟩,⟨⟨(R Z593 u92 92),Z4060,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u26 Z1507 26),Z2365,(R u121 Z3037 121)⟩,⟨⟨Z785,Z4135,Z785,Z785⟩,Z1758,(R u57 Z2490 57),Z3294⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3910 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1050,Z2056,(R u101 Z2742 101)⟩,⟨⟨(R u65 Z430 65),(R Z3990 u20 20),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1228,Z2253,Z2896⟩,⟨⟨Z637,(R Z4078 u32 32),Z637,Z637⟩,Z1589,Z2381,(R u57 Z3123 57)⟩,⟨⟨Z806,Z4154,Z806,Z806⟩,(R Z1842 u164 164),(R (R Z2563 u58 58) u178 178),Z3322⟩⟩,⟨⟨⟨Z247,Z3936,Z247,Z247⟩,Z1112,(R u121 Z2102 121),Z2786⟩,⟨⟨Z481,(R Z4009 u22 22),Z481,Z481⟩,(R u28 (R u26 Z1300 26) 28),(R u37 Z2291 37),(R u57 Z2925 57)⟩,⟨⟨Z683,Z4099,Z683,Z683⟩,(R (R Z1654 u92 92) u94 94),Z2421,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),(R Z2616 u179 179),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,(R u101 Z1935 101),Z2659⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3959 u12 12),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1158 71),Z2168,Z2817⟩,⟨⟨Z541,(R Z4048 u27 27),Z541,Z541⟩,(R Z1471 u157 157),Z2342,(R u121 Z2977 121)⟩,⟨⟨(R u71 Z739 71),Z4121,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1734,Z2475,Z3246⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3895 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1008,Z2022,Z2700⟩,⟨⟨(R u71 Z370 71),Z3976,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1213,Z2224,Z2858⟩,⟨⟨(R Z598 u92 92),(R Z4065 u32 32),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1553,Z2369,(R u121 Z3041 121)⟩,⟨⟨Z791,Z4140,Z791,Z791⟩,Z1763,(R u57 Z2503 57),Z3304⟩⟩,⟨⟨⟨Z179,Z3916,Z179,Z179⟩,Z1056,Z2060,Z2754⟩,⟨⟨(R u26 Z446 26),(R Z3994 u20 20),(R u26 Z446 26),(R u26 Z446 26)⟩,(R u57 (R u26 Z1245 26) 57),Z2260,Z2904⟩,⟨⟨(R Z650 u69 69),Z4084,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1594,Z2388,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z821 1),Z4161,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1852,Z2570,Z3328⟩⟩,⟨⟨⟨Z288,(R (R Z3941 u12 12) u22 22),Z288,Z288⟩,(R Z1123 u94 94),Z2124,Z2792⟩,⟨⟨(R Z490 u90 90),(R Z4013 u22 22),(R Z490 u90 90),(R Z490 u90 90)⟩,Z1378,(R u101 Z2310 101),(R u121 Z2930 121)⟩,⟨⟨Z696,Z4104,Z696,Z696⟩,(R (R Z1658 u92 92) u94 94),Z2432,Z3192⟩,⟨Z891,(R u101 Z1892 101),Z2630,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3703,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,(R u101 Z1939 101),Z2676⟩,⟨⟨(R u7 Z341 7),Z3964,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),(R Z2193 u171 171),Z2833⟩,⟨⟨Z576,Z4052,Z576,Z576⟩,Z1490,Z2346,Z2999⟩,⟨⟨(R u71 Z746 71),Z4125,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1750,Z2479,Z3258⟩⟩,⟨⟨⟨Z88,(R Z3899 u20 20),Z88,Z88⟩,(R Z1018 u92 92),Z2031,(R u37 Z2712 37)⟩,⟨⟨(R u1 Z405 1),(R (R Z3982 u20 20) u27 27),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1220,(R u60 Z2229 60),Z2875⟩,⟨⟨(R Z620 u5 5),(R Z4069 u32 32),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1580,Z2373,Z3105⟩,⟨⟨Z797,Z4145,Z797,Z797⟩,Z1791,(R u121 Z2525 121),(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z183,Z3922,Z183,Z183⟩,(R Z1070 u69 69),(R u57 Z2070 57),Z2765⟩,⟨⟨(R u26 Z459 26),(R (R Z4000 u22 22) u27 27),(R u26 Z459 26),(R u26 Z459 26)⟩,(R u121 Z1276 121),(R Z2270 u124 124),Z2909⟩,⟨⟨Z656,Z4088,Z656,Z656⟩,Z1600,Z2401,(R u121 Z3144 121)⟩,⟨(R u65 Z843 65),Z1865,Z2588,Z3384⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3946 u12 12),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1127 u94 94),(R (R Z2140 u58 58) u170 170),Z2796⟩,⟨⟨Z506,(R (R Z4035 u27 27) u32 32),Z506,Z506⟩,Z1385,(R u101 Z2317 101),(R u121 Z2934 121)⟩,⟨⟨(R Z702 u94 94),Z4108,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u37 (R u1 Z1678 1) 37),Z2437,(R Z3207 u94 94)⟩,⟨Z903,(R u101 Z1899 101),Z2643,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,Z966,(R u37 (R u7 Z1971 7) 37),Z2683⟩,⟨⟨(R u71 Z361 71),Z3968,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1174 71),Z2214,Z2839⟩,⟨⟨Z583,Z4056,Z583,Z583⟩,(R Z1496 u94 94),Z2358,(R u57 Z3010 57)⟩,⟨⟨Z758,Z4131,Z758,Z758⟩,Z1754,Z2485,Z3262⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3906 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1022 u92 92),Z2052,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z422 65),(R Z3986 u20 20),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1224,(R u60 Z2237 60),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z628,(R Z4073 u32 32),Z628,Z628⟩,Z1584,Z2377,(R u57 Z3112 57)⟩,⟨⟨Z801,Z4149,Z801,Z801⟩,Z1817,Z2541,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z187,Z3928,Z187,Z187⟩,(R Z1075 u69 69),Z2086,Z2780⟩,⟨⟨Z470,(R Z4005 u22 22),Z470,Z470⟩,(R u28 (R u26 Z1289 26) 28),Z2276,(R u57 Z2921 57)⟩,⟨⟨(R Z678 u142 142),Z4092,(R Z678 u142 142),(R Z678 u142 142)⟩,Z1641,Z2411,Z3158⟩,⟨(R u65 Z851 65),Z1869,Z2592,Z3390⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3950 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),Z2148,Z2800⟩,⟨⟨Z523,(R Z4039 u27 27),Z523,Z523⟩,(R Z1389 u92 92),Z2329,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z713 7),Z4113,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2456 u64 64) u176 176),Z3211⟩,⟨(R Z914 u90 90),(R u37 Z1907 37),Z2647,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477328 ok2477328)
