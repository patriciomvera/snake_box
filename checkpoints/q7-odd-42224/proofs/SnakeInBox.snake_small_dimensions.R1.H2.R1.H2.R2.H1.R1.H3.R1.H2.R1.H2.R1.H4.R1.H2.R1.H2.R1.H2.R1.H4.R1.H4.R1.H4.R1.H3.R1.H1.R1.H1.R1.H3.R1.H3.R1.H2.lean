import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2486810 : Store4 := (node (node (node (node (node (lf 1204357) (lf 3959857197) (lf 141304358887615) (lf 1204357)) (node (lf 117108525670533) (lf 1794253) (lf 139648446742556) (lf 117108525670533)) (node (lf 106113677861009) (lf 9298154428528259072156) (lf 106113677861009) (lf 106113677861009)) (node (lf 1062946280693907596) (lf 132507057823949) (lf 1062946280693907596) (lf 1062946280693907596))) (node (node (lf 10268844169) (lf 69823216672799) (lf 3350935) (lf 10268844169)) (node (lf 963870386419851410) (lf 62128917192777) (lf 138550948364346) (lf 963870386419851410)) (node (lf 15369347237) (lf 1153045214564941984) (lf 15369347237) (lf 15369347237)) (node (lf 62125695688749) (lf 140203773485287) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 1433759) (lf 140200551833759) (lf 3391845) (lf 1433759)) (node (lf 1286173) (lf 14899929286) (lf 138553901154406) (lf 1286173)) (node (lf 1035927981531652258) (lf 127558852591782) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 132504104607889) (lf 9445818463007429755056) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 84672462880915) (lf 125907571875973) (lf 3449251) (lf 84672462880915)) (node (lf 14966579355) (lf 14967070875) (lf 14966579355) (lf 14966579355)) (node (lf 129205167055019) (lf 1080992019110461640) (lf 129205167055019) (lf 129205167055019)) (node (lf 12752183462) (lf 7986667575) (lf 12752183462) (lf 12752183462)))) (node (node (node (lf 11074084997) (lf 8389091357) (lf 140754603065534) (lf 11074084997)) (node (lf 47832447000599) (lf 14027432133) (lf 1409068) (lf 47832447000599)) (node (lf 11208532131) (lf 123710025195735) (lf 11208532131) (lf 11208532131)) (node (lf 4228259887) (lf 130307497500845) (lf 4228259887) (lf 4228259887))) (node (node (lf 900803498022609028) (lf 140200686117051) (lf 3326223) (lf 900803498022609028)) (node (lf 720660063086346376) (lf 132506252353741) (lf 138551351017536) (lf 720660063086346376)) (node (lf 99517413499013) (lf 6913040483) (lf 99517413499013) (lf 99517413499013)) (node (lf 106114751783085) (lf 1974385) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 10805715085) (lf 1581121) (lf 3359079) (lf 10805715085)) (node (lf 121506572181645) (lf 6510272597) (lf 139654889193596) (lf 121506572181645)) (node (lf 15637815463) (lf 57731273498697) (lf 15637815463) (lf 15637815463)) (node (lf 1482805) (lf 2072805) (lf 1482805) (lf 1482805))) (node (node (lf 86321931657363) (lf 127008023060679) (lf 3416479) (lf 86321931657363)) (node (lf 88521357631641) (lf 139103322218715) (lf 88521357631641) (lf 88521357631641)) (node (lf 1053944579064422562) (lf 16040943787) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 31339772813337) (lf 8523833403) (lf 31339772813337) (lf 31339772813337)))) (node (node (node (lf 13221666949) (lf 8389140525) (lf 141304358904033) (lf 13221666949)) (node (lf 118208171548823) (lf 14832738501) (lf 105565196386356) (lf 118208171548823)) (node (lf 1351717) (lf 140202699612375) (lf 1351717) (lf 1351717)) (node (lf 11745452199) (lf 1957999) (lf 11745452199) (lf 11745452199))) (node (node (lf 112711552868493) (lf 140200686117039) (lf 3522869) (lf 112711552868493)) (node (lf 87971199090824) (lf 132505178546321) (lf 1638472) (lf 87971199090824)) (node (lf 11745419427) (lf 1062977070777794724) (lf 11745419427) (lf 11745419427)) (node (lf 12953460909) (lf 13577312605488510992432) (lf 12953460909) (lf 12953460909))) (node (node (lf 14026940553) (lf 140750441922736) (lf 3375473) (lf 14026940553)) (node (lf 990879889489084556) (lf 6510272537) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127554490237064) (lf 15638257893) (lf 127554490237064) (lf 127554490237064)) (node (lf 12148048020) (lf 1876149) (lf 12148048020) (lf 12148048020))) (node (node (lf 117108525670547) (lf 1646665) (lf 3383707) (lf 117108525670547)) (node (lf 123705863954585) (lf 123709890928797) (lf 123705863954585) (lf 123705863954585)) (node (lf 7315234853) (lf 62129722662957) (lf 7315234853) (lf 7315234853)) (node (lf 12752216218) (lf 140754468831452) (lf 12752216218) (lf 12752216218)))) (node (node (node (lf 9731907717) (lf 8389042205) (lf 141304224686273) (lf 9731907717)) (node (lf 118209782210711) (lf 15906480269) (lf 1490998) (lf 118209782210711)) (node (lf 15369281699) (lf 6510321745) (lf 15369281699) (lf 15369281699)) (node (lf 16040452263) (lf 140203907735787) (lf 16040452263) (lf 16040452263))) (node (node (lf 918828892453707908) (lf 140200551866551) (lf 3342663) (lf 918828892453707908)) (node (lf 120407060603027) (lf 1744981) (lf 1835104) (lf 120407060603027)) (node (lf 15503581351) (lf 108203214755541699262988326) (lf 15503581351) (lf 15503581351)) (node (lf 132504104607917) (lf 9445818464107210014896) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 7674638256168252833928) (lf 140750441808032) (lf 3482023) (lf 7674638256168252833928)) (node (lf 10805829783) (lf 5704851481) (lf 10805829783) (lf 10805829783)) (node (lf 102815948431523) (lf 132506789388489) (lf 102815948431523) (lf 102815948431523)) (node (lf 93696104703966975552176150) (lf 8523800663) (lf 93696104703966975552176150) (lf 93696104703966975552176150))) (node (node (lf 99516071190661) (lf 1044945627757707400) (lf 102265050841116) (lf 99516071190661)) (node (lf 123705863938201) (lf 121510330736797) (lf 123705863938201) (lf 123705863938201)) (node (lf 130303739076749) (lf 132507057873069) (lf 130303739076749) (lf 130303739076749)) (node (lf 4362559541) (lf 14093884496544902398014) (lf 4362559541) (lf 4362559541))))) (node (node (node (node (lf 1335429) (lf 3959857181) (lf 141304358756543) (lf 1335429)) (node (lf 7822230218758660702340) (lf 1925325) (lf 98967589650476) (lf 7822230218758660702340)) (node (lf 123705863905425) (lf 69825498701915) (lf 123705863905425) (lf 123705863905425)) (node (lf 1062944631225090188) (lf 139104396091597) (lf 1062944631225090188) (lf 1062944631225090188))) (node (node (lf 110511187435657) (lf 106115691405495) (lf 3547567) (lf 110511187435657)) (node (lf 1253401) (lf 62128917192721) (lf 139650460008506) (lf 1253401)) (node (lf 12148056197) (lf 9445746397716005126304) (lf 12148056197) (lf 12148056197)) (node (lf 62126769446957) (lf 140203773452463) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 11678236816) (lf 7084410014100092207262) (lf 3424613) (lf 11678236816)) (node (lf 88521223397517) (lf 14899929238) (lf 1966192) (lf 88521223397517)) (node (lf 11879637157) (lf 130857387475110) (lf 11879637157) (lf 11879637157)) (node (lf 3691421747) (lf 1007735) (lf 3691421747) (lf 3691421747))) (node (node (lf 46731190542357) (lf 1026937276964839556) (lf 3187075) (lf 46731190542357)) (node (lf 12819095703) (lf 122060556427418) (lf 12819095703) (lf 12819095703)) (node (lf 129205167022243) (lf 109412288176133265261609002) (lf 129205167022243) (lf 129205167022243)) (node (lf 12752183446) (lf 8523849851) (lf 12752183446) (lf 12752183446)))) (node (node (node (lf 13221568645) (lf 4362510381) (lf 140754602934462) (lf 13221568645)) (node (lf 100615582834835) (lf 14832771277) (lf 138550008840236) (lf 100615582834835)) (node (lf 11476967587) (lf 140202833862875) (lf 11476967587) (lf 11476967587)) (node (lf 7449485359) (lf 139104127393965) (lf 7449485359) (lf 7449485359))) (node (node (lf 86321394720901) (lf 106115691372719) (lf 3178801) (lf 86321394720901)) (node (lf 87971199107220) (lf 123709085556881) (lf 139650862661696) (lf 87971199107220)) (node (lf 8412526040113556504708) (lf 13134568226422340206660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953460911) (lf 62129856716849) (lf 12953460911) (lf 12953460911))) (node (node (lf 14026940557) (lf 141300197744817) (lf 3424615) (lf 14026940557)) (node (lf 720662262378037388) (lf 5839167561) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96768164659336) (lf 62129454227529) (lf 96768164659336) (lf 96768164659336)) (node (lf 3825639461) (lf 2072789) (lf 3825639461) (lf 3825639461))) (node (node (lf 99516071190675) (lf 14362935495) (lf 3441021) (lf 99516071190675)) (node (lf 106113677910173) (lf 123709890977949) (lf 106113677910173) (lf 106113677910173)) (node (lf 1417261) (lf 130857723322538) (lf 1417261) (lf 1417261)) (node (lf 1531963) (lf 2072701) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13221798021) (lf 8389140509) (lf 141304358904001) (lf 13221798021)) (node (lf 118209782161559) (lf 15906480325) (lf 1474612) (lf 118209782161559)) (node (lf 55528894341157) (lf 140202699579551) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226795) (lf 69826572574823) (lf 12819226795) (lf 12819226795))) (node (node (lf 95118293049477) (lf 140200686117023) (lf 3359031) (lf 95118293049477)) (node (lf 87421711769747) (lf 132506252353681) (lf 117661971955796) (lf 87421711769747)) (node (lf 12282290339) (lf 1892455) (lf 12282290339) (lf 12282290339)) (node (lf 11879686289) (lf 13577312604388730732592) (lf 11879686289) (lf 11879686289))) (node (node (lf 11879587985) (lf 140750441922720) (lf 3408241) (lf 11879587985)) (node (lf 990878240020267148) (lf 5839069209) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127555161342088) (lf 132506789404873) (lf 127555161342088) (lf 127555161342088)) (node (lf 1499191) (lf 1745077) (lf 1499191) (lf 1499191))) (node (node (lf 86321931657349) (lf 1044949476249747652) (lf 3441023) (lf 86321931657349)) (node (lf 123708011454623) (lf 139103322218701) (lf 123708011454623) (lf 123708011454623)) (node (lf 97318390292645) (lf 68726792429613) (lf 97318390292645) (lf 97318390292645)) (node (lf 104466155389082) (lf 2089087) (lf 104466155389082) (lf 104466155389082)))) (node (node (node (lf 10268778629) (lf 8388976669) (lf 141304224555201) (lf 10268778629)) (node (lf 819742003801809042) (lf 8707854109071898083468) (lf 138550679928886) (lf 819742003801809042)) (node (lf 99517413499043) (lf 141302345474257) (lf 99517413499043) (lf 99517413499043)) (node (lf 16040583343) (lf 140203907735783) (lf 16040583343) (lf 16040583343))) (node (node (lf 148437157003280) (lf 140200551866543) (lf 3195211) (lf 148437157003280)) (node (lf 120409073885339) (lf 12544200348022960848916) (lf 139653010145376) (lf 120409073885339)) (node (lf 15503646887) (lf 131407143297191) (lf 15503646887) (lf 15503646887)) (node (lf 12953460881) (lf 8892402629997261095088) (lf 12953460881) (lf 12953460881))) (node (node (lf 10134659219) (lf 55531042054213) (lf 3359091) (lf 10134659219)) (node (lf 12819112095) (lf 6510157849) (lf 12819112095) (lf 12819112095)) (node (lf 129204227498147) (lf 16175145189) (lf 129204227498147) (lf 129204227498147)) (node (lf 93696104730988573316399126) (lf 8523800631) (lf 93696104730988573316399126) (lf 93696104730988573316399126))) (node (node (lf 117108257235077) (lf 1044949476249747592) (lf 105563585773596) (lf 117108257235077)) (node (lf 106113677893777) (lf 139103053652125) (lf 106113677893777) (lf 106113677893777)) (node (lf 792728653582860428) (lf 130307900350637) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4362559533) (lf 14093884496544365527102) (lf 4362559533) (lf 4362559533))))) (node (node (node (node (lf 1335443) (lf 8389091381) (lf 140203773386943) (lf 1335443)) (node (lf 7822230220957683957892) (lf 1925339) (lf 102266124582956) (lf 7822230220957683957892)) (node (lf 123708011454617) (lf 69825498701911) (lf 123708011454617) (lf 123708011454617)) (node (lf 1062946280693858444) (lf 139104396091565) (lf 1062946280693858444) (lf 1062946280693858444))) (node (node (lf 13490069641) (lf 106115691405487) (lf 3162383) (lf 13490069641)) (node (lf 88520954929289) (lf 123709085556937) (lf 126456722931776) (lf 88520954929289)) (node (lf 15369412773) (lf 1153045214564843680) (lf 15369412773) (lf 15369412773)) (node (lf 11215908654132681342992) (lf 1144046262788374702) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 5436219409) (lf 9371810785588483047582) (lf 3457381) (lf 5436219409)) (node (lf 121506840682651) (lf 14430027926) (lf 2064508) (lf 121506840682651)) (node (lf 11208532105) (lf 1908841) (lf 11208532105) (lf 11208532105)) (node (lf 3959857203) (lf 811091) (lf 3959857203) (lf 3959857203))) (node (node (lf 46732801155093) (lf 56630687899719) (lf 3219847) (lf 46732801155093)) (node (lf 14966579351) (lf 68725987057749) (lf 14966579351) (lf 14966579351)) (node (lf 837765199746654370) (lf 16040960235) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12282282134) (lf 8523833451) (lf 12282282134) (lf 12282282134)))) (node (node (node (lf 10000375941) (lf 4362510365) (lf 141304359002337) (lf 10000375941)) (node (lf 118207768879251) (lf 15906513101) (lf 139649520484396) (lf 118207768879251)) (node (lf 11476983971) (lf 140202833862871) (lf 11476983971) (lf 11476983971)) (node (lf 12819243183) (lf 9298240007368016167116) (lf 12819243183) (lf 12819243183))) (node (node (lf 95117487743109) (lf 106115691372703) (lf 3375413) (lf 95117487743109)) (node (lf 84122707067016) (lf 132506252353737) (lf 116561655005256) (lf 84122707067016)) (node (lf 1368103) (lf 13134568226422340206628) (lf 1368103) (lf 1368103)) (node (lf 16174686383) (lf 62129722499121) (lf 16174686383) (lf 16174686383))) (node (node (lf 10805715081) (lf 141300197744801) (lf 3539303) (lf 10805715081)) (node (lf 8117288054694580748428) (lf 5839167513) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127555161342116) (lf 132506789404901) (lf 127555161342116) (lf 127555161342116)) (node (lf 11363446580124630417428) (lf 2072757) (lf 11363446580124630417428) (lf 11363446580124630417428))) (node (node (lf 117108257235091) (lf 15436677319) (lf 3473789) (lf 117108257235091)) (node (lf 123705863954589) (lf 121510733455517) (lf 123705863954589) (lf 123705863954589)) (node (lf 26941055131685) (lf 1941613) (lf 26941055131685) (lf 26941055131685)) (node (lf 105015911211163) (lf 1711436586065690716) (lf 105015911211163) (lf 105015911211163)))) (node (node (node (lf 7231862348606289805445) (lf 3557138461) (lf 141304358772929) (lf 7231862348606289805445)) (node (lf 100615985488019) (lf 15906611405) (lf 138550545711156) (lf 100615985488019)) (node (lf 11611185315) (lf 1843297) (lf 11611185315) (lf 11611185315)) (node (lf 16040452267) (lf 62129856897071) (lf 16040452267) (lf 16040452267))) (node (node (lf 112711552966797) (lf 105015911309487) (lf 3522871) (lf 112711552966797)) (node (lf 102815008792731) (lf 1080978823225868432) (lf 1736788) (lf 102815008792731)) (node (lf 15503515811) (lf 108203214782563847118798918) (lf 15503515811) (lf 15503515811)) (node (lf 16174686381) (lf 132507192107217) (lf 16174686381) (lf 16174686381))) (node (node (lf 14027071633) (lf 1153027620231053472) (lf 3441009) (lf 14027071633)) (node (lf 990879889489035404) (lf 6510256201) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127555161325704) (lf 16175145191) (lf 127555161325704) (lf 127555161325704)) (node (lf 93696104730989123407855654) (lf 138553767657652) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 99516339658901) (lf 936859236700815496) (lf 1245208) (lf 99516339658901)) (node (lf 88521223381137) (lf 123709890863261) (lf 88521223381137) (lf 88521223381137)) (node (lf 130303739125925) (lf 132507057873125) (lf 130303739125925) (lf 130303739125925)) (node (lf 12550750362) (lf 14093884496544902529118) (lf 12550750362) (lf 12550750362)))) (node (node (node (lf 110511187370117) (lf 1564735) (lf 141303419248833) (lf 110511187370117)) (node (lf 963857191877664914) (lf 1712209) (lf 105565599039546) (lf 963857191877664914)) (node (lf 12148121765) (lf 1153045214564942032) (lf 12148121765) (lf 12148121765)) (node (lf 8781505959783715651750) (lf 132507192058031) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 1302673) (lf 140200551866527) (lf 3424597) (lf 1302673)) (node (lf 120409073868947) (lf 1761367) (lf 1867876) (lf 120409073868947)) (node (lf 127005875298467) (lf 130857454854342) (lf 127005875298467) (lf 127005875298467)) (node (lf 16174817457) (lf 9445818464107209818288) (lf 16174817457) (lf 16174817457))) (node (node (lf 10403094675) (lf 112713432342661) (lf 3424627) (lf 10403094675)) (node (lf 10671579287) (lf 14967087323) (lf 10671579287) (lf 10671579287)) (node (lf 129205167038635) (lf 15638241481) (lf 129205167038635) (lf 129205167038635)) (node (lf 105015642742935) (lf 7986798679) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 117110136316053) (lf 1044949476249731208) (lf 1277980) (lf 117110136316053)) (node (lf 123705863938193) (lf 9298167940976811344076) (lf 123705863938193) (lf 123705863938193)) (node (lf 1062946280693907620) (lf 139104127639725) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 4362559517) (lf 14093884494345342271550) (lf 4362559517) (lf 4362559517))))) (node (node (node (node (lf 10872832132) (lf 8389091373) (lf 140754603065566) (lf 10872832132)) (node (lf 1237015) (lf 15705260236) (lf 105564659515436) (lf 1237015)) (node (lf 123708011454609) (lf 69825498701855) (lf 123708011454609) (lf 123708011454609)) (node (lf 3288719399) (lf 132507057627309) (lf 3288719399) (lf 3288719399))) (node (node (lf 13490135177) (lf 106115691405471) (lf 3211535) (lf 13490135177)) (node (lf 720660063086346376) (lf 132505178579145) (lf 1572928) (lf 720660063086346376)) (node (lf 15369281669) (lf 1153045214430625952) (lf 15369281669) (lf 15369281669)) (node (lf 11879702701) (lf 1144045712696983726) (lf 11879702701) (lf 11879702701))) (node (node (lf 9731940489) (lf 9371806279240076607646) (lf 3539301) (lf 9731940489)) (node (lf 121506572230797) (lf 122060220711062) (lf 2080894) (lf 121506572230797)) (node (lf 15637733541) (lf 62129454243941) (lf 15637733541) (lf 15637733541)) (node (lf 3959873587) (lf 13651140118577370775602) (lf 3959873587) (lf 3959873587))) (node (node (lf 46732801187861) (lf 179226167279687) (lf 3375485) (lf 46732801187861)) (node (lf 14966841503) (lf 68725718556701) (lf 14966841503) (lf 14966841503)) (node (lf 1053937981860438178) (lf 15906726059) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 104465886920854) (lf 8523833435) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 11074183301) (lf 8389140533) (lf 141304359002305) (lf 11074183301)) (node (lf 100615985504407) (lf 14027432077) (lf 102266661453876) (lf 100615985504407)) (node (lf 93469629776035) (lf 140202833862815) (lf 93469629776035) (lf 93469629776035)) (node (lf 16040468655) (lf 9298240007368015970476) (lf 16040468655) (lf 16040468655))) (node (node (lf 95118293082253) (lf 140200686117047) (lf 3473717) (lf 95118293082253)) (node (lf 87971199107208) (lf 123709085524113) (lf 117661166649416) (lf 87971199107208)) (node (lf 56628540203047) (lf 13134568226422339960868) (lf 56628540203047) (lf 56628540203047)) (node (lf 132504104607919) (lf 13577312605488510992464) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 11879456905) (lf 106115624206496) (lf 3359083) (lf 11879456905)) (node (lf 990879889489084564) (lf 6510272585) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1044931881714614408) (lf 128108608659657) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12148056213) (lf 1876181) (lf 12148056213) (lf 12148056213))) (node (node (lf 99516339626131) (lf 15436792007) (lf 3359103) (lf 99516339626131)) (node (lf 106113677910169) (lf 139103053766813) (lf 106113677910169) (lf 106113677910169)) (node (lf 3288703013) (lf 68727060930661) (lf 3288703013) (lf 3288703013)) (node (lf 12752216234) (lf 17249050861) (lf 12752216234) (lf 12752216234)))) (node (node (node (lf 84122371432581) (lf 8389042221) (lf 141304224686305) (lf 84122371432581)) (node (lf 118209782145171) (lf 14832738445) (lf 105565330604086) (lf 118209782145171)) (node (lf 12148056227) (lf 6510338141) (lf 12148056227) (lf 12148056227)) (node (lf 12819226791) (lf 132507192090855) (lf 12819226791) (lf 12819226791))) (node (node (lf 918820095555379332) (lf 105015911309471) (lf 3211591) (lf 918820095555379332)) (node (lf 102814874558611) (lf 5839167571) (lf 1753174) (lf 102814874558611)) (node (lf 12282355879) (lf 108203214782563847118798886) (lf 12282355879) (lf 12282355879)) (node (lf 106114751766673) (lf 9445818464107210014928) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 14027202705) (lf 1153027620231053472) (lf 3457393) (lf 14027202705)) (node (lf 6375858207) (lf 6510256153) (lf 6375858207) (lf 6375858207)) (node (lf 102816082665643) (lf 15638257865) (lf 102816082665643) (lf 102816082665643)) (node (lf 93696104730989123407855638) (lf 8523800679) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 117108525703317) (lf 8560226109437932765320) (lf 98966515908636) (lf 117108525703317)) (node (lf 106113677893785) (lf 139103322218653) (lf 106113677893785) (lf 106113677893785)) (node (lf 130303739125901) (lf 139104396091627) (lf 130303739125901) (lf 130303739125901)) (node (lf 104466155389082) (lf 14093884496544902529086) (lf 104466155389082) (lf 104466155389082)))) (node (node (node (lf 13490004101) (lf 69823216705591) (lf 1157564759124345056) (lf 13490004101)) (node (lf 963870386419859607) (lf 62128917192781) (lf 1523770) (lf 963870386419859607)) (node (lf 11611185285) (lf 1013431976714698912) (lf 11611185285) (lf 11611185285)) (node (lf 1450033) (lf 140203907735727) (lf 1450033) (lf 1450033))) (node (node (lf 1433745) (lf 140200551833775) (lf 3375461) (lf 1433745)) (node (lf 981871590655615122) (lf 122609976533143) (lf 1884262) (lf 981871590655615122)) (node (lf 127005875364007) (lf 130857454854310) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174686353) (lf 9445818464106941382832) (lf 16174686353) (lf 16174686353))) (node (node (lf 10403111059) (lf 117111478853765) (lf 3539315) (lf 10403111059)) (node (lf 12819095707) (lf 14832853147) (lf 12819095707) (lf 12819095707)) (node (lf 102816082649251) (lf 16175145161) (lf 102816082649251) (lf 102816082649251)) (node (lf 104465886920854) (lf 7986798647) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 99516339626117) (lf 181426532859980) (lf 138548935098396) (lf 99516339626117)) (node (lf 123708011454621) (lf 8265136760400524181660) (lf 123708011454621) (lf 123708011454621)) (node (lf 8707655931444491223180) (lf 139104396091621) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8389140539) (lf 141304358887647) (lf 8389140539) (lf 8389140539))))))
set_option maxRecDepth 524288 in
private def p2486810 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe561ae85b683b70f6c0ed438588260e521a4c419070902260448423078d0cb60ae81f4813f038c04f40a1875a028214dc32906920cb20bac37d07e105ce0168001002600240b9817503e2016414d80c5017d116616d82cf08ea149425b40bd817a0014000828508b216c40fa45c9840a17242e5c223093d172610b85c7849e17160d884888b87088c0f044db823e136a2ddc5bb029a045400344d782760d5c26b4435886a11cc2bc444186e216fc22085068b8315142af8042846b04dc11a81e08b7f044c1b885ac83d3124c0f4849884cb0d2419482648b7b079407181e08b7705340048152803306cc00c85b9823e055200fc01f04c209da225c3d707260dbc1a3844b0762087422881e1088a04b419b45b7803e049e093815488970f8c1b7844a8b6b0a4c13145b38b32093a2d8c19302cd0e5611883948b5f0dbc2d6c329068e0cb21d5c36f07c60eaa2b4c3d70ad10eae1f683d7075516ae1b283a687570e4c2338445066d076e0e3821f03b50cde1948347066d0d8e0128154814302841d58362827b04f40f2400b8016098a2d4c1270232001a268c41909a1169e1c18377050d043e0c98197021d017602e82e28b4b06ec0d585450086079e04781e689a7022c26945a3874608c4204458b84d2162a2d0c08f015d167e1cd833e831702c406c80ac830f062c0c383368b3b04ec0f0459981f616622cdc397067d166607580428b2f009413b444b868e0ecc1c9844a8b2b015413a45738016004c0a84335868e0f5c1c983348ad30d1c2b4409b858a0b04072805b01350f9e1f283e6884f0e4c1d983c307ca15ca1f3c3e7084d164e1f383f481430a8c0504591837609622c7c123022e001a2c6c20f03fe123a0d6c1bf035904fe2a281e103c604fc288416382c6043a2c5c30d058116260dc82588b0f0e64203458583fe081424843f7843e0fda2c1c22f03c1160603f80068aff04a40e8457d87260f5c1fa444b88960ec22bdc441076115e61f483b287f30f641fc43b387ae0e4c1fb429d853a0eca2bbc3c9097915d606f80e705c50e161c283f08ae70c0c18384268ae301fc037800681430a7c213405f81ba017c050456f805e05ea2b6c3a106d515ae010804288e306c4127446580ba07c2230c23903ed117e05d851488b311640f8445d803201620d4c1a9036e089c02180b503e507560e181d488b302f4003427f88ca09fa227c461089d115e22c845686c711c41b143c788be0f1a227c45d078d0d8e2278362825f0f7c097453186be14c20c1c37d030513360c884cc86d306541b4456987260ca419b4567861a0c8219cc2690671067609c819c8acb055c0f744db8032052a029c05309b513e60d984f88ac7025c0f14561816e07c222dc47108b50a5e0ac81ee82b7056c0874039804214fc0588297001a00e22afc09903c5157614a82970301156e1cf83bc8ab304ec0f2455782ba07ba2aac021014d154e05f81f085bf0b7c0f84551805e032a180c0c10601153e09b81e08a9b038c021454b804e02ba2a4c291051609ca2a3c0270161114e129825901c6114a2a2c22d0456010a120c1bb08a508fe11f82410085150e04980ae8a8304ec28c453f8042016229ec02101610a8615083b28a77078409b8043011e078a29cc02702a90da61b481668a6f04540ac817a8a6b045409a8159021d14ce05b80ce8a6306fc297c02502a514b601780f501a914ae01381528a5306c412844d9841e12aa0ecc1c303b110960f281e3032e136219cc02704f1075e134833c839b070c0e6408981120f840eb426584ca0ce20d2c1b70352010a01dc1a5084a00ea19ac3290669149e04b81e48a4b024c162432f84b60d2c19745238126078a290c021015d147e0de83c0814b02940a5451d8266078228dc035030905a60c8810d02d1060e0ae8182899f03c42674519812607921a7c269069e0d0228bc3510299145611181f08a270ddc1db4511811e010a287c135067d06b60d680428a1b0d7c1e0450b838206bc021418f80a6063c02143fd86520cb21fdc26f06ae09aa1e1c3fd07860fea21ec461087914162828043016a08dc0f8450582ae1412284c19702a5141e1c983ae826304c4087443b816e018213fc43b04fd141611a81ee8a0707ec2504501847608f402144ff822a052a27ec15903e9089e112822687f30c141fc44fb83e207d4276c0db09d913e60d3804289ef08e40f144f5841607e424244f3846208cc02144f182a604240aa44ef82b205f2276c193008513ae08c8150836b04740da815489d309040f144e782760542272c2690589138e1e684c489c308bc0f144df8266079226ec22f08110a6611681e2806f05ec0be8299006d089e113804288d304dc23441df8266077a26dc18d09b3036c02144698456077a229c1ab008511062298469088104ae0aa8153021204aa144c27b04f20a2413144d784d20d0226ac1b1023a052a269c06d0159110e230844289a306f41df40e181c202fa213c03b04fe109c232843a813b07840f280e30139112e2378450886b11842254423884610d2237c47108dd10c62118430899f040c021445b88b60f1a214c02f0309108601d842108511336086814088c706fc0108152889310fc222c471089110ce2388432885711642224425884a118c21544cb83da0602076c0fd01da010a1cac39f081104be0978395066d) (ReplayFast.packedGroup 6 0x1616035808b015905d625c84a702ea1294249417582ea129a273c3510b52139a0bac49302ea083423e41758796154427a806902e912b603d8006884b009c1ae84ad04f609e41308007011602bc02a84248b0711642584175812613d426f8174827b024c27a813d0625154626b84b689eb024c05680ab009a1092267c11509f2052a251c1b3008511de0fe81f908ed029e00d80a7034e047c074c1370295029e00d8073014d02a601080a8814f029c0748584892b02dc2a880428907066c19f43df89ea123c0fd848287af16342518494862701ac13bc079000d05d60398006801300240098276815303d4054414982ea052423a83130bea12fc1eb83df098e133c24c44e9840a127a264c08f09d10f6609d85a4862705240ba847507b213242d183fb062608cc12082588627160c24c83e1096e05240ba847509920f642d183fb062516661e584b48b0705240ba847509920f642d183fb0b050c4e12b840b062609022c1c22f04ae078c0478240895712ac2b6c10109cb15140f143d982920f6425f83d7098e05d423a83df0932133c2fa43d982ea11d40a483d9082a12e42b682b90b060b54258802706ae162c24c83e1096e09a4272833905120244009824102a9162e09d85a502a5160e1ec8149082a15b42c184b902ea162c23a458389720b2425b456d82920f6420784c5096a17840a44567803602c2267c22f0a4512ae0f180af081b00842a243d9829205d423a84c707b612641ec84b70126078c2a2824d0a410fee08080ef008505260a484ab09320f8425b83df097e05d423a84c9081a12e418683fb098a101c16183a1074602442678043064a159c155828705d6157610c847c87f70c341fd83a10746133c2ae8566870f0e1c244451b86aa12fa206c149095612641f084b707be12fc25384c9041e083410581f90bba131423e8489093e12d42f3859907e1052625384c9029212e420684a484bb09741434149894e1294253814907ff082c2444149879612d426483ef095612641f084b707be12fc253817508ea08340fc847d093e05e42b685d3058a0b042c1808d06220ffc00382870686052408f851a8ba712ac24c83e1096e0f7c2e984be8bcf0e2c1be828706220b042e9c269071116662b685f68b170d3c1c4c2d509610d3e1a88269004e0d3c2728279026a02342f3437b87120dec143456b815602c4048856a8b0b03d402145838b060cf22b6c15d0ad9160e1ff82c08957132425584a68a8301cc0348006895705d423a84ab012613dc27fc1f9093d12ae252817508ea12ac2fa44eb85aa12d226bc2c9096912ce1d681b309fe001a255c20d08fa082c0fc84ab0912127c2fb82390aad12ae10581f90956122424f807300d214d400344ab841607e424484ab093d12be11f853a895b04cc27542cf859e0b2416a84ae859f12cc16784ac802f005c05844c98992131c1ed8498899305d4263847507ae0f6425f8541096d12ae296850482eb05d42cc84d7098e105425585f5097e0c341ef84c9093112ae0ba859909ae131c2f884b50956160a264c22f081512ae16c858b09610fee2068406867f0d0c1fd833e89370b3425b449789620b4e16984b688bb0b3425a442986fa0a1a0bac59908ba10a424b820f02ea126a214c4d70852131a22ec45d094e129610784c488bb11742cc817589ae131c20684a70932083410581f907c211f4244849f096e0bdc0ba85d3061a0e2c171828688bb135c22e84290991128e0e484a30b0a083c24e44a38bf612a2214c4a7041e10a222ec59909ae0fac214845c891b17e4240c20d03f211e2214c429094d117618a84ab041a082c0fc8481094a123425185350a0a03f40d9802f01a202ec05b8007023e11740c182ab050d17ee0fc84a08bf31274101847a8b3316642ef84b888531314106820b03f211f4244849f0472155c0bc85050ac207c40d980070176047c143838b085117de17785f385f60a1a2e4c38b050d16662f885f3097e0f2c1ef8499098a08642e485e908fa04dc2cc45f5896e0f7425f45f18be617c41e584c50bc30864102821708fa127c24482290a6a15840d880070102047c019817b02ba055c2cc85e101a9160e25b83e1093204ec2c145f38bba129a2f8c4d7098d157617982e9050d13061c182a7076d12ee13682c0894b12ec17b8480893713041ef849a892f125c1ef84a489b300d40bd855d001e0352264c4d90991135e1eb83db097e126409d84d70bd213122f7c3ad000d145e2d4851689af0f6c24c83d7097e0f6425b84d70bdb12c41e585eb85b212d22f4c20f040a129c2e1849e8bcf098400345e585b212c22f1c5db0969178617c82ed050d177e16b84b48bbb083c2edc3cb0989176607b84708baf00cc06945d5811607922e9c2f707e1136e08f84da8b9f047c00681848af704740e8453786e216fc1a3857a89fb173c2d6429780ea07420bcc15902f213f405a81f480cb019423a417982f20a5a27ec4f90a6d05e60ac84fd006a00bc14382270a0207d406f8505048a043c0cd817906d5174626384b90822130a27ec0bb09f9173e1c9857a8b9b02ec06845b7832e052a2d8c1bd049d15361bb83f089b700cc0c24161844a05840f743c7817607c2027c25904a60634027854c870f0e1c1bc828686cf05741bc839706d507de1b381f685c702ec17143ad8366136a00fc35d003d)) (q (ReplayFast.packedGroup 6 0xf16134834084af090412b432b837a14aa15dc3c7094d02961fd8137014a11a212dc25b05760f14195409b84d2026a0bfc08b09ed05a60b4817e86ab04d41aa4151826a054226dc1010a7913660de829a899f1554272413f86ae04fa265c13b0a620a462a280fc84fb0a44145827c870b0e1402142c584d20b1225fc39b080d09561cb836a81b3038c06c8254881b089c0f84171881a03f20b7c17102de0ec20f3c24b03ce0902008c011016112b609d8150827f04fc01184ac82e704e4021415f836e0a6c07781a48263057c0984159837614fa06fc00502b205e406f40c585160a5401980b5018a069426c81850996055c0b9804287ef0d7c158859686670ccc1fb40bf866602fa0a8c151097d0d561aa84be874f0ccc1d344cd8a1e12fa13bc277097d12ee27384be87b30f6425f434f869e12fa19cc339097d12b62c584be8947156425f433f867e12fa23cc517097d0d9e1b384be88c314d425f41d783ae12fa22dc59b097d04fe09f84be833b067425f4139827212fa19dc33b097d04d609a84be84d309a425f439d873a12fa1d1c3a3097d0e861d084be872f0e5c25f413b827612fa1a8c351097d0d5e1ab84be86a70d4c25f43b7866613320a0c33302810d0e1a184be86830d0425f433d867a12fa1cdc39b097d09be199826e86c30ccc1b0426d866609b21a6c34d097d0dd61ba83b6856b06c412a428f851e0ad2224c29b04a606ec113443b804e024c2b685428853008425741b784b2094c0db82268383094c0e082588807089c02180b503e107060e0822687ef0ac401f835f077e16ac19741278036049a1fac13308050e2e013838a85c70964129822d048102fe2af82410a3a158c28a81ef0aa602fc0708167050212ec171818486570dbc1a5832a82a3009c1ab815084c30d7413041c5829207141f4845a858b0234162429b84b20944080822684cb0994224829a87cf0fa41fb43c3844a15920d4c15d035206021aac3550b3d06261fa83c303120f9a1ffc133099d091612284a9090e081c24e438b80fa02c2092c12506b6055209ec10307f604f21b4c36908c10bee1c5842880f70ffc26282fb00f5100e08c814c87ff034c2cc42fb8106034e06983c685c70d8c1c640d388f214b4106820b03f211f4244849f093605e417183ff05f60e2c01a83f10876140420181b309b6132c161800700b6034a21dc1790ac207bc0f8800702ae02d425184da87ff05e41438585000e047c292438189c6124a197c2b10a19090e089832e81b7036c121435984720782044c32901110c461c08359076d0b8e18882e286f70dec24443c780ba131a170c57103a1038617080e086d30da4204433180860b7e05a847c81a7034c067802f09f5091619882110a0506d61af80270369017623c805d05721662107c2df050d07b6099800682eb0f4c249406d80da12b207ec59d097d03b62e684b480bb017425a407b841e124a00bc07b002d020e1e984b480bb14b427f84f5087611e40ba80a307e60ae412485a3092611f41ff82f702f2020c02e8007006603f40d981a7008603b405a80d080bb02dc2b081f503260574076824501a217d4073803500ba0a1a07ec11f006616340bd818502ae0e2c0768537050d020e17b8505078e03f401781b301a2035405b81ed0106003c2b743c7878e158428281790b02155c0d980070b92173a21dc3cd08f1025e04b843a82eb17c427a84fd08f2168c1f9824908ea11f407c82f70bce0ffc0ba817908ff150423f44fd89fa17c627f852d8bce11e227ec47509ea11e42d1847d079a0bdc249852d07fd05ce1408172830708440c1433986ae0ce20b9c03d02e502261f0808888830d1c27e41838426060a1eec347088109961ee82648aab04042aa41d582920752296c1790a0a150429644f588f20f3427a4479898a083c23c82110926084c1eb458182f20f1c0f7856102ae057400380ed050e00cc2f843d7891216942bd4183849207fc0c183d688f307fc24f418388f2060c198447f81aa00cc003406f88fe01bc2c045f5816e033c17582f50b0917c617a80d4874f0efc1e08377074d179e1e684928bc30d7c0d68363026e0532059c095016601821b1c35f035a0d8c02145dd852e11f2048c091015d04a6094811b000d175e16584b68ba7047c00345a18b42010a2e6c2cb0961154e14285528b47168c25c45818b0211fa2b8c57108f9169624485a508f9168e1f982490b4516960bc85708b470b5c2d142ef8b7a06b40a542e385de0b8a2d1c13d08e916361be815d02f914de17785cc827b04f425c4277822a04d40a7413d894e04f41e984930bba04f20edc0ad010e076a09ec13d094e09dc10984c484ef13141088489041e11f42498183823a0a5a09ec4b5094e0f3424984f507fe0b54258847d027a060c27f425d8b1e07420c1c02702f205d4003811f0066060c2fb8277017601cc12e8014890b0e4c29b40df83de037c0fa4331891607fc242426184c20cc206fc0df017d15fe03c857e82eb01a405b856103ea05740ab81750196033c01a82ef050d161605b832d050d1496019818289df046c27744f5841a124a241c289002609e213bc0730bad05d606d8244827b05d413b802107a613d409e813b0a7616f4241804289eb09dc013826d0a4a12e401382ce84ef05d41e981750b0a09dc2a884b884ef024c27a84df04ed) (ReplayFast.packedGroup 6 0x131c03782bd09ee08d40bf8359002a12bc04781330276006c0df826f002612c400b84c70472130c2e882b30206102c1b480590056038200bc2bd04de1162004c2b10011000e000848900ee129c02e84c700de0af40d180030222005c0bf8359002a163c2d4812d0276051c24984bd04de0d1c2df83710886099422a84b1053a002200bc001091201dc00b84a680070004001848900ee129c00a801783f6127a00ac077094e0174263817f03da0d62002c2010925000e03b84a700ba131c257806f057a001413584b108b2040c00284b1003602c40378003059604fa002c01b00ee129c02e84c700de0af4256826f000a12bc08180110a19001603b84a700ba131c257806f057a12b4137801b09ae097c2ca80168003001400c8001000e006c08f80e9012608fc018806d04be062c00a802d008500c626b806e8003000403782bd00ee129c02e84c70baa04ec1378019095e160c081400180ee129c02e84c702fe12bc00c805500de0af42ea813b04de06cc010827504f610940008147006100660028077094e0174263801901161484257400580ee129c02e84c70852001200cc0070032001c049c4b100de0af4135801b08b2024a00cc01b023e03a42d0806f057a047c256826f003604f400c801709ad00160028133034d025e18582e90645024e049810301e2010c074811f026e0ffc2ea80068127024c057808b011e010c1ff85d301d1024e01e83ff036601bc0588093024205541ae806d01d9024e049808b007a0ffc04b813b0bdd025e049808b007a0ffc003801983660064016809700b100e6081802100b202c401c80c9064d025e15780a480270fdc009836280df01bc25b40938042040c057406f8126137c03b806f014e0f3425483130af6074424382450b1e086c04b847a814f01bc04980770922029c085849c814f01bc04984df00ee07ac100848d014e121a037c09309be02a40f581fd03fe07ec0378477014e0f7a037c3cd091601bc2bd40a9812602a402e84c709ee0f340c184a08153024c26f8169091e0f7c24080a78152029c00341698126042e2918237046a010c01084f70215000600084d304c500c61418293006205a20d3c4af0b7a0eb41ff8006827b0e5402b801e8153146409b80a8821704f405740e9834e03a2084c01b0b7102ce09983f50b7a06b2052c2b306c100e601c832680ef0b8c258810b01ee01dc08580a50756163c24985a9097a02cc19482e3096210ec25b84b5056e08ac2a08109022a0cac24484c30b7e10fc0ef822f0446131c0e2849e83bf042c115854105c612c421d84b703ce077a085c0a50756163c249847d0216080c24f422b8a22136c115853a82170eac052810b000e003c11a851083cf135c08281e68217088c052810b03dd0eae17184b1011611a41fd854a85c7128c171810107b10b8e17180b304e209b422c42e3816212ac047824103ce07740a984f5014a003c255808b04e202cc003811906c1079e0478241049d02960f382e3035602920f3c1e7026e04cc1fd85110a5a12dc1d5853108290eae26381e7025a04cc09b851107f614b425b80b304de14d420e841b027e150426284c308fa0b9c16583ab0962109425e453583ce04cc09b851107f614b425b8531859204fa296c0930a421412288c3fb09b6144405541e783ce052c251c02107b3151429d4171883a130a09fc06d096902ce09d83d9016605c40a540b382e204fc059858e827f128c276813b0a3204fc1e585258926127c167c205098904fe09f83d5059e133a28ec4b1096e0b2c25a423f820603c4021407780ee151a06dc407081608fc280819b01b50c9608182af0649125603485610a0208ec11e80f5092906ae0d583fa8a2f04d400344cf8836133a27ac1bd09ea107412844f5883a13d2276c13b0b8507660a481d8899f13d427644bb883a1622059c06b0116133a054c08b00d202a405980428947128c04584ba8a2b089c0f744bf861612fa199c1bf06650a2e190828b064913d62a2810705c513b6128825301e609020bec18502fa0124276428585020a141c6440381e6041c02142ff8b7a09020b0c54d05fe0584201440185660ef21e0c35f09e9053e012814e87770f0420083ba89ff06dc1288107044d0efe156835304d20efc27f832704f6152400543bf883a041c07983be86eb0e5c1ba406580ca12d2289c2a9064d13ee20d84fa8a1f0b6423a450d855e09d2160c30d058114162e085450a9d140e1578107064913fe134827289fb0c8402a831c89f70bcc1f844f5855a0f02273c135078912e61868406877f010c285839d077d107e082832684870dc4121436984720da2195c35f06550566080815887cf0f6c1f34311854e0c420c1c3eb030504f601f813c862b0c5420f42ff862a0bfa17ec31505f90c9619284b8863f0c7c25c4323864612e2190c32109710c7618e84b8864f0c9c25c4103820612e2083c107097103c607884b881e703cc25c4309861212e2175c2eb09710ba617484b8820b041425c431b863612e2155c2ab09710ace15984b8855f0abc25c42ad855a12e2187c30f09710c2e18584b8861b0c3425c42a9855212e217ac2f509710bce17984b8854b0a9425c4411882212e2178c2f1097103e607c84b885ef0bdc25c441d883a12e220bc4170971105620a84b881ff03fc25c441b883612e2272c3970a25))) (q (q (ReplayFast.packedGroup 6 0x3161f081c7089d025e05180c50ab9023e176847c80db0b042eb400980da0ba404b83cd092603f400480498402127a004c06d05d2025c1e6808f08ea124c01f83cb00ca03f41e484bd0226002410a81cd08fa117c24c4009882e01b4174809707e20db406d82ad01fa0f3424983c9097a044c004842f085605ac1fe8345037a0ccc2688049032a14520b5c417012e036c1e584b5011e11d41e483bf0935036e04785ed08e9023e20b806d05d2025c1e58105011e025428e406d80da025e00482ba811708fc2b5406d882e01b41bb83cb096a06f404584b105b211d4049c10504b1022e0de83c080db169c27d8286807f00040f4400980da002420b80db007e100c19380db082e002401f8403012e024c04540db80120acc279841708160c3c1c2403f835e156a004c41700da036c17982a90a2600fc11f8008807f0e7c01f83bc81b7024c143841706160ba419084fd01b501b620b85a706160ba41e5806d063a12d425883b5059605aa049c417012505ae20b84b9096d05a602e84a682cb089c0f94147897e131a09cc0270a56051c09c8165000d03e607c847c814305b418380a081af171412c401581ae005204ac2e90129059e08e847c82cb0fec02d415385e211f207fc0ff08f9005e20e8153002d057e00282c5000d01e603c856682670e7400d819c818b085c1028475093e03dc08e815f0a8205940038033019602ec0628287015a04ca0b2c0b7024a032c0178035044e083a0afc11d0a8214cc0904153844e041c0e0406f80de054a009c03d065e0fdc00985b4801b00342444109821212220aec4950911056e0be848882af057c24441558afe122206fc0df0911052e27c8488828f09dc244413f88c2122209ec367091104ee15a8488826f06dc24440c5818a1222099c1a9091104ae1e1848882530bec2444125865a1222091c1b50911048623f8488823f04a4244411d82f2122208dc57b091104562e78488817b05ac05e410b8a521222081c1a5091103f61a4848881e3135424440ed82d604aa017c02f091103a60bb848881cb057424440e186fa1222019c033091103760b58166819305ac0b240bf8302122201ac035091102ce0c28488815b0de424440a9822a1222053c11b0911029608e8488810f13bc2444041886a15a201bc04101de15aa00dc1570911006600c829a801b05ec0ea81d9043a021c2ec8471020200dc00d800d015902760a5814d004e0d8202dc0af00b602c204cc1050976122204ac3090641024e1bb839906d6161c2048193061e010c0d68400811f0ab420f408b85e60a1a03dc121091101be278814080db0ab4208831c80b313fc244405585ca0fb2027c36f0541011e0dc8488802309ec144827900aa0042022c23b03dd00fe0c6840880770c0c2c9402d839200960f484748043000424c40198356112200ac3b1002a0eba00bc41d04a60944079850a802b011401d400586ae139a001c21d049d00060108001023a122400b8019026e00fc20181c9000a0054012400180320084099800108ea0f34262802d096e000c023849e809b177c23a404988320e9a01fc03f0041000e01080170a0a006409b80050006088c2d9856307a20f34127858f009202fa023c20905c100fe000803988ea00c61e985de805b0f4c22e40218002001400b8019026e00842f18493005a088c2d9855c805b13a42494021892604dc23a8021098a0b5c2018205004b172c1274021805a11d200cc017000211d400c8021096a0784012802d85ae133a012c2230a4900862ed80190bd2124a00fc2170925006604180190b1e149c25b8001059a11d200cc017000a000423a814b07a612d40f082d90a8a00942584005800211d400280190962067c0018001037a06c42618489003e0bfc09683cd092615dc0a484850b7e131c21f840f088a13741c88336803f11d400f84c704821384116809901ca12dc20582d10829007e1208299098a06f426181b109120904116819f012a026406e826f004204cc0a18007089612f400f8261051a0e3c0fb802b840e127a010c099012a027200cc017048208b400084750abe0b4a00bc0010013001423a4003800211d4001800580f6129a001c005000612c2002c13b06ae03f41168545048214ba001c0010006005c1e98009091213b4002849e802f00042f58474802b081c1c0400985220ea40048351036204ec01f83ad03ca078411780150a4e001c259811502b601340238051074a0d0c15f8185009e0fbc1c68315052a0c7a00ac00906ae125c23a4009836204ec2dd81530a4e07842a2802504d60d02001c4c3000211d403d84a7099612c416d84f48003000c26180010276146c0154001800201dc2538003002a130c02e84c700de0af41378019002e12c4013835f005604dc01084c906be06b41b18043001204aa010c0030986005c258835f005604dc000801500de0af4137801900ee129c02e84c7099217841e981ad0086163c09182b107ee022c2da83bb03c5005e00080030042005c0374021898601dc253805d098e1744010402b80ee129c02e84c708c612ba010c4af037e0acc01c401980320d6c05985d50b52001c00d82ee80330d6c24f8077094e017426384af003200840df81dd024a124c057805507760dfc167401986b601dc253805d098e12bc0f18021037e022c2d48154802b130c03b84a700ba) (ReplayFast.packedGroup 6 0x11d4032842f085616fc1ab849b03ae03a41e2819902ed00fe253817508a6152a008c5db09c6177c138803f06ae004201fc4bd0926044c0a4801300120dc41ee83930b5a1214151829f087e0684222846f066a00ec213803904ce0c140c48221004100e621b843904fe10841f283070af900462a8800f84d211d4009805d094e021c01384828013130c007821b0012004420e817c8063175c18980ab00f20234003401182d2004a004c009002200e200cc25904a203ec113401189860064262821b0021006600481c90bcd0046009805d094e002407b800f00260f8c25e837300ee06f41e985b1000612d402a82d508ce12c4237835f004e0fe40378010801f138c004c01f098a166426284bd0986002424980310026017425382d50962019c0898021007e0b2421684b7086601cc1af81bd0832004c00c80270656021c24f80ed025a003c0ed4031892602f4009805d094e130c0de80090832064c02740138026020c01880f28027020c00980908107124c041821901c1030e06181f28103020400340e1802601140418205093e047c2e380eb01f60612041c5db098a020c02680f28107004c02280e101ae042c08080a680eb17140c9407385ae11d2009c07301e600e40398013010501ce06580730b32004e00980f305aa12c41ab8027008a03cc15c82c9096e09a42418086802701d40798013007101d603a80ca81bb085424940cb892602f610b84c480eb004c039c04f01e501962498021004a01940e6404f87960132009c0f3002601d42498073009e086c262804501c2012624980190091013e25e85bf08861154009804501e603dc05e84b1098a013c102819f093e047c12740bd817a0112039c493008a130c0de80ef042a064a009c0f3008a004c03985e704361312039c215002702f407b84c5042e124c1c58073002502f607b80e104a6032c0c9407589620b54041406f8a1201ba039c07503a2163c08b80bd016e07c40fa815502b60374021828301ea0bf40d1406980e601a400341078066001a079c04502be041c05380f2824304840b540f382be03cc0b5414b88ba12da02cc5c500b103ce129825101e6063a049c15f0296090404941a582ba05aa0bac2af083d048e036815f0a060672048c06b08e901160488175008a129a048c091094e0fac02283808123024409184c48347074406780b70b1d0246253809100d6043207cc0f900ea151a0c5c2df048106160c5804281d30d940eb40d181760614068822701d207ca0cac0bb032a03ec206419d814e05b20cac12b017606140c6419183060fc20bec1bd019100d60be803501a90636198840c820f041c2c840cb8376029a02fc05f0195062e0ad818a828f0cf40a3826a8317006c0f7403789b600dc0958042828f01b40b941238422129a086c0450925036e10c849281b3179423a40c981fe0962053c14b0246010a015c07d028e0a1a009c02b0989002e0c5800b04d20f2c2a8800880170f2c0c583530792029c140833d00260ed4005401383160d4c1e580a7067a0e7420c83c900120fc416e8013058e1542005c273001609ea009c1bd0026036402140a78192062c20c8353031a036c1a9810d0676029c2608286831b062c1a9833d031610641cb819481930f2c0c5841906a6032406dc45b032903261a98419031a0ac41538287072e0ddc05380db077206440648046831b0d4c20c84e5031a0a1a0cac287054e06361c1818c83170f2c0c5403f839a080401f419381ee09620c6c51b0a3d062e25884b505aa002201fc419093e136401f8474830b00bc068412586de0fb41a38319075d00561c9846708da11142378457025e15f400a83b2818302dc092401d803a01cc058408581820212065c0cb08f90346068847c819b033423e40cf819e11f20c1c2f708f9060617a847c82ff0bac23e40eb81d611f2017c02f08f900ce019847c80e701cc23e4081810211f203fc07f08f903ee07d847c81eb03d423e40f781ee11f2034c06908f901c6038847c80eb01d423e4035806a11f20bec2f908f902ee05d847c818f031c23e40c3818611f205cc0b908f902de05b847c82f70fcc18a417987e6091a0bbc3f3074905ce20384c682db102c263416b8812131a0b0c30f098d057e20a84c682bb0e84263415b8476131a0aac23d098d052e11984c6824708c426341218746131a08fc229098d04761cd84c681fb101426340ef8826131a070c40f098d036e0b08008802706fc009404f8696013a069c24b0b6d02d61a6837480a7014c0ad403f839200fa053c37704a9012e025828e81330c2c2634045894a01141e58091896a034c23a4045894a083423e81f90416011401e802f093e024407280e1029602fa048c3c7041607e4106847d094a011424f80f5005e14dc2f9820b03f2083423e8045093e057407a811d024101160fc849f041a11f41058091016a010c02283c6812307c428083c6810f009c29c824101de0242022c01b008901f620884c680db0c342634011896e001413483570626009c19c818b0022057c0b9857280d701b4035811a80db0f340aa806d023e001c14b83d108fa13141098209094e127c06f85c5050a021a036c0a700fa12d403684a701320b5409184b080db036c053807d096a0174263812300da0d52053c0db014e074206dc313023501b6258826d05aa01b206ac0d508f9)) (q (ReplayFast.packedGroup 6 0x264192819c800f007400d800302be001c008801303020a1c0ae801902e5004e0088007003a000c082801b0026006600c810502be01b40b0826b04ae03f419e40138036000c0af817302da00841914011800e000c00e81050036057c008809902fe0c8c0258003020a006c0af809902fe0c8c0b680a700a2015c00c84f1002601a401640078006001c00e40258036000c0af8175083e029c15281a5050d007600284b508ea00742f2402182ba029c1558286803b006c0018123000a052c23a401b801a003c00d84c5092605a427484c50926086410b8025005d006e262849302d2000c065821902fe13a424982190329005600280d90969004608e851b00fa00441568015004200aa008c11d00fa051a003c0ff004e016c00e800700220542001c005096a0b2416b84b705aa11d400184b08027006400d8517002500be01485c5016600bc01b40318242010a016c0b90199000e1a78002805301ec001402586f6000a010c0b50005006e093800280330d4400140158622000a009c4790005004608c8002801f0f44001400d8792000a004c35d000500161e7800380060014004400b84321312002c3d30926176c10c801302d2004400084c50932001400683d3092609240078015098613a40b3800b003203ac07d80210086089c1c3801b017607ca00cc0470066009405680e5017e00bc0638164802b004c1c984bd068e0dbc194800307c6001400a83ed024a114423783170af9003e002800d07a6124c00c84c309d2011c09e813f0016003c012c033006a023c1434019801a0f4c24984e9000a171400183a9002605ec00c402181d603ec08182270086006c06180be80230f2c006400f81d603ec0218227026500360048003801a12d4007801300ba129c01c800307021314267802c800700e40108011000a00e40078001004a0294009805d094e046c2e2802107c612f407f83d7019201fc2b88003049e127c0b88031021e03c40a68179007a038c073802905860d5c25b83290af20adc06284728073004c02e84a7000a041401c800500d6124c10c800500d6124c009805d094e005e27481050b8e00040b38225044e01a4045802f00be1552007c005002e01ac249801300ba129c01d8105026e003c2e384c5044e0864017816702b201a418d80328077127c002801700d6124c009805d094e041400782ce806f04ac0c64017804200fc1f5800d000a004c02e84a7002e00dc1ea80ff0b4a00cc0c0817f050e030412e4037807e127c01d849f038e004c10f805d094e01040b881d308ea00fc1f1801701fe001425e85c50236029403f8571049e043c018817901e2053401e80e301ce00a41618357006e12da019c0d5019e00cc05b80bb01be001a020c01300ba129c00b80ff000a035a01fc021000a004c02e84a70702070c0e98475002e03fc25e84c50836060c0c8813b025208740688575093e05e41f4819b032e025425b833f006f0adc0444017804200fc008c03703a60b9c00983e3001a01742538005097a11d42e280630432124c09580170022100c26182cd07da000c25b846708d611bc21e84430766096c03984b0807f00dc002801300ba129c262841b00b100de24f8209006d00ee10284928023004c02e84a7000a12f41b6836f02e2004201cc00f098900de10183808063004c25e812d008204d2008c0a50b8a042c0298258801f106c06b400d802601742ed84a707a600142498219040a054c07f849f02ce002c06780d5016e041a005c07101010026026801300120174253800507d601ac249801300160ea40bd821900e9002e002806b0926129c04b84c2801313ac25a84b101460b240048357001e12da004c2c90962004c02e84a7000a0024006800b096d003603b80050b8a0ea40358493002612f40888021013a04b41db8569089a108c0e5800c8017009c009805d094e00440028009001601ac249814900620db4101849f006e055c2e28115010a1194126805a806312f41948013072616b4220843f088611142378455066a061c01d850704ce0a7c15180388023129c03b8005002603dc03a85c70962009c05880af01c601a405480d302ce05e2005c005001212f41a283470b8a042409c84b08013130c26284b10002011c1af84190016009c0378250800b002402780048013176c002c0090436002400284b1096a004c02e84a70a1e0b5407f82170926177408b80308013131400884e300260174253841b000212d400284b1001212f424981130486111c218804900c9004625a8389000b001410d84c5079a0374002c05500260174253803f000a03fc00880090752000407c806706ae081c24f807300f2097405b8061013e07c203cc571039e04d4266813102c605da039c35704d2026c1e281d1028a120a033c01300ba129c00483e3040e127c033846f07660874001818b03e1019e25e8009068e004c1c9843f08a205bc2d74005800a0156008804f87a6007a002c01300ba129c01f84bd00120dc400883e3096a0154233846f07520fac0bd8021009e0d5c16484b704d200142b881d10682075c0a1839100320f9c24f404f80260f6c236845708d6110c233846f088a00241f184bd06e20e4c19483470b5e15f409783b1075e00ec050403f803e00462ed801300ba129c2628011083606440c184b501fe00241d484bd09c600042498113007e) (q (ReplayFast.packedGroup 2 0x5c262400180020052001c0050712000600684c5001e036c00784c5003e124c000800309d1001600284b48007000c00485c5005204ac01b81670282053a001c00d008a006c001801d000e057c00c809302d9001e0038003003a041400d815f000a0d5c0088025060209f4145802302c2029c018401182be) (ReplayFast.packedGroup 0 0x7810d094e003c001800109260014006800a800b00342628217001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486810 : (runProg 5 (evenMask 217) (s2486810,get4 s2486810 0) p2486810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h92 h122 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486810 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u30 Z1505 30),Z3246,(R u65 Z21 65)⟩,⟨Z484,(R u101 Z1891 101),Z3979,Z484⟩,⟨Z801,Z2380,Z801,Z801⟩,⟨(R Z1126 u94 94),Z2791,(R Z1126 u94 94),(R Z1126 u94 94)⟩⟩,⟨⟨(R u84 Z184 84),Z1572,Z3328,(R u84 Z184 84)⟩,⟨(R Z545 u67 67),Z2028,Z4063,(R Z545 u67 67)⟩,⟨(R u84 Z903 84),(R Z2484 u108 108),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1186,Z2843,Z1186,Z1186⟩⟩,⟨⟨(R u71 Z330 71),Z1598,Z3776,(R u71 Z330 71)⟩,⟨Z652,(R (R (R Z2217 u105 105) u108 108) u123 123),Z4160,Z652⟩,⟨(R Z969 u67 67),(R (R Z2644 u113 113) u123 123),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1228,Z2911,Z1228,Z1228⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1754,Z3861,(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z746 71),(R u101 Z2317 101),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1064,(R Z2694 u124 124),Z1064,Z1064⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u57 Z3015 57),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u30 Z1510 30),(R (R Z3259 u123 123) u125 125),(R u65 Z64 65)⟩,⟨Z503,(R u101 Z1932 101),(R (R Z4014 u60 60) u124 124),Z503⟩,⟨(R u65 Z840 65),Z2409,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1137 7),Z2798,(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R Z189 u67 67),Z1583,Z3390,(R Z189 u67 67)⟩,⟨(R Z594 u108 108),Z2051,Z4077,(R Z594 u108 108)⟩,⟨Z907,(R u57 Z2490 57),Z907,Z907⟩,⟨Z1210,Z2859,Z1210,Z1210⟩⟩,⟨⟨(R u71 Z362 71),Z1606,Z3784,(R u71 Z362 71)⟩,⟨Z696,(R u44 Z2224 44),Z4167,Z696⟩,⟨(R u84 Z1003 84),Z2650,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1288,(R u122 (R u121 Z2977 121) 122),Z1288,Z1288⟩⟩,⟨⟨Z467,Z1799,Z3875,Z467⟩,⟨Z785,Z2358,Z785,Z785⟩,⟨(R Z1075 u69 69),(R u101 Z2742 101),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1397,(R u57 Z3118 57),Z1397,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u30 Z1515 30),Z3298,(R u65 Z70 65)⟩,⟨Z526,(R u101 Z1936 101),Z4019,Z526⟩,⟨Z864,Z2420,Z864,Z864⟩,⟨(R u71 Z1167 71),Z2806,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z289,Z1588,Z3570,Z289⟩,⟨(R (R Z598 u92 92) u108 108),Z2056,(R (R Z4111 u60 60) u124 124),(R (R Z598 u92 92) u108 108)⟩,⟨(R u84 Z944 84),(R Z2590 u113 113),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u84 Z1219 84),(R Z2881 u64 64),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1654 u92 92) u94 94),Z3826,(R u71 Z367 71)⟩,⟨(R Z702 u94 94),(R u44 Z2230 44),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u84 Z2677 84),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R (R Z1335 u89 89) u92 92) u94 94),(R u122 (R u121 Z2981 121) 122),(R (R (R Z1335 u89 89) u92 92) u94 94),(R (R (R Z1335 u89 89) u92 92) u94 94)⟩⟩,⟨⟨Z473,Z1818,Z3881,Z473⟩,⟨Z791,Z2368,Z791,Z791⟩,⟨(R u30 Z1094 30),Z2766,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z3208 u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R u30 Z1519 30),Z3305,(R u84 Z179 84)⟩,⟨Z538,(R u101 Z1941 101),(R (R Z4047 u60 60) u124 124),Z538⟩,⟨(R u84 Z894 84),(R u44 Z2446 44),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z1174 71),Z2834,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R Z298 u69 69),Z1592,Z3651,(R Z298 u69 69)⟩,⟨Z632,Z2117,(R (R Z4150 u60 60) u124 124),Z632⟩,⟨(R u84 Z950 84),Z2618,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1223,Z2907,Z1223,Z1223⟩⟩,⟨⟨Z386,(R (R Z1658 u92 92) u94 94),Z3830,Z386⟩,⟨(R u71 Z736 71),(R u44 Z2238 44),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1054,Z2685,Z1054,Z1054⟩,⟨Z1365,(R u57 Z3011 57),Z1365,Z1365⟩⟩,⟨⟨Z480,(R Z1868 u108 108),Z3964,Z480⟩,⟨Z797,Z2373,Z797,Z797⟩,⟨Z1121,Z2783,Z1121,Z1121⟩,⟨(R u30 Z1501 30),(R Z3234 u64 64),(R u30 Z1501 30),(R u30 Z1501 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u30 Z1506 30),Z3247,(R u65 Z22 65)⟩,⟨Z490,(R u101 Z1892 101),Z3999,Z490⟩,⟨Z802,Z2385,Z802,Z802⟩,⟨(R Z1127 u94 94),Z2793,(R Z1127 u94 94),(R Z1127 u94 94)⟩⟩,⟨⟨Z185,Z1580,Z3339,Z185⟩,⟨Z546,Z2031,Z4064,Z546⟩,⟨(R u84 Z904 84),Z2485,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1197,Z2850,Z1197,Z1197⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1600,Z3778,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z680,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z4162 u60 60) u124 124),Z680⟩,⟨(R u84 Z997 84),(R (R Z2646 u113 113) u123 123),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z1239 57),(R u57 Z2919 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z453,(R Z1763 u97 97),Z3866,Z453⟩,⟨(R u71 Z748 71),(R (R Z2325 u105 105) u125 125),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1067,Z2722,Z1067,Z1067⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 Z3106 57),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u30 Z1511 30),(R (R Z3260 u123 123) u125 125),(R u65 Z65 65)⟩,⟨Z522,(R u101 Z1933 101),Z4015,Z522⟩,⟨(R u65 Z843 65),Z2411,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1139 7),Z2799,(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨Z284,Z1584,Z3545,Z284⟩,⟨(R (R Z595 u92 92) u108 108),Z2052,Z4078,(R (R Z595 u92 92) u108 108)⟩,⟨Z915,(R Z2562 u58 58),Z915,Z915⟩,⟨(R u84 Z1213 84),Z2869,(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 Z364 71),Z1641,Z3787,(R u71 Z364 71)⟩,⟨(R Z699 u94 94),(R u44 Z2225 44),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2659,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u30 Z1299 30),(R u122 (R u121 Z2978 121) 122),(R u30 Z1299 30),(R u30 Z1299 30)⟩⟩,⟨⟨Z469,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3876,Z469⟩,⟨Z787,Z2359,Z787,Z787⟩,⟨Z1076,(R (R Z2748 u113 113) u125 125),Z1076,Z1076⟩,⟨Z1447,Z3158,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u30 Z1516 30),Z3299,(R u65 Z71 65)⟩,⟨Z529,(R u101 Z1937 101),(R (R Z4031 u60 60) u124 124),Z529⟩,⟨Z882,Z2427,Z882,Z882⟩,⟨(R u71 Z1169 71),Z2811,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z290,Z1589,Z3572,Z290⟩,⟨Z626,Z2057,Z4132,Z626⟩,⟨(R u84 Z945 84),Z2594,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u84 Z1220 84),(R Z2885 u64 64),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1655 u92 92) u94 94),Z3827,(R u71 Z368 71)⟩,⟨(R Z703 u94 94),(R u44 Z2232 44),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2679,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1341,(R u122 (R u121 Z2982 121) 122),Z1341,Z1341⟩⟩,⟨⟨Z477,(R Z1865 u108 108),Z3883,Z477⟩,⟨Z794,Z2369,Z794,Z794⟩,⟨Z1103,Z2771,Z1103,Z1103⟩,⟨(R (R Z1497 u94 94) u125 125),Z3211,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R u30 Z1520 30),Z3306,(R u84 Z181 84)⟩,⟨(R Z540 u67 67),Z1957,Z4048,(R Z540 u67 67)⟩,⟨Z895,Z2475,Z895,Z895⟩,⟨(R u71 Z1175 71),Z2837,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1594,Z3663,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z635,(R Z2142 u58 58),Z4152,Z635⟩,⟨(R u84 Z952 84),Z2639,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u84 Z1225 84),Z2908,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u65 Z415 65),Z1726,Z3833,(R u65 Z415 65)⟩,⟨(R u71 Z739 71),(R u44 Z2241 44),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1056,(R u84 Z2686 84),Z1056,Z1056⟩,⟨Z1367,(R u57 Z3012 57),Z1367,Z1367⟩⟩,⟨⟨Z481,(R Z1869 u108 108),Z3965,Z481⟩,⟨Z798,Z2375,Z798,Z798⟩,⟨(R Z1123 u94 94),Z2786,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u30 Z1502 30),(R Z3235 u64 64),(R u30 Z1502 30),(R u30 Z1502 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u30 Z1507 30),Z3257,(R u65 Z31 65)⟩,⟨Z491,(R u101 Z1901 101),Z4001,Z491⟩,⟨Z803,Z2388,Z803,Z803⟩,⟨(R Z1128 u94 94),Z2794,(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩,⟨⟨(R u84 Z186 84),Z1581,Z3382,(R u84 Z186 84)⟩,⟨Z577,Z2048,Z4074,Z577⟩,⟨(R u84 Z905 84),(R Z2486 u108 108),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1203 u20 20),(R Z2856 u103 103),(R Z1203 u20 20),(R Z1203 u20 20)⟩⟩,⟨⟨(R u7 Z344 7),Z1604,Z3780,(R u7 Z344 7)⟩,⟨Z682,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z4165 u60 60) u124 124),Z682⟩,⟨(R u84 Z999 84),Z2647,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z1242 57),(R u57 Z2926 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z456,Z1773,Z3868,Z456⟩,⟨(R u71 Z749 71),Z2341,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1070 u69 69),(R u101 Z2729 101),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R u57 Z3116 57),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u30 Z1512 30),Z3293,(R u65 Z66 65)⟩,⟨Z523,(R u101 Z1934 101),Z4016,Z523⟩,⟨(R u65 Z849 65),Z2414,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z1163 71),Z2800,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z285,Z1585,Z3563,Z285⟩,⟨(R (R Z596 u92 92) u108 108),Z2054,Z4105,(R (R Z596 u92 92) u108 108)⟩,⟨Z917,(R Z2563 u58 58),Z917,Z917⟩,⟨(R u84 Z1215 84),Z2875,(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 Z365 71),Z1642,Z3792,(R u71 Z365 71)⟩,⟨Z700,(R u44 Z2227 44),Z700,Z700⟩,⟨(R (R u84 Z1018 84) u92 92),Z2674,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1312 u58 58),(R u122 (R u121 Z2979 121) 122),(R Z1312 u58 58),(R Z1312 u58 58)⟩⟩,⟨⟨Z470,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3877,Z470⟩,⟨Z788,Z2362,Z788,Z788⟩,⟨Z1077,Z2753,Z1077,Z1077⟩,⟨Z1487,(R (R Z3179 u58 58) u64 64),Z1487,Z1487⟩⟩⟩,⟨⟨⟨Z87,(R u30 Z1517 30),Z3300,Z87⟩,⟨Z531,(R u101 Z1939 101),Z4032,Z531⟩,⟨(R u84 Z891 84),Z2435,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z1171 71),Z2813,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨Z293,Z1590,Z3579,Z293⟩,⟨Z628,(R Z2060 u103 103),(R (R Z4137 u60 60) u124 124),Z628⟩,⟨(R u84 Z947 84),Z2615,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u84 Z1221 84),Z2888,(R u84 Z1221 84),(R u84 Z1221 84)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1656 u94 94),Z3828,(R u71 Z369 71)⟩,⟨(R Z704 u94 94),(R u44 Z2234 44),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R u84 Z1022 84) u92 92),(R u84 Z2680 84),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1363,(R (R u122 Z2998 122) u124 124),Z1363,Z1363⟩⟩,⟨⟨Z478,(R Z1866 u108 108),(R (R Z3957 u60 60) u124 124),Z478⟩,⟨Z795,Z2370,Z795,Z795⟩,⟨Z1109,Z2780,Z1109,Z1109⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z3232 u64 64),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨Z182,Z1553,Z3310,Z182⟩,⟨(R Z541 u67 67),Z2011,Z4050,(R Z541 u67 67)⟩,⟨(R u84 Z901 84),(R Z2482 u108 108),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1177,Z2839,Z1177,Z1177⟩⟩,⟨⟨(R u71 Z320 71),Z1595,Z3710,(R u71 Z320 71)⟩,⟨Z644,Z2170,(R (R Z4155 u60 60) u124 124),Z644⟩,⟨Z958,(R (R Z2641 u113 113) u123 123),Z958,Z958⟩,⟨(R u84 Z1226 84),Z2909,(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨(R u65 Z418 65),Z1751,Z3837,(R u65 Z418 65)⟩,⟨(R u71 Z742 71),(R u101 Z2304 101),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1058,(R u84 Z2689 84),Z1058,Z1058⟩,⟨Z1384,(R u57 Z3013 57),Z1384,Z1384⟩⟩,⟨⟨Z482,(R Z1870 u108 108),(R (R Z3977 u60 60) u124 124),Z482⟩,⟨Z799,Z2376,Z799,Z799⟩,⟨(R Z1124 u94 94),Z2788,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u30 Z1503 30),(R Z3236 u64 64),(R u30 Z1503 30),(R u30 Z1503 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u30 Z1509 30),(R (R Z3258 u123 123) u125 125),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z493,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4002,Z493⟩,⟨Z804,Z2392,Z804,Z804⟩,⟨(R u7 Z1135 7),Z2795,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u84 Z187 84),Z1582,Z3384,(R u84 Z187 84)⟩,⟨(R Z593 u92 92),Z2049,(R (R Z4076 u60 60) u124 124),(R Z593 u92 92)⟩,⟨(R u84 Z906 84),(R Z2487 u108 108),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u84 Z1209 84),(R Z2858 u103 103),(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z361 71),Z1605,Z3783,(R u71 Z361 71)⟩,⟨Z687,(R (R Z2222 u105 105) u123 123),(R (R Z4166 u60 60) u124 124),Z687⟩,⟨(R u84 Z1000 84),Z2648,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u57 Z1248 57),(R (R u57 Z2929 57) u58 58),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z459,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3873,Z459⟩,⟨(R u71 Z751 71),Z2348,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1072 u69 69),(R u101 Z2736 101),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1392 u92 92) u123 123),(R u57 Z3117 57),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u30 Z1513 30),Z3294,(R u65 Z69 65)⟩,⟨Z525,(R u101 Z1935 101),Z4018,Z525⟩,⟨(R (R Z859 u89 89) u113 113),Z2418,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1165 71),Z2803,(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨Z287,Z1586,Z3568,Z287⟩,⟨(R (R Z597 u92 92) u108 108),Z2055,Z4106,(R (R Z597 u92 92) u108 108)⟩,⟨Z935,(R Z2567 u58 58),Z935,Z935⟩,⟨Z1217,(R Z2880 u64 64),Z1217,Z1217⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1653 u92 92) u94 94),Z3801,(R u71 Z366 71)⟩,⟨(R Z701 u94 94),(R u44 Z2228 44),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u84 Z1019 84),Z2676,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u122 Z1334 122),(R u122 (R u121 Z2980 121) 122),(R u122 Z1334 122),(R u122 Z1334 122)⟩⟩,⟨⟨Z472,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3880,Z472⟩,⟨Z790,Z2365,Z790,Z790⟩,⟨(R u30 Z1087 30),Z2764,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R u122 Z3195 122),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨Z178,(R u30 Z1518 30),Z3304,Z178⟩,⟨Z535,(R u101 Z1940 101),Z4035,Z535⟩,⟨(R u84 Z892 84),(R u44 Z2436 44),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z1172 71),Z2833,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R Z295 u69 69),Z1591,Z3644,(R Z295 u69 69)⟩,⟨Z631,(R u57 Z2067 57),(R (R Z4144 u60 60) u124 124),Z631⟩,⟨(R u84 Z948 84),Z2616,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1222,Z2906,Z1222,Z1222⟩⟩,⟨⟨(R u71 Z370 71),(R Z1657 u92 92),Z3829,(R u71 Z370 71)⟩,⟨(R u7 Z725 7),(R u44 Z2236 44),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1051,(R u84 Z2683 84),Z1051,Z1051⟩,⟨Z1364,(R u57 Z3010 57),Z1364,Z1364⟩⟩,⟨⟨Z479,Z1867,Z3962,Z479⟩,⟨Z796,Z2371,Z796,Z796⟩,⟨Z1112,Z2781,Z1112,Z1112⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z3233 u64 64),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z1566,(R Z3311 u124 124),(R u84 Z183 84)⟩,⟨(R Z544 u67 67),Z2025,(R (R Z4062 u60 60) u124 124),(R Z544 u67 67)⟩,⟨(R u84 Z902 84),(R Z2483 u108 108),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1182,Z2841,Z1182,Z1182⟩⟩,⟨⟨(R u71 Z321 71),Z1597,Z3775,(R u71 Z321 71)⟩,⟨(R Z647 u69 69),Z2214,(R (R Z4159 u60 60) u124 124),(R Z647 u69 69)⟩,⟨Z961,(R (R Z2642 u113 113) u123 123),Z961,Z961⟩,⟨(R u84 Z1227 84),Z2910,(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z424 65),Z1753,Z3841,(R u65 Z424 65)⟩,⟨(R u71 Z745 71),(R u101 Z2311 101),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1060,(R u84 Z2692 84),Z1060,Z1060⟩,⟨(R (R Z1388 u89 89) u92 92),(R u57 Z3014 57),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨Z483,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3978,Z483⟩,⟨Z800,Z2377,Z800,Z800⟩,⟨Z1125,Z2790,Z1125,Z1125⟩,⟨(R u30 Z1504 30),Z3245,(R u30 Z1504 30),(R u30 Z1504 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2486810 ok2486810)
