import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113556504708) (lf 44535388905489) (lf 139104396091565)) (node (node (lf 1302673) (lf 123155503644696) (lf 1302673) (lf 1302673)) (lf 3959840803) (lf 9076798002144061472918) (lf 974951)) (node (node (lf 47830433718291) (lf 16107618358) (lf 47830433718291) (lf 47830433718291)) (lf 1482925) (lf 123709890977949) (lf 3326211)) (node (node (lf 2080595991) (lf 138552693194836) (lf 2080595991) (lf 2080595991)) (lf 1630279) (lf 8634112179769926238370) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (lf 1368229) (lf 5839167571) (lf 140203773485287)) (node (node (lf 936836693155217544) (lf 123155772080156) (lf 936836693155217544) (lf 936836693155217544)) (lf 12148056213) (lf 5973385241) (lf 25233899608)) (node (node (lf 7896026205551489900678) (lf 13422362691) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12819325103) (lf 9298167940976408625308) (lf 3211535)) (node (node (lf 10625756950164884619280) (lf 139653278580836) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 14027399365) (lf 13208400238163494748198) (lf 3178833))) (node (node (node (lf 1368199) (lf 13422362631) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 12544200349672429731908) (lf 1007715)) (node (node (lf 29139004465171) (lf 123156845821996) (lf 29139004465171) (lf 29139004465171)) (lf 7010591510958326464662) (lf 977398781112287384) (lf 8389615725)) (node (node (lf 119309428007049) (lf 17046683715) (lf 119309428007049) (lf 119309428007049)) (lf 1515681) (lf 140202699579551) (lf 3326235)) (node (lf 1335331) (lf 1925325) (lf 7315742763) (lf 3277149))) (node (node (node (lf 24740957888517) (lf 16912449543) (lf 24740957888517) (lf 24740957888517)) (lf 4228243495) (lf 9003002017000365523092) (lf 2056419)) (node (node (lf 117108257235091) (lf 125356405981236) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 53332555817045) (lf 1148555360443678942)) (node (node (lf 1286173) (lf 15034081376) (lf 1286173) (lf 1286173)) (lf 55530236715013) (lf 1013431976714764496) (lf 3424565)) (node (lf 55528357404707) (lf 15906480325) (lf 68726792478765) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (lf 10846928735012479320070) (lf 132506252353741) (lf 9298240007368016167084)) (node (node (lf 1433759) (lf 138548666662936) (lf 1433759) (lf 1433759)) (lf 12148170899) (lf 48934106603593) (lf 8523800663)) (node (node (lf 47832447049751) (lf 13087752250) (lf 47832447049751) (lf 47832447049751)) (lf 2072749) (lf 139103322218709) (lf 3457285)) (node (node (lf 10805829783) (lf 126458199326806) (lf 10805829783) (lf 10805829783)) (lf 7896134315035445444742) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 13221601413) (lf 10201653272) (lf 13221601413) (lf 13221601413)) (lf 1351817) (lf 5839151123) (lf 8855513644349823500462)) (node (node (lf 82814444134824463330082835) (lf 138548935098396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 30239992635415) (lf 5973286937) (lf 8389615675)) (node (node (lf 10330573011789929414664) (lf 14228676692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12819292319) (lf 53332690034719) (lf 3326223)) (node (node (lf 123705863954585) (lf 16913399932) (lf 123705863954585) (lf 123705863954585)) (lf 14027399305) (lf 1892581) (lf 3391829))) (node (node (node (lf 40133852209157) (lf 14227767303) (lf 40133852209157) (lf 40133852209157)) (lf 24741897609229) (lf 121510599237843) (lf 811059)) (node (node (lf 29139004497941) (lf 138550008840236) (lf 29139004497941) (lf 29139004497941)) (lf 9076653869361651826838) (lf 6241869907) (lf 16980549869)) (node (node (lf 7969822186296669536392) (lf 116561655005256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 581699) (lf 1843297) (lf 3178785)) (node (lf 87650737709102135901454371) (lf 1925315) (lf 16040960235) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 85772107743256) (lf 112710479126669) (lf 112710479126669)) (lf 12819226795) (lf 103367511432038939215151174) (lf 1859763)) (node (node (lf 99516339658901) (lf 139650057355316) (lf 99516339658901) (lf 99516339658901)) (lf 11585104751532957843482) (lf 68725718605853) (lf 1148553160883421374)) (node (node (lf 10477894764999764770828) (lf 15436734566) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 97926090784102505085681668) (lf 1013430876934635680) (lf 3359031)) (node (lf 55528357404677) (lf 15906480269) (lf 68726792233005) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 15503515811) (lf 123709085524113) (lf 1957999)) (node (node (lf 3288473609) (lf 100066027552796) (lf 3288473609) (lf 3288473609)) (lf 6863008549520194945170) (lf 53332287348761) (lf 7986667575)) (node (node (lf 100615985504407) (lf 116560715481146) (lf 100615985504407) (lf 100615985504407)) (lf 16979959965) (lf 139103322218653) (lf 3522821)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (lf 48933166964805) (lf 1603340847750348836) (lf 3490121))) (node (node (node (lf 7231862348606289805445) (lf 12080021511) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438747504683) (lf 14295916691) (lf 16175194349)) (node (node (lf 10403111059) (lf 102266124582956) (lf 10403111059) (lf 10403111059)) (lf 11437512784544503578646) (lf 123709622509769) (lf 17114833147)) (node (node (lf 84122774184073) (lf 15033983072) (lf 84122774184073) (lf 84122774184073)) (lf 105015911309487) (lf 105785658223678075989245982) (lf 3211543)) (node (lf 123705863938201) (lf 745551) (lf 16175112393) (lf 3539285))) (node (node (node (lf 84122371432581) (lf 15033171975) (lf 84122371432581) (lf 84122371432581)) (lf 11068532857727317475340) (lf 121510599237829) (lf 2056437)) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (lf 101717107974297) (lf 104576584825608357357961242) (lf 8523735135)) (node (node (lf 32437673631771) (lf 126457259802696) (lf 32437673631771) (lf 32437673631771)) (lf 1630403) (lf 123710025212065) (lf 3178789)) (node (lf 15235063971) (lf 6241755205) (lf 16040943843) (lf 3424613))) (node (node (node (lf 918828891648401540) (lf 102264782405656) (lf 918828891648401540) (lf 918828891648401540)) (lf 1071961176664260774) (lf 103367511432038389123694614) (lf 16980549845)) (node (node (lf 117110136316053) (lf 109963377180726) (lf 117110136316053) (lf 117110136316053)) (lf 1532077) (lf 53332555702301) (lf 3162371)) (node (node (lf 10478164982626875768844) (lf 16913129596) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 125908377215173) (lf 6778806307) (lf 3522871)) (node (lf 12148056227) (lf 778319) (lf 139104396091627) (lf 3309935)))) (node (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (lf 127005875298467) (lf 8265082710607389065360) (lf 140203907735787)) (node (node (lf 14026940557) (lf 10469629980) (lf 14026940557) (lf 14026940557)) (lf 1387137825643986964) (lf 53332287332425) (lf 16577781975)) (node (node (lf 118209782145171) (lf 126456320278586) (lf 118209782145171) (lf 118209782145171)) (lf 34638576148511) (lf 8265136760400524181660) (lf 3211529)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (lf 12101460469257547055112) (lf 1892455) (lf 3260747))) (node (node (node (lf 319495) (lf 12482723847) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 1744981) (lf 132507124990160)) (node (node (lf 1220629) (lf 11543371820) (lf 1220629) (lf 1220629)) (lf 105015642841255) (lf 123709622493337) (lf 17114816747)) (node (node (lf 88520954912905) (lf 1966147) (lf 88520954912905) (lf 88520954912905)) (lf 9371806279240076607646) (lf 123710025162911) (lf 3408153)) (node (lf 123705863905425) (lf 12175328519692063703106) (lf 131956832239816) (lf 3473751))) (node (node (node (lf 110511187435657) (lf 15435874311) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 9003002018649834406084) (lf 2056439)) (node (node (lf 46732801122309) (lf 13893009460) (lf 46732801122309) (lf 46732801122309)) (lf 1515701) (lf 14967070931) (lf 140204578693311)) (node (node (lf 120407194837147) (lf 14227767375) (lf 120407194837147) (lf 120407194837147)) (lf 46734412161093) (lf 123709890961617) (lf 3195179)) (node (lf 12013887651) (lf 14027432133) (lf 9224444023324234498218) (lf 3359079))) (node (node (node (lf 647199) (lf 10201194520) (lf 647199) (lf 647199)) (lf 3557187619) (lf 9076798002144061571270) (lf 16443416757)) (node (node (lf 7822230218758660702340) (lf 117659958689846) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550840477) (lf 68725718491165) (lf 3227907)) (node (node (lf 121506572181645) (lf 123159530176596) (lf 121506572181645) (lf 121506572181645)) (lf 125907840311429) (lf 15369789603) (lf 3473723)) (node (lf 15369347237) (lf 1827023) (lf 139104396091621) (lf 3391859))))) (node (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 53331750363153) (lf 132507057627309)) (node (node (lf 1433745) (lf 125354526933016) (lf 1433745) (lf 1433745)) (lf 3959840787) (lf 9076798001593970114710) (lf 974935)) (node (node (lf 30238650343447) (lf 138550679928886) (lf 30238650343447) (lf 30238650343447)) (lf 1482909) (lf 139103053766869) (lf 3350935)) (node (node (lf 4228112411) (lf 139652204838996) (lf 4228112411) (lf 4228112411)) (lf 56630687899719) (lf 1876069) (lf 3178821))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (lf 1515687) (lf 6107603027) (lf 140203773485231)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (lf 9002839869819446395028) (lf 6510288969) (lf 2056315)) (node (node (lf 7896026205551422750854) (lf 13423370312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12819325087) (lf 1826911) (lf 3244303)) (node (node (lf 88521357631641) (lf 16108011622) (lf 88521357631641) (lf 88521357631641)) (lf 14564270277) (lf 13208400242012120989734) (lf 3211601))) (node (node (node (lf 1630343) (lf 13422878792) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 12544200349672429731860) (lf 1007699)) (node (node (lf 46731190509587) (lf 125355869110316) (lf 46731190509587) (lf 46731190509587)) (lf 9076653869361651925158) (lf 1008925627905540248) (lf 68727732019293)) (node (node (lf 6789122479188201341064) (lf 17047249022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12752191648) (lf 8265145767599913156766) (lf 3440925)) (node (lf 2617548835) (lf 1794255) (lf 7449960547) (lf 3211615))) (node (node (node (lf 42334217805837) (lf 16912539772) (lf 42334217805837) (lf 42334217805837)) (lf 7449468967) (lf 9003002018649834291348) (lf 2056403)) (node (node (lf 117108525670547) (lf 126455917625396) (lf 117108525670547) (lf 117108525670547)) (lf 11584834533905444192282) (lf 53332555816989) (lf 1148555360443678910)) (node (node (lf 15944730714125) (lf 15301640271) (lf 15944730714125) (lf 15944730714125)) (lf 55531042086981) (lf 1013431976714764448) (lf 3473717)) (node (lf 55528894275619) (lf 13758931085) (lf 68726792429645) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 10847144907794593103878) (lf 123709085556881) (lf 8855504637150434525356)) (node (node (lf 927837191354318982) (lf 139648178307096) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550856883) (lf 5973401685) (lf 8523800631)) (node (node (lf 84023517438318590189256710) (lf 109963645616186) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 2072733) (lf 123709890928797) (lf 3482023)) (node (node (lf 12819112095) (lf 16107880534) (lf 12819112095) (lf 12819112095)) (lf 8486430125394151096454) (lf 1603340847750594628) (lf 3375433))) (node (node (node (lf 11074183301) (lf 10470088732) (lf 11074183301) (lf 11074183301)) (lf 1515657) (lf 102157552558725185994768402) (lf 9372026984762365821102)) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 123709622509781) (lf 8523833403)) (node (node (lf 10330573015638421454856) (lf 14362001475) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 17114325175) (lf 69825498701911) (lf 3358995)) (node (node (lf 15100813471) (lf 17047617662) (lf 15100813471) (lf 15100813471)) (lf 7969930299079227113608) (lf 16175128777) (lf 3424597))) (node (node (node (lf 40133852274697) (lf 14228185172) (lf 40133852274697) (lf 40133852274697)) (lf 59926403964965) (lf 119311307530389) (lf 679987)) (node (node (lf 46731190542357) (lf 139649520484396) (lf 46731190542357) (lf 46731190542357)) (lf 9076653868811560468630) (lf 6241869851) (lf 16980484317)) (node (node (lf 7969822190145161576584) (lf 117661166649416) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 680003) (lf 106389051217826615441096736) (lf 3359011)) (node (lf 11208532131) (lf 1925339) (lf 15906726115) (lf 3514795))) (node (node (node (lf 112711552868493) (lf 94568200896536) (lf 112711552868493) (lf 112711552868493)) (lf 12819226791) (lf 103367511432038939215151126) (lf 1728691)) (node (node (lf 117108525703317) (lf 102266795671606) (lf 117108525703317) (lf 117108525703317)) (lf 11585104749883086422042) (lf 53332555767885) (lf 1040509)) (node (node (lf 10478164982626875818004) (lf 1966159) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 97926681115943859833552900) (lf 1859683) (lf 3408183)) (node (lf 55528894275589) (lf 8707854109071898083468) (lf 13429720636300764741676) (lf 3211631)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 12282355879) (lf 132505178546321) (lf 61030076833839)) (node (node (lf 5435957257) (lf 102265050841116) (lf 5435957257) (lf 5435957257)) (lf 1482805) (lf 5973401673) (lf 17114783975)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 1135009372759752860) (lf 139103053717709) (lf 3547567)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 40136939708425) (lf 15906676901) (lf 3162443))) (node (node (node (lf 1105927) (lf 12080701492) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 14698602707) (lf 132507192107217)) (node (node (lf 12013723795) (lf 11543273516) (lf 12013723795) (lf 12013723795)) (lf 11437512780695877238806) (lf 123709622509721) (lf 16980599019)) (node (node (lf 119307280507029) (lf 15301640259) (lf 119307280507029) (lf 119307280507029)) (lf 140200551866527) (lf 123710025195735) (lf 3293463)) (node (lf 123705863938193) (lf 876623) (lf 1974501) (lf 3359063))) (node (node (node (lf 9731907717) (lf 15033491552) (lf 9731907717) (lf 9731907717)) (lf 11068532859376786243596) (lf 134705007239381) (lf 2007267)) (node (node (lf 29139004465157) (lf 13087703092) (lf 29139004465157) (lf 29139004465157)) (lf 1515703) (lf 14967087323) (lf 115457101795695841518534718)) (node (node (lf 32437539397651) (lf 16107765832) (lf 32437539397651) (lf 32437539397651)) (lf 1728707) (lf 123710025179345) (lf 3211559)) (node (lf 11476983971) (lf 7315497029) (lf 16846282987) (lf 3457381))) (node (node (node (lf 918828892453732493) (lf 10201096216) (lf 918828892453732493) (lf 918828892453732493)) (lf 1466419) (lf 122610110881943) (lf 16980549813)) (node (node (lf 117110136283269) (lf 12214460470) (lf 117110136283269) (lf 117110136283269)) (lf 1532061) (lf 68725718556749) (lf 3187075)) (node (node (lf 10805813397) (lf 17046683727) (lf 10805813397) (lf 10805813397)) (lf 117111478853765) (lf 7181492323) (lf 3359035)) (node (lf 15369281699) (lf 909391) (lf 132507057873069) (lf 3342703)))) (node (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 8855378520966094717072) (lf 132507192090799)) (node (node (lf 10805715081) (lf 13892812828) (lf 10805715081) (lf 10805715081)) (lf 1387137825643986964) (lf 6510288981) (lf 16577781943)) (node (node (lf 118209782210711) (lf 16107651130) (lf 118209782210711) (lf 118209782210711)) (lf 69823216705591) (lf 9298167940976811344028) (lf 3227913)) (node (node (lf 18144022470681) (lf 126459138850916) (lf 18144022470681) (lf 18144022470681)) (lf 12101460473106039095304) (lf 56631493189671) (lf 3342667))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (lf 96218878664867) (lf 51132995625029) (lf 974947)) (node (node (lf 15944596496403) (lf 13892943916) (lf 15944596496403) (lf 15944596496403)) (lf 105015642841239) (lf 119311307448473) (lf 17114816731)) (node (node (lf 119307817394325) (lf 1966275) (lf 119307817394325) (lf 119307817394325)) (lf 1564857) (lf 140202833862815) (lf 3490073)) (node (lf 15100813465) (lf 1695949) (lf 1925227) (lf 3490135))) (node (node (node (lf 13490135177) (lf 15436144742) (lf 13490135177) (lf 13490135177)) (lf 1062944631225090188) (lf 8117540287063797563540) (lf 2023651)) (node (node (lf 83418980732527781374738436) (lf 116560312827956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12416622745) (lf 16846151899) (lf 140204310388927)) (node (node (lf 837756402579759250) (lf 14228774996) (lf 837756402579759250) (lf 837756402579759250)) (lf 55530505183301) (lf 123709890961569) (lf 3522861)) (node (lf 8338730055520019054755) (lf 14832771277) (lf 1941613) (lf 3408231))) (node (node (node (lf 647215) (lf 13892780056) (lf 647215) (lf 647215)) (lf 3557187603) (lf 8191327264458147414166) (lf 1135041811574325428)) (node (node (lf 7822230220957683957892) (lf 123157516910646) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16980074677) (lf 105180088500219139439820828) (lf 3252619)) (node (node (lf 14832345237) (lf 125358553464916) (lf 14832345237) (lf 14832345237)) (lf 125908377182341) (lf 15772475619) (lf 3522875)) (node (lf 12148056197) (lf 1958095) (lf 132507057823949) (lf 3424627))))) (node (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 12396644407632502292496) (lf 139104127590605)) (node (node (lf 1302663) (lf 126454038577176) (lf 1302663) (lf 1302663)) (lf 12282405043) (lf 1777753) (lf 974903)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 2072757) (lf 139103053766813) (lf 3416479)) (node (node (lf 4228112407) (lf 123159664394326) (lf 4228112407) (lf 4228112407)) (lf 98530627489893313900199942) (lf 59930162520101) (lf 3195205))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (lf 1368201) (lf 5704933395) (lf 140203773452463)) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 53332287234073) (lf 8389615723)) (node (node (lf 1253401) (lf 1597519) (lf 1253401) (lf 1253401)) (lf 17114325179) (lf 53332690034775) (lf 3260687)) (node (node (lf 123705863954589) (lf 138553901154406) (lf 123705863954589) (lf 123705863954589)) (lf 13490495625) (lf 9076870067985174806694) (lf 3342675))) (node (node (node (lf 1122313) (lf 1105999) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 12544182333624451366932) (lf 1007667)) (node (node (lf 46732801122323) (lf 126455380754476) (lf 46732801122323) (lf 46732801122323)) (lf 9076653869361651925142) (lf 1794139) (lf 1711436586065690716)) (node (node (lf 7969714099905612644488) (lf 13422420040) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1597507) (lf 9371954918371161129118) (lf 3490077)) (node (lf 6644080675) (lf 1925327) (lf 8255299691) (lf 3277151))) (node (node (node (lf 9887797121270329483268) (lf 17046683655) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449600047) (lf 1761367) (lf 2056371)) (node (node (lf 117110136283283) (lf 16107601972) (lf 117110136283283) (lf 117110136283283)) (lf 11585104751532957909034) (lf 68725718605909) (lf 1148555360443547838)) (node (node (lf 51129237069845) (lf 15302516836) (lf 51129237069845) (lf 51129237069845)) (lf 55530505150469) (lf 1013431976714698912) (lf 3506485)) (node (lf 29140078338053) (lf 15906611405) (lf 68726792429613) (lf 3359083)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (lf 11745419427) (lf 132505178579089) (lf 9298226494919463764140)) (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (lf 12282388643) (lf 48934106603545) (lf 7986798679)) (node (node (lf 100615582834835) (lf 12482895930) (lf 100615582834835) (lf 100615582834835)) (lf 16980025517) (lf 139103322218701) (lf 3490053)) (node (node (lf 14966595743) (lf 138552827412566) (lf 14966595743) (lf 14966595743)) (lf 8486466157489704943750) (lf 1603340847750594596) (lf 3408201))) (node (node (node (lf 13221666949) (lf 11543085063) (lf 13221666949) (lf 13221666949)) (lf 101166211170440) (lf 14430150867) (lf 9372026984762097385646)) (node (node (lf 12013707411) (lf 98967589650476) (lf 12013707411) (lf 12013707411)) (lf 11437260579116744491030) (lf 119311441764553) (lf 8255266875)) (node (node (lf 10330573015638421438472) (lf 14362894422) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 17114325167) (lf 69825498701855) (lf 3522835)) (node (node (lf 88521223381137) (lf 139654889193596) (lf 88521223381137) (lf 88521223381137)) (lf 647245) (lf 1974503) (lf 3473749))) (node (node (node (lf 9739988966106397196292) (lf 14362001415) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 59926403915789) (lf 121510330785989) (lf 13651140118577370775602)) (node (node (lf 29138736029701) (lf 100067638165556) (lf 29138736029701) (lf 29138736029701)) (lf 12416639157) (lf 8255168603) (lf 1139548161054703836)) (node (node (lf 7969822190145161560200) (lf 123158724870216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 811075) (lf 123710025212121) (lf 3391779)) (node (lf 11476967587) (lf 1053962173398220994) (lf 16846266603) (lf 3375461))) (node (node (node (lf 774704907479523460) (lf 98966247473176) (lf 774704907479523460) (lf 774704907479523460)) (lf 16040452263) (lf 103367511405016791359471638) (lf 9224480056518695862450)) (node (node (lf 99516071190661) (lf 12214362166) (lf 99516071190661) (lf 99516071190661)) (lf 12819325099) (lf 68725987057749) (lf 1040481)) (node (node (lf 10478164982626875817996) (lf 1966287) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 117111747322053) (lf 6913040483) (lf 3424567)) (node (lf 10773348923200854310916) (lf 663631) (lf 13429788191944845393964) (lf 3244399)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503581351) (lf 132506252353681) (lf 13503516619794991923246)) (node (node (lf 5436088337) (lf 13087506460) (lf 5436088337) (lf 5436088337)) (lf 169328347856932) (lf 48934106505241) (lf 17114783959)) (node (node (lf 118209782161559) (lf 123157785346106) (lf 118209782161559) (lf 118209782161559)) (lf 1564735) (lf 139103053717661) (lf 3383707)) (node (node (lf 14966579351) (lf 16107962464) (lf 14966579351) (lf 14966579351)) (lf 44535120437257) (lf 15369543845) (lf 3195211))) (node (node (node (lf 73735) (lf 12214255623) (lf 73735) (lf 73735)) (lf 32438613270563) (lf 14430134419) (lf 16175194321)) (node (node (lf 14161207443) (lf 13087637548) (lf 14161207443) (lf 14161207443)) (lf 11437512784544503480342) (lf 119311441666201) (lf 16980599003)) (node (node (lf 88520954929289) (lf 15302418532) (lf 88520954929289) (lf 88520954929289)) (lf 140200551833775) (lf 140202833862875) (lf 3326231)) (node (lf 15100813469) (lf 876611) (lf 1876169) (lf 3408215))) (node (node (node (lf 10268778629) (lf 15301640199) (lf 10268778629) (lf 10268778629)) (lf 15906218155) (lf 121510599237781) (lf 2007251)) (node (node (lf 46731190509573) (lf 109963242962996) (lf 46731190509573) (lf 46731190509573)) (lf 12416639129) (lf 14832853203) (lf 140204578824415)) (node (node (lf 50031738724379) (lf 138551887888456) (lf 50031738724379) (lf 50031738724379)) (lf 1859779) (lf 123710025179297) (lf 3227943)) (node (lf 12013854883) (lf 7315628109) (lf 16040943787) (lf 3506533))) (node (node (node (lf 918828892453707908) (lf 13087473688) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691421747) (lf 122609976631495) (lf 16443547861)) (node (node (lf 6641530511650192507012) (lf 13893025846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 2072763) (lf 51132995575837) (lf 3195139)) (node (node (lf 14832378013) (lf 17047347326) (lf 14832378013) (lf 14832378013)) (lf 125908377247941) (lf 6913024035) (lf 3391803)) (node (lf 12148121765) (lf 1712335) (lf 139104127639781) (lf 3482023)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539325) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8486322024707295297670) (lf 8855446076609906966672) (lf 140203907735783)) (node (node (lf 14026940553) (lf 116558702215196) (lf 14026940553) (lf 14026940553)) (lf 169328347742228) (lf 5973385289) (lf 16577650871)) (node (node (lf 6715326495144419672198) (lf 138550948364346) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11732696719070832476190) (lf 9298167940976811278492) (lf 3195149)) (node (node (lf 53328528777241) (lf 16107995236) (lf 53328528777241) (lf 53328528777241)) (lf 12101460473106039078920) (lf 13208400242012121219142) (lf 3440973))) (node (node (node (lf 1122439) (lf 1105987) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 46734814781461) (lf 974931)) (node (node (lf 29138736029715) (lf 116559775957036) (lf 29138736029715) (lf 29138736029715)) (lf 105015642742935) (lf 123709622395033) (lf 17114816699)) (node (node (lf 119309428007061) (lf 16912449603) (lf 119309428007061) (lf 119309428007061)) (lf 1564833) (lf 140202699612375) (lf 3522841)) (node (lf 15100813457) (lf 1679555) (lf 7449976939) (lf 3539287))) (node (node (node (lf 7379382255801213173892) (lf 1966087) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 9003002018649834406036) (lf 2023635)) (node (node (lf 86321931657363) (lf 117659824472116) (lf 86321931657363) (lf 86321931657363)) (lf 12416622745) (lf 9224371956933029675162) (lf 140204310257855)) (node (node (lf 981886983952629915) (lf 14362001487) (lf 981886983952629915) (lf 981886983952629915)) (lf 55531042054213) (lf 123709890896033) (lf 3375413)) (node (lf 1351717) (lf 14027432077) (lf 68726792478821) (lf 3424615))) (node (node (node (lf 9961593105864873607174) (lf 116558433779736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959873587) (lf 9076798002144061571222) (lf 2023543)) (node (node (lf 1237015) (lf 125356540198966) (lf 1237015) (lf 1237015)) (lf 16980074669) (lf 123709890978005) (lf 3285391)) (node (node (lf 14832345229) (lf 126458065109076) (lf 14832345229) (lf 14832345229)) (lf 8412634141899923931268) (lf 15504007331) (lf 3277119)) (node (lf 15369412773) (lf 1712209) (lf 132507057823917) (lf 3506547))))) (node (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 123709085556937) (lf 139104127393965)) (node (node (lf 1433735) (lf 16107372568) (lf 1433735) (lf 1433735)) (lf 12148170915) (lf 53332287348821) (lf 8523800679)) (node (node (lf 47832446984211) (lf 12482797626) (lf 47832446984211) (lf 47832446984211)) (lf 1417373) (lf 123709890928845) (lf 3449251)) (node (node (lf 6375596055) (lf 125358687682646) (lf 6375596055) (lf 6375596055)) (lf 127008023060679) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 11074117765) (lf 10200743943) (lf 11074117765) (lf 11074117765)) (lf 1515685) (lf 6107619411) (lf 9372026984762366017742)) (node (node (lf 1812127763) (lf 16107405340) (lf 1812127763) (lf 1812127763)) (lf 34638307680279) (lf 6510288921) (lf 8389615707)) (node (node (lf 10330573015638421454868) (lf 14227767363) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12819292335) (lf 69825498701915) (lf 3293455)) (node (node (lf 10805829785) (lf 139653412798566) (lf 10805829785) (lf 10805829785)) (lf 14564335817) (lf 16175128805) (lf 3375445))) (node (node (node (lf 40133315338245) (lf 1695879) (lf 40133315338245) (lf 40133315338245)) (lf 1417261) (lf 12544200349672429617172) (lf 811091)) (node (node (lf 15944596496389) (lf 16107536428) (lf 15944596496389) (lf 15944596496389)) (lf 9076626847213796245654) (lf 6376104027) (lf 16980599021)) (node (node (lf 7969822190145161576596) (lf 13893173320) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 565315) (lf 9371950412022486253726) (lf 3522845)) (node (lf 2886000675) (lf 1794243) (lf 109412288176133265261609002) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 17046757502) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 47834326425623) (lf 1859795)) (node (node (lf 86321931657349) (lf 138550545711156) (lf 86321931657349) (lf 86321931657349)) (lf 11585104751532957909018) (lf 51133398294557) (lf 1148555359906676926)) (node (node (lf 51129237069837) (lf 15435874383) (lf 51129237069837) (lf 51129237069837)) (lf 55531042021381) (lf 1013431976446263456) (lf 3522869)) (node (lf 55528894341157) (lf 14832738445) (lf 59930162339885) (lf 3441003)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 12282290339) (lf 132506252353737) (lf 9298240007367613317292)) (node (node (lf 2214731785) (lf 98966515908636) (lf 2214731785) (lf 2214731785)) (lf 12282388627) (lf 6510288983) (lf 7986798647)) (node (node (lf 118207768879251) (lf 13893058618) (lf 118207768879251) (lf 118207768879251)) (lf 16980025501) (lf 123709890863261) (lf 3514795)) (node (node (lf 10671579287) (lf 139652339056726) (lf 10671579287) (lf 10671579287)) (lf 1646665) (lf 1603336999258325028) (lf 3424585))) (node (node (node (lf 13221798021) (lf 11543830572) (lf 13221798021) (lf 13221798021)) (lf 1400875) (lf 14698586323) (lf 9372022478413690945710)) (node (node (lf 14161191059) (lf 100067101294636) (lf 14161191059) (lf 14161191059)) (lf 11437512784544503578662) (lf 119311441764505) (lf 8255135803)) (node (node (lf 88520954929301) (lf 15033172035) (lf 88520954929301) (lf 88520954929301)) (lf 17114325151) (lf 105785658228184424664121374) (lf 3178773)) (node (lf 10805813401) (lf 745549) (lf 1892553) (lf 3490133))) (node (node (node (lf 9740205138888510980100) (lf 14362402902) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11068532859376786292748) (lf 121510330785941) (lf 2023669)) (node (node (lf 46730922074117) (lf 102266661453876) (lf 46730922074117) (lf 46730922074117)) (lf 12416639157) (lf 6107586587) (lf 2089087)) (node (node (lf 1269787) (lf 125357748158536) (lf 1269787) (lf 1269787)) (lf 1614019) (lf 123710025212113) (lf 3522851)) (node (lf 12013838499) (lf 1679437) (lf 15906726059) (lf 3391845))) (node (node (node (lf 918820095555379332) (lf 100065759117336) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040583343) (lf 103367511432038939215052822) (lf 16980549861)) (node (node (lf 117108257235077) (lf 13087719478) (lf 117108257235077) (lf 117108257235077)) (lf 1532085) (lf 53332555767837) (lf 1024097)) (node (node (lf 10478164980977407000588) (lf 16912449615) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 125907840344261) (lf 7181475939) (lf 3473719)) (node (lf 11611185315) (lf 647239) (lf 132507057873125) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 15503646887) (lf 8855446076609906966728) (lf 13503584176538449985582)) (node (node (lf 5436219409) (lf 109961632350236) (lf 5436219409) (lf 5436219409)) (lf 169328347856916) (lf 5973401625) (lf 17114783927)) (node (node (lf 118208171532435) (lf 125356808634426) (lf 118208171532435) (lf 118208171532435)) (lf 34638576148527) (lf 139103053652125) (lf 3178761)) (node (node (lf 14966841503) (lf 138553498501216) (lf 14966841503) (lf 14966841503)) (lf 12101460473106039095364) (lf 9003074083391570215076) (lf 3244363))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 8043744303020015894674) (lf 16175177937)) (node (node (lf 7748434236364146507923) (lf 109962706092076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93696104730988573316399126) (lf 123709622493385) (lf 16980598971)) (node (node (lf 119307817394327) (lf 15436636262) (lf 119307817394327) (lf 119307817394327)) (lf 140200551833759) (lf 140202833862871) (lf 3375385)) (node (lf 10805780625) (lf 876635) (lf 1974473) (lf 3424599))) (node (node (node (lf 10268844169) (lf 15301927012) (lf 10268844169) (lf 10268844169)) (lf 11611185293) (lf 121510330671253) (lf 2007219)) (node (node (lf 46732801187861) (lf 12080242740) (lf 46732801187861) (lf 46732801187861)) (lf 12416639129) (lf 16846135515) (lf 140204578824383)) (node (node (lf 10404368998033204142098) (lf 139651399532616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1613893) (lf 123710025113761) (lf 3309863)) (node (lf 15235080355) (lf 100344827939109294114897932) (lf 16846250155) (lf 3539301))) (node (node (node (lf 647185) (lf 109961363914776) (lf 647185) (lf 647185)) (lf 3959857203) (lf 122609976533143) (lf 16443547829)) (node (node (lf 7822122132367603810436) (lf 116560447045686) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550840493) (lf 68725718556701) (lf 3219847)) (node (node (lf 10537312397) (lf 117661971955796) (lf 10537312397) (lf 10537312397)) (lf 117111747289221) (lf 15772459235) (lf 3440955)) (node (lf 11611185285) (lf 1695943) (lf 139104127639725) (lf 3359091)))) (node (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (lf 11208532105) (lf 1728595) (lf 140203907735727)) (node (node (lf 14027071633) (lf 117658213859356) (lf 14027071633) (lf 14027071633)) (lf 12148170901) (lf 48933972287513) (lf 1144050110474928310)) (node (node (lf 7895918115861830975622) (lf 139650460008506) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819325111) (lf 9298154428528259072156) (lf 3162383)) (node (node (lf 10625756950164884652048) (lf 138553766936676) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14564270279) (lf 13208400242012121219110) (lf 3457357))) (node (node (node (lf 1237127) (lf 1597575) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 51132995510293) (lf 974899)) (node (node (lf 46730922074131) (lf 117659287601196) (lf 46730922074131) (lf 46730922074131)) (lf 135802505322647) (lf 1008925627905638600) (lf 2072701)) (node (node (lf 119307817394313) (lf 16913031292) (lf 119307817394313) (lf 119307817394313)) (lf 12819308705) (lf 140202699612319) (lf 3244315)) (node (lf 8264866511433774596240) (lf 1794253) (lf 8255283307) (lf 3359067))) (node (node (node (lf 24740957921293) (lf 1966215) (lf 24740957921293) (lf 24740957921293)) (lf 3154468903) (lf 9002984002601856041108) (lf 2023603)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 1515673) (lf 1810525) (lf 140203773386943)) (node (node (lf 981886983952621714) (lf 15033172047) (lf 981886983952621714) (lf 981886983952621714)) (lf 46734143692805) (lf 123709622460577) (lf 3391797)) (node (lf 29140078338083) (lf 14832738501) (lf 59930565189677) (lf 3457383))) (node (node (node (lf 1187975) (lf 117657945423896) (lf 1187975) (lf 1187975)) (lf 3691405331) (lf 9076770979996205891734) (lf 1040503)) (node (node (lf 30238247673875) (lf 126456051843126) (lf 30238247673875) (lf 30238247673875)) (lf 16980074653) (lf 139103322218715) (lf 3318163)) (node (node (lf 8117288054694580748428) (lf 16107864148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8412670172895966150788) (lf 15772442787) (lf 3350935)) (node (lf 15369281669) (lf 53331750395977) (lf 139104396091597) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25e24d7c37108b1 0x21fa4d8c977091e 0x25324d9c48f094e 0x252a4dac9850926) (w 0x26d64da848f0946 0x26de235864b0561 0x141628285170799 0x11021e4c3c90029)) (q (w 0x245c488851786ba 0x1aec1e649b99216 0x1bbc4aa49bb8d72 0x26fe40b875e937b) (w 0xcbc04549c19006 0x271640b88029387 0x105404549c7902a 0x251c377894d065e))) (q (q (w 0x1c0c38049c99086 0x1c1c3b047018002 0x10540de85669397 0x273e24289b5139b) (w 0x1a824e8c3cb0a3d 0x275638289d39006 0x276636289d7902a 0x1aa42b285db09be)) (q (w 0x242c4e781bd0c72 0xcb4192808b1392 0x251c377894d065e 0x1a5433e86e71086) (w 0xa5c46a49db8dc2 0x15c0a180b9060a 0x41443b82df036e 0x1da43af82b101fa)))) (q (q (q (w 0x200440187150e0a 0x242c4e7827d0d42 0xcbc19683250116 0xc5433e8843128e) (w 0x23c434a894b0dce 0x276c4aa86e10d2e 0x277628486cc93b7 0xee437c87ff0f2d)) (q (w 0x14341e649df8002 0x205c3d449e189fe 0x279607e82b093c7 0x279e28185130799) (w 0x120a4f4c275052d 0x79c4a749eb8866 0x27b630085f9116e 0x200c382875f052d))) (q (q (w 0x35c4f8c6a113df 0x25344a4849b13e7 0x14144f089e7112e 0x1f4a282c9471246) (w 0x27d63b189e18fea 0xa544fbc56d0b1a 0x17e44f6894f13f3 0x9d428286cd0bb6)) (q (w 0x1a0419588f10a0b 0x276c30e89510c32 0x27ee37d86f893db 0x27b446a49fd8002) (w 0x204439049ed8dca 0x27fe000807d0dea 0x5ac030815302a2 0x20843b44a0182e2))))) (q (q (q (q (w 0x281641087d89407 0xc144f64a078f9a 0xc1428288d493db 0x27b433e869711e2) (w 0x276c30e89510c32 0x1ab435783b88a0b 0x23404583331216 0x1bec390879700fa)) (q (w 0x437a86f90dee 0x16342c581eb06c6 0x251c4a289211082 0x1fa42f646f99086) (w 0x110437883d50de6 0x79c0f585890002 0x81437c85bf052a 0x19340838109040e))) (q (q (w 0x1ea43e782b1055e 0x1c143b487f70ebe 0x1a8440088030e2a 0x2484420848b0842) (w 0x1a042b683150d7e 0x280c40043d584ea 0x3f435082b10b13 0x252c23c8483090a)) (q (w 0xe2c30f827507aa 0x195442189471246 0x1a0418a86711292 0x253c4ed861d12a2) (w 0x1b9433988d50cde 0x23c21eac5050c9e 0x193c37283d50656 0x10542b243d58a0a)))) (q (q (q (w 0x16fe40b88148a0b 0x17b627e85070799 0x1eba379c277052d 0x272c40c46f98e1e) (w 0x20562f2858c8df7 0x1a5c4f6c32b0dc9 0x1a84389880c9413 0x159c4a64a0b8ece)) (q (w 0x1a8437789c9090a 0x1bbc0de894c9393 0x13f41e649c99392 0x6ac2b385630812) (w 0x26d4245808b1292 0x251c4918485139e 0x25324e7c94b1086 0x6f40454a0d8dde))) (q (q (w 0x273c3504a0f8356 0x28460e9821c939f 0x22da509c1e70529 0x16cc4a78a1305e2) (w 0x1d7c47888d504ea 0x22dc1838896942b 0x253c43b8a130192 0xa5c1a185b305be)) (q (w 0x6ac5064a1784ea 0x1c8403e808d0116 0xac437a83190dee 0x81c21484670002) (w 0x78c2ce859f0c9a 0x251449088410ada 0x9d43478843128e 0x16cc4a744678d52)))))) (q (q (q (q (q (w 0x252c50b8467141b 0x1c543fb87d90ed2 0xa5414b80191002 0x273c40187050ebe) (w 0x285448582750d1e 0x1a544e788030e0a 0x186430f86110dca 0x255430e89510d1e)) (q (w 0x282447888d507aa 0x4241c2446793b6 0x1e242b6807d0b3a 0x16cc37b894f0e42) (w 0x81c10280010dea 0x210415882af0146 0x285634789451242 0x210c19789c90115))) (q (q (w 0x1f6450a49c9928e 0x272440087150ed2 0xcbc00c808b011a 0x1a3c4218947052e) (w 0xa5418a88f104ea 0x272250ac8f104ea 0x28543af87051006 0x187c30888d508ce)) (q (w 0x254450488f10d1e 0xf544aa89db0c3a 0x1f4381872888cf 0x253c2b688148e07) (w 0x22dc394c1dd03fa 0x20564a8822d03ea 0x19ac21a81db0029 0x22dc24187290cce)))) (q (q (q (w 0x21dc08283011296 0x400b881500ae 0x1f439086f70dea 0xb9c11780a70302) (w 0x81c10282d905ca 0xac415780fd0406 0x242c04686a904fa 0x1f3c19783250116)) (q (w 0x1c5438287690ee6 0x1b6c4e488011006 0x25144908841062a 0x251c491838b0c3e) (w 0x18744a8868f1086 0x41413e82b28def 0x205443b890b0406 0xd0c04d81b705de))) (q (q (w 0x1ca64a8868f05b2 0x1a3c2cf86490565 0x1da4394894a9393 0x1c143e788010e2a) (w 0x23c434789cf1006 0x114095472992a2 0xd0c40a8a158332 0x125c4e4820305b2)) (q (w 0xd0a40ac951020a 0x13dc22149c9834e 0x272250bc48b0842 0x22c40a887705ba) (w 0x252c42189470e52 0x200438a87d90ed2 0x1cec40187050f9e 0x1a3c4e7880b0e1e))))) (q (q (q (q (w 0x1b9434a895111e2 0x186430f86110dee 0x276c30e8a0911e2 0xf5623383d512aa) (w 0x1172233c7f70c99 0x1d9237bc0e10862 0x205c39c47158df2 0x18cc2b247298ebe)) (q (w 0x205621684788fb3 0x252a4a3c7130ecd 0x14041e649cf892e 0x201c3db49db8a1e) (w 0x2826403876c8f6f 0x47250cc42d08f9 0x200250dc18f0162 0x201c4024a1d940a))) (q (q (w 0x1f744038824943f 0x207e410881e904b 0x1f723b8c7130ee1 0x10b423f47dd900e) (w 0x1f263e587c89443 0x47a511c50908b9 0x289616182c70326 0x1e52513c3cb0a39)) (q (w 0x1f41dc87211022 0x19cc33c89809453 0x28b624d84469457 0x28be25e81bb0295) (w 0x52518c1bb1321 0x1f42519c9091076 0x10c405b47d1900e 0x28de2078568946b)))) (q (q (q (w 0x28e6425895b0115 0x193251dc56d0b1d 0x24a400a4a3d8842 0x28fe4f188029253) (w 0xb7c1164a41888a 0x1d6640887589487 0x522516c4ef1459 0x8b2522c4bb01c2)) (q (w 0x29260fa8a4785b2 0x2392525ca3f0d41 0x39451a4a4d8b6e 0x293e27b86c4946b) (w 0x1112528c69508f9 0x29562458a538842 0x1cca52bc1bb0289 0x10bc22e46ff8dfe))) (q (q (w 0x126c5258a2c8e67 0x296e40b87ce94b3 0x1d1a4e2c9c50f9d 0xc9c16047478e26) (w 0x62e0c5808a94bb 0x297e107828d0581 0xc9c530c65f0591 0x298e1098a5d94ba)) (q (w 0x29963e987f50f59 0xaba533c3230115 0x163a534c68504ea 0x1a5c3714a6b93ea) (w 0x9d414c4a6d8656 0x29c6106822c94df 0x29ce107828d058d 0x163a53ac7f51035))))))) (q (q (q (q (q (q (w 0x1a6423f4a77940e 0x18743714a79870e 0x29f635886cc94f7 0x1b3253fc61f0115) (w 0x1b32540c3e107be 0x2a162ed8a8389be 0x22a543c7150535 0x83c1634a898426)) (q (w 0x270e19689c29517 0x2a3620784bd0ad1 0x2a3e35986b50799 0x1b92533c32114cd) (w 0xb12548c5370d2a 0x16dc4bf4a938d2e 0x1d163878744952b 0xb123cac7950771))) (q (q (w 0xc6c1584a978d3a 0x201c3d54a998d16 0xb9254dc8190f57 0x192c2224a9d8d56) (w 0x2a7e068849f052e 0x2a861cc8093072d 0x162a551c42108d5 0x56a2dec5bd0b86)) (q (w 0x16bc1c441918322 0x8144ff4aa5871a 0xac41578107040e 0x2aa62b6858c954f) (w 0x141c43484a11139 0x10242b385610376 0x10542b34aab890a 0xcbc4e6808a955b)))) (q (q (q (w 0x26ec37086e50c3e 0x226c44a882b1556 0x1a5429b88a7090a 0x2aae2ff83cc939b) (w 0x6444f384dd0d9a 0x1b940878619064a 0x226c44a847d0dc2 0x1ac421686710d2a)) (q (w 0xf3454084588323 0x22a557c67113ce 0x1b8c19686390826 0x14f455785f10c32) (w 0x10b435881910a82 0x229c454889710d2 0x1bbc25184a7113a 0x1a544e688a10936))) (q (q (w 0x121444d88951056 0x1b342f88aaa8323 0xeaa4e6c6710a12 0x16ac03a838d0052) (w 0x225441580590142 0xb7c1a14aab9136 0x2aac045832d155f 0x18e444d882b0be6)) (q (w 0x15a428385ed0c32 0x226c44a840f0376 0x21a424288a70a76 0x22742498897092e) (w 0x227c24788a10916 0x11622f6c6a10322 0x6ec2b34aab86da 0x17b44538ab1881e))))) (q (q (q (q (w 0x124c4508869112e 0x64444f848f092e 0x225a0c8c6a1090a 0x128424e88691562) (w 0x12a444b45ed890a 0x15840dd840f10d2 0x17b444e85090ac6 0x1acc1e645ed890a)) (q (w 0x11644e6856907b2 0x142421685330376 0x227444f88690ce2 0x225424e84930952) (w 0x17b62f684851136 0xa40a284770755 0x16dc44b4477804a 0x228445388a90bda))) (q (q (w 0x64445586ed0dd6 0xcac37441918d42 0x19f429b88a70c3a 0x1a04452867f1156) (w 0x1a144488683113e 0x1ac453d45ed8322 0x22a4453832b139b 0x22442f688a10dde)) (q (w 0x1a0434288ab114a 0x6460c8867d0cfe 0x2aaa2f6c32b0dc5 0x1bbc4544a7b93ce) (w 0x2ac6077845e9557 0x22a559c5350dc1 0x6f453f4ab58222 0x1bac4544a7f8356)))) (q (q (q (w 0x2ae629b86e0956f 0x1acc35a83750799 0x10bc2304abb88b2 0x2aee3318aba957b) (w 0x36c378880f0e5d 0x1fbc3be40db8002 0x6dc557472f8e4a 0xf942e783cc8efb)) (q (w 0x1ece41087b2957f 0xa5255ec5031579 0x2b0e0c88ac19382 0x2b1634284a30d41) (w 0x1632563c115058d 0x1f4c564c6c50c82 0x1d8c383870b1032 0x1f2c39d47078ec2))) (q (q (w 0x1d860c7815e8e77 0x91613381d30489 0x19441b684ad08b1 0x1bf43cc4acb8cc6) (w 0xb0a37ec7c10772 0x194453d4799841e 0x25d454786b30cc6 0x27c23e0c6b11286)) (q (w 0x4d41164a7b8d06 0x2b3e18588aa959b 0x26aa568c1e71341 0x12743504ad38b6e) (w 0x255a56bc68115ab 0x200c56b8ad995a6 0x9dc14b875f0e0a 0x1adc48f88ab01ae)))))) (q (q (q (q (q (w 0x1a8256dc6b111d2 0x16a44d04add8942 0x1a8431e844506ba 0x269c2d78957093a) (w 0x1c3c40187af15b6 0xa5c3af87650e0a 0x247c13b88ab01ae 0x1c3e35888e90d6e)) (q (w 0x269a56dc0d10889 0xc2c3874adf8d02 0x2b8608a82c48e1f 0x294a571c35d088d) (w 0x148c2a54a5386ba 0x2b9e24c8ae295cb 0x2ba62c786470889 0x1d82575c4ef15cd))) (q (q (w 0xc4445547618162 0x45423f43119196 0x1e9c41087f695db 0x10843468445147a) (w 0x15b42c547f78ada 0x1ea43e78ae8947b 0x2ba62d689aa8f9f 0x1a143504aef934e)) (q (w 0x1e5e3cb83b895e3 0x1c3a579c6851209 0x464163470f860a 0x163c532844495eb) (w 0x200c350863b0c7a 0x26aa3e7c7cf0e0a 0xf8c2cb4af78b66 0x1a8451f844295f3)))) (q (q (q (w 0x2bee3418421147f 0x1a8257ec2170585 0x16243504aff9002 0x2c0e08780b69603) (w 0x2c162b483d908b1 0x2c1e33186510972 0x194422c813d08c1 0x1944582413d8cc6)) (q (w 0x9dc4f84b058cc6 0x3240f383109613 0x9dc3af8297052a 0x2c2e18288e88623) (w 0x1a82586c0c91611 0x2c3e0f38ac19582 0x199432c81331515 0x250c07780e1002a))) (q (q (w 0x9dc4f74a8b90ce 0x260c25d87c093df 0x2c1a588c6b10e1e 0x12bc22c4b078376) (w 0x1a0c2c7898f06ae 0x1c2c3e98ac10c76 0x198c32882950ec6 0x116454584608e17)) (q (w 0x1672545c6630ca2 0x79c3854b138ada 0x247c18288e904ee 0x2c1c4cc84a30d6e) (w 0x2c444ab86b313ce 0x1c3c4c183091196 0x1ac44a18975151e 0x24144f78ac48e17))))) (q (q (q (q (w 0x118409e8a8b0172 0x266438589a106ea 0x255c18288e9160e 0x247c33186511622) (w 0x260c4f38a8f0d6e 0x25d435989430e1e 0x1a04577413d8d62 0x1d7c38288030d42)) (q (w 0x1adc48f8277052e 0x1ac409e888b094e 0x1c140648ace8e0b 0x2c2c358813d1116) (w 0x1c8403e47058d62 0x1c4e389873c8e17 0x12142558a7b131d 0x1c144cc870f1306))) (q (q (w 0x23a435b891f04ee 0xe2a390c6b1060a 0x6342a3847f15d2 0x196435a83d90ac2) (w 0x11641bb80f50156 0x26645828173060a 0x2a3c35989e70e0a 0x250c331813d0ca2)) (q (w 0x2e439087c112ea 0x1ac4433870f1306 0x1a0c4ea831082e7 0x117424284ab131e) (w 0x194418288e902e6 0x279c35b891f0cc6 0x1acc4a1870f1306 0x266409e888b12ea)))) (q (q (q (w 0x2b0209ec6b10e0a 0x263c474868304ee 0x121425581dd0542 0xdd455d859708c2) (w 0x266409e89a10c0a 0x198c33086510e0a 0x279c54786b7123e 0x1acc4a1870f1306)) (q (w 0x1f4a09ec6b112ea 0x184431c417394ea 0xe0c2d043118b3a 0x41434882b086ef) (w 0x1c861078a248e0b 0x1cf63628a9b0885 0x28f23e0c64b0885 0x80c16349d586ba))) (q (q (w 0x40c07f89fe93cf 0x289613a829493df 0x277a51ec6430885 0x163253ac5730aea) (w 0x191432486c502e6 0x29ee32c82c282e7 0xe9601183a500b9 0x116e22d865508c5)) (q (w 0x19e4151866b08bd 0x2a2e2d989a088c7 0xb1410f864f0545 0x206c3624a8f8582) (w 0x1f4e3e984df0fea 0xb1c162826b0315 0x206e28184dc8317 0x116255dc0c9052d)))))))) (q (q (q (q (q (q (q (w 0x9d41594acf8cba 0x4b4394829695d3 0x1e6e3cd83b8960f 0x110a2eac5d50c71) (w 0x172585c2970e2a 0x2c4604d80210272 0x1b32531c2d314c5 0x19643278b158bfe)) (q (w 0x1a4c2be866c962f 0x1c6e3ff871a9633 0x4a258dc0fd08d9 0x1bc40004b1d820a) (w 0x14942344b1f901e 0x9dc14d4525884e 0x1af448489ba9643 0x2c9641d808a9647))) (q (q (w 0x28fa593c2d30685 0x137c14b863f0c96 0x26ec30e86e09653 0x11e401f83510716) (w 0x103c204855908fa 0x1a82595c69507ea 0x1ebe3d784430c7a 0x128406887650f96)) (q (w 0x2cb63af88171006 0x205c3e588030f5d 0x137c594875f0eca 0x2c2a3d7c0d10942) (w 0x2642594c63f0c7a 0x134c2a14b2f8b66 0x199408a81110dca 0xb2634b82c30592)))) (q (q (q (w 0xb2410989c90115 0xb2616f832b0efa 0x146e29083bf0a35 0x146c290c1af0685) (w 0x2cc616f86bf0872 0xb94362824b1449 0x20843bb88190eba 0xac43b68769100e)) (q (w 0x15c0bd814301fa 0xcbc48a808b0d52 0x2cc418a8325065a 0xb2447d868504ea) (w 0x258442984df05be 0x1afc21c851b035e 0x2672164c7af1102 0x1084236476d8bca))) (q (q (w 0x2cce19283429663 0x2cd601f803d0285 0x2742164c6ef0591 0x5ec59a49d18782) (w 0xcb419783130116 0x2cd616f8343064a 0x21a406b849d15f5 0x1a541e6887f0a02)) (q (w 0x270c37386e50c32 0x21d441488771376 0x1574204854f166a 0xa4c1fa8415081e) (w 0x130259bc4df0d7e 0x159c37286950b6e 0x143c1894b39941e 0x2ce459dc6bd1376))))) (q (q (q (q (w 0x19643734b398c3e 0x1ba659c86e78dd2 0x18e41118abf04e1 0x14ec1a1808b0c3e) (w 0x1ba6374855109a6 0x16cc56081e71105 0x14dc43f848b157f 0x159c2428abe9673)) (q (w 0xa4c37481bd157f 0x21ec4148875048e 0x1ba643782750d0a 0x1ba41968a0f157d) (w 0x21bc34282751672 0x10e435f882910f6 0x282374c247166e 0x16cc3064abf80ae))) (q (q (w 0x2cd41fd83c50c72 0xc4c287817d157e 0x6ec16f8343064a 0x1afc1498b370dd2) (w 0x1ba616487af048e 0x5f455f896d1669 0xb7c1a183250626 0x2cde35f82930376)) (q (w 0x200259cc93b0799 0x91c59b4b3d8f66 0x1ebc44386e90592 0x270c3724b378dd2) (w 0x15741fa8b34967f 0xc940bd8312966b 0x2cd402b877d029a 0xa4c2ac855d05be)))) (q (q (q (w 0x2cdc44382470d7e 0x157637482c90f5e 0x22a374c1150295 0x18a219bc335066e) (w 0x19942e982c3042e 0x1a5c37386e507f6 0x2cde1958342966b 0xd0a5a0c2d70376)) (q (w 0x2cec3724b438aa2 0x21ec19582d31686 0x157434b8b4110ea 0x1ebc12386bf0526) (w 0x153c31c42c98592 0x5cc38382948abb 0x2d06179889090f7 0xf6c20889bb167d))) (q (q (w 0x26ee34a85370ace 0x2cfe19483270115 0x11e256fc67f15bd 0x26aa5a2c4d509a6) (w 0x2d261648b478dd6 0x146a5a5c02b01f5 0xc4a5a6c1af0376 0x84c1614b4f863e)) (q (w 0x5f420a8abe96a3 0xc9c19483130116 0x2b025a9c1bb063e 0x1a1413a85b315a2) (w 0xb7c1a18b53120a 0x222c4ab81bb093a 0x1bac4cc897510ce 0x91c35f82930dde)))))) (q (q (q (q (q (w 0x4445444ad18b6e 0x110a544c2c50586 0x2b445a44b538842 0x11f2164c7af0592) (w 0x10f42c747af821e 0xc544f24ad18c8e 0x2d26183851a93cb 0x26ea5aac0fd0565)) (q (w 0x12844c58887169a 0x25b421c84850916 0xa5a5abc85f1276 0x6ec44380d1165a) (w 0x9d426f84b11376 0x1bbc4ca86eb1356 0x2cb642f893b12da 0x2d6621082751615))) (q (q (w 0x2d6e06b8307114d 0x2d6c5ac8b2d1315 0x1afc4d5899516ae 0x2cb637586ef09be) (w 0x283c4e1861f0dcd 0x27c25abc551037a 0x26ea5acc2750d0a 0x35c5ac49bb8962)) (q (w 0x18642f9863896b3 0x2d7606b8b0a96b7 0x2cb25afc1610a3d 0x16dc4634b2d8b6e) (w 0x2cb61648b2d16c3 0x108424580d7147d 0x23e44488b638d06 0x103c5ad89bb13b6)))) (q (q (q (w 0x20dc47a88fb16ae 0x22bc480890511de 0x137c37786eb165a 0x276c44949bb8592) (w 0xd3c1bf49099212 0x2cb6301863886ff 0x2d96341868511f1 0x2d9e24d848b1309)) (q (w 0x1c92579c67f15e5 0x1cbc03e47258fde 0xf0c28f431d863a 0x1974240451f8776) (w 0x1884371447b88f6 0x1c7c40787488903 0x127424d894c8e5f 0x1cbe397807c8fdf))) (q (q (w 0x2d2621c86bf1691 0xb245a486ef1181 0x2da656884409693 0x1b125b5c5b3114d) (w 0x27cc45549c7938e 0x2db624e82750d0a 0x1b1432186a91371 0x201c40b88190f52)) (q (w 0x201635088051006 0x21a44dcc0570285 0x3f405c80d701a2 0x1da43b382b1052e) (w 0x200440688210f02 0xc544e1833b0d42 0x1da65ab82750d0a 0x21a25b7c80315ad))))) (q (q (q (q (w 0xa5c06b80d105be 0x9d440687810ece 0x2d5c3b483430d42 0x10e428f849d0d0a) (w 0x2d6441547698d7e 0x1da624e8b6d0ed2 0xf542b386631655 0x1214245894b0a6e)) (q (w 0x1d7c40b880315e2 0x255c5ab80d7052e 0x147c3b48843112e 0xf5613a86bf0872) (w 0x254c453849d13e5 0xf56342827507aa 0x127426f8b2913e1 0x75c0ea866c8ed3))) (q (q (w 0x23ac13b87689657 0x23c444880d705e2 0x26ec375830707aa 0x1bac46543d59692) (w 0x176c2f788048ed3 0x2db620a8638900b 0x20142ae86e71386 0xbcc37588cb0c32)) (q (w 0x20bc26f8439118e 0x22dc24e88af0d0a 0x22ec45a89db1376 0x20165a482c907aa) (w 0x12744028b591119 0x26ec1ea88af116e 0xf9431c43d58592 0x1864371480587b6)))) (q (q (q (w 0x199c33185d89377 0x2d6602d814c9693 0x18e2592c90f1649 0x96431c4b718c3e) (w 0x10542d68abf0c5e 0x146c5a383270656 0x10e45a6851f13a2 0x50a4e8c32b0d7e)) (q (w 0xfc001803d01f6 0x274459f4b738016 0x2d3416a8b730a3e 0xd0c14984390d7e) (w 0x1afc21c8b4d05aa 0x3445948b0893a3 0x1bac445891f0942 0x2dd626f831f0656))) (q (q (w 0x84c5bbc6650585 0xb2a59acb350dca 0xfc02088670d2e 0x1f063e0829696f3) (w 0x205c3b387a98f52 0x1d9e40688030f02 0x1b923afc75f0f51 0x1a823d4c4d709a6)) (q (w 0x2dd45934b7b8ece 0x1ce40934b7d93a2 0x298c3af80fd102e 0x222c50784a101a2) (w 0x283a39cc19910ce 0x19945bc82c30426 0xb4c39c86970dca 0x2dd43758b7d0aa2))))))) (q (q (q (q (q (q (w 0x147c28d84df13a2 0xb1228dc6bf0872 0x146a28fc69d0236 0x1da228dc3d5060e) (w 0x26ec4ed47398656 0x230434b8b3b118e 0xa4c37586ef1196 0x1ce445d88b50d7e)) (q (w 0xb545a783428e73 0x2ca45bd475f969a 0x1d7c43584a11377 0x137c21c86bf0526) (w 0x1ce639c888d01ae 0xf9c3afc02500e9 0x274602b8abf029a 0xb241ea851b0e71))) (q (q (w 0x44fd873e8593 0x208423343d582ae 0x103c258856088cf 0x1fa42f5451b8a6e) (w 0xee61dc8793101e 0x7b4378880f0ea1 0x20843b945eb8002 0x1ce63c0877a8de3)) (q (w 0x1cfe40489e10b21 0x8b23b9c6110b3d 0x1bd4000477b80a6 0x1cd43bf87f28003) (w 0x1c96392807c8deb 0x167a3c9c5370ac5 0x104404547e98ada 0x276e01f8a1a8fe7)))) (q (q (q (w 0xe2a4fdc03d1621 0xfec317438b86a2 0xe261a883888c5f 0x150a1c6c3510719) (w 0xfe42a3454387f2 0x16061aa85808a8f 0x18aa316c3fb0c59 0xfec313462b87f6)) (q (w 0xdf61a7837c8c4f 0x151221bc353086d 0x2d9c4d8454587f2 0x876020821c9363) (w 0x2842314c3fb0c51 0xfc090426784ce 0x47601f811c8243 0x47a091c03f0245))) (q (q (w 0xfd420b411f807e 0x10761fa841c882f 0x106a20cc3f50831 0xf402e441b87ea) (w 0x28463388abc80bb 0x42a1d2c03d0749 0xfb4202410b806e 0xe1601d8384880b)) (q (w 0x13a026c0350099 0xd1c1b4404f806a 0xdae1a3836a86d3 0x14c2297c3f10a5d) (w 0xfcc30a453187e2 0x185e1f986168c2b 0x82a215c34b0855 0xe4104420b8072))))) (q (q (q (q (w 0x286e13e8a988413 0x206a54cc3511549 0x243c484481b885e 0x2a960dd8a8c9213) (w 0x2c124e4c2df1391 0x122c57d4abd8a0e 0x29d61a68a7495f7 0x27ba00fc01f08ed)) (q (w 0xb5c5444477806e 0x2a263468aa693df 0x72386c70d0039 0x1c4400e47098e12) (w 0x1c46391807c803b 0x1f238fc71f00f9 0x1cac054407d8e4e 0x2a639680a88e47))) (q (q (w 0x722393c74d0391 0x1d3c0e4472b8e96 0x1cb63cf83d68393 0x10aa1ebc79d07ad) (w 0x1efc268442b8f4a 0x1d2e3f285c689a3 0x19322e3c7e70b8d 0x1fec326474d8ff2)) (q (w 0x19363fe864c8e9f 0x1caa391c8210e45 0x2084268472b9042 0x1d2e410874a89a3) (w 0x1c223cec7f50fbd 0x1fd439647098fea 0x1e463e587908e5b 0x1c323cfc7cb0f75)))) (q (q (q (w 0x205c3ba470d8f96 0x1c9e40b87268eeb 0x1e3a3a6c8170e99 0x201c3a7478f900e) (w 0x1d6e3c0875a8e9f 0x2a200ec7810039 0x1e040e440a98f02 0x1c7e407871e8393)) (q (w 0x1e1238ec8110e39 0x204400047819022 0x1e1640887948003 0x1f23aac7ff0ea9) (w 0x1dfc39a407d8f8e 0x1d063bf87408e6b 0x521aac3550029 0xef400a434f869e))) (q (q (w 0xd4e1a98014877b 0x521a2c3450029 0xf1c00a435186a2 0x1dfe4928014878f) (w 0x523cac9230029 0x250c00a47a5916a 0x1efe49a80148f77 0x523e3c8950029)) (q (w 0x24b400a47cb926e 0x1f9646980148fbf 0x523f3c8ef0029 0x24fc00a47f590ea) (w 0x1fee49880148ff3 0xf3200ac93b0029 0x241e640118022 0x4e00983cc8013)))))) (q (q (q (q (q (w 0xe121e6c83f0799 0xe2a1a4c3ef0692 0xfdc1c4438587ee 0xe2e1fb838c8713) (w 0xd12133c04104cd 0x10c1a84345907a 0xe36422877e86a3 0x2a621e6c8470799)) (q (w 0x1ad440d43f787ee 0x1e5642187948eff 0x1eea3d2c82f0f49 0x215c3df47bb90ce) (w 0x1f1e41587c68f7f 0x1f7a3e5c85b0f95 0x212c49447df909e 0x1f9641987e48ffb))) (q (q (w 0x1fd23f3c8370fcd 0x218c3fc47f59052 0x1fee42987fa8ff3 0x7a00ac85f0029) (w 0x443fe401f896a 0x201e13a82b08fff 0x5340a184af0245 0x204633a8596901f)) (q (w 0x1182029c0530141 0x27f240bc3e507c2 0x2c0a13cc27904f6 0x19d44d7481b81c2) (w 0x16420980a09043 0x20ae2bb866c8827 0x11ec23e86990709 0x129c2518876907f)))) (q (q (q (w 0x2204254894c908f 0x12a443f4847908e 0x273c43b484b8926 0x12a44ab484b9096) (w 0x12a443748759116 0x26fc3b5489591e2 0x22d613a8807052e 0x26cc4c284971101)) (q (w 0x1fec25387f491a7 0x1fd424b87de91df 0x18842bd85d89247 0x24a620a8568924b) (w 0x24b6328866308b9 0x2c60c780b10245 0x111a0c7c68b055d 0x8c44ff435f86be))) (q (q (w 0x1ffe00987fe8d17 0x24c600980110f8d 0x24d600980111465 0x24de00880130f49) (w 0x1fe249dc0fd1435 0x34414b493f850e 0x4400487e49287 0x443df49af8026)) (q (w 0x24de00489369367 0x273e45d88c70bfe 0x1c8e21280ff0e45 0x1cae11a85750e55) (w 0x149e293852d1451 0x1682296c0091269 0x1c07b49358ada 0x2d433649ff801e))))) (q (q (q (q (w 0x1cde3d987369533 0x4c00480110fcd 0x2ac08f48f591ea 0x2c0e2e48628954f) (w 0x163a4d7c8d9135d 0x296c3c64b058fae 0x2cee1cc858f1623 0x2d3601b80350251)) (q (w 0xbaa498c0091261 0x243ff4b4f82a6 0x67e397819e8fff 0x131e21184c70885) (w 0x1cbe1a583470889 0x55427384c709a1 0xf4c22344c78846 0xd4c1aa866c89a3))) (q (q (w 0xdc01a812a96cf 0x2dd613b8942806b 0x2a8a5bec40f0ac9 0x244d94b7f8d06) (w 0x26744b285ff0026 0x2ce64b68b389367 0x2ce25c0c5f90c0a 0x26ca303c6010c0e)) (q (w 0x17e436649b39702 0xd5c2cb4b838cde 0x1ffe4ad87fe970b 0x4c00480110ff1) (w 0xc64158495b92e2 0x2e1e13e82e692e3 0x19b25c4c677133d 0xcac5484b8b8866)))) (q (q (q (w 0x24cc42a8a28971b 0x1cbc5144b8f92c6 0xd1c220472f969a 0xa243f34b4d8696) (w 0x2e4e0c082e69723 0x2e5618183011119 0x13ea549c32b1525 0x12a44a444fb8dfa)) (q (w 0x217449c8a288dfb 0x1e5c2b889fc972f 0x186435c86e09733 0x2e7632385a09737) (w 0x25c613e810312e1 0x1d325cfc56f0b15 0x26125d0c2810ae2 0x14b25d1c94d070e))) (q (q (w 0x1c425d2c5fb0bde 0x119a18cc319062e 0x12345a945c38b86 0x223c18388ac891b) (w 0x55c3a0879a974f 0x29c17282e70b82 0x191c220415785ce 0x188c37147418b16)) (q (w 0x194c333845e8c47 0x2eae29b88149753 0xd0a206c40d1659 0xb540dd8059167e) (w 0xa34147834e965b 0x109c21489de975b 0xb1410d8ab4975f 0x86e16a8b3f0586))))))))) (q (q (q (q (q (q (q (q (w 0x2ad627e85350ac5 0x158c2b4853b0fe5 0x4545968a2e8fe7 0x2cc0914a2f85aa) (w 0x141c2048568965b 0x2ece016837c9763 0x2ede22c8bb588ba 0x2a7e4df89e3153d)) (q (w 0x168400087890691 0xd2631e8421084a 0x1e26135826d0dc5 0xd3a5dcc74f1031) (w 0x144c2964bbb86f6 0xa241438bba977b 0x1f825ddc2a308c6 0x6740934bbf8f3e))) (q (q (w 0x243c2818bbc9783 0x2f0e216866c977b 0x11025e2c4670eb9 0x2f1e2c58a6594ca) (w 0x16723dac9e30f69 0x1f342b68bc9940a 0x18645de86cc9797 0x2f361b98ab0977b)) (q (w 0x16725e7c57b0cd9 0x1141cd4bd18c8e 0x2f56216845897a7 0x28143c54bd789be) (w 0x11a25ecc3970b3a 0x9cc4f34bdb8842 0x534055812284e7 0x2f761ef837e93cf)))) (q (q (q (w 0x118a5efc3570b15 0x2e422e4be181e2 0x2f961ab846097c7 0x117a5f3c79d0f59) (w 0x2c441cb4be98cba 0x79c4584b118b16 0x2fb6301852c97d7 0x11b25f7c0bb13f9)) (q (w 0x192c2384bf18c96 0x1b92238c1050e0a 0x198c21a811d0326 0x2fce29b847908f6) (w 0x1e7415986490b41 0x1a3c3de87b90ee2 0x2fde1ab845897eb 0x283a5f2c4df17c9))) (q (q (w 0x1f0c2974bf9865a 0xc540cc834297f7 0x2ffe1ca858a97fb 0x2dba600c5e51161) (w 0x245c48c89d514b6 0x1b9a601c5b30b5a 0x246a53fc34314fe 0x2d6c5f64c039806)) (q (w 0x16dc4854bed921e 0x300e48d8c03180b 0x1b12603c80115ad 0x2d5c2b04c098c82) (w 0x20541c2840f0ace 0x302e34a85370956 0x1a82606c5b71235 0x30465548c0f938a))))) (q (q (q (q (w 0x13f43738bf90ac9 0x243c5d24bf98a6a 0x20ec5fc8639174b 0x16cc48b4bf9921e) (w 0x1a04308859d0ada 0x302c489890b0706 0x246c375891f0b32 0x20ec48786ef122a)) (q (w 0x24446068801140a 0x19143824c139806 0x137c25c86c510e2 0x283c20a85050ace) (w 0xcac19689c311d6 0x243c41d86e7062a 0x247c48d86ef122a 0x305660189110dd6))) (q (q (w 0xaac23880f110e1 0x1d4c33c820908c2 0x70c0f38001119e 0x2aa4458835706c2) (w 0x18e448b8bed0b16 0x280c41c890717f2 0x107c237880314b6 0x16742d082630852)) (q (w 0xe0c3d984690c8e 0x1a043508801140a 0x166460589130926 0x1162238c83b121e) (w 0x2c8c1ab86e30c9e 0x10242a983971386 0x137c23883fd082a 0x11a420f86430d8a)))) (q (q (q (w 0x304c60a85230a6a 0x280c3d985bf0f22 0x1a8440088031016 0x242c1c184930d02) (w 0x16646058913181a 0x1bac48f8c031222 0x243c37789151236 0x16b448c44719076)) (q (w 0x14b2238c91b08e2 0x2c8e487850709fa 0x16cc48b83011801 0x2c8c48882c9119e) (w 0x18e430c86df0a0a 0xcb44e18a0f082a 0x2c8e2ed890f1076 0x9d406484a913e1))) (q (q (w 0xb6416f88cf10e2 0x283c2ab8b7097db 0x1b9a53fc34314fe 0x283c30f86390aae) (w 0x179411e88b097f3 0x14d448b82710a5a 0x1b9c20485b30446 0x176c487861f0c72)) (q (w 0x105429d808a9803 0x119a601c6390dce 0x7ac0f185dd175e 0x2b0448b88010b0a) (w 0xf3c24b85b30d42 0x14d429b852d1226 0x1b0441c8907121a 0x9d434282df10e2)))))) (q (q (q (q (q (w 0xb4c47582d9119e 0x29fc6008c030c32 0x245423885db1646 0x246c41d890f0dde) (w 0x24222c2c6eb123e 0x18d4485856517da 0xb4c47586850b6e 0x5660ac84dc8d83)) (q (w 0x300c30c85850d81 0x20ec53f8bf91802 0x11c459185db121e 0x245448d86eb123e) (w 0xb6446744718dde 0x1b061ae8a548b0b 0x78c4fe483981ae 0x242634989cc920f))) (q (q (w 0x2736163866b14a1 0x277252ac69508f1 0x11c448e49dd8ce2 0xd5c535829c94ff) (w 0x2c8e22e84590172 0xda25f6c6710a12 0xf4e2c7858d07a6 0x2fe60a681890291)) (q (w 0x300616b81110295 0x300e312832d0dc5 0xda2605c9c50b19 0x29b21b4cb1f0f06) (w 0x12743e747838c32 0x1a6c10d4c0d86ba 0x247c09e8b8c8437 0x1a1433f891311d6)))) (q (q (q (w 0x251c14e4b8d8d06 0xc244584c13901a 0x3246098c1583ce 0x142449686cc9827) (w 0x24442ed84b90ce2 0x192405c80d70b1a 0x22c40f38295053a 0x296c40689470612)) (q (w 0x304c4384c179006 0x244a609ca7f182e 0x300a60bc90b0926 0x1e4c60b4c038d26) (w 0x243c50784850fe6 0x16b448d47f39076 0xc245f58bec982f 0x125c4888913085a))) (q (q (w 0x304c35084850942 0x1fca5f5ca7f171a 0x10bc0cb8547065a 0x14245f68563085a) (w 0x3f445a47f3890a 0x16c517814b11d6 0x1274245890b1226 0x79c3f9891101ae)) (q (w 0xc241a188b1062a 0x2fac43882df0376 0x20ec60b89190ada 0x304c3508485121e) (w 0x24523f9ca7f171a 0x288241dc7f30dde 0x28be08a869d095e 0x2e625c6c10d1489))))) (q (q (q (q (w 0x80c116456f8ade 0x1a1413a8b0e9733 0x247460a8294961f 0x17b25f5c2751076) (w 0x23ac2ed8697177a 0x26fc52d8beb1552 0x79c376891f027a 0x246c33883091162)) (q (w 0x20ec48e87f3122a 0x35c27787668bdb 0x1a8440185ed1222 0x245460b89190d02) (w 0x128c60245ed8fe6 0x1fcc48a891b0bda 0x192460586a08bdb 0x191c2c547f38c7e))) (q (q (w 0x12dc51b483b888a 0xf341488b66946f 0x2b025dec0110012 0x2ef25f5c2750d0a) (w 0x1a544f54bbd8026 0xf1c3ef8351007e 0x2be61f48af893d7 0x2e2e35d86951715)) (q (w 0x12ac3388509176d 0x29841604bed885a 0x226e44d89308583 0x21f2498c28f15e9) (w 0xd42530c0d70192 0x13dc2464af5851a 0x51c010814a891b 0x14d435d86e4980b)))) (q (q (q (w 0x288e2558a229817 0x270c1a1818d0dc9 0xfe43704c138116 0x187c3714c1587f6) (w 0x3941a74c17865a 0x146260cc45d08b2 0x7ec3dd4c1b8796 0x2e742364c1d83e2)) (q (w 0x10c40558460983f 0x1e6614687989843 0x19b2390c28d0e41 0x2efc2364c238ba2) (w 0x1a3432086430b42 0x84c19a82c2977f 0xfc02082c6866b 0x11741ef837c984b))) (q (q (w 0x7ec1a94c2788be 0x19ac1514c2983e2 0x150a615c4311852 0x30b637186e1032e) (w 0x20643d587d10e81 0xa3c08f4c2f8d8a 0x30ce3cf87d49863 0x306a61ac0230459)) (q (w 0x32c39e4c1b8782 0x171a39ec42109ee 0x1e7c3264c37846e 0x1f6a61dc46d1873) (w 0x8d40f085a10e4e 0x9f42b6868f040a 0xd6c1b089de8e4f 0x30fe201839c987b))))))) (q (q (q (q (q (q (w 0x120a620c56d06ed 0x1d2a621c4350232 0x3c390474b846e 0x31160658aea8e43) (w 0xb0a623c66b08f1 0xcc614582130662 0x147e59f851f0115 0x11f21c4c0430711)) (q (w 0x2f7a1cfc483073e 0xa2c1614c498bb6 0xd742224c4b863e 0x28145e8846c989b) (w 0xf6420d4bd18f66 0x4c00887ba989f 0x7ac2c74c5192ea 0x141c0094c5386c2))) (q (q (w 0x48c0a54c5589fa 0x2e7262bc08100ae 0x2fd43b7846d0f3a 0x12445e04b9d8566) (w 0x2fe40914491820a 0x2fd60fd82a29783 0x2e40a44c5981da 0xe6422280fd008a)) (q (w 0x1ecc3c886f908da 0xd742c787cd0faa 0x12241c184210ada 0x16845f3844498b7) (w 0x10841c1848906ba 0x2462844458ada 0x9bc2ec4be792ea 0x314632c865b04d2)))) (q (q (q (w 0xe2a1c2c0430709 0x10c1fb438b8086 0x14b6487852c87ef 0x249249bc8bb126d) (w 0x17d45c049258d72 0x17de2fb86069703 0x310a303cb95174d 0x1a744984ba78d3a)) (q (w 0x273e2fb89ce9263 0x2dfa40dc4351035 0x1a745764b7f8916 0x2ae634a8ab895db) (w 0x288a19ac6970669 0x9fc3914a238ce2 0x1c8e140872a84ff 0x1c82395c2771575))) (q (q (w 0x30940c54721801a 0x2aee4b58b968317 0x2eba5cbc6751775 0xd1c1b44baf8696) (w 0x2eee33c8c1886d3 0x149a5e8c68d17a1 0x1abc263452787e2 0x26de34889b6898f)) (q (w 0x316a60cc3471879 0x30546094c3d8d1a 0x2e763488b9c9827 0x183a1a4c6470691) (w 0x288a304c6090782 0x2fc13f460f885a 0x9fe1a58348817f 0x232a1a4c2df1371))))) (q (q (q (q (w 0x140c366434b83ce 0x288e09e86711373 0x35c21084871615 0x17cc4ad4c1589de) (w 0x12cc2b14c438c06 0xb541624c5b8a6e 0x17ec2f7895a98bb 0x1ebe21a87ae98bf)) (q (w 0x240a630c5f111e9 0x1bec3624c638dde 0x17940f386a91642 0x30be1ae8c2e8df7) (w 0x7ec3f34c658bca 0x1fc603e87f08fcf 0x1b9a5c8c2871721 0x127441d4c678c32))) (q (q (w 0x1bac481483b86ba 0x31ae35e8c1698d3 0x116a636c665182d 0xf045134c6f87b2) (w 0x63e18d818e944f 0x28ea638c2750e09 0x2c7c38b4c73938a 0x1a2634488dc8e2f)) (q (w 0xab2394c729024d 0x27e2156c2b50c7e 0xc1446c81e704ee 0x16b44b482f5121e) (w 0xeec2d989650c1a 0x22ec2ed896d078a 0x137c24289d8856b 0xcf435485650ace)))) (q (q (q (w 0x258417886e7121e 0xfec37586ef12ea 0x25a434083f507f2 0x17dc62185db0b5a) (w 0xad64b682b50786 0x2fca1ddca5b13a9 0x1cfc35043c38d2a 0x20521e2c49d06ba)) (q (w 0x9f40c743f9895e 0xfd41fd8638831f 0xdf215ac2b512da 0x11742ca802f0746) (w 0x1a7457043a388c2 0xfee08682c687eb 0x11a239fc43106a5 0xd7456d48bb8706))) (q (q (w 0xf4e31d83d291b3 0x145428185131135 0x25861b8845a921f 0x20824b2c7151285) (w 0x136c3364969895a 0x11745408bb292db 0xb422e497588b2 0xad404549f988b2)) (q (w 0x299e15a8a668117 0x62a507c2b5141d 0xad44f7418b856a 0x2a0615a8b5693df) (w 0xcda4e1c2b51385 0xad459f4337856a 0x4e15a801295b7 0x22008c2b50021)))))) (q (q (q (q (q (w 0xad410d4009856a 0x147e15a851e8437 0x3152570c2b51779 0x10b44b442b5856a) (w 0x175e2eb81da92d3 0x264a46cc49f11b1 0x264259fc99113aa 0x25e44b2897911b2)) (q (w 0xb0246cc63d0c7e 0x22a4b2c03f0082 0x3244524b578c3e 0xa2e145866c9767) (w 0xa2a5dec0130f29 0xdcc22d428b8d7a 0x315605580f497e7 0x29b263ac0c91119))) (q (q (w 0x181453e4c778c42 0x1f2a63cc6750a26 0x31ee00880130012 0xd3a63ec61d14d9) (w 0xf3463fc0110026 0x320e1bd83751903 0x1a0c5b28c7d1315 0x26943778992990b)) (q (w 0x2400987fa990f 0x4c3ef4c898022 0x159a645c0090022 0xbcc0af4c8d8962) (w 0x4400a415f82fe 0x31de35c8c76991f 0x2052637cc6f0ad1 0xad4004801106a2)))) (q (q (q (w 0x2bd215ac5070956 0x19fc4d54af5851e 0x324e56f8c918b5a 0x322264ac2130115) (w 0x19946424c978a26 0x85c19582d30586 0x3266649867d16ca 0x8b428980090401)) (q (w 0x14f4239809b12ea 0x31dc3728343037e 0x16bc216830b0612 0xb0c33286570f32) (w 0x85c19582c10236 0x199463e89a905a6 0x85c19582d30586 0x32642d481250526))) (q (q (w 0x24020dfc67d1926 0x1a140df8c778b5a 0x31f44ca41bf8dde 0xcac16982c30cca) (w 0x1a140df88fb042e 0x26220dfcc930cfa 0x165a64dc6810d06 0x7fc0048c9d8bea)) (q (w 0x19a414787cb06f6 0x1cec09380fd058a 0x3240ce82970eca 0x31e437288a50a7a) (w 0x326c31f86b10616 0xb4c33e832b0f32 0x23fc6498c870cea 0x1a044c984a70d0a))))) (q (q (q (q (w 0x1e041e94c9f837e 0x10e41c7804f0e32 0x137c53e43d3802e 0x16341ca85db0a96) (w 0x2341e989510b1e 0x1041478c130f96 0x3f453182c1058a 0x1cec3e489e1024e)) (q (w 0xa5c58387650ec6 0x148c064819d03ce 0xc2437288a5118a 0x18fc35886710616) (w 0xcac3cc84a70c76 0x1a0447f82d30cfa 0x327c4cd8c870d0a 0x324c0df86811326))) (q (q (w 0x32439d8126837f 0x77414a8ac30eca 0xd0c0cc809b045a 0x1b940ca830b0116) (w 0x3f4253863f1806 0xb0c33282c1007e 0x85c649832b05a6 0x13b44d443958cfa)) (q (w 0xe544bf80d11652 0xb4c161866518fa 0x324c33e82170656 0x22421cac4a7037e) (w 0x13bc1e9c9030616 0x23dc0688b2909da 0x1a140df84a7072a 0x25342d488d8872b)))) (q (q (q (w 0xe560df83950b5e 0x18fe00580030f95 0x26943c0c30b1149 0x128459484ed09de) (w 0xe544be899301a2 0x16920dfc1bf0d02 0xad21cac6210af6 0xfdc2d242b589fa)) (q (w 0x13b625086fc87ef 0xcac1698b770dc9 0x142c3c946fd842e 0x1b9a3e5c4ab036a) (w 0x14ec61848d99386 0xb4c37e82c10586 0x2cda561c2170656 0x2d92583c335141e))) (q (q (w 0x31da561c67d1586 0x49456185370dfa 0x1a1433e8c93037e 0x199431f8b068dfb) (w 0xcac16986e50f32 0x1bf464d88ff0a6e 0x6fc34086851926 0x16404541bf8cfa)) (q (w 0x146028814c8c7f 0x184437ec5230dcd 0xcdc4f74ac3862a 0x18941fb4b07984a) (w 0x4400987be9653 0x7642ec4b778012 0x6b60d6808a990f 0x53408980570115)))))))) (q (q (q (q (q (q (q (w 0x443fa4113828e 0x1aec29e86e09927 0x32860118c26993f 0x328e0db81a70115) (w 0x12022a0c5410115 0xdec55844818d72 0xb5c10b82c086f7 0xdee33a837a9563)) (q (w 0x329635c86bb0025 0x324e00480131925 0x31f64378c7d110d 0x12bc5178c0515e9) (w 0xc1c4544ca7822a 0x1bbc4444ca99192 0x2632656c8811957 0x2ac2657c9850dde))) (q (q (w 0x79c4604cb1822a 0x32c61958cb09967 0x1a140df8c7d190a 0x1b9263ecc910d62) (w 0x32163be85418a82 0x31f63428c7d18ed 0x132657c683195e 0x32b265ac3991542)) (q (w 0x32440df8caf1962 0x31f46314cad98fa 0x31f63428cad11f6 0x4c6116813108fd) (w 0x32b62d681bf110d 0x45416b84b31399 0x85c64c8537195a 0x31dc63e8c910cfa)))) (q (q (q (w 0x298c64249cd8d0a 0xb5462e89650cca 0x45456f867d0656 0x1a1447f81bf110a) (w 0x6fe4e68c9b0d02 0x1a260df868911d1 0x273607280f316cd 0x309a5b3c6b3179d)) (q (w 0x317633c82a303f6 0x1ff20abcb9302ad 0x1f7a5c9c0dd01ce 0x2b9a63bc0dd01ce) (w 0xd7452d89e316d2 0x2da62a2848295cf 0xd525c9c0eb1725 0xf3400480130022))) (q (q (w 0x144c2248b670cda 0x245a63ec6710a06 0x35c5a94c918bda 0x14ac5bf4b5389de) (w 0x32662ff89ae8a57 0x11ba31fc03d0c7d 0x225a64dc0370076 0x278c3e04cad8706)) (q (w 0x29942c747c1937e 0xb02532c56d06ba 0x6b264ac965192a 0x26920d1c1430346) (w 0x39c0d141ad8dde 0x1d4c10440e780aa 0x7ec3fd41a38002 0x84c1164caf83e2))))) (q (q (q (q (w 0x10a4051846c9963 0x32e63f58616996f 0x32ee3358af515d9 0x5240a3809b0315) (w 0x76a04dc69d022a 0xbf4456418b845e 0x11bc1c18948997b 0x2e457d4cbf96fe)) (q (w 0x291407783509983 0x30a41a7845e9987 0xa8c62c803f03e2 0x316607886790292) (w 0x7c40fe873f184d 0xf407886790546 0xa7239fc05b00aa 0x30f44d04cc583ce))) (q (q (w 0x309c017845e998f 0x332e1ae8a3a9993 0x31ce56b835d18e5 0x3336461835d116d) (w 0xab2014c02906f9 0x27a201bc0370072 0x140c64b42ad81ae 0x311e32f8c46992f)) (q (w 0x52667c5f10ffd 0x7c43f34cd181da 0x193637c864c8fcf 0x31725dacbb517a9) (w 0x10c462ec2a303fa 0x1cfe078873f18b2 0x10aa615c6791855 0x15dc64e4c598e02)))) (q (q (q (w 0xa2406f82a2993b 0x33563e6858a99a7 0x167a66bc7910735 0x7ec3fa4cd984c2) (w 0x1ce43d84cdb83e2 0x280402f817099bb 0x7ec0f8801499bf 0x7c40fd87a499c3)) (q (w 0x1a6c57e4ce383ea 0x1084245844295fb 0x108424488ba99cb 0x33a632d85d899cf) (w 0x33ae27a83630881 0x268a676c1f10ff1 0x9cc2334cef8b6e 0x9ce502856d126a))) (q (q (w 0x1b32678c0570299 0x745824cf38a1a 0x7603081e90092 0xd1e1a3834d0b15) (w 0x2ef2582c1c70415 0x24da5dec0110012 0x2c6c1394cf58c0a 0x294c3d383830f66)) (q (w 0x172c2c042738842 0x27a438a8a529637 0x1a7456347158912 0x9ee13d829694a7) (w 0x8b217dc2fb1979 0xa145c84cbd80ae 0xa61f180289723 0x310a1f1c5f918bd)))))) (q (q (q (q (q (w 0x1a4c1ca4c438c02 0x12063498480872b 0x327262fc695193d 0x142464b4c9d8cde) (w 0x201e0df8806992f 0xa2a1a4c1b70691 0x1a34620428b8d2e 0x2f3625d8bcc9883)) (q (w 0x111264fc68d19cd 0x141c63744458d1a 0x2c1e16b8b0698df 0x2b02073c00301cd) (w 0x6fc45a4ac1837e 0x273633c89cc916b 0x32fa2b7c34d0add 0xb7439f4cbf8d1a))) (q (q (w 0x25d633889748e7f 0x321262ec67918b9 0xd8400e4c858d2a 0xde01b8a88803b) (w 0x2d4a544c697160d 0x19e439f4487890e 0x2b9e24c8ae68e7f 0x223200ec0c70039)) (q (w 0xfda17ec2ff05fa 0xb5c3308665158e 0x42a17fc2170d36 0x238237fc7570dfe) (w 0x2a5a563c66f0ce6 0xb3c57e4a97859e 0x178e2f1858a960f 0xee01d80390b41)))) (q (q (q (w 0x309a5a9c1fb19d9 0x142673c05b00aa 0x3bc00a405181de 0x31862ff8c6099db) (w 0x1c5267bcc8308b1 0xbc1a74cf981ae 0x2fce0778bf299f7 0x33f607980e50029)) (q (w 0x1c125ddc9f91775 0x1cdc64d4bf197e2 0x32445a4035806a 0x280c3d98bf08e6f) (w 0x3943fd4bf1820a 0x17843cd4c9b81e6 0x9f438245e98bd2 0x1acc35a8cf699ff))) (q (q (w 0xdb46404cf78cc6 0x11da640c9f908b2 0xabc1588207040a 0x2f265e4880088ef) (w 0x340600580030fe9 0x27f413c81df0529 0x122c24e894a84f3 0x9dc5e286f29a07)) (q (w 0xa0411a8a9c978b 0x341e2b7858e9a0b 0x1e62684c6bd1521 0x21345144d0b8d2e) (w 0x46454b4d0d9256 0x1b8c29d8b568233 0x32946474a978dca 0x2d5e35c86bb0012))))) (q (q (q (q (w 0x3432647c1050e51 0x143c4cb4d0d92ba 0x108c2214d0f9152 0x344e2c0866c9a23) (w 0x79c68ac7f31581 0x1a844e2883a9a2f 0x2e162bc8b84938b 0x323268cc2290141)) (q (w 0x2f12646c40f0a6e 0x2a142234bc58d52 0x2fc2542c35d1076 0x17c44ce4bf18d22) (w 0x26525c0cb811366 0x23aa68dcc890be2 0x33ca475c27504ee 0xe7c1c24cf38bfe))) (q (q (w 0x107c241439f8906 0xcdc54b4d1d81fa 0x32c24643378d2e 0x287650e86a0891b) (w 0x2a5e5638b8911cd 0x2a12563c4d90a8d 0x1a8440189e314b6 0x1a8454f8802950b)) (q (w 0x2a7e0df84a106ba 0x17dc4e785f1118d 0x1a842c487048bef 0x138421f8d06939f) (w 0x14fc0ac443f89d6 0x13860f5890682b3 0x2eaa275cc8f13d1 0x8d460c453f8956)))) (q (q (q (w 0x79c5544907846e 0x2eae11882e49713 0x2e0a647c1cf0521 0x1b7c2824d078d62) (w 0x34865e887cc9a3f 0x348e07e852308dd 0x1e4a692c0c913d1 0x1ca44f44d278956)) (q (w 0x1e3e3c7839a8e53 0xad428d85ad0709 0x14dc34a853f1736 0xfcc3f886169a53) (w 0x1a0450e8c408fe3 0xb341614a1d8926 0x1a0c1bb4d2b850a 0xcdc332833486ef))) (q (q (w 0x34b659b81bd141e 0x150c26d83cb1a25 0x2f3e35c8bce89b7 0x2fd20c4c189023d) (w 0x2fd633c8285059e 0x522594c2151651 0x19ac39f4bc19782 0xa1408c473f88ba)) (q (w 0x296c21f8ae68233 0x1f3c40180c501b2 0x6fc1ae84990d42 0x940918348818b) (w 0x2cf4350443f800a 0xb2c07e8d1388de 0x34be34b86e30cca 0x1162698c4a91581))))))) (q (q (q (q (q (q (w 0x124c3504d338a12 0xefc1e5860c9a6b 0x34e62558bd49a6f 0x1a8269dc4a90d41) (w 0x9a41204d3d894e 0x32c24842ed85da 0x350613b8a129a7f 0x21f2559c6bb1565)) (q (w 0x19bc242849d19ee 0xb94101818a9a87 0x9f439c8771055e 0x10c41b989228317) (w 0x121422e845b085a 0x351e12181da9a8b 0x1b12011c0231781 0x29ac14d4bb99772))) (q (q (w 0x2f44561846e94d7 0x2b0e08287b317e2 0xd7a5e0c08f033d 0x14dc5cd40cf819e) (w 0x2fc6354846686bf 0x1b8c6a4c2690bb1 0x2e761c18b9c9a97 0x441a7835308b1)) (q (w 0x35361e680130012 0x353e2bf85cf03b5 0x23720e5c1cb07ed 0x1cda6a8c1bf0d06) (w 0x1ae43114737820a 0xdcc1b68c7e8c47 0x31fe475829486db 0x1b8a567c64f159d)))) (q (q (q (w 0x1a82611c6b91846 0x39462e4d53892e 0x347c5b64d558512 0x6140854d1f9386) (w 0x2aa20c2c2b3055e 0x178a503cc41140e 0x10a42138baf1832 0x117c00280228bc7)) (q (w 0xf6c20c4023984e 0x5440a9868a975f 0x1a2e35582e7153a 0x355e19e82bf028d) (w 0x356621a810f08fd 0x6fc13b86ab08cd 0x29cc66181489ab7 0xb5c34e8115145e))) (q (q (w 0x9ea661c05b095e 0xc54403427b817a 0x2f3e3498bce9abb 0x2b225f2cbe50b21) (w 0x2b0a564ca5b0b7e 0xad26afc6810706 0x2215ac53706be 0xe721afc5ef0bf6)) (q (w 0x1ae463d439d808a 0x1bac4d34d618d76 0x35962d989a29ac7 0x14246b3c6eb1349) (w 0x33dc5c189a29ad3 0x35b61828d669ad7 0x269c4c98d2d1345 0xb3442d86eb0dde))))) (q (q (q (q (w 0x35bc18289a49adf 0x35c634a86e29adf 0x31ea6b9c6ed134d 0x162a6bac6b50d66) (w 0x5942b782eb120e 0x16fc36284f909d2 0x200440186f114b6 0x2ec2f286a91a76)) (q (w 0x305c5634165818e 0x158450781ab0cba 0x12dc51b892d08ba 0xc545a14907881e) (w 0x280c54087050ace 0x1b143758813134e 0x12dc207890709be 0x216405c816512a2))) (q (q (w 0x1a1413e896710b6 0x179424b873d12fa 0x1a82483c6a91312 0x664093873b1016) (w 0x275c36284df146e 0x2ff65fe81269687 0x203450187130e0a 0x2d0c4a88d3b1002)) (q (w 0x1cf44be8679120e 0x22944c48105092e 0x2464354827d0606 0x35bc47f868505de) (w 0x231418289a50bca 0x27144be49078602 0x269c4f186950a7e 0x12a469d86eb1006)))) (q (q (q (w 0x14fe2f2838512a2 0x146e6468a810a35 0x146c4a881650a7d 0x216448386eb134e) (w 0xc0c452896710b6 0x269413e8301118a 0x1a141778919060a 0xf0a0b2cd6f11fe)) (q (w 0x14d463d453f8956 0x347c28285fb0bde 0x216642d833d1386 0x159c20a89c30685) (w 0x259e2d9899a920f 0x2694377899302ca 0xc140d64165860a 0x2a06632899a835b))) (q (q (w 0x104c402875f0299 0xcb44e186df0c7e 0x2a94483853b0686 0x24a231fc1bb097a) (w 0xd0c4e1841513a2 0x22140d689930376 0x216c181830102ca 0x1aa42d98a808ebf)) (q (w 0x25f427b89510926 0x269c31f875f0972 0xc0c452885b1ada 0xc144d28301118a) (w 0x59444282ef1232 0x241a31fc1ad1326 0x26242598d630a6e 0x6b44c981bb0c7e)))))) (q (q (q (q (q (w 0x269442d8165110a 0x34220b2c9a3060a 0x66c09341ad864a 0x54c05f41038206) (w 0x59616c8164817f 0x35aa0cdc2891469 0xc54158463f8a12 0x145e21085168ebf)) (q (w 0x1172483c27705d5 0x2a2251ac42d095e 0x1a5c3be8ca318da 0x35cc540c2d3166e) (w 0xcac6b94b4390b6 0x79c6984b439686 0x24644628c8d84ee 0x59447182f3060e))) (q (q (w 0x2462684c951110a 0x251c3958d6385ea 0x1bbc35089a5101a 0x12940b288e3037e) (w 0x2d0c44285b712a2 0x1fce3f98d30894b 0x259c68484a51149 0x2542252cb430b6e)) (q (w 0x26fc40185b7158a 0xc2448c88c51a82 0x594471896705ea 0x1bbc4d284a511fe) (w 0x26fc4018d3c894b 0x1a544e1854092cf 0x34c42db89508a83 0x9dc14a4b4383ce)))) (q (q (q (w 0x1ba625a86e89a13 0x4de651813714c5 0xb7c02d84b50299 0x12944d144b5835e) (w 0x114422b814c894b 0x1a5c35889ec9ad7 0x1ba45318ca293db 0x3582374c05b022a)) (q (w 0x2af62528993157a 0x238c54f8cef12a1 0x358a677c88502ca 0x358e0b288e304ee) (w 0x345a677ccef1335 0x35946774d6d8bca 0x13aa6b7c97d19df 0x35ce47f8989092e))) (q (q (w 0x268c4d38d2d035a 0x66417a89a50dd6 0x229406484a51326 0x238c442885b05e6) (w 0x2ccc4d341ad82ca 0xbd44d24d778dd6 0x25420d6c1ad1aee 0x200c4d18a371a76)) (q (w 0xc2c452872b137e 0x12944c981bf0a12 0x35bc0b288e3110a 0x266a6bbc1ad1232) (w 0x26fc42c88c51a82 0x22943b5850b060e 0x262418a87370e0a 0x34b4694834311fe))))) (q (q (q (q (w 0x269437589a3134e 0x12944c9885b1aee 0x246413b8d6f110a 0x21660b288e3035a) (w 0x269c6968d291ae5 0x35bc42d86eb1346 0x6d445280c90332 0x2214252899310b2)) (q (w 0x266a42cc16511c6 0xc2446282771686 0x238c42c89a51346 0x6b448c888502ca) (w 0x1f020d6c9a30b66 0xb4c47f47c189ee 0x2d0e0df86a090b3 0x35be45282f31231))) (q (q (w 0x2d0e0b28b4311c5 0x22c4f481591765 0x141434b861f11fe 0x1aec29a8c0b0dce) (w 0x12944c9885b085e 0x25f40b288e3110a 0x102463d415999de 0x12944c98c670aca)) (q (w 0x8ae11580a09767 0x229406489e910b1 0x187c045822b00d2 0x221442d84090c72) (w 0x264c0d6816511c6 0x2f8c4f44d73894a 0x23fc327865d0aa6 0x186453686e30c72)))) (q (q (q (w 0x14ec6b98d6118f6 0x59447181591766 0x12944c98cef12fa 0x26fc4018b4282b3) (w 0x28dc693884b02b2 0x12944c98cef12fa 0x1f663ec86e682b3 0x266c46281e70fe5)) (q (w 0x238c2fd86031767 0x35ce2ed888502ca 0x31ec2f785f31765 0x176c3ec85351ae6) (w 0x349c4a8884b02b2 0x22140b288e3146e 0x12944c98cef12fa 0x266c68b88c482b3))) (q (q (w 0x125c2ed85ef0be6 0x186463389890aba 0x13f46b08c7b1522 0x22140b288e30a0e) (w 0x12944c98cef12fa 0x1af419b88fe8fb3 0x1cac0938919020a 0x1a8440689470e26)) (q (w 0x32429b8989092e 0x6d430f88a50dce 0x5640cc8a0f037a 0x22140df885b0fb2) (w 0x12944c9816511c6 0x262424b89ce82b3 0xcac47588ff1a52 0x6fc0ac8315064a)))))))))) (q (q (q (w 0x25f40b288e3110a 0x566252899319de 0x359a19bc26f0c5d 0x251c4f480b90c1e) (w 0x238c2528993101a 0x1f66677897d02ca 0x283e44284a91685 0x6b450787d910b1)) (q (w 0x28dc4a88159134e 0x12944c98cef12fa 0x286c0648d6e8fb3 0x22144a3877113d2) (w 0x1a823b8c16511c6 0x23fc0828771101a 0x12a43ec898905a6 0x22140df8a3712a2))) (q (w 0x25f40d6816511c6 0x269c252899319de 0x35a44c9477182b2 0x269c677897d094a) (w 0x15982b2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,131952268165252),(14,30528992835895347489480709),(15,552186244958834735082623836293),(17,332153477494246187551254757495941190852756),(20,125357748953229),(26,35666780062882016161636359),(27,421967250557172199599835663569579493425156),(29,1612353544697692167),(38,1188963496839159812),(39,1188989885118226436),(40,65289853400915678338359429),(41,936836693155217541),(46,900803498022609028),(62,14942214005766452543494),(69,95668115996806),(77,65289927187904619238072468),(84,130869245464505973024653331),(88,117659959255191),(95,124824727087445609443172371),(98,250093207523070283724399869958),(103,102762089264516543759458309),(109,1703885825068828578298268649308164),(115,6789185531782209126533),(129,84628054247696038992486420),(133,10256777031044749778962),(137,534855083523274098506038673542),(140,968378385771700371),(142,819742003801809042),(143,963857191877664914),(144,963870386419859607),(145,963870386419851410),(152,40878142403238244656586332739084689557),(155,977381735259119750),(158,16980598910),(171,3501383072076922303766703468608220092350824471),(172,1085493968865788006),(175,544759509646406076895413289100),(178,15436521574),(185,4612172462718655553572),(194,6288235307460345269194200354848786),(196,963858841145106578),(197,71949049537185222856822018935915765815),(199,1396185707433091110),(200,25234210844),(205,959366236768223379),(207,237708063293524588113074192390),(209,163424407381511107640194809860),(214,126456186470502),(223,974901),(228,130869835760325128897200163),(229,74357719596934553090171043),(260,1324087980348203042),(261,1324114368627269666),(269,8523220018652425355398),(270,1035927981531652258),(277,936850438057238668),(290,128655344099495),(307,126456052408487),(313,2743242137649885606854581325556615383649689620),(316,983017480915911197966488092676),(317,169328347652115),(319,7261357679448126950716917101412356),(325,9408938480159858057399),(342,1387155418165714973),(346,77078097884008095074148565),(352,855785096552431766),(356,121504424173621),(374,105014904578210),(381,139100770697260),(382,139100770631708),(383,1130534363857346713),(392,886437914616764074627049472070),(396,119686534117683002794442758),(398,311984466277949301900057903110),(408,1107988325019869359),(410,1148519072331612335),(411,1144045712696983743),(418,89070240825411),(419,195720318328899),(420,84122707067025),(421,9371720677856370925605),(423,887298196832829572),(424,109412279795844),(425,950348591616016516),(426,1022406185653944452),(431,1085497817693896837),(436,207996898847158477818741964804),(437,11953940565911115702276),(438,8634058128326315778182),(443,13208332681419566948390),(445,8449581680390569140357),(446,1026932878649892996),(447,1026937276964839556),(450,15436677319),(452,14362935495),(453,15436792007),(454,89070240825423),(458,1148547113099509926),(462,12101681153886296547396),(463,9076834034239615418518),(465,73752592523266994902179988),(466,108312097063049),(476,269902968788186869195566759980),(477,15385071002865149583433),(478,923326993851793540),(481,77077323008161509486805144),(482,4353918045686252249124),(483,986377388634980484),(484,1058434982672908420),(486,128657491853447),(489,100063880069148),(490,1825580282690812405835944039596036),(491,126941195970631135958433804),(497,1085497817693896828),(506,7932955736791659724953),(507,9076870067985174937766),(508,9076798001594171441305),(509,74355727132375418844422291),(514,1513262256791060496),(518,1085498365838729361),(521,8892235955024304414860),(523,1080987069898653896),(524,1008921229187940496),(525,1080978823225868432),(526,1080987069898653840),(533,15052948535398095282194),(539,981902380739747986),(543,64684246675878354619572357),(546,31133566489239492302782484),(557,990910679573102740),(561,65289853454972069885542548),(563,15237560108916392214578),(568,12483272762),(571,421969743184182849975524084990973204103172),(573,999917878962077846),(576,140203505017022),(579,12544222867120810532893),(582,12544348967910376710169),(584,84628386433217747979804692),(594,15435874401),(602,968384431340593300),(611,1022641234502095135462077472788),(616,102762716471831098466869268),(621,334878395169593665187956620903309435486366),(624,119989614136321549866778630),(629,26599578012717786016718868),(630,116561655046169),(637,2150173130585465956269840052797468),(642,8892344075504718184593),(651,102762421323925919248326729),(653,9408924968811555790982),(655,64986552030362043277246598),(656,104465953955993),(658,103367511445551387431854150),(659,2576128492272046993798200480104454),(661,12618144956902162472982),(662,1053962173263855674),(663,12913288357932669026334),(664,12913288357382577635358),(671,77077323003656810347806872),(672,9408965495707892056198),(673,1008928926708973726),(674,1144037465621479582),(675,1144036915530088606),(686,8892402629996791455965),(695,250093812170447533423001124868),(704,1053968771944571042),(706,102266996998196),(708,3088695),(734,1603342497420714052),(735,3416445),(737,124826092412250233525387314),(739,126941712560545388294848554),(746,1085497268340654251),(747,75868766168444007664091299),(753,3969702804136231098607738573545375659219533828),(756,123315045777652445849600045),(757,247607956756579826726766428164),(758,837725059920863261),(763,139104127500332),(771,3490021404),(772,1135039063399366828),(775,1139534415213011092),(778,1648378493627318318),(779,1648386740300103726),(785,1148553160681832623),(787,1144046262788374758),(788,1080995317913796782),(789,1144046262788374702),(790,1144046262788341934),(791,1144045712696983726),(799,626471412839932633409230905446),(806,12581228962302216781874),(836,139652339499127),(837,28683385836118142332270315980964047803659843584004),(864,12544240881519320178708),(883,140203706269886),(884,7933005276387560595590),(888,3383611),(889,169328750534676),(890,3006743),(891,9003002018649833939091),(892,3514709),(893,37782658519623655907237908),(894,140203706007647),(895,10883966329550874533906),(896,15089733908562725355524),(897,15089787958356128956422),(898,11437373172956055093273),(899,11400650846886330859556),(900,128450877253388956818538501),(901,14462598659850004201478),(902,129659803073003585993244677),(903,139105066270805),(904,14610172612439680614406),(905,3547417),(906,30528587061584316315639828),(907,9777071615334374490116),(909,3252489),(910,3219725),(911,14351918195407746891782),(912,9076761955752708694168),(913,124825391170226766032961571),(914,14794640053176776130566),(915,31133566412664003778420771),(916,26598397412078324008796180),(917,1387141124380139545),(918,128452353245149422426816524),(919,31060032041904160473561125012703293039438213578768),(921,9003002020299303198868),(922,3350807),(923,3210012722242485723161),(924,3547451),(925,3514649),(926,309521886043736399437541646361),(927,604181238061297195281848410260),(928,881516070650809633275095195716),(930,3514653),(931,3547421),(933,1022575348745992497062811754541),(934,15385134061506068627506),(935,15532708014095745040434),(938,3252519),(940,3219755),(941,3547437),(943,11437841578103627202582),(944,119859250946199),(947,13909259411126936313876),(948,139649520476204),(950,1080989263283986477),(952,8892366592399316811878),(953,13208945181965079560230),(954,3416379),(957,828753601908318341),(958,12751937681),(959,1139532766214004890),(960,139103656787996),(961,1148555360108110007),(962,14499618272979467206722),(964,1148555360443162791),(967,15532554870816015695880),(968,3514697),(969,9408852908468806017184),(970,900808995714924616),(971,14610298737421724516418),(972,1107989974287311011),(973,15053020595190753755202),(974,3481959),(975,3514711),(978,774708206148550700),(980,1148553159742546110),(981,3449173),(983,9076798002144061104275),(985,3383639),(986,2810197),(987,3449175),(989,1144003375592931454),(991,1026909785281298532),(992,126035128777207018860814356),(995,729668911339962396),(996,3514721),(997,1148541614467752093),(999,3726638666390345908244),(1000,3449189),(1001,1607906571395743852),(1006,3449191),(1007,963859390498111574),(1010,810737003167514676),(1011,819754649057902646),(1012,13208400242012121243686),(1015,123158724812885),(1016,38085258972452033805811718),(1017,32644723768254779986575385),(1018,729666712316706840),(1019,2474709017822220544144454808125460),(1020,1134996176338190460),(1021,1008895386771816544),(1022,954852191243370580),(1023,1053962173800874068),(1026,132507124867277),(1027,1396149973036736534),(1031,4320608862524291282464005604655240),(1032,8707894651364685938852),(1034,9076798002144061595846),(1035,9003078578194030895252),(1037,7933059316282608001171),(1039,3383679),(1040,8449599696438547857609),(1042,3137895),(1045,75566940623006105582846130),(1052,102762421301406270904246301),(1053,107606942218116409842016276),(1055,67103352950441143751065734),(1059,123158725328985),(1061,117661167190105),(1082,1144024266716463193),(1085,4612172462718655569956),(1098,900819991233503286),(1101,1053962173263609884),(1114,279253417023684628),(1117,846786653983331405525146026057),(1129,123159664853081),(1132,1148548761762529414),(1141,102266795630643),(1143,8264871011734195830873),(1146,1053962173263822902),(1155,11585104749883287748634),(1156,1148557009375518910),(1159,1139539363417989148),(1169,7895936130260004798553),(1170,1148547663124029610),(1172,8892344074404938121361),(1174,1130524467246309524),(1176,968375087236694163),(1178,13208400238163696074790),(1179,1053962173263740972),(1181,1396198906136059959),(1183,9297974263098257735804),(1185,1387155418031472665),(1187,3547445),(1197,1135035763589218428),(1200,8449599696438547783828),(1202,104465954168967),(1203,169882466131993),(1204,1031445275377049801),(1206,74357940935343790536409266),(1208,11437512782895235981337),(1210,626473226154834541713504747720),(1239,1053962173263806516),(1240,123159665344601),(1241,1139541013557887076),(1242,123159665246297),(1243,846844682090604492249562013718),(1244,9335178535360133816533),(1245,414379549934395412),(1246,138551887667272),(1247,3416373),(1248,3088693),(1249,140200551514246),(1250,841834894010688850359902347284),(1251,1697925787183579228),(1252,12751986841),(1253,3449141),(1254,619044376439724661944037318790),(1255,35666558697435789668007961),(1256,4482947375374922244458048463773841),(1257,27918254168),(1258,13134568225872584286281),(1259,25569443928),(1260,4612235522460361654360),(1261,100065961246871),(1262,1139548160517742805),(1263,2150158270771006118228631549427716),(1264,3481957),(1265,3416405),(1266,11437841596249796960306),(1267,4381530368342877992108847482986632),(1268,169328482099220),(1269,77077212341178725563400278),(1270,140204712902839),(1271,74355948493304302486552710),(1272,531473138098520084),(1273,4353827964895464144925),(1274,2924853),(1275,1391671665398423588),(1276,9003002018649834406021),(1277,109961968525449),(1278,14647012050793696116740),(1279,954852741670437013),(1280,25942680003081725013854013281011702741382419578886),(1281,3383607),(1282,3383655),(1283,32644797613785567904186404),(1284,3449143),(1285,20737605720),(1286,132504573739080),(1288,1139531116543770772),(1289,1387164214124494893),(1290,10330901836139807842326),(1291,12544348967910376710164),(1292,9076798002144061595798),(1293,1396185707433091094),(1294,463926292795432998),(1295,3449209),(1296,9076770979996407218326),(1297,1139540462795399294),(1298,169328482099236),(1299,1135036313747824796),(1300,2150158270771006118235229424582662),(1301,134702322122836),(1302,12544222866020157857812),(1303,968391031162069145),(1304,1026909235994984544),(1305,837758600931737658),(1306,9003002018100078125204),(1307,8892344074404737130656),(1308,954858789118541908),(1309,1603338098971279396),(1310,12544339963460102823956),(1311,4353845980945388814356),(1312,13909241395078958186516),(1313,91270472212616),(1314,64382716314343088936083592),(1315,99516943728776),(1316,99517413507208),(1317,22885089368),(1318,13490356276),(1319,14020088513050138288157),(1320,9408839395470833500310),(1321,7932928714643804045465),(1322,9408839395470833500358),(1323,8302007694811517321352),(1324,4353868497293116940308),(1325,3416421),(1326,828762948495523990),(1327,855785096552407190),(1328,954846687443263509),(1329,12282355862),(1330,255046176864330879080394727460),(1331,105015910989958),(1332,1396149973036736550),(1333,30528992813381748808515604),(1334,140204511707319),(1335,1387138925356941332),(1336,828758549710790792),(1337,1107986675685154966),(1338,255045572327589054522597621764),(1339,1616847798140436516),(1340,8523368657784919367830),(1341,9261121310098747441318),(1342,1148557009576886492),(1343,16912957498),(1344,9408924949567954428038),(1345,1139548161054703709),(1346,5132068673492344190401825829625876),(1347,1535756613347213332),(1348,1148518522240049296),(1349,139654150996068),(1350,8892344074403931488409),(1351,470472832268470357780556054665),(1352,1148555359034204350),(1353,1148519072331612310),(1354,14228725844),(1355,134698496720948),(1356,75566940623001154357485715),(1357,3121493),(1358,11585127269531094761514),(1359,454910296507981849),(1360,12101460469257547055121),(1361,103367511432038939215175702),(1362,1085491220020011161),(1363,963857191877664917),(1364,1603340847884836900),(1365,138548934877212),(1366,8892344075504449749137),(1367,12751995033),(1368,1040435979809398934),(1369,1148553160883445979),(1370,9408852907919050186912),(1371,138548935122972),(1372,1148555359906701527),(1373,72539460291987127899766800),(1374,77078282301904287928942694),(1375,936836693692129420),(1376,48382068801572),(1377,8377266551395287533305758818426905),(1378,206714696179767),(1379,1144036915261628574),(1380,15385147566807594008612),(1381,9261256435132012273865),(1382,6789149506834017755287),(1383,1112510068736827588),(1384,13134536690778379681813),(1385,17047298174),(1386,206716105564233),(1387,206715098931273),(1388,17046683720),(1389,105015642554502),(1390,206716105564185),(1391,17047535735),(1392,5071211541165355067697820354396340),(1393,102762421323925919114010644),(1394,106393699810843989130215456),(1395,126034243374027727887212580),(1396,11437512780696078565398),(1397,102762421346442267177754644),(1398,7969961829224420925593),(1399,17046683750),(1400,25233653815),(1401,17047142519),(1402,109413689352324),(1403,17047527550),(1404,9003042556543501631629),(1405,50583374045204),(1406,1040435979876753586),(1407,27649818712),(1408,20871823448),(1409,1080995318115123374),(1410,1324114368627302439),(1411,1040435979809628338),(1412,531473138501197844),(1413,27808540860944495759736852),(1414,4353827950601812811801),(1415,454911944567463981),(1416,267425577478545607964517515332),(1417,13208400242012121243718),(1418,9335178535360469369037),(1419,1139546511585804493),(1420,77078245471474781429055651),(1421,1067479570826682530),(1422,84628054391824420939399176),(1423,14351864145614343290884),(1424,1387141124380196884),(1425,4949452702198146668740914293678116),(1426,837765198806908986),(1427,12752183456),(1428,9408947490108965830831),(1429,9224480056517621768355),(1430,963870387829194903),(1431,132506184351840),(1432,103367511405016791560798230),(1433,140200283406496),(1434,77078097879502844098707639),(1435,140200082071712),(1436,131957100593356),(1437,250093509865183132177553195016),(1438,3088727),(1439,881482829618542760213879627849),(1440,102816551452700),(1442,9076793500193768792262),(1443,17047617661),(1444,1071986469458567338),(1445,7822230225905956069522),(1446,1531274456747122755),(1447,94905178111042243969392659),(1448,9076653869361651925167),(1449,1135006622973837436),(1450,11437661434118532382758),(1451,140204578832588),(1452,7969898764533436194964),(1453,1148550411902910637),(1454,27808540860944495759736861),(1455,9298154428528259072029),(1456,13490290732),(1457,414379000178581533),(1458,14362787959),(1459,76473634987717077598093490),(1460,5152341173534742342002605238239382),(1461,15369207836),(1462,1085498367919530129),(1463,228705331486793),(1464,1148550411970019503),(1465,64079857652130375701569671),(1466,1387155418434150425),(1467,1053967671761666148),(1468,855784546460819582),(1469,4353845980945388576788),(1470,8892344075504718520480),(1471,1540282755446382614),(1472,139104127500388),(1473,1139548160853319900),(1474,9003074083387409195077),(1475,11585104751532957949978),(1476,13134568225872584024109),(1477,9408938480160462266546),(1478,64382716314359581811826824),(1479,564532698138107373520033136656),(1480,99517815881782),(1481,729669461565677652),(1482,12147064860),(1483,567041827846105093127747567750),(1484,101166076723239),(1485,1148553161084854494),(1486,255042247670882120309248671766),(1487,1603340848153272388),(1488,126035018231859363464044579),(1489,8523404677778193956936),(1490,8892398122548403322938),(1491,999917328065290387),(1492,1022435876964696212),(1493,94905178124557991190847533),(1494,887309743919513732),(1495,1008927826593251472),(1496,8892344072205713907872),(1498,4949472510447811757483962417119432),(1499,604183656060523895077528502472),(1500,309521886412761358952064237618),(1501,604181238061297200779406622854),(1502,1053962173263970376),(1503,37178269378793631952191510),(1504,237708063293524588113074135046),(1505,75566940623001156841021618),(1506,37783285735956404582653972),(1507,267425577478563626761878913092),(1508,13909376516813084180550),(1509,13171506753864702140486),(1510,9002970490153102155909),(1511,9408938485109069856946),(1512,124825649622825824359596054),(1513,12101681153886296547398),(1514,9003002018649968648388),(1515,9002984003701568995421),(1516,2393596711172995706962154353115204),(1517,103367511432038939215175750),(1518,1026942225304035460),(1519,1603389776487817314),(1520,65289853454972069885542553),(1521,9003002018649834405909),(1522,7221141998022214130081459052716068),(1523,1144042962843959422),(1524,9113790569483148492948),(1525,48382203043876),(1526,76472970819351034809909448),(1527,982944339723124794798035222532),(1528,124826203092707527279206450),(1529,8117540287063193231493),(1530,959367338091774085),(1531,9003002018649834405957),(1532,7969822189595405746312),(1533,14462814860124271362078),(1534,84631596171194570847207444),(1535,107598382897339361682595849),(1536,7969817686545936883848),(1537,140204511649967),(1538,7969822190145161576581),(1539,226506308231241),(1540,1711436585126092892),(1541,1148553160010981566),(1542,454910296507842580),(1543,23958831192),(1544,4353918046786837741604),(1545,77078245480456139744346246),(1546,3579060210200035606557),(1547,1148555360443703471),(1548,2150185509078721673959301611405318),(1549,1058469072567173276),(1550,1144013822228578430),(1551,7261949424761281316156492445171734),(1552,9003002016999425630355),(1553,77078097897524390775996594),(1554,1107986675685277831),(1555,604183655912936430039030988932),(1556,950359038251647110),(1557,7859263336088861835398),(1558,77078245480485829914345686),(1559,309521886043794948981678317641),(1560,7896030720696392024215),(1561,2924887),(1562,887310292803158149),(1563,1039906509295987820911399493677),(1564,12655015938597054988338),(1565,2474746155116704740840080767598614),(1566,4381456082568430915963916080717860),(1567,99135496273106795925479432),(1568,13208332683068834390054),(1569,1085497816955330684),(1570,102762421346442267177754649),(1571,999917878962077875),(1572,1603411772693061730),(1573,1107988325019869350),(1574,102762421305909871135760404),(1575,1080978822957408400),(1576,1112518866104737967),(1577,13134536697924534312965),(1578,6641530511650326749316),(1579,534854781291855223645763944593),(1580,1825629815405912092242252031639556),(1581,9408852908468738457753),(1582,534854480019712089810678464660),(1583,140203706245335),(1584,9335137999113988522038),(1585,138550679707702),(1586,309521885785499997353873580077),(1587,1148550411903025342),(1588,138550679953462),(1589,1148553161084461231),(1590,1148553161084395695),(1591,8302007727800557240468),(1592,11437373172956055117849),(1593,463926292661215268),(1594,6346382552037966684181),(1595,7895936133009253769302),(1596,1148557008570065101),(1597,1053968771273293926),(1598,626473226818966870711997210802),(1599,1387210952025743396),(1600,604185469449262325870014120137),(1601,1053968221517553861),(1602,77078245340847849830817926),(1603,75566645439072129009475747),(1604,1053965472738410592),(1605,1053962173935091798),(1606,3726571098101277630489),(1607,6863008549520194969746),(1608,1026922973514604573),(1609,1053962173263577112),(1610,7010591510956984156304),(1611,1139539363417989216),(1612,76473450488750592482508852),(1613,8265100711259184210016),(1614,1139539913710534820),(1615,12618036868861838139465),(1616,4949472509238775234879745149796489),(1617,95668317397126),(1618,140204578537635),(1619,64987621946024667173355673),(1620,138546786959388),(1621,138548666441752),(1622,7379400247656378327068),(1623,1008905833407463520),(1624,828762948495507592),(1625,8264916019689566937125),(1626,812168458122259784092505800708),(1627,103367511405016790553763859),(1628,1765480330611736622),(1629,7969961814379738636420),(1630,828753601908383889),(1631,846815067318801235305653002262),(1632,81919790997589),(1633,968391031363395737),(1634,1387164214124453908),(1635,345764772171009431550445834850400467492900),(1636,604183655912936430039031128212),(1637,13134545706773861965860),(1638,8412616112100734443564),(1639,76473450488741795987030100),(1640,8855252395983849562258),(1641,9002839869818506780819),(1642,1855542426883342404),(1643,15827702775995368521736),(1644,108203214782563297027153967),(1645,815242252465094680),(1646,2793787),(1647,3166831055063687135480226230592248869797658630),(1648,131953543389330),(1649,99516876472364),(1650,1531274456680013844),(1651,604183655912936430035876872329),(1652,9224484556820459643050),(1653,102762421305909871135793181),(1654,8855396511171925418130),(1656,7969822190145161560209),(1657,9335178535360469409997),(1658,76473302901284455144849452),(1659,76473819455154515420578005),(1660,30528587061584316315639837),(1661,887299847174111366),(1662,1080981020705308821),(1663,11437373172956323569689),(1664,89070643503128),(1665,117661166674005),(1666,11585127269531094720547),(1667,1148557009375502556),(1668,169328750534692),(1669,1148522370933645475),(1670,529870376669163829950157144080),(1671,9298154421375527026716),(1672,12544200351321898524692),(1673,4353854988144777674774),(1674,486444290999230500),(1676,936839442940960908),(1677,9335119977568653639776),(1678,9076798001593163866135),(1679,631422266524052355272494284934),(1680,107900688148221015913709590),(1681,103371385505016089722675270),(1682,1387138925356883993),(1685,1107989974220185766),(1686,9408924968809475268742),(1687,42373970049602391955912132149205721158),(1688,328791913211920409),(1689,76473561115161943271424196),(1690,206716105580617),(1691,1135037413527871660),(1692,9003024538847128756420),(1693,206716105465881),(1694,206716105662489),(1695,84628386433234242399084569),(1696,1387164214527172653),(1697,626473528423182898325522817048),(1698,604181237950562666751395528793),(1699,4746643452373866307779312733159587),(1700,75566645439072129009574063),(1701,631424986976139925256530575535),(1702,73753109063630655013429452),(1703,8744815134718435819683),(1704,14362771575),(1705,206716105580569),(1706,65289853518031260963217555),(1707,74659139214931890244100244),(1708,9076770979995400216723),(1709,15237582615918338859061),(1710,1396220891536728086),(1711,1022615545271150183461595570201),(1712,1148555909125472358),(1713,139103656788019),(1714,15436914790),(1717,66801010733993954571919496),(1718,563005484664528941),(1720,1148555359906619582),(1722,1139548709870731366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2313460 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b40ac83410ee1 0x10bc63d41599346 0x1dc60dc8aac835b 0x18fa3ecc53b0ac5) (w 0x56425289930972 0xad43c9463f8cea 0x1bac4d389a30d2a 0x316c4d342b5934a)) (q (w 0x59447186eb0592 0x12944c981590376 0x2a443b889c28f27 0x216c4d3870f0a6e) (w 0x56425289930966 0x221624e8bea90b3 0x2b6c20788ff12a2 0x6ec42d87710ace))) (q (q (w 0x79c252899302b2 0x42a3b8c16511c6 0x60411b86150dea 0xb9c17286d3014e) (w 0x1d7445a86f1103e 0x246412e8a6f0d56 0x299c04588ff11d6 0x4940df885b15b6)) (q (w 0x35944cd81e702b2 0x185618a816511c6 0x15a428882df13a1 0x148c29c8615082a) (w 0x119412381bb0ee2 0x56425289930966 0x35944cd89a310b2 0x18e230ac793134a)))) (q (q (q (w 0x6ec55746f58d96 0x12944c981590ee3 0x268a30ac615103f 0x34e41ec8bed151a) (w 0x6ec33885090ad2 0x56425289930966 0x12cc30a897d056a 0x12944c981590376)) (q (w 0x2a944a842b59aca 0x2fac383849309be 0x186453688ff144a 0x2af455a8bb118f6) (w 0x179437589a71346 0x238c0f381bb134a 0x12944c984b902ca 0x17c40d6461582b2))) (q (q (w 0x2a946ba89dd12ea 0x56425c81bb1762 0x268c25289930a12 0x2bea0d6c99b0c2a) (w 0x26240d6897d09be 0xa6a30acd65056a 0x1b043d889471ac6 0x268c30a8aa512a2)) (q (w 0x79c0ac84a51326 0x25f40b288e31336 0x359415a8989035a 0x26942f28d148c2b) (w 0x6b44be848b0c2a 0x266c0f382b51312 0xad60b288e31aca 0x2ae44c48d650359))))) (q (q (q (q (w 0x2af455a8c7b0c32 0x31bc37589a71346 0x264c0ac81bb0972 0x185615a80b9094a) (w 0x18fc30781ad1311 0x12944c98615134a 0x1e020d6c2b50172 0xad40d6897d01ae)) (q (w 0x3452307c16511c6 0x17940b288e30916 0x25f44c4860f134a 0x238c4cd81e7035a) (w 0x1e4c4be460f82ca 0x2692307c60f035a 0x35c452860f0616 0x238c15a81ad12fa))) (q (q (w 0x305a0d6cd6502ca 0x18642f9823d19d2 0x14d40458c7b1ac2 0x158c3ec89290812) (w 0x5640dd885b0ad2 0x6b446284a51326 0x8f64d186eb134e 0x347c05081410685)) (q (w 0x14d463d860300d6 0x216c20a850516b6 0x12944c981590376 0x23144d186eb134e) (w 0x207a0a0c23d035a 0x269c42d81411386 0x2db446c41418dd6 0x31ec30c85f30aba)))) (q (q (q (w 0xb244be84fd0a0e 0x1bac4d389a30282 0x264c0b288e310b6 0x5060d688c5094a) (w 0x23140a083091349 0x1bac4334141835a 0x280c382884f0f96 0x596169883682b3)) (q (w 0x25920d6c6ed0ff5 0xc7c41b823d85a6 0x21403f8087164a 0xb3461242b5906e) (w 0x129641b80031722 0x123c0a581bb10a5 0x141601e803f090a 0x8f63dd832b0479))) (q (q (w 0xc00588630dd6 0x20a22aec837001a 0x25d40f38d310972 0x2e0c51b88571086) (w 0xc2419e882f10be 0xb1c16086650cd6 0x1294419827702ca 0xad441b8041007e)) (q (w 0x8f2307c55d0a12 0x2c30787fb0dda 0x183e41b800d0006 0x195c42b8a851085) (w 0xb4c16385b30b6e 0x10401f80d10942 0x3400580030ffa 0x217c25288330cfe)))))) (q (q (q (q (q (w 0x185641b855d0c1e 0xb540dd830b16e5 0x20dc25286151052 0xf32252c60f0aba) (w 0x2de4605865719e6 0x1eec536832b0c32 0x129400680030016 0x12962ae883710be)) (q (w 0x1994165833b1849 0x20dc020803f094a 0x340058003035a 0xc0058837047a) (w 0x144c1e641ad801a 0x34044918b0c847b 0x19f400680030016 0x20dc0d682b50d3a))) (q (q (w 0x141433e86a08597 0x20dc0d6869d109e 0x71c2e089de894b 0x310455480d306b6) (w 0x215c421829b1476 0x8b42d985b703ba 0xf441e88450066 0x50434e884f10be)) (q (w 0x20344a38a050d36 0x54c54e880314b6 0x200437882e702aa 0x1aac13b82cb094a) (w 0xc540d6869710ce 0xfc02081650582 0x248a0b2c2b5106e 0x1bac43141c78a0a)))) (q (q (q (w 0x5944198305056b 0x20dc0d6869710ce 0xc005800d0f8e 0x1a5c43382b50616) (w 0x11fa0b2c837035a 0x120a0d6c64f0caa 0xf452142b58d2a 0xb6c0a142cb8082)) (q (w 0x108415a884e894b 0xad6021803f083e 0xf401f84b314ad 0x6ec16d814a8a0b) (w 0x157601e803f0966 0x6b6021803f0359 0x28e441484b914ad 0xf401f80d70192))) (q (q (w 0x2e4043808500fe 0x183e2728d108b83 0xcc0938bc10251 0x2c3c42b4033908a) (w 0x121418188330b66 0x217c0b284090ad2 0x1a4c30e8ab28c2b 0x357c16588288c7f)) (q (w 0x1a845f5880103ba 0x210c419863f0282 0x158c5be8303090a 0x18541e6853513d6) (w 0x1a1437587bb10be 0xc005882f02ca 0xc2c4314615801a 0x185618386150c7f))))) (q (q (q (q (w 0x2c183807102bd 0xf04042807f0006 0x216a038c6150796 0x1c5456b88570b4e) (w 0x316c546884f1086 0x1c405c800d1726 0xca03fc165036a 0x213c4918317020a)) (q (w 0x3e44b8853f02b2 0x1cec401807f1a02 0x1d743b289bf1406 0x217c181883313d2) (w 0xc2c43186eb0f76 0xc0058a3304fa 0x1a141528043001a 0x2e42a4816102ca))) (q (q (w 0xce17981b500e2 0x1c62508d5f180d 0x1ff416483031065 0x218c006800b0a16) (w 0xce01980030a22 0xcc3fd86ef0c7d 0xce00680030016 0xb2c4218d3b1a01)) (q (w 0x284c4df88030b6e 0x20cc417820104ea 0x59434283050612 0x341c42b8003001a) (w 0x122c0d6884e80ff 0x1fc42f4085890a 0x215c0428b0e80ff 0x19c433788330ffa)))) (q (q (q (w 0x2c00681650ce6 0x141441440858006 0x1a8424584a1109e 0x3ec4f48947101a) (w 0x17040b286850ffa 0x3401987c71066 0xf3207cc0030016 0x288423d8b170a66)) (q (w 0x210a0acc043007e 0x213c4918493154a 0xc005848502b2 0x214c18280f9001a) (w 0x1fc433885f0dda 0x27a44df88030d42 0x214c18288330b82 0x1a1403f88670dda))) (q (q (w 0x3401987c702ca 0x8f203fc0030016 0x77416540f98a06 0x200c0658ae71052) (w 0x59434286a114b2 0x2c00680330f8e 0x210c1ae849b0006 0x1fec2d985b710ae)) (q (w 0x3e43fe84df0a1a 0x34005800300fe 0x20cc13a8b5c82b3 0x137c3e38165060a) (w 0x1eec15a849b0066 0x134c27f87fb0dda 0xc03f80f90ffa 0x5641e6800d0016))))))) (q (q (q (q (q (q (w 0x12145f5407f90be 0x30b442b8a2103ce 0x20cc2ec865b0aee 0xbd4182882f0482) (w 0x1eec2f886190612 0x15243768c1b10be 0x34001803f0016 0xcc0b280870086)) (q (w 0x21e03f86b30796 0x141468084a116f5 0x3ec2e08b63109e 0x1f1c0b286851066) (w 0x14243fe84df0066 0x2c001808710a6 0x2002043c305001a 0x21436640f988ce))) (q (q (w 0x1acc18485f1105e 0x1fe42f808700fe 0x9d450981e713ed 0xb640e386a0810b) (w 0xc0058a5b1006 0x213c0b28685001a 0x2aa40ee8a46810f 0x2144198041007a)) (q (w 0x20cc043815982ca 0x50455c8857010a 0x1041ca86190bde 0x1bac3dd81650086) (w 0x176c42f86ef10a6 0x2c006807f10c6 0xf0c49140878006 0x5941528043090a)))) (q (q (q (w 0xc00586eb0f76 0x218c3778853001a 0x124c427404380fe 0x6b6524883282bf) (w 0x215c2f28c0f02b1 0x1fc43181650d0a 0x71e0ee8bea82b3 0x5040ac85b310bd)) (q (w 0x210c62d815e82b3 0x1eec0218aa50376 0x34001800b0dd6 0x218c42f86ef10a6) (w 0x16b40ac415f80fe 0xa5a0acc15f10be 0x1f1c0b282750b82 0xc005800d0066))) (q (q (w 0x1fc43186ef10a6 0x1a844068947035a 0x1e940af81650d0a 0x2c006800302b2) (w 0x1292020c03d0082 0x2e406588290376 0xcc3e3803d007e 0x214c001800b001a)) (q (w 0x10416488330dde 0x2bec019c07f10c6 0x13f426987fd13d6 0x3400186eb0f76) (w 0x1fc43186ef10a6 0xf6005804109be 0x217c2f98087105d 0x218c37587bb0d72))))) (q (q (q (q (w 0x34001800b00fe 0x200437882e4807f 0x1a8413e86a9045e 0x196c2498a330bb2) (w 0x2e6c4218315064a 0x18e42a7840f18ce 0x186455c884f007e 0x1eec0b286850d72)) (q (w 0x34001800b0dd6 0x218c42f86ef10a6 0x28fa01fc04100fe 0x157429b8043056a) (w 0xcc4198afb109e 0xf3428387fd0592 0x10426f803d007e 0x1bac37787bb10a6))) (q (q (w 0x2c342807f10c6 0xe0b2800d0006 0x502005c5990d3d 0x16b40a0400d8b4e) (w 0xf62cc83848067 0x18ba01fc5990b71 0x16641c540418b32 0x1fe2bd81408087)) (q (w 0x18b2043c5990b01 0x18740a041598b32 0x5962cc862682bf 0x8720d6c5a50281) (w 0x1664314421d8b32 0x99e2cc8266847b 0x50215ac5ab0281 0x16bc0a042cb8d36)))) (q (q (q (w 0xe2e2d48140870b 0x5021e1c6990281 0x85c0a043cd8d26 0x12962be8140842f) (w 0x502282c6210281 0xe1c0a0453f8c4a 0x86610c8140870f 0x502108c2110281)) (q (w 0x29e40a04215842a 0x15ee58c81408abb 0x5022bec9250281 0x86c0a045819746) (w 0x169648481408437 0x5022d3cc030281 0xe540a043f787ee 0x12062408140872b))) (q (q (w 0x2b7a2d4cab10281 0x166459f45ab8b32 0x16be5b381408b5b 0x5022dccc7d0281) (w 0x2c1c0a045c195fa 0x18762cc8b1a8c2b 0xe7a17fc2ff0281 0x1664581439f8b32)) (q (w 0x18965e781408c43 0x5020e5c1cb0281 0x166426d41419652 0xcde2cc833689b7) (w 0x1b9a2ccca3d0d89 0x34ca313c61f065a 0x128447787fd0ce2 0x1fd41a78353090a)))))) (q (q (q (q (q (w 0x1bf469746298006 0x4542598b688c5b 0x2ce2317c69d15da 0xdac5088c9d079e) (w 0xdae4ce897f06ae 0x1a1447282851201 0xb54602463f837e 0x2c2a349ccbb022a)) (q (w 0x35c27b848b0842 0x1bbc3b889948d33 0x1bbc4d4469b910e 0x22e001808a8d3f) (w 0x27ba360c00314cd 0xc4e146fd8006 0x1c560018ada8e0f 0xef23b8c003107d))) (q (q (w 0xc1a943bd8006 0xf2600183c886a7 0xd521e3c003078d 0xc1a743558006) (w 0x1e060018b96869f 0x2eb210dc0030435 0xc60947938006 0x147e001851e8f97)) (q (w 0x27323ecc0031851 0xc642481f8006 0x44e00181129053 0x30aa417c0031945) (w 0xc5dd48338006 0x20f60018d2c906f 0xdb241fc00319f5 0xc28d436d8006)))) (q (q (q (w 0x210e0018a808a37 0x4da2a0c0030a81 0xc37441378006 0x1ba65a389a88007) (w 0x211628985031671 0x213e40380fd0691 0x214e3d98a05183d 0x1db442bc3051351)) (q (w 0x216e18388c690b3 0x286a42fc0f11469 0x32cc5354863820a 0x44404548678612) (w 0x231616b85c0914b 0x1b9246cc1110581 0xb5459b48e38e0e 0x210e195884291df))) (q (q (w 0xd0a47fc4850d41 0xd7443349098e2a 0x25342d989910ada 0x228406b80330b6e) (w 0xbd448a82770616 0x774560491992f2 0x15c0a5822d090a 0x80c1968707105e)) (q (w 0xc5445a82af01fa 0x2652491c2df037e 0x2b7248cc9971232 0x24a64df89259006) (w 0x1ad44dc49518e56 0x270469d49658ce2 0x28ba4c4c72b12fb 0x19b24c9ccc3007a))))) (q (q (q (q (w 0x266e25282cb051a 0x27a24d1c309132d 0x29cc47d89a59416 0x2e407080ef077a) (w 0x116423084850266 0x19643598c971912 0xb7c33881bf0cc6 0x269e417814a8267)) (q (w 0x4cc3388b151329 0x77464e89909373 0x251c13a8beb1426 0x270e0df86a1101a) (w 0x26e44e6cd1b0d99 0x1bf24dcc1330ce2 0x19ac41781b7064e 0x1c5437e49eb8cba))) (q (q (w 0x27ac0a680570dfb 0x19ac32e8449089e 0x4bc1a1444985be 0x52a4f7c2df14be) (w 0xafc41789f780ae 0x19b44f783270e2a 0x3bc3fd857f051a 0xb7c338845f01c2)) (q (w 0x1a2a4f7c449192e 0x1b442ce4a0f9a0a 0x1ddc3db87dd08de 0x15fc3fd8017141e) (w 0x16e433683830ad6 0x3f415f810d0576 0x2454046834904ee 0xcac18f87151332)))) (q (q (q (w 0x2144497895f062a 0x228464b8671037e 0x115424284490a2a 0x12bc4c284bb129a) (w 0xb7c4f781370686 0x16e624289c28a2b 0x26524f7c61b0115 0x2144c84a378b6e)) (q (w 0x327251cc5db0bea 0xe441884a3f83e6 0x26442b68867132a 0x28143be8baf147e) (w 0x3bc4f487fb0eba 0x10b422f80b901c2 0x28e451b894d136a 0x270c13a8671037e))) (q (q (w 0x4cc28a88fb0b72 0xcc4ca4311992e 0xce2188c3110723 0x11fc0cb869518a2) (w 0x22d407e82f50ee2 0x26d4216845f0172 0x28e44e18a37007a 0x16e418883150722)) (q (w 0x26e464b851511f6 0x4ce46086710266 0x339c188c5b31329 0xb7c338833d1ad6) (w 0x1456226845108ae 0x1df44e489ef0c71 0x16e63be8baf132a 0x4cc4608a390a2a)))))))) (q (q (q (q (q (q (q (w 0xf0433889cd146e 0x19c44e645158d66 0x2652433c6b30782 0xcf410982710c36) (w 0xb7c6738d6b105e 0x26e6226845108ae 0x1e4c3368d570b71 0xb7c2bb85b506f6)) (q (w 0x15de226845108ae 0x84c11f883f0459 0x35ac0a4882f021a 0x19c42bb8ce71372) (w 0x113436586b305be 0x1136433845708a2 0x4cc226851511f5 0x27d4684444d8722))) (q (q (w 0xbd401989151476 0x320c4c881e7132a 0x23040998357089a 0x4ce4d189971232) (w 0x11363388c971901 0x265435085b7108d 0x1cac48a4451837e 0x251c18582f51142)) (q (w 0x4cc4408451101a 0x12145fb4133932e 0x1d8c4f08d150b22 0x264448a81e71a82) (w 0x1b345c182f50bb6 0x140c35a8671132a 0x268c09988c1085e 0x237a099c9971232)))) (q (q (q (w 0x4ce4cb8133060a 0x1a82228c15f0dc1 0xa243fd45159482 0x13dc6324577850e) (w 0x219e02b8a428b73 0x1b8a48cc3111321 0x26624cbc3cd02be 0x179404249a38dd6)) (q (w 0x270e60b808a9373 0x23041c889b91231 0x32427549cd8266 0x148616f852089d7) (w 0x26424f7c2650c2d 0x4cc46085b31ada 0x28dc42349f5932a 0x26524fac9f5146f))) (q (q (w 0x273447d89f51086 0xe16a8002939b 0x273609989cd1345 0x20bc38a8a8f0285) (w 0xa141688a630692 0xa1454989a293eb 0x4cc4e688df05a2 0x273418188de9473)) (q (w 0x29062db894c947f 0x20643d5844106ba 0x10842f286c5132a 0x25e44d8899109ee) (w 0x4544c286790cee 0x22844e688df1472 0x26c64608133147e 0x4bc3758b371331))))) (q (q (q (q (w 0x28e44e688df05a2 0x32bc1514a3f8266 0xa1416889b1147e 0x273446f8a39021a) (w 0x1aa4177891485a3 0x237c09982d11363 0x268c09942d1939a 0x4cc4d886c49347)) (q (w 0x28e62b680329363 0x291e1ab8a3f8b16 0x25e433c883308c2 0x265418188a109ee) (w 0x292626f82dd0266 0x15dc1bb80551731 0x19e425782a3130a 0x16dc4a689d512f2))) (q (q (w 0xe442b68aa903ba 0x273446f82dd132a 0x20643e88813140a 0x299e0db8cf094af) (w 0x337a53cc27d17e1 0x1d3c4bc843d09ee 0x9f4354825d08c6 0x22c450819906ae)) (q (w 0x162c0ee81e1122a 0xbbc4e485210686 0xe44383856d1552 0x1d1c3e88a5714ce) (w 0x24bc428881d1032 0x1a1409988c112be 0x268c16e82d111f6 0x34d221ec9cd11be)))) (q (q (q (w 0x12ec52d894d1006 0x28d422e89851492 0x13dc4bc86791066 0x1a1409983031142) (w 0x137c16e82d111f6 0x273446f843d1362 0x4cc18889910bca 0x2a6c4d842d19182)) (q (w 0x25343f7835d088e 0x3a445084f70172 0x237c16880f112f2 0x4cc46085e5139a) (w 0x265459789950b6e 0x19e464d82a285a3 0x10f411082c2887b 0xa1416686970656))) (q (q (w 0x23ea21ec9cd11be 0x1bac4cc843d15e2 0x2f7c230443d8266 0x26c41c884df0ada) (w 0x326c33c82d91066 0x200c2df8a5b1322 0x273446f8311087a 0x2e2c0438580887b)) (q (w 0xdcc1b68577168a 0x1a54513845f06e2 0x12a424b8d45085a 0x10f424288d3108e) (w 0x1afc64d86eb1332 0x19e416888810266 0xdc60b089cd11be 0x57a21ec2d1146d)))))) (q (q (q (q (q (w 0x15de23c86e7007a 0xa1c0f882d90545 0x1a842c484768b03 0xd0c47d831504fa) (w 0x27ec00e808d166e 0x8b42db894d00ba 0x2204460895f125e 0x1a0416c899505a2)) (q (w 0x16262b689cd11be 0x4140f484e918b1 0xacc55486c501fe 0x280c2338a5b0b7e) (w 0x9f435088011006 0x1624101820f11f6 0x1aa401986810ada 0x7c42c082ef122a))) (q (q (w 0x22044978851087a 0x19e421c899505a2 0x230409989cd11be 0x26441b881c1000e) (w 0xb464ca85b31346 0x4cc46085e51231 0x2282168c2d106e3 0x273446f82d10606)) (q (w 0x228427b89b085a3 0x290221ec1330606 0x13dc2cc45898b5a 0x16222d6c5bf13c6) (w 0x10f440c87d10622 0xb444bc899506e2 0x312a168c9cd11be 0xb441c843118596)))) (q (q (q (w 0xa1416782a285a3 0xfee14783fa86e3 0x10f61018a1d1309 0xb94101822f04e1) (w 0x1bc4501827d055e 0x162618382d0855f 0x136a3f7c2f105a1 0x199432886631ab2)) (q (w 0x8ec3138c170ff6 0x8b40458055027e 0x220416f89c90686 0xc0412288df1312) (w 0x162445082d104b6 0x1a042d987ef122a 0xcc2db803d129a 0x106211dc9a30e0e))) (q (q (w 0x188c31c823b07ba 0x22044e4808b0c3e 0x1c1c18088df1312 0x24542c488a105a2) (w 0xcc34089a30fde 0x18e211dc5b7129a 0x1dbc04c879d0ee6 0x80c1338a6904b6)) (q (w 0x15c47d8315045a 0x220416f88430efa 0x24542c488a11312 0x1a0416889a30fde) (w 0x16cc4c880330ada 0x26611d85b7129a 0x26411dc30111bd 0x219c440409985a2))))) (q (q (q (q (w 0x28744008ac30406 0x25344da8d350706 0x19f42d989910b6e 0x261434b88fb079a) (w 0x9164d180990d2a 0x150c31c83bf0831 0x272441786270c3e 0x99e38383430b6e)) (q (w 0x99c44088d309d5 0x162445083430332 0x1a544c2869711f6 0x1c1c18088df0132) (w 0x91616889a3048a 0xb7c44088d31619 0x1a5418088df048a 0x228416880990cfa))) (q (q (w 0x268c3f789150b12 0x2b3c60b85408133 0x137c4bc848511a6 0x1b1452786a106ae) (w 0x278440c88030b16 0x1cac3b189cb137e 0x176c09986a91102 0x1c1c4cb856d0d02)) (q (w 0x17cc3018c890d76 0x10f4138413385a2 0x22c313861f0a7a 0x16dc4e48255129a) (w 0x265c18088df0266 0x24542c488a10e0e 0x1aec2d989910fde 0x2642f986031912)))) (q (q (q (w 0x282099c9a305a2 0x6dc02b82590c6e 0x99e0df8988848b 0x253412288810476) (w 0x162445082d10b6e 0x4cc04c87ef122a 0x22041338a408133 0x7d446f85891142)) (q (w 0x1fbc48a809905a2 0x356401e83908267 0x12142db89b50d2a 0x26fc40181330d42) (w 0x237c3fd81bf1a12 0x7740f781f503ee 0x1fbc48a82d10132 0x298a04cc9951346))) (q (q (w 0x4ce4178213159a 0x3d20fac64f17d1 0x2b0211dc00f000e 0xfcc2ce424584ee) (w 0x124c45d426787de 0x23cc169883c85a3 0xf76375896e8723 0x257221ec5b312d5)) (q (w 0x122c04c89450a36 0x22e226dc49b15ae 0x277418485db1712 0xc2445c44eb827a) (w 0x23cc13a8a130a37 0x1a5460b882f11de 0x34f4247887912ba 0x251c09e84eb0132))))))) (q (q (q (q (q (q (w 0x25643ed8a5b0fc6 0x25ac350897309b6 0x258c1338a051002 0xd0a26dc1bf087a) (w 0x6ec53384eb8e0e 0x2e4064887905be 0xc1c44c839113d2 0x17940f3858c8723)) (q (w 0x1bbc04c83911172 0x251c4b984db12de 0x25ac3ed8a5b0fc6 0x281440086a1090a) (w 0x10f44b181bf04ce 0x350417a890c8723 0x6fc13387e3128e 0xf7428d843d12c6))) (q (q (w 0x16cc4b143918722 0xe464b583910ada 0x136e1688b3d1a69 0x25ba28dc7190099) (w 0x191c13345418dde 0x16263d98a0508d2 0xfb42b6835d17b1 0xca311c3f307de)) (q (w 0x25aa3b7c96b0722 0xad44b547738066 0x1acc35a844c8fdf 0x241c647fb8cc6) (w 0x26240ec0130022 0x6d404c44b7896e 0x14262848098836b 0x26225cc4b90131)))) (q (q (q (w 0x144404c454d8a9a 0x6ce0d980988a23 0x2620d8c1b10131 0x101c04c450b8a16) (w 0x14362868098880f 0x262287c50f0131 0x102404c45078a0e 0x14de29b80988813)) (q (w 0x26229ac5350131 0x14e404c453b8a76 0x153e2a780988a73 0x2622a8c5510131) (w 0x104404c440f881e 0x155e2ab80988823 0x26220ac4150131 0x157c04c440b8816))) (q (q (w 0x15662ac80988abf 0x2622a9c5530131 0x12c404c44bd897a 0x12ce25980988963) (w 0x262255c4ab0131 0x6ec04c45558aaa 0x156e2ad80988377 0x26227ec4fd0131)) (q (w 0x140404c44ff89fe 0x14ce29980988a03 0x2620d5c1ab0131 0x69404c41a98352) (w 0x6f60de8098834b 0x2620dcc1b90131 0x158404c45698ad2 0x158e2b180988ac3))))) (q (q (q (q (w 0x2622b2c5650131 0x15242a140998ace 0x15162a485448a87 0x107220bc549082d) (w 0x152420c441d8a92 0x130e2a484c28833 0x147228cc5490a31 0x152425f451d8a92)) (q (w 0x152625d8bf2897f 0x1fea2b3c083105d 0x6dc55f47fb896e 0x211e16f8a66907b) (w 0x22ea428c68d1a69 0x12dc22648678d1a 0x4ce16f8132889b 0x68a440c1bf1789))) (q (q (w 0x1a3426d40398072 0x3163b780c48347 0x9ca26dc4951abd 0x1a3c23b42738d1a) (w 0x22660dd856888ef 0x14dc37048a1897a 0x1dbc18288d69173 0x117c2a184b89177)) (q (w 0x14dc68648c19422 0x237e400885091a7 0x1a341f883ef0b11 0x1fec2f886cc8b13) (w 0x14dc5cd444d889a 0x27c2b048f38d2a 0xa1c312409f8ac6 0x141c27e838d103a)))) (q (q (q (w 0x117c22c80f301ca 0x1bac4b9438d86ae 0x16244008d3a91f7 0x1a0c69d45898d06) (w 0x25142c48032921b 0x12dc4ae858990f2 0x25ac24284ab0972 0x107c1c68972922b)) (q (w 0x1e4423483dd072e 0xfb4400880b0f66 0x19e445d83f107de 0xe36249876f11ae) (w 0x1b9c1f6c4150e0d 0x25cc0dd815f0132 0xe3448686eb10f2 0x24544b588bb12de))) (q (q (w 0x10242838560921b 0x20745cd88fa9233 0x246445d896f09fa 0x2ed2497c96b122a) (w 0xf0c497894d885a 0x1e403b890d1a1a 0xecc1d883ad00f6 0x1dbc46b86791232)) (q (w 0xf0e4a2891512d6 0x2e6c0af8c5f1039 0x19fc34189731a1a 0x1e403b83c30cfa) (w 0xecc1d883ad00f6 0xad44b589151232 0x16dc4b543c392d6 0x99c50288de8cfb)))))) (q (q (q (q (q (w 0x2952486c56d0d02 0x243401e8d0d085a 0xf744b9867d128a 0xeb403d807900ee) (w 0x245445d83b30762 0xf721e1c9630786 0x10f41e1467d9176 0x1a0c46989728787)) (q (w 0x1ec03c80770cfe 0x234e1d983b1075a 0x5341a180590e0d 0x21e407882db0376) (w 0x20041ee89731aa6 0x1fbc2b6859d140a 0x10f44b183f307de 0xf761e188d31176))) (q (q (w 0x51a133c56d04cd 0xe3435043f38376 0xf744a28493121a 0xf0c469843d12c6) (w 0x12dc2c4438d92ba 0x25741c684850972 0x19f44b9438d92d6 0xe361e1838d0a6e)) (q (w 0xe361c6876f11ad 0xe341e1c8bb0a81 0xf760fe8cd2871b 0x150620881bd0131) (w 0x147c38a82131a55 0xa1434e82cf0a82 0x12c43b9839111ae 0x101c0d580988b13)))) (q (q (q (w 0x1aec23e881d023a 0x25cc37286630d72 0x16262c484b10cfa 0x25aa3b7c1bb0685) (w 0x11f408b808b0c3e 0x1b9437385890cc6 0x1dbc33e89730d2a 0x1dcc1c888d705b2)) (q (w 0x23ea08bc4b10a82 0x25bc2a081170e0e 0x1f8208bc4b11176 0x10f45c7439199ae) (w 0x1a0424e8623087b 0x1e41c689590ee6 0x1dc03d83ad0762 0x45e08b89450766))) (q (q (w 0x25bc08b853711f5 0x6ac04541179176 0x1e74133843c8b13 0x25742458bdb0f72) (w 0xfc41c68959022e 0xec403c868107de 0xecc03b807b075a 0x203203bc3c30ee6)) (q (w 0x2e1203cc6a10316 0x278c2d684470bb6 0x12cc23c407b89ee 0xaca08bc6950a6e) (w 0x414233846d0b36 0x280c34284a10842 0x13644b6418b8f66 0x1924154837684cf))))) (q (q (q (q (w 0x2ce407183bc8553 0xac2d981f3114e 0x19842c189b31022 0x320c331890f08c2) (w 0x38e33786b30d6a 0x19bc23080e10029 0x1acc35a8c830cc6 0xeb63598844871b)) (q (w 0x16cc1d6838d110d 0x251c4758298871b 0x1a84055880d058e 0x1994071816101ea) (w 0x77405c86b70cb2 0x33dc230848511ca 0x1ad464186630cde 0x211435885ab0d66))) (q (q (w 0x4941c640e38d66 0x88411381fd01c6 0x16cc1c581ff03e6 0x38c363859681c7) (w 0x1ad464186610cde 0x58407a40e38d66 0xa662898460844f 0xe3644e894310d1)) (q (w 0xeb648880d71125 0x8bc0ed80b70779 0xb9c1728203029e 0x286c18d818f01fa) (w 0x23da05bc6f11406 0x18e20a7c89101ae 0x27041c6422f84da 0x1bf21d8ca610322)))) (q (q (q (w 0x25fa1d9c6590cca 0x2dc400819101ae 0xec441e83b3029e 0x198c3328661075a) (w 0x16cc18580b90d46 0x2be4071813d0d6e 0x18142cb837907b2 0xeb205bc6610cde)) (q (w 0x1adc05b82770616 0x127428a40b781c6 0x192c13b89111216 0x6ec6a1887686f3) (w 0x1a8424284ed0ad2 0xa5c4df86ed1006 0x19fc35b80b706f2 0xdbc1ab80e3027a))) (q (q (w 0x18142cb83df07b2 0x165a05bc6610cde 0x4c004834f1366 0x19bc2c180b70022) (w 0x2de35a86b30cc2 0xc1405b85b311c9 0x221a1b7c1fd016f 0xde611082c7021a)) (q (w 0x1ad435985b31671 0x9dc69883788763 0x199416989531236 0xef40ee86b70cb2) (w 0xde605b81ff03e6 0x254c4bf88851201 0x2dc0ee80e306f2 0xec42da85b311ca))))))))) (q (q (q (q (q (q (q (q (w 0x6ec2b140b786de 0xa7413b83ac81c7 0x10242b4429d852a 0xde603b8a0086df) (w 0x29d201bc077006d 0x1dc38843ad80ee 0xece03b87968763 0x1f21dec0770e3d)) (q (w 0x1dc385407d80ee 0xfbe03b87248787 0x1e6a1f8c0770e05 0x1dc3c2443d80ee) (w 0x166e03b872e8b2f 0xee227dc07709f5 0x1dc51443b980ee 0x67e03b819e8b57))) (q (q (w 0xc7218cc0770631 0x1dc0ab431d80ee 0x181603b8c1882af 0x11da2b7c0770add) (w 0x1dc4ef447780ee 0x17a603b85e88c47 0x178a337c0770d15 0x1dc50745e380ee)) (q (w 0x1084244844280ef 0x67e047819e8cfb 0x1a2e34a86b91055 0x19b2228c3cd08a1) (w 0x5aa351c2850596 0x118a35bc1530176 0xb6c664814d1942 0x51a231c0f10cf2)))) (q (q (q (w 0xfd2363c0f105b6 0x52c34980590e2a 0xfd608a82d50376 0x1bf634a85370dc9) (w 0x80c3c88bd30459 0xe0c4288a1d1016 0x17cc3ff47038926 0x1aa44ec470b8c06)) (q (w 0x1c7e20a86388e23 0x1c9620a855f1211 0x2602397c6ef0375 0xd0c3978773860a) (w 0x105404c478585b6 0x1e6e37589828f2f 0x79c512479d8e0e 0x1fbe2ff8cce8f73))) (q (q (w 0x1582408c0b71705 0x6f4045481d8a66 0x15ac351482b8356 0x1592351c58d1552) (w 0x11e243cc1b50a6e 0x55431148858a6e 0x6841bc48bb82a6 0xa845cc82b68343)) (q (w 0xcf40a5814d01fa 0x28744bd48d3862a 0x77465e879c91af 0x1dcc2f28aa90f0a) (w 0xb744bd8301117a 0x23ee083846c8f0b 0x24360f483610b1d 0x136c52d878510f9))))) (q (q (q (q (w 0x80c42888011006 0x1dca3c2c8f711ae 0x243e4c188d78dd6 0x1bac4c047858f0a) (w 0x78461b8604922b 0x17944888a070b16 0x1b9c4c086bd0c22 0x109c21489ed0dca)) (q (w 0x1e7c65f846d0a46 0x1f6c3f087dd14b6 0x34ac1018377177e 0xb34549832b01fa) (w 0xa1446b89830d2e 0x212424983830f0a 0x15b43408301117a 0x147a3c2c38f12f6))) (q (q (w 0x1bbc29b81bd0c4e 0xa1459b83051302 0x1e144bb897f121e 0x1bbc3b9479f859e) (w 0x8b450a83428fc3 0xacc1588203062a 0x119c20f848301fa 0x14dc488827d0d52)) (q (w 0x7744c182ef0d2a 0x22f42f28aa90dd6 0xb6401e856d0602 0x12a41c7878512ee) (w 0x203438988011406 0x25ec69d880314b6 0x1dcc3cf88f70d02 0x1e6a3cfc87d0fc2)))) (q (q (q (w 0x10543ce479b8a6e 0x6ec1a1879b0132 0x1e7c3b987e10966 0x25fc3c2897705b2) (w 0x1dcc2db89488ee7 0x162404c477392fe 0x103c29b85410c4e 0x6ac29c80988f0b)) (q (w 0x13fc28687fe8f37 0xd961b285aa8f3b 0x1dce3b9803312fd 0x5323cfc53508a1) (w 0x137c2b247e18362 0x1dce2d9877291af 0x22a3c2c4b10f09 0x1dcc4bf490f8366))) (q (q (w 0x21441c18bc88ee7 0x19c428486cc925f 0x14242168974928b 0x12742498983131e) (w 0x19dc16e83dc92b3 0x37c08689f487bb 0x257637784b881bf 0x8c0a68551188d)) (q (w 0xf437784b908ba 0x1eec5e6805506e2 0xa8c4198cd3050e 0x2bdc16e80f10cf2) (w 0xc144d6402395de 0x3322011c02312bf 0x5324aec38f12ba 0x25744ab84bb0e5e)))))) (q (q (q (q (q (w 0x2bdc0118305135a 0x19e407882dd1066 0x26b44ae895700b6 0xb744198af7060a) (w 0x8e011867901e2 0x1cbe4f18a5b0e81 0x2b443a0c1e10c45 0x111c211842501aa)) (q (w 0x258e4f18a5b0882 0x85c4c7828514a5 0xb74340868315e6 0x78445d816c92d7) (w 0x2b544c1496d849a 0x22aa4b5c96b0046 0x247c46586a90b72 0x268417783030602))) (q (q (w 0x8c4c1849d15ee 0x139c27a843c92df 0x6406184410e02 0x16445cf86470ae2) (w 0x12741ae858b1076 0x177c54189628ae3 0x22ac2b885db0bce 0x1c3c186830f1196)) (q (w 0x296c4b789ad0ce6 0x12744b5880313c6 0x26844a0886506ba 0x8e011898315ee) (w 0xc362f385df0e81 0x22aa011c02315b1 0x159c04545918606 0x188a2b3cbf9029a)))) (q (q (q (w 0x3a43f04741884a 0x98c2de87f08fc3 0x31042ce8aa1030e 0x296c3c88c9f1662) (w 0x200c40587b3140a 0xe0c2b6835d1002 0x111c27b895e8b7b 0x8c44585910196)) (q (w 0x1a9c362459193c6 0x200c57986a092d7 0xd7456c45918b22 0x2bdc4d045918b22) (w 0x222c250859112df 0x2b4c43a45918046 0xd5c5eb49738046 0x296c2df858b0d8a))) (q (q (w 0x17942b686a11006 0x1c4c5fe82b092f3 0x200440681051406 0x26844bc86a1131e) (w 0xc0446586790b66 0xbbc48f86a904fa 0x222c4b982d90172 0xcc57989050046)) (q (w 0x4a24bcc5911306 0x296c381810517fe 0x200c4ab898f0e26 0x1a8425b84ab101a) (w 0x2a2c2f2856d0dde 0xc04465803312f2 0x25cc16c82a10172 0x2bcc48280231116))))) (q (q (q (q (w 0x25ce4d585911306 0x162a43ac5b710e9 0x49c06380bb0ade 0xd0c2d981991342) (w 0x263c0828705062a 0x118422e83570956 0x1b1426f84e909f2 0x280c3898a5b0b7e)) (q (w 0x2194400880d1006 0x1aa413e83031156 0x26ac43a86ef1066 0xbbc48f867912e6) (w 0x222c2c8898305b2 0x2bcc35089050046 0x31e01189ab10ea 0x31c2b7c5e51515))) (q (q (w 0x257c18088cb1356 0x16460118874818f 0x105412185cf0ba9 0x8b40ed805d0106) (w 0x1eec390820f0cb6 0x8c1b880f301ca 0x19e40638285059e 0xe0c5e58aa88487)) (q (w 0x173e31c80330c22 0x173423087d30d45 0x34dc40b8be706fa 0x10c461387250b9e) (w 0x7ec60e82a11342 0x19e412181dd03fa 0x1194341873d1306 0x31c16780231116)))) (q (q (q (w 0x16442db89570d7e 0x1bbc465856f0d52 0x1832011c91f1356 0xcf42b485071a9e) (w 0x3cc3dd8799041e 0x12ac6aa8c5d183a 0x26842dc8983085a 0x232c35f8285059e)) (q (w 0x16cc063869d12ae 0x90e31b85910b6e 0x1a7438a8b510a3d 0x260c33c8bc28a3f) (w 0xcdc2dc85d10ba6 0xd0c4d086390066 0x147c0de85b3082a 0x8c4c7869d0486))) (q (q (w 0x232c2c885b712ae 0xa1416789ab0602 0x247c37786a9018e 0xc144d682ef1156) (w 0x32dc06d40238606 0x184449740c78706 0x15be3b38adc8487 0x2ba22c8c02311d1)) (q (w 0x23c18e45cd837e 0x1cec08181290e52 0x98406489e90eca 0x85c188408f8556) (w 0x17943f9410385a6 0x18dc366431183ce 0x49c0cf8128863b 0x26a418788e48253))))))) (q (q (q (q (q (q (w 0x16c25d814c833f 0x173e17a8916861f 0xa9e32582a708d5 0x239a2e8c4bb1041) (w 0x41c23545d58dd6 0x12f45ac46a38852 0x15940cb85468e53 0x15a239ec3bf0812)) (q (w 0x33b23e9c4b7081e 0x106c2b0482181c2 0x15a220dc4b90ba2 0x104404c45d18822) (w 0x1044045495f8372 0x25e64108ba892e7 0x6a60dc81a90115 0x12ac21686951109))) (q (q (w 0x28d416a8122910b 0x19d40a681450dee 0x313c1be8081013a 0x24224c2c45b07b2) (w 0x8b4099899180ae 0x1bb44d5499585ae 0xb5c1a181bb1333 0xa6c3f249a38066)) (q (w 0x26c60ee80b90056 0x45404581411345 0x1c5433485a90222 0x1df410dc2cb0436) (w 0x50c01583c89347 0x268c19582bb0c56 0x85c16582d707ee 0x86c0db80830066)))) (q (q (q (w 0x19a6146828f0cd2 0xac57a83c70c5d 0x4542d481430656 0x19ac147828d0cd2) (w 0x86c0db808105ae 0xd5431583f68b53 0x118425f462f8792 0x199c32983db0816)) (q (w 0x156436686e88817 0x1fc205860b082e 0xe1417f83f70ca6 0xe2c01982170596) (w 0xbfe0db82d7029a 0x9dc41c8cdd00ed 0x26ac4bf88c7114e 0x246c4ce88e51316))) (q (q (w 0xfde42e893912a6 0x1d8425c855902fe 0x18ac1e083cb082e 0x7dc029814d05fe) (w 0x18bc00b802b004e 0xcc0818385107e 0x6dc041808d0716 0xb1c08683150436)) (q (w 0x294c462832b0596 0xbfe10b82d70b52 0x229c06c8a871071 0x25fc13b830b07ee) (w 0x246c4ce88e51316 0x10dc4cd867b12a6 0x3660198103070a 0x19c42d784490d99))))) (q (q (q (q (w 0x266425c43f78596 0xb5c18980eb029a 0x3641fb80330206 0x18ac1e585c90ba6) (w 0xbfc0f784a50396 0xb1c18a832b021a 0xb5c2d488c514a6 0x77401982170596)) (q (w 0x6dc041808d0716 0xcac31740d98436 0x37c0f881fb14a6 0x20c06c82850c2a) (w 0x85c16582d70436 0x85c4ca82290066 0xb5c099834281b3 0x1e4a081c0570e2a))) (q (q (w 0xae41a141cb805a 0xb5c081822d0266 0x8a626985428437 0x38415cc6ed0f75) (w 0x51a165c4bf01de 0x20bc16b8847114a 0x2a24195877c85ff 0xb5c1a1421b8436)) (q (w 0xd24165814a87ef 0x83c38a82bd00ae 0x86c16b89950686 0x22a165c4650266) (w 0x84c08882bd0efa 0x16dc4cc42bd932a 0x52a165c21b0596 0x1da205c05b097a)))) (q (q (q (w 0x1ce452d88bd18a6 0x26043f187db0612 0x9dc375856d1882 0x16cc46d889d12f6) (w 0x249c4248b931222 0x25244c1897f0ee6 0xc7c18a820f0406 0x12e41a18715011a)) (q (w 0x50c0a582cb0816 0x36410d8995057a 0x105e08182d70266 0x239c472881111c1) (w 0x19f450b827709be 0xddc3ed89e30e9a 0x112622284210d1a 0x1d42d4c3e70e79))) (q (q (w 0x267c01283090b5f 0x1c942d986eb157e 0xb2c1a1871508ca 0x86c15e81430296) (w 0x174e08182d70266 0x1f7443386d10b45 0x182e1c1868d0f6e 0x1d2427a81a10471)) (q (w 0xf0c1de8abb0eb2 0xc244d441a190ba 0x68411886eb118e 0x2a74173815502a2) (w 0xd342ba85730ba6 0xc5409284490c92 0x2e42228715011a 0x108430587430eee)))))) (q (q (q (q (q (w 0x50c1658343082e 0x4cc081814b090a 0x265410182d7057a 0x228a0d0c6ab01b2) (w 0x2e422281a116d6 0xaf416b81030286 0x80c20b80d90266 0x1c9400a41a1932a)) (q (w 0x39c0bb80dd107a 0xd0c38a820f0426 0x40c0a1814b0596 0x4cc16b8995057a) (w 0x255211cc5d301cf 0x111403a83090dd6 0x2afc01282390b52 0x119405c82030e4a))) (q (q (w 0xb2c20583430e2a 0x265415e81430296 0xb5c09980d90436 0x8e607384170206) (w 0x254c0d080df19a1 0xc7c10782391236 0x50c165840b0686 0x4cc4ca82bd0206)) (q (w 0x2a2a073c0e705ae 0x39c4ab89ab088a 0x364165840b082e 0x2e44ca82030436) (w 0xaf416b81030286 0xc244c640e78266 0x942d486eb00ea 0x12cc3928c77157e)))) (q (q (q (w 0x50c07383430e2a 0x83c15e81030296 0xb5c10d8133132a 0xc241a540258dda) (w 0x1bbc1ae89ad14d6 0x12cc13b856d1306 0x23a448f89a11326 0x944c7802312ae)) (q (w 0xd0c2db831f0b66 0x2e40a5821b01b2 0xaf416b81030286 0x26aa012c0e70266) (w 0x12ca0d0c0250436 0xb5c081814b0dda 0x262c0d08133057a 0xb02012c02501ce))) (q (q (w 0xb5c10f80570e2a 0x5dc2d740e7804a 0xac3928abf04ae 0x20bc16b80e70286) (w 0x40e38a802514c6 0xe0c5988c331995 0x298c41781428267 0x298c4d341a185ae)) (q (w 0x68401587948437 0x87e01282d714e6 0x332411cc1370685 0x9416b866b0576) (w 0xaf637684b88577 0xb0c38a833d00a2 0x1bac4aa86710576 0xfc42189570056))))) (q (q (q (q (w 0x9411082d701b2 0x8c40a883648577 0xb9c3378427046e 0x1d743788d5b153a) (w 0x211c05c8a6b0536 0x25541858897057a 0xc5438a86eb011a 0x7040f78799116e)) (q (w 0xfec10f82bb0f2a 0x312c48582770d56 0x9411081dd05ae 0x28bc4a589211082) (w 0x255c4a7856d007a 0x87e06c803f1086 0x2aa42ed86ed1289 0x242c590876313c2))) (q (q (w 0x2e4375895505ea 0xafc11c42bb83ba 0x196415d81a11992 0x255c10f864f0cba) (w 0xb5c4a7803f1086 0x68210fc0d9004a 0x235211cc10d01c2 0x7cc0f8821f843e)) (q (w 0x7fc10f42bb804a 0x8e415d879503f6 0x53210fc0251292 0x30ea15dc1bb0972) (w 0x2c4215ec6af084e 0x185a165c35b0bce 0x1e2c4298bd104c6 0x1c6c3f5804d0736)))) (q (q (q (w 0x1361c183b30b2e 0xb945c489e10ef1 0x13435682370bbe 0xff413b82bd0596) (w 0xc7c0468053123e 0x4941a183150e2a 0x9c00b868105ae 0xe0c0fb88cb1282)) (q (w 0x940ff89a10ada 0xb0a026c0d91086 0xcf466481f50cae 0x263c02689eb026e) (w 0x28bc11082d70dda 0xfc421802b005e 0x128c07e802503fe 0x23a2026c0d9007a))) (q (q (w 0x210c15d804d0dda 0x7fc015803f0342 0x87c01282d703f6 0x27442b4404d81b2) (w 0x1dbc38a841503ef 0xb5c0f781f3007e 0xaf60dd802501b2 0x6ec3b787970e29)) (q (w 0xf1c2a380150697 0xaec60080eb057a 0xb5c37681bb0972 0x8e406c803d145e) (w 0xfa15ec04d0d9e 0x1f7c4c781f31086 0x309a1a6c02501b2 0x193c32e8137025e)))))))) (q (q (q (q (q (q (w 0xc7c6258a5f0686 0x940f9822105ae 0xd94122891e86cb 0x7c401f884311d2) (w 0x124c01281dd03e6 0xf45178239069a 0x150c0dd434d81b2 0x210c16b8b350686)) (q (w 0x521b2c6970656 0xd341dec7bb1086 0x87c11c804d057a 0x1bb4081897e809b) (w 0x2a4c41789830296 0x4344988a630582 0x20f210fc2d7051e 0x1c5418584150b5e))) (q (q (w 0x1bac0dd876f1302 0xfc42189830dda 0x73c0f781f314a6 0x88406c82d70ffa) (w 0x1c9455f4239804a 0x6ec3b7814d0e2a 0xfc42189830dda 0x8e40ff802b004e)) (q (w 0x36416b804d043e 0x1072026c0250442 0xaec42383ab07b6 0xac4bf84bb0a92) (w 0x13210fc043005e 0x35ac2b44239952a 0x342a15ec2d70376 0xe8415e89990656)))) (q (q (q (w 0x12ec2db8025107e 0xd9215ec2d7171a 0xb043cc8111078e 0x44616b832b0d2e) (w 0xfda10dc2d70435 0xeac0dd84110e2a 0x36400180430976 0xd340888998869b)) (q (w 0x87c11c8b8d057a 0x88402680030b6e 0x13606c802505ae 0xf1c37683650f75) (w 0x87e19488d88223 0x1b3428684ff0021 0x88611080248473 0x2352013c02700a5))) (q (q (w 0x68407e8133149a 0x7fc01588dd11c2 0x1a0401281dd03f6 0x14e242804d01b2) (w 0x338466585b70f29 0x4ce0fe87bf03ba 0x1aa427b817308cd 0x28cc5a987c70bca)) (q (w 0x1f3417783050606 0x7f43df856d0266 0x1f7c3f2842119c6 0x1a0401281dd00a6) (w 0xef2029c04d01b2 0x16dc00a41338dd6 0x16cc00a41738f2a 0x4cc3fc83090402))))) (q (q (q (q (w 0x14e0298293004a 0xe9c25f8415007d 0x14c48481ff004e 0x13421c80d9004a) (w 0x2662013c13705ae 0x12f4029c3430656 0x4dc16b80d9007e 0x151a099c02503e6)) (q (w 0x5f433d856504ce 0x2afc2d480750616 0x1c940818715057e 0x16dc42184bf0ede) (w 0x7cc0f881d10266 0x9400381cf03de 0xb5c10f804d0872 0x40a099c1370442))) (q (q (w 0x13421c85b7097e 0x43454982210582 0x4cc013828f05ae 0xa3c54989988207) (w 0xb5c0998027021a 0x8e418941378206 0x7e42c982410bb2 0x56409b84bd007e)) (q (w 0x196406e831f0206 0xb04549865b0c9e 0x4341fd8a630342 0x4cc01380df051e) (w 0x88416b80d9004a 0x1ef44a389b0804f 0xe0c5198b3104ee 0x1f945a5879505e6)))) (q (q (q (w 0x36434081fd0b6a 0xac08680fd0872 0x376026848b004a 0x3743df8c3d02e5) (w 0x36402681dd0fbe 0x534015821b021a 0x9401382d70376 0x1c540bd85d081bb)) (q (w 0xb5c0dd814d07ee 0x10e406e81f11696 0x53410d810d009a 0xb5c01280270376) (w 0x1c5420a856881bf 0xd2c3b7854709a6 0x7cc06f803f1086 0x9406c81bb01ba))) (q (q (w 0x9c11082d7043e 0x255461e898c81bb 0x2d2c377830b133e 0x7c40f9843903ba) (w 0x14ac3da848681bf 0x40e46a8957112e 0x40e08186ed198d 0x40e08186ed131d)) (q (w 0x77406f814d035e 0x9c10d810d01fa 0x210c0f8804d01ba 0x940f980d9007e) (w 0x4bc02940df85ae 0x16dc06e80270436 0xeaa029c2d701be 0x5941e0837f083a)))))) (q (q (w 0x211c193833504e2 0x37c2db805305fe 0x1c0e681cf03e6 0xb5c0268439004a) (w 0x9c06c80430442 0xd944cc405381ba 0xfc1d5841d077e 0x3640218221043e)) (q (w 0x434029883f01ba 0x211c16b80250436 0x7ec081403f804e 0xfc2db88430572) (w 0x3f406c802503ba 0x13406e821b021a 0xb5c0a681af00a6 0x3f804e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019703812),(1,118210990366873),(4,128657491853445),(5,1144050109400924263),(6,16175112294),(8,128657491853459),(9,128657491853475),(10,131952268165252),(14,30528992835895347489480709),(15,552186244958834735082623836293),(17,17047134334),(18,12282265753),(19,977398779165745288),(20,125357748953229),(25,1974374),(26,35666780062882016161636359),(27,51509674140276182596399989975869947908),(28,19949268479188367631859716),(29,1612353544697692167),(30,13423403111),(31,8412679168547395633288),(32,1144045712696524903),(39,1188989885118226436),(40,65289853400915678338359429),(41,963870936511225992),(46,900803498022609028),(56,77072821421571695779962905),(59,427415755685924351888863206407067406483460),(60,37554301555926924521159065493263835191),(61,69290958755258140848204318213339848724),(62,1823983139865886726),(63,15772442726),(66,3984960646211910934573),(67,1053967672365301863),(69,11678236816),(71,20937125941655522748955155648575905798),(76,999917878492004448),(77,65289927187904619238072468),(79,999920078052008032),(84,130869245464505973024653331),(88,117659959255191),(91,16980599013),(95,124824727087445609443172371),(98,30528955996465790372315142),(99,255925562426373911572701400578683027702694838152511492),(103,102762089264516543759458309),(108,12282175590),(109,1703885825068828578298268649308164),(110,963870935839998048),(113,999920078052073568),(115,100615582826633),(124,13909394535609304498226),(133,10256777031044749778962),(136,529893651147846859687025737825),(137,65289927187899670227787924),(139,9408807866973765705824),(140,968378385771700371),(142,819742003801809042),(143,963857191877664914),(144,963870386419859607),(145,963870386419851410),(148,46524927181685356780077201621201879046),(152,40878142403238244656586332739084689557),(158,16980598910),(160,9408947487359381135462),(167,7822239228150562594837),(171,427414925790639929054189556803002207272983),(175,140203907735654),(194,6288235307460345269194200354848786),(196,963858841145106578),(197,1022575348487643492341189591065),(199,1396185707433091110),(200,25234210844),(205,959366236768223379),(207,131951932440628),(208,824242854515867784),(209,463922444504809545),(210,88521357631584),(212,95668317397088),(213,10805829728),(214,9076870065234516426854),(216,88521223381088),(217,88521223315552),(218,10805813344),(220,88520954880096),(221,10805780576),(222,10805715040),(223,974901),(227,90715615322165),(228,130869835760325128897200163),(229,108314177724565),(250,1112507869512106132),(251,4381515513062037632662974990786656),(260,1324087980348203042),(261,1324114368627269666),(264,11208515686),(266,11745419366),(267,12282290278),(268,100616522457190),(269,972878135094853768),(270,819750800901554279),(271,828762947891486873),(272,12282290329),(275,6641512495602214141981),(276,1004424227301081185),(277,936850438057238668),(279,1085497266528444583),(285,810737553594581141),(286,1080995317913337959),(289,8818075148620621602889),(290,48382471479332),(307,9076897086833958805682),(313,334868425006089547084445215388860987023380),(316,983017480915911197966488092676),(317,169328347652115),(319,7261357679448126950716917101412356),(325,9408938480159858057399),(332,76473561061115448671109268),(334,11364149214791137140772),(339,846786653651262990049243226163),(340,108202661276641798750887959),(342,1387155418165714973),(343,8377224483197273067725780792336439),(346,16174882918),(349,7859141721854277910624),(352,855785096552431766),(356,121504424173621),(357,250093509865214661223571308589),(360,103367511472574634396368969),(374,105014904578210),(381,139100770697260),(382,139100770631708),(390,2211032737889233837254991509766148),(391,7859218300091178885268),(392,37782658501616953979150361),(396,14610105065593773359110),(398,9335178535360469369041),(408,1107988325019869359),(410,1148519072331612335),(411,1144045712696664167),(418,89070240825411),(419,195720318328899),(420,84122707067025),(423,108312768168068),(424,109412279795844),(425,116009349562500),(426,124805442584708),(431,1085497817693896837),(436,207996898847158477818741964804),(437,6572127181784619995299661658759172),(438,1053962173867958469),(439,8892321554207039815776),(440,1098978926540390548),(443,13208332681419566948390),(444,3166831053069703132748883200831401373210902534),(445,8449581680390569140357),(446,1026932878649892996),(450,1646694),(451,118210990497894),(452,14362935495),(453,1876070),(454,93095110232458807612948508),(456,13245158605676031295496),(458,1148547110884655206),(462,12101681153886296547396),(463,9076798001593969721447),(465,73752592523266994902179988),(466,108312097063049),(470,31133492715769044853112836),(472,1783450743219552262),(473,1783483732595408962),(476,32947139744651717296799788),(477,15385071002865149583433),(481,1765436344710070278),(482,4353918045686252249124),(483,120407396073604),(484,129203489095812),(486,17114783846),(489,100063880069148),(490,1825580282690812405835944039596036),(491,126941195970631135958433804),(494,125906229338259),(497,1085497817693896828),(502,1148550410157940832),(503,1805968741356404742),(504,1841997538375368710),(505,7969822186296669536352),(506,7969961824275611721824),(508,9076798001594171441305),(514,1513262256791060496),(515,114912724066400),(516,132505178579040),(517,7416419867933875028064),(518,1085498365838729361),(519,132505178546272),(520,114912455172192),(521,8892235955024304414860),(522,132505178087520),(524,941364485729419361),(525,39881485095058588641687785871246491744),(533,15052948535398095282194),(539,981902380739747986),(542,1837526928123854914),(543,64684246675878354619572357),(546,31133566489239492302782484),(550,5132053817308942063908476176375904),(552,1148555360108003430),(557,990910679573102740),(561,564565947767651436614762365081),(563,15237560108916392214578),(568,12483272762),(571,6287802012729674287392267459231748),(573,999917878962077846),(576,140203504681062),(582,12544348967910376710169),(584,84628386433217747979804692),(594,15235047526),(597,119311441764448),(600,119311441666144),(601,119311441272928),(602,968384431340593300),(603,119311307448416),(604,119311307055200),(606,119310501748832),(609,977398780306587745),(611,1022641234502095135462077472788),(616,102762716471831098466869268),(621,124830999178606649434103833),(624,119989614136321549866778630),(629,140200081883280),(630,116561655046169),(637,262472305979671137239836409884),(638,121510733455456),(639,139103053766752),(640,121510732996704),(642,140203773485158),(643,121510330736736),(644,139103053717600),(645,121510330343520),(646,139103053652064),(647,121509793472608),(648,139103053258848),(650,4353827964897410449428),(651,102762421323925919248326729),(652,8154442781860312612961),(653,1765424249142583300),(654,9298154428527721807969),(655,968375087236792464),(656,12751970457),(658,103367511445551387431854150),(659,2576128492272046993798200480104454),(662,1053962173263855674),(663,12913288357932669026334),(664,12913288357382577635358),(665,122610245099616),(666,140202699612256),(667,140202699579488),(668,122609976205408),(669,140202699120736),(671,140203772993638),(672,999917878022119520),(673,1004422578033639521),(674,1144036915529629793),(675,1144036915530088606),(678,122610379333728),(679,122610379268192),(680,122610378874976),(681,122610110832736),(682,122610110439520),(683,122609573568608),(684,121510599204960),(685,121510598811744),(686,7969961829224621981798),(687,119311038685280),(688,999920078052524128),(689,999920078052130912),(690,999920077515260000),(691,7969822197841742954632),(692,990910679237263456),(695,35666706275904623221088276),(696,7221379650771432484256134839115782),(699,5172623588276476324247665370529982),(701,77078245471463234409357414),(702,1148547663123529830),(704,134152566628500),(706,102266996998196),(708,95668317323360),(712,17046683700),(715,1769972933713297474),(716,940937193163728710173769506836),(717,3791507817615253964057754444230164371015368720),(722,1148557009375182950),(723,140204511191142),(725,262470491963644309505084358662),(726,126035128867280662823149588),(732,309521885785481981305291120669),(734,62642425177159203458908814137813966854),(735,3416445),(736,855785096552530022),(737,124826092412250233525387314),(739,126941712560545388294848554),(742,1396146124611698710),(743,139103522553914),(744,8117540280463371935840),(746,138550545735732),(747,75868766168444007664091299),(753,484582861833036022779264962588236843106308),(756,15053106174029839482925),(757,247607956756579826726766428164),(758,837725059920863261),(763,139104127500332),(770,262473817026188621641226010630),(771,3490021404),(772,1135039063399366828),(775,12544348970109601751060),(779,1648386740300103726),(782,1067478471247413351),(784,1080995318114664551),(785,262470491963644302907209203716),(786,9408938485107660308582),(787,140203907596463),(788,9334782168009349824601),(790,5172603765820604486805679791333446),(799,16107593847),(806,12581228962302216781874),(836,139652339499127),(837,77078024070012401092280498),(841,7969961814379738693785),(844,4612077878327770497053),(845,131954147041304),(847,16913399905),(849,103367511432038939214929939),(859,85837127659278206108901395),(864,12819325072),(867,7969952806079697199254),(883,140203706269886),(884,17047716080),(888,3383611),(889,169328750534676),(890,1139543212849602768),(891,9003002018649833939091),(892,3514709),(893,37782658519623655907237908),(894,1148555358362910816),(895,10883966329550874533906),(896,15089733908562725355524),(897,55616638698255411564904521),(898,11437373172956055093273),(899,17114325136),(900,128450877253388956818538501),(901,8892398116500686610516),(902,129659803073003585993244677),(903,139105066270805),(904,4612217502563220258875),(905,3547417),(906,12819292304),(907,9777071615334374490116),(910,3219725),(911,1085498367918874720),(912,9076761955752708694168),(913,124825391170226766032961571),(915,31133566412664003778420771),(916,7416419867933875011680),(917,1387141124380139545),(918,128452353245149422426816524),(919,126034501646459158531842116),(921,9003002020299303198868),(922,3350807),(923,3210012722242485723161),(925,3514649),(927,604181238061297195281848410260),(928,2150158272886884602024854072377348),(930,3514653),(931,3547421),(933,1022575348745992497062811754541),(934,15385134061506068627506),(935,15532708014095745040434),(938,3252519),(941,3547437),(943,11437841578103627202582),(947,13909259411126936313876),(948,139649520476204),(950,1080989263283986477),(951,104465953923168),(952,8191327264458147430550),(953,14228562004),(954,3416379),(957,828753601908318341),(958,12751937681),(959,1139532766214004890),(960,69218973125745250625945748),(961,1148555360108110007),(962,1148550410560675936),(964,1148555360443162791),(967,15532554870816015695880),(968,3514697),(970,900808995714924616),(971,8892330561403274535008),(972,1107989974287311011),(973,972895730971959392),(974,9335106465120100548692),(975,9408965510004562772064),(978,774708206148550700),(980,1148553159742546110),(981,3449173),(983,9076798002144061104275),(985,3383639),(988,1387164214258737197),(992,126035128777207018860814356),(996,3514721),(997,9408965512750993621136),(999,3726638666390345908244),(1000,3449189),(1001,8892321552557503938656),(1004,116010624786578),(1007,963859390498111574),(1008,65288783476246955034738784),(1011,819754649057902646),(1012,13208400242012121243686),(1015,9335137999113988767828),(1016,38085258972452033805811718),(1017,32644723768254779986575385),(1018,729666712316706840),(1019,2474709017822220544144454808125460),(1020,1134996176338190460),(1021,1139548708729856096),(1023,1053962173800874068),(1026,132507124867277),(1027,1396149973036736534),(1031,4320608862524291282464005604655240),(1032,139104396026076),(1034,9076798002144061595846),(1035,9003078578194030895252),(1037,7933059316282608001171),(1038,8117553799512282759264),(1039,75566940483364826897465493),(1040,1080981019430166677),(1042,3137895),(1044,9408965495708966043801),(1045,11678261344),(1047,11678261401),(1049,959382731456159892),(1051,73752592536779443454517410),(1053,107606942218116409842016276),(1054,114359478132876),(1058,1139542662825353429),(1059,118757524668561),(1061,117661167190105),(1063,93697396390432779767570485),(1064,206715098947657),(1065,1022574139561828382412160417814),(1067,16107610236),(1068,1080989267042082861),(1069,16107413548),(1071,9003002018100078354585),(1073,11437553330685313736729),(1075,103366958029716727928602697),(1082,1144046806704832601),(1084,9408830387721352749152),(1085,4612172462718655569956),(1088,4612127416274806808596),(1090,1148536116775272544),(1098,900819991233503286),(1100,990910679237206112),(1101,1053962173263609884),(1104,990906280720932960),(1114,279253417023684628),(1116,9408965512754617835616),(1117,2150123604822501335320604474130436),(1120,42041784826827198400054165761296638100),(1129,51511966310088591108962114346198425650),(1131,999913477223743581),(1135,226506308247625),(1137,1148555360443547792),(1141,102266795630643),(1143,140200014774425),(1145,1148550411902967904),(1146,1053962173263822902),(1149,846786653429897554816791928851),(1151,25234710646),(1155,11585104749883287748634),(1158,13134536697924534247429),(1159,783714856452989024),(1162,138552693219412),(1164,8892330561406831796320),(1169,767599900425281520187507884052),(1170,228706338119705),(1172,169882466033689),(1174,1130524467246309524),(1175,4353927053985891147849),(1176,968375087236694163),(1178,13208400238163696074790),(1179,1053962173263740972),(1181,1396198906136059959),(1183,9297974263098257735804),(1185,1387155418031472665),(1186,1139548160517644384),(1187,3547445),(1190,604183656060523896177241456840),(1192,4353814439802930700313),(1196,42208120934839739221615533174672793673),(1197,1135035763589218428),(1198,4949472508331969987016505968009289),(1199,8191327256757740380256),(1200,8449599696438547783828),(1201,4649849670400579049289943971875421244501499910),(1202,139104060399829),(1203,169882466131993),(1204,1031445275377049801),(1205,1711436585126035547),(1206,212523987742993233192314330481493000021097504961511428),(1207,17046683748),(1208,11437512782895235981337),(1209,941362834717261920),(1210,626473226154834541713504747720),(1212,72543924971581845273854105),(1214,169882465935385),(1218,39881302538514759537426068670933794948),(1220,4353760396607402254361),(1224,828762947488784521),(1227,1148555360107741286),(1228,17047617633),(1234,531473138232762388),(1239,1053962173263806516),(1241,1139541013557887076),(1243,846844682090604492249562013718),(1244,4612149944718035689517),(1245,414379549934395412),(1246,138551887667272),(1247,3416373),(1248,3088693),(1249,9408965512754818695312),(1250,841834894010688850359902347284),(1251,1697925787183579228),(1252,12751986841),(1255,35666558697435789668007961),(1257,27918254168),(1258,13134568225872584286281),(1259,25569443928),(1261,100065961246871),(1264,3481957),(1265,3416405),(1266,11437841596249796960306),(1267,4381530368342877992108847482986632),(1268,169328482099220),(1270,140204712902839),(1271,1648386740300103743),(1272,531473138098520084),(1273,4353827964895464144925),(1275,7969822190145161576593),(1276,9003002018649834406021),(1277,109961968525449),(1278,14647012050793696116740),(1279,954852741670437013),(1281,3383607),(1282,3383655),(1284,3449143),(1285,20737605720),(1286,132504573739080),(1288,1139531116543770772),(1289,1387164214124494893),(1292,9076798002144061595798),(1293,1396185707433091094),(1294,463926292795432998),(1295,3449209),(1296,9076770979996407218326),(1297,1139540462795399294),(1301,134702322122836),(1302,12544222866020157857812),(1304,1026909235994984544),(1306,9003002018100078125204),(1308,16174063715),(1309,1603338098971279396),(1310,12544339963460102823956),(1311,1603413965743628356),(1313,91270472212616),(1314,64382716314343088936083592),(1315,1603413971716374629),(1317,22885089368),(1320,9408839395470833500310),(1321,7932928714643804045465),(1324,4353868497293116940308),(1325,3416421),(1326,828762948495523990),(1328,954846687443263509),(1329,12282355862),(1330,255046176864330879080394727460),(1332,1396149973036736550),(1333,30528992813381748808515604),(1334,140204511707319),(1335,1387138925356941332),(1336,828758549710790792),(1337,1107986675685154966),(1339,1616847798140436516),(1340,124826203092707527279206455),(1341,9261121310098747441318),(1342,1148557009576886492),(1343,16912957498),(1347,1535756613347213332),(1349,139654150996068),(1353,1148519072331612310),(1355,134698496720948),(1356,75566940623001154357485715),(1358,11585127269531094761514),(1359,454910296507981849),(1361,103367511432038939215175702),(1363,963857191877664917),(1364,1603340847884836900),(1365,138548934877212),(1367,12751995033),(1371,138548935122972),(1375,936836693692129420),(1376,48382068801572),(1378,206714696179767),(1379,1144036915261628574),(1380,15385147566807594008612),(1381,9261256435132012273865),(1383,1112510068736827588),(1387,206715098931273),(1390,206716105564185),(1392,5071211541165355067697820354396340),(1393,102762421323925919114010644),(1394,106393699810843989130215456),(1397,102762421346442267177754644),(1398,7969961829224420925593),(1400,25233653815),(1405,50583374045204),(1407,27649818712),(1408,20871823448),(1410,1324114368627302439),(1412,531473138501197844),(1414,4353827950601812811801),(1415,454911944567463981),(1417,13208400242012121243718),(1418,9335178535360469369037),(1419,1139546511585804493),(1422,84628054391824420939399176),(1423,14351864145614343290884),(1425,4949452702198146668740914293678116),(1427,12752183456),(1429,9224480056517621768355),(1430,963870387829194903),(1432,103367511405016791560798230),(1433,140200283406496),(1435,140200082071712),(1436,131957100593356),(1437,250093509865183132177553195016),(1440,102816551452700),(1443,17047617661),(1444,1071986469458567338),(1446,1531274456747122755),(1447,94905178111042243969392659),(1449,1135006622973837436),(1450,11437661434118532382758),(1451,140204578832588),(1455,9298154428528259072029),(1456,13490290732),(1457,414379000178581533),(1458,14362787959),(1461,15369207836),(1463,228705331486793),(1464,1148550411970019503),(1466,1387155418434150425),(1467,1053967671761666148),(1469,4353845980945388576788),(1471,1540282755446382614),(1472,139104127500388),(1475,11585104751532957949978),(1480,99517815881782),(1482,12147064860),(1485,1148553161084854494),(1486,255042247670882120309248671766),(1488,126035018231859363464044579),(1490,8892398122548403322938),(1491,999917328065290387),(1493,94905178124557991190847533),(1499,604183656060523895077528502472),(1500,309521886412761358952064237618),(1502,1053962173263970376),(1507,267425577478563626761878913092),(1512,124825649622825824359596054),(1514,9003002018649968648388),(1518,1026942225304035460),(1520,65289853454972069885542553),(1521,9003002018649834405909),(1522,7221141998022214130081459052716068),(1525,48382203043876),(1527,982944339723124794798035222532),(1530,959367338091774085),(1533,14462814860124271362078),(1538,7969822190145161576581),(1540,1711436585126092892),(1542,454910296507842580),(1543,23958831192),(1544,4353918046786837741604),(1546,3579060210200035606557),(1547,1148555360443703471),(1552,9003002016999425630355),(1553,77078097897524390775996594),(1555,604183655912936430039030988932),(1559,309521886043794948981678317641),(1560,7896030720696392024215),(1562,887310292803158149),(1564,12655015938597054988338),(1567,99135496273106795925479432),(1568,13208332683068834390054),(1569,1085497816955330684),(1570,102762421346442267177754649),(1571,999917878962077875),(1572,1603411772693061730),(1574,102762421305909871135760404),(1575,1080978822957408400),(1576,1112518866104737967),(1577,13134536697924534312965),(1578,6641530511650326749316),(1579,534854781291855223645763944593),(1580,1825629815405912092242252031639556),(1583,140203706245335),(1584,9335137999113988522038),(1585,138550679707702),(1586,309521885785499997353873580077),(1587,1148550411903025342),(1588,138550679953462),(1589,1148553161084461231),(1590,1148553161084395695),(1592,11437373172956055117849),(1593,463926292661215268),(1594,6346382552037966684181),(1596,1148557008570065101),(1599,1387210952025743396),(1601,1053968221517553861),(1603,75566645439072129009475747),(1605,1053962173935091798),(1606,3726571098101277630489),(1607,6863008549520194969746),(1608,1026922973514604573),(1609,1053962173263577112),(1610,7010591510956984156304),(1612,76473450488750592482508852),(1615,12618036868861838139465),(1618,140204578537635),(1619,64987621946024667173355673),(1620,138546786959388),(1621,138548666441752),(1622,7379400247656378327068),(1624,828762948495507592),(1626,812168458122259784092505800708),(1628,1765480330611736622),(1632,81919790997589),(1634,1387164214124453908),(1636,604183655912936430039031128212),(1637,13134545706773861965860),(1638,8412616112100734443564),(1641,9002839869818506780819),(1642,1855542426883342404),(1644,108203214782563297027153967),(1645,815242252465094680),(1648,131953543389330),(1650,1531274456680013844),(1651,604183655912936430035876872329),(1653,102762421305909871135793181),(1658,76473302901284455144849452),(1660,30528587061584316315639837),(1662,1080981020705308821),(1663,11437373172956323569689),(1665,117661166674005),(1666,11585127269531094720547),(1667,1148557009375502556),(1668,169328750534692),(1671,9298154421375527026716),(1673,4353854988144777674774),(1674,486444290999230500),(1676,936839442940960908),(1678,9076798001593163866135),(1680,107900688148221015913709590),(1681,103371385505016089722675270),(1682,1387138925356883993),(1685,1107989974220185766),(1690,206716105580617),(1691,1135037413527871660),(1693,206716105465881),(1694,206716105662489),(1695,84628386433234242399084569),(1696,1387164214527172653),(1699,4746643452373866307779312733159587),(1700,75566645439072129009574063),(1701,631424986976139925256530575535),(1702,73753109063630655013429452),(1704,14362771575),(1705,206716105580569),(1706,65289853518031260963217555),(1708,9076770979995400216723),(1709,15237582615918338859061),(1710,1396220891536728086),(1717,66801010733993954571919496),(1720,1148555359906619582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2313460 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9401f81ff0221 0x43411082d7043e 0x14c06e80270436 0xfc0158110807f) (w 0x86c08680dd00a6 0xb5c10f8025004e 0xf1c2a240278442 0x120c01584b30656)) (q (w 0x86c1608a730cd6 0x294c498803d0342 0x9c00181150d3a 0x36416b8221043e) (w 0x4d44c84003804a 0xe00182d701ce 0xddc62085750bd5 0x9e1318038804b))) (q (q (w 0x52a01fc67906e1 0xba2021c0570372 0x16aa026c2e30c8a 0x2fea029c15502a2) (w 0x5e42b440d98b2e 0x15c050814d03ee 0xe240d640dd8372 0x159206fc15f056a)) (q (w 0x351a073c53509fe 0x30d2081c4a5072a 0x6544f6402f805e 0x175c336410d9526) (w 0x6d418941118afe 0x315422e412f8686 0x156c1a1413393f2 0x5660de8342826f)))) (q (q (q (w 0xd0a0b2c1e714d5 0x28820b9c1590b12 0x62416241798956 0x19ac32e8431085a) (w 0x204c26486c482fb 0x6263bb86f10e9e 0xb9c26584cf1771 0x9f403b41898312)) (q (w 0x6b6030805f0343 0xbac12881670d89 0x1f44378875b1032 0x1aa42c687cd0fae) (w 0x6e625c83f282cf 0x11d41148509086d 0x3c2bd81d3072a 0x1b840cb82ed03b2))) (q (q (w 0xf3424085050afa 0x73636586b30796 0x140c35a842f12e9 0x168408383ac83a3) (w 0x1ecc50288530a4a 0xf642b441078d22 0x6d42858bd5129a 0x7662fa8cf483a7)) (q (w 0x22da0f9c6ef1191 0x127443588bf07ea 0x103c2b041f78916 0x251439985f683f3) (w 0x24da0fdc509096e 0x1acc35a836d0532 0x1c8440f41ff8cc6 0xb3c3ec82a301e2))))) (q (q (q (q (w 0x10c432e8679050a 0x24ba10dc663085a 0x24da013ca1d004e 0x232c2fc8c791446) (w 0x88637588c8843f 0x16742d082630411 0x9062fb89448473 0x85a14cc4ab17a9)) (q (w 0x1b3210bc2030fd2 0x19c42fb89370a26 0x24bc2db88b68573 0x15b415c853d117e) (w 0x184430c821f1186 0x1ac44f685a514da 0x87e19586cf037e 0x1aec372853503e6))) (q (q (w 0xae645e86970656 0x1f4c45f892f116d 0x265c37e882b0a0e 0x24dc15fc6ef057b) (w 0x230c30886190ada 0x19d44cb8c1714da 0x1a5c19581bf0ca2 0x1e0a162c21f1192)) (q (w 0x15ac15f42cf8d72 0xcac10f88c9037e 0x29b43088697182e 0x10b40d188be857f) (w 0x16c414588b7083e 0x1b942918997057e 0xc4a145c6970656 0x305c29d808b00d2)))) (q (q (q (w 0x25f445b42bf8dca 0x12e425b86f310d6 0x6fc23084590172 0x15b430882bc85af) (w 0x6fc4cb8c1714da 0x18e215ec6970656 0x20ac2b242e38daa 0xf8416b42e98c4e)) (q (w 0x198c35e82e31162 0xb5e283840905d2 0x17ec14582bf07d5 0xb5c15e88c31906) (w 0x24dc37785070812 0x232415c82c5059e 0xcac14988bd043e 0x12144f8421f8d2e))) (q (q (w 0x6fc23084590172 0xb4c19881728517 0x231a15cc6970656 0x84c0b9421f843e) (w 0x6d428587d2857b 0xb1610f8768857f 0x21ac45889891119 0x6fc00182f50616)) (q (w 0x125c45f42e3916e 0x4cc53142ff8a66 0x1bb428484b702e6 0xb4c185834302fa) (w 0x232433882e30006 0x232c14988bd058a 0xc2c446417d843e 0x21ac171c72b058b)))))) (q (q (q (q (q (w 0x20ac20a85690972 0x251c46386ed0a12 0x1c54193880d0442 0xcc6465831f1162) (w 0x6fc20a88ff0ad1 0x231c37588c90a12 0x1c5419886ed1056 0x87c465817d064e)) (q (w 0xc14464417d917a 0xcac46586eb043f 0xd2e0be8331915a 0x232c1a6c33502e5) (w 0xd9614286eb0dde 0xc14464834b059a 0xd320bec17d115a 0x23221a5c2850dde))) (q (q (w 0x5ca1b2c30506ca 0x232c463869718d6 0xbd446486eb0dde 0xdfc58488b086ff) (w 0xe561b288ad037e 0x23241d0c6ef025d 0xe521bfc37f0616 0x22b41bf888d01ae)) (q (w 0x22321b2c17d06ca 0x9dc110830b13e6 0x22c4198867f02fa 0xd94195831f1196) (w 0x128424d81f68663 0x5f6198817d090a 0x5f20fbc4f309a1 0x16cc463417d85a6)))) (q (q (q (w 0xd962ee88c30663 0x7dc1bfc9e31249 0xe560be88af0d0a 0x2a7c22384f70c0d) (w 0x160c2db88b7199a 0x1a14350880313c6 0x22cc1dc817d115e 0x183a1cac8c7072a)) (q (w 0x1a141b2839506fe 0x22ba1bfc17d115e 0x200c1cac17d15e2 0xc0c44643a793c6) (w 0x160c666844709ee 0x119c21088be8757 0x15b435088010f0a 0x9f44638685056a))) (q (q (w 0x13821dec17d115e 0x31343e788ad084a 0xef445b8ccd0756 0xeae2c188b3105a) (w 0x22c416f81bb1665 0xee41bf886b0756 0xe9c30781f70766 0x28f21bfc8b31196)) (q (w 0x1bbc1d3837f0d86 0x2e521b2c3650dd6 0x27a42cc88ad09ee 0x200c4a389e30b7e) (w 0xd940be88af101a 0x5f445786850d42 0xcc2de885086cb 0x22dc42384b3117e))))) (q (q (q (q (w 0x6ec3b787290e0e 0x5f44578685105a 0x232c46183650172 0x231c5ca80cb10d6) (w 0xb641b286ef0dd6 0x14dc46543318662 0xc54427870686ff 0x5f44578521074f)) (q (w 0xe544008a030757 0x21ac05c86eb1196 0x22b406b888d01a2 0x82a198c3650662) (w 0x1c1426d85cd04c2 0x82e5018275020a 0x1a5429b84ab0aed 0x1d4c10588bf085a))) (q (q (w 0x21ac06680bd0002 0x22bc459882d0756 0xafc45b80b902fa 0x280c19888bd0dde) (w 0x22fc082886a817b 0x105407e88790372 0xc54383833b100e 0x336285817d115e)) (q (w 0x194435d82d7126d 0x82e37789970902 0x22fa0bcc69502f1 0x3f40bc826186ee) (w 0x8142ba803d0b9a 0x281406680bd0416 0x2e40be88af1406 0x22f437782bf116e)))) (q (q (q (w 0x22bc3428aff0662 0x136c43540bd82fa 0x22bc25584b9117e 0x136c06340cd82fa) (w 0x33449686fd117e 0x22bc34288b3105a 0x1ecc05c88bd02fa 0x71437e8260818f)) (q (w 0x334063892d0386 0x6450280b9117a 0x71626d88be818f 0x3f4051817901b6) (w 0xc5453488070386 0xafc45b803d018e 0x22cc416850b0066 0x5f44578331117a))) (q (q (w 0x31e00c8a0302c2 0x5e60f185b31185 0x24da105c49d0661 0x2e6c0af891918be) (w 0x24da130c6950a6e 0xb5e28382bf89fa 0x205401e8261118d 0x12141c785370d2a)) (q (w 0x22f424988bf0946 0x2324130c7690416 0x106a1b2c4a30a12 0x25140ec8533013e) (w 0x10b440880b706ea 0x226205bc67117aa 0x2f5405b894d07b2 0xd9413088c90ce2))))))) (q (q (q (q (q (q (w 0x12a425188bf10d6 0x2de1c784850926 0x2e407889a51159 0x22bc3428671146a) (w 0xdfc2b041d982fa 0x231a130c6ef0dd6 0x12bc37782610812 0xd9605b81d91192)) (q (w 0x232c20a87070df9 0xdfe37786eb04c2 0x2322050c1b70141 0x253432881d906fe) (w 0x2dc257838f06ca 0x329446541d9918e 0x204446486eb06fe 0x1bdc1ba87a5118e))) (q (q (w 0x76433a837b17aa 0x320ecc42d095e 0x27a44df880310a2 0xd960be88af0172) (w 0x158c20f852310cd 0x1bbc25c81bb08ba 0x1ecc0ec88bf016e 0x76445f88511002)) (q (w 0x22fc1b2800d0cea 0x1cfa1b2c8c903b2 0x19d4376837b8972 0x148c0d1437f81e2) (w 0x19741ba89371736 0x117422d8733083e 0x232c00686ef0972 0xd9445680f106fe)))) (q (q (q (w 0xe3c0ec88bf0cea 0xe3c1bd43659192 0x232437780f10cf2 0x1c5c65a4375915a) (w 0xcc44683830182 0x12e422d8357017a 0x202c3c881251166 0x78c4f480190172)) (q (w 0x251c14a86eb1196 0x9d405b86a1101a 0x23241b288c306ea 0x22bc34281d9117e) (w 0x2324377882d02fa 0x17dc5238a1083b3 0xd963388a7d0bb6 0x12e449681d10481))) (q (q (w 0x2e41b288cb0dda 0x200c4a38a5b13d2 0x204446186a1101a 0x2dc0be88af0d0a) (w 0x762120c1d9071e 0x231c12088ad060a 0x9064c2856883b3 0x5f445786851a75)) (q (w 0xbec69282fc86cb 0xbf626d880085f7 0xb8a0e9c4ab03a5 0x1a1469d880d128e) (w 0x5f445781d910d6 0xb8c18288ac85c7 0xbee17d88b086eb 0x34ec406894706ea))))) (q (q (q (q (w 0x22bc0ec886b0d0a 0x33fc458437582fa 0xdfe49d88b086f7 0x2621d5cc0f1475) (w 0x17142e143b9881e 0xf1e24d8330877b 0xf6e21684ab08b9 0x71637e81c5132d)) (q (w 0x23cc48c82bf0ac1 0x1bb428442bf8a6e 0xfde37588c907e7 0x76417182fb10d5) (w 0x1a84406894707ee 0x22bc34288b7016e 0xb8e37588c902fa 0x2e40ff86ed03f5))) (q (q (w 0x19c40be88af13d2 0x21aa0fdc6eb1192 0x6ec2b085f705fe 0x1fec3e9840f128a) (w 0x1a8437688c7090a 0x7fe0be88af0d0a 0x7fc406894703f5 0xfcc17186eb1192)) (q (w 0x7320fdc6eb1192 0x140c28989370ce2 0x188c1ff8702839b 0x70c29282df0bd6) (w 0x22cc41680250706 0x7740be88af0d0a 0x28844f28d7083ff 0x7fc45f8695095e)))) (q (q (q (w 0x73401e88c70c32 0x142428989370b76 0x30443581d90a06 0x251c4f480c901a6) (w 0x203450187b3140a 0x22343508ac11002 0x9d4342830b0d62 0x7ec465817d115e)) (q (w 0x7cc0e6c8b7016e 0x7b432385e283e7 0x2c7c29187510346 0x22cc41681790dc2) (w 0x2dc350880314b6 0x5e60be88af0d0a 0x11404c8d230289 0x7b61cb839907fa))) (q (q (w 0x1ae41ab81f502f1 0x22fc0dd838303da 0x16ec479861910d6 0x223449b80c90182) (w 0x334063850709fa 0x1ecc0e688c903e6 0x2e440587911002 0x20344a389e90032)) (q (w 0x2dc56086850d42 0x5f44578275116e 0x660fd88cb118e 0x76405e8c7510d5) (w 0x7ec46588c70032 0x251c4f481cd1192 0x22dc05b86a1101a 0x660be88af0d0a)))))) (q (q (q (q (q (w 0x2d8400c8033118d 0x15a429d89728033 0x117a05ec82b0ac6 0x31e33c837301e6) (w 0xb6c07880590acd 0xc54192837a80b3 0x48a0bcc17d115e 0x1e020e6c431085a)) (q (w 0x73422f84630b2a 0x6ec0dc8099032a 0x5f416d80f10972 0x136c01941958cf2) (w 0x1bac13088cb117e 0x20042a883751192 0x21ac34288b71a76 0x6e60be88af032a))) (q (q (w 0x136c0bcc179132d 0x232c15f86b9117e 0x13f446489370dd6 0x6e42b485090a0e) (w 0x1a1469d88011406 0x2d840ca886b116e 0x5f44578019115a 0x265c33080de8373)) (q (w 0x232437588cb079a 0xe0c159820306ea 0x26dc2378315054e 0x22bc3428a030f66) (w 0x22fc29180b702fa 0x2dc4008364816f 0x12ac2a688bf020a 0x65443588b70372)))) (q (q (q (w 0x22bc00c88ad16c2 0x3340bc40b782fa 0x280c37588cb0d72 0xc1446483651002) (w 0x65443584ab117e 0x2d8445b8019115a 0xb5c1748768819b 0x1da206fc3051192)) (q (w 0x33404c882b0c4e 0xc1446480b701be 0x319a05bc019115a 0x153c37588cb0e0e) (w 0x6445683051192 0xd92066c0b7082a 0x1c1c45f899705fa 0x5f445788f30d72))) (q (q (w 0x7644358769116e 0x22dc18288c9019a 0x105400c88ad16c2 0x1aec0e240cd816e) (w 0xd9446588010e0e 0x24dc0ec886b0dd6 0x102420a80cd05ae 0x22bc18288c9016e)) (q (w 0x22dc00c88ad02fa 0x87c37788c716c2 0x22da00cc019115a 0xc14464820b16c2) (w 0x21aa05bc019117a 0x1214250853701c6 0x22f41648331078e 0x33605b88ad0032))))) (q (q (q (q (w 0x14dc37e85410e0d 0x12d443540df8962 0x2e406b80d1111a 0x2dc4568019117a) (w 0x37c24d89a501c7 0x22b400c88bd0d0a 0x5e60be88af016e 0x20344a382ad0589)) (q (w 0x6445e8ac5032b 0x5f445780b7115a 0x2b5c22888c68373 0x223415689bf1006) (w 0x22dc0dc85370616 0x334464870f02f2 0x2dc4568019117a 0x336465817d115e))) (q (q (w 0x122c198830b1191 0x6445e80cd117e 0x223450582ac82f3 0x33445f848b02f2) (w 0x22b400c88bd0d0a 0x3360be88af016e 0x6445e81950729 0x5f445780b7115a)) (q (w 0x6564e082ac82f3 0xb7c17a837f0815 0x22dc066817d115e 0x128443581bb093a) (w 0x6445e81790936 0x27a20dcc75d1406 0x22fc45b81b901c6 0x22f40bc848b093a)))) (q (q (q (w 0x22bc05b88ad0032 0x66066822102fa 0x8b205bc9db0905 0xf52066c201042a) (w 0x1ab448382e50306 0x38e13b83b7046e 0x5ba0bcc1a5121d 0x7842f3824d1176)) (q (w 0x278466589d503d2 0x111c3d887ad0e8e 0x11020bec35d093a 0x22ea0c1c42309ce) (w 0x6e635582e71a0a 0x278c1ae8b4d12c5 0x165a0e2c5e70bbe 0x185c3f887eb0a52))) (q (q (w 0x24d42ce82630a4e 0x33620e6c56d0076 0x61c16841d984ca 0x1d5c214807d08da) (w 0x98c01d82390072 0xee34083830b3a 0x1f62ef85e70b2d 0x7b643e84ab10fd)) (q (w 0x219a0f9c4ab1029 0x1ecc2138467099a 0xe6c04a812a83f7 0x1e4440687130096) (w 0xbd446740959016 0x3312105c8e703ff 0x1cac64842158192 0x223c6a08018843f)))))))) (q (q (q (q (q (q (q (w 0x62110c3050612 0x150447142618612 0xa9e178801884cb 0x3262159c5131629) (w 0x9f446742bf8be2 0xb1618a83250562 0x1aec4d785071595 0x175447480df0d72)) (q (w 0x236c24b88dd094e 0xb5e25488d50942 0xb8e207881d0899 0x1424338842d11ca) (w 0x236c25488d505ae 0x129c24b88dd0942 0xc6c54e42d7890a 0x191c0d142f184fa))) (q (q (w 0xbf616f876e85f7 0xbfe4ad85111135 0xbfe17f850d1a1d 0xd52198c2771829) (w 0x14d41324355894a 0x441a842658d76 0x1b4a1b2c0130012 0x22821bac7751046)) (q (w 0x12c404c437b881e 0xe5628082fe86ff 0x12cc0dd842d08c5 0x13dc18188a28733) (w 0x184c11985c6876f 0x19c42898a7c8467 0xf563408b12878f 0x200407e8a030589)))) (q (q (q (w 0x235401e8ad70906 0x20c42de88dd0d02 0x127446686810d9e 0x16dc46a8ad711aa) (w 0x193c372865513da 0x1afc54b867111b6 0x237a162c65108a2 0x14dc2a043f389b6)) (q (w 0x17f400c43f78962 0x10244a6884a87f7 0x105e24285690fa6 0x106e3408033110d) (w 0x324a206c40d0031 0x88c15e441d8a1a 0xcac2b682430c5a 0xbec12142238706))) (q (q (w 0x88c44185fb0c72 0x21fc4258c930812 0x106c29185370a6a 0x88e1678033071e) (w 0xb2443682cd166d 0x1024174850710fa 0x189c35d882b1926 0xcac16782230dca)) (q (w 0x27b2121c6970dde 0xd740b242238446 0x9dc2d988830ada 0xbd418488710032) (w 0x21b4530887d0066 0xf1c1858869060a 0x79c53b41658bfe 0xf5443e856d06ba))))) (q (q (q (q (w 0x25d443688830032 0xc1468383090706 0x14f43d4887f0986 0x88c0b28c9309b2) (w 0x27b41678a6d0c22 0xcc1c786970656 0x1d9c56b41658d62 0x5944444223893a)) (q (w 0x5962db88770486 0x21da121c4ff0839 0x1a8456b848503f2 0xc145b1886c83f3) (w 0x21f412188f310fe 0x137c28888690a12 0xaf620486388487 0x57c2db81a310ed))) (q (q (w 0xf1c43e8421057a 0x14d443f8c930bfe 0xab215ec5230a6e 0x21a4406886f128e) (w 0xb140bc81f902ca 0x29f42b2887d0ce6 0x187c3188635128a 0xaf422886e10d02)) (q (w 0xba20bcc6b10486 0x29f464986370a6a 0x90c0bc864f162e 0x14ec38f808a82f3) (w 0x17645cd86e304d2 0x186453e86530c9e 0x1ac412181790be2 0x111c4f18b6e82f3)))) (q (q (q (w 0x21dc441849d06ba 0x21f426f85b70b66 0x1444434850914c2 0xc1443641f98066) (w 0xd0406641f983f2 0x8ec4fd856d1056 0x11744fc8b23082e 0x212c43e842d0ce2)) (q (w 0x21dc5608485093a 0x21c413b830b0b6e 0x204444181e705ea 0xc1443683090032) (w 0x14cc2b140cd83f2 0x336066888683f3 0x150a121c27d08cd 0x308c3668519085a))) (q (q (w 0x8f431083c10796 0x8f635886e50dc6 0x222a15ec5b710ed 0x33444386ed02ca) (w 0xb16412821682cb 0xb2a167cc3908d1 0x10b417142cb87fe 0x254a171c5090ce2)) (q (w 0x1424408898b12d2 0xf1e283895a85f7 0x6220bc77311b5 0x2ac0a6441b8602) (w 0xc14374441d8296 0x21a4082889e884f 0x1a5429b847c886f 0x21b2224c42d0956)))))) (q (q (q (q (q (w 0xd3c22f42d785ae 0x2240d38112889b 0x8fc0ed445185be 0x11b211fc57f041a) (w 0x2ec21480a90f7a 0x67a054c28302a6 0xc1c00c44698dde 0x11a406281e708eb)) (q (w 0x53402d895310ba 0x1ee400c40c5835e 0x2b144068947060e 0x24040d7830f12a6) (w 0x11a6062897f0006 0x117467381751ad5 0x239433c883308be 0x160c062897f08d2))) (q (q (w 0x5d618188e4818b 0xc2c33d850b0481 0x53402a85830e52 0x5d414980c50362) (w 0x25fc0e9898a88d3 0x64587849d0926 0x74e4a98583060e 0x5d4001890108d2)) (q (w 0x31606281b10e52 0xc540bac6ef0edd 0xc480880708d3 0x139427983b288fb) (w 0x29436280db04f2 0xb9417382370496 0x77c0f282970d52 0x16fc23480a5852a)))) (q (q (q (w 0x11f43b589bf0eea 0xbcc4d480191236 0x24e442e830b060e 0x9d407e812502c2) (w 0x6bc0a380031202 0x1bbc02a87e081b7 0xa8c143819f002a 0x23941ee81fd0cee)) (q (w 0x316062899d01b6 0x3f41018b9d0715 0x1c1c02b8349045a 0xc48082750ede) (w 0x74a06dc72912a6 0x71c06d899d0cf6 0x12cc394898b168e 0x6bc06284850972))) (q (q (w 0x239400189010d7e 0x26a2062c6ef0606 0x31606280db8616 0x1d745018923168d) (w 0x2e418582971352 0x2394001890104ea 0x3163b780c501d2 0xb7c06286ef01b5)) (q (w 0x3a629b8562818b 0xfcc1c5419f8956 0x26a44a98311133a 0x74e4c584970032) (w 0x169c4ce876d0109 0x12dc05e892d12c2 0xb64472819f03a6 0x644d482d31202))))) (q (q (q (q (w 0x221c28581b50dd2 0x26a43778307018a 0x1c1418b812883a7 0x67c4c58105092e) (w 0x1bbc5a3850b036a 0x1d94501873b12e2 0x74c05c82970eba 0x221c0b0885d1352)) (q (w 0x240413a81bf018a 0x246c16c88e505a6 0x1bca094c2f30616 0x25fc06881bf1252) (w 0x239406288870252 0x346179891b05b2 0xc2c4d486ef0369 0x74e195812e8253))) (q (q (w 0x216c12383030741 0x34418582e11352 0xc545808c70860f 0x125c0e98901060e) (w 0x1bbc285819f1316 0x91c18188e5037e 0x31444382e110b6 0xc2c4d4812901a2)) (q (w 0x344179891a81a3 0x246c5058b7481a3 0xc0c47281bf05e6 0x221c068897f0942) (w 0x31606d8b47018a 0xd32068c4ab14a1 0x254206dc2d30656 0xc1447289ab0cfe)))) (q (q (q (w 0x254447241298dd2 0x31445382850c7e 0x74e00188871236 0x2392183c1bf12a1) (w 0x4a4443434d884e 0x314453891b0006 0x26a437780da8253 0xc1c4728129060a)) (q (w 0x2404001888703a6 0x314453891b12fe 0x7840f4827e8253 0x1eac3e885711552) (w 0x204c40c8a0508ce 0x13dc2b685e50d8a 0x1b9c136817283a7 0x1dbc443427f8a6e))) (q (q (w 0x9fc4c580710743 0x2eac3f8427f85b2 0x1e9c2d185730de2 0x33941c183770212) (w 0xadc46984b31316 0x27fc03d876b0fb6 0xcb4046821d044a 0x127413f83150e0e)) (q (w 0xa8c05c85b512a6 0x74c4ce867703fa 0xa9449c885d0406 0x1b3c094827d0d0a) (w 0x229c27b891b0d52 0xc0400c897f018a 0x3304151407b85b2 0x2ee2084c67703fa))))))) (q (q (q (q (q (q (w 0x4244ce88590ada 0x229c27b86850842 0xe7a084c2d9018a 0x15c07b80ab015e) (w 0x7f4151877b045a 0x12742dc899d0cee 0x1a5429b83f712a6 0x229c38381091316)) (q (w 0xc0400c897f018a 0x17c2cd40ab85b2 0x25c40b884c70bc2 0x1c4c3a389e30b5a) (w 0x200440688031406 0xf3c25080cb15ba 0x2d5c443825d0332 0x1bf43b781730686))) (q (q (w 0x13dc48d81290d0a 0x2be4bf80c5114e 0x262c1d080cb15f5 0x6403d80ab015e) (w 0x4a413e82d90602 0x26a427b891b0d52 0x1ee4bf80c5114e 0x262c0dd84b301d1)) (q (w 0xc1c1648699110e 0x314453807b11ca 0x246c094827d12fe 0x62c3d3407b9352) (w 0x122c35040ab891a 0x254c06f80af9316 0xab44df880315ae 0x314453830511ca)))) (q (q (q (w 0x1c3c094868501d3 0x1ee4bf86cf00f6 0x1a1407bc0d716f5 0x31445384ef0252) (w 0x4264bf807b0936 0x23940c5c3050d3d 0x239203dc07b0212 0x1bbc4d4830501ee)) (q (w 0x31445384ef0936 0x3de094868512fe 0x4a434280e912fd 0x3a607b807b0cca) (w 0x37c084cad712a5 0x1a644df898b1006 0x74e06288a7055a 0xcb4112c21d0ef5))) (q (q (w 0xbf4443427f8e0e 0x9fc37e898b0156 0xa241438ce1002a 0x1aa40e988e505b2) (w 0x199407b80e91352 0x25fc06288a700f6 0x246c094827d054a 0x422074c42700f7)) (q (w 0x3f44df840b1006 0x239406b88b5052e 0x229c0dd82df01d2 0xc6c13e897f018a) (w 0x246c094807b1356 0x3a4183888681d3 0x25fc48d80c5114e 0x3de18288e481d3))))) (q (q (q (q (w 0x26ac37589a901d2 0x1bac42b40e980f6 0x3a20e9c8e50213 0x1ee03d89ab0dda) (w 0x31445385b91339 0xe1420d8953093a 0xc144d486a90716 0x3a603d897f1236)) (q (w 0x246c0628307114d 0x9fe07488e512fe 0x6ec15bc4b30ac5 0x1ba429b827f110e) (w 0x1a6437782c91316 0x229c13e897f0d7e 0x3a4472891b018a 0x248c37e427f8252))) (q (q (w 0x54c37f43a18d62 0xb9c12f8b0502a2 0xc6c0c78a1b05e2 0x11941d089ab0d56) (w 0x1d743788a0300f6 0x31445380d7052e 0x25fc48d812904fa 0x9fc4d480e911ca)) (q (w 0x200c34280af110e 0x229c06b8297137e 0x246c094827d018a 0x2be07488e512fe) (w 0x262c2d389231051 0x1bb419889ab0e1e 0x280c03d8887015e 0x229c06b82970eba)))) (q (q (q (w 0x246c094827d018a 0x26a407488e512fe 0x3a4472830704fe 0x246c06288a712fe) (w 0x11642b68c4880f7 0x14243fd899d0d9a 0x12ac37482fb0ce2 0x2be4a9898b085a)) (q (w 0x27c425489530aba 0x3f44c584ab085a 0x1b3c18d8a1b0e6e 0x1d74501868500f6) (w 0x229c14b876313c2 0x3a648d827d018a 0x19445ab85070265 0x10b429b80df01a2))) (q (q (w 0x12a424b89531316 0x49403d80c5090a 0x1a1407489ab1416 0x246c13e82970526) (w 0x280c49182fc81a3 0x2b1a074c2970eba 0x11641a181970532 0x14242b18569189e)) (q (w 0x10c20586e90ce2 0x3a44d58a1b01fa 0x221c25c82df0376 0xa5c3ae8a0301a2) (w 0x34648d827d00f6 0x6ec25c85090481 0xd0c38386e881d3 0x15407484b9108e)))))) (q (q (q (q (q (w 0x6ec16f830f0576 0x31445380c9110e 0x34603d80d10172 0x118a074c1fd0f01) (w 0x27ec53841299066 0xc5403c41539056 0x254c25481530686 0xa7c2da8579110e)) (q (w 0x1aa43428cfd01e2 0xb6403d83051352 0x34447281fd1236 0xe2c1f98b4680f3) (w 0x12ac44389531316 0x1e407484b9096e 0xb6403d83051352 0xaea03cc0d111ca))) (q (q (w 0xc540b940e980aa 0x262c26d87050b4e 0x16fc36284df07b6 0x34ec40088031406) (w 0x9f434289530dd2 0x1e43b6891b0d52 0xc144d483010032 0x5407488870cca)) (q (w 0xb6433c85810512 0x3a603d80d111ca 0x5407484b7018d 0x160416c88330512) (w 0x344472807b0cf2 0x2aa43128b46818f 0xdb436288190fa2 0x20dc22f84df09fa)))) (q (q (q (w 0x267448d86a9096e 0xc0400c80790eda 0x160441983051352 0xb6406382a303ba) (w 0x1ec06888e50cf2 0x296c5f28ac881d3 0x25744438d3b1006 0xa8c0ee80e912a6)) (q (w 0x26743428833018e 0xc0400c80790eda 0x1ec18289a90cf2 0x31e06888e505b2) (w 0x8441e681410205 0x262c1c483f306aa 0x16fc36284df033e 0x254c0a98d3b1006))) (q (q (w 0x3cc3b686a90d0a 0xa8414f8cfd01ca 0x3c444386eb1356 0xc0400c8079018e) (w 0xb6403d83051352 0x3a648d80d111ca 0x15841f585351671 0x1b411683a9074a)) (q (w 0x2f4041820d047e 0x354c4c5406d818a 0x2d5c40c80df143e 0x1b426f85070d8a) (w 0x1bac4d580e9096e 0x3c414f82a1110e 0x182406380f319fa 0x1aa400c80790eda))))) (q (q (q (q (w 0xb6418289a90602 0x246c34280d111ca 0x42411d406d80f6 0xe1203cc003018a) (w 0x1ec3508497015e 0x27844d5867f071e 0x1cac4df88030ec6 0x221c06288a71236)) (q (w 0x239403689010006 0x26ac03c8cfd015f 0x1b4480807b01b6 0x32c4195817280f3) (w 0xac01085090dd2 0xa3c0e580f508b2 0x1e432b866b050a 0xb4c03d80c5096e))) (q (q (w 0x8603689010006 0x239203cc38b1339 0x229c142863f1312 0xc443891b018a) (w 0x3144c488a6817b 0x246c4a98003110e 0xd34063c9ab0cfe 0x844a980bd01b6)) (q (w 0x74a010c06d1202 0x36c4d5838f018e 0x109a063c06d1202 0x2bc036890101b6) (w 0x240406d80c712a6 0x12dc22f40af80da 0x2f400a895306e6 0x195c335828d051e)))) (q (q (q (w 0x1b44808021015e 0x129c586402180f6 0xa1444388e500db 0x246c06288a70006) (w 0xa42057c63f0042 0x2bc01080bd8316 0x221c02d822c818f 0x75431f802100da)) (q (w 0x239448d80c5114e 0x221a068c1cf050e 0x239406882df00da 0x246c06288a7050e) (w 0x82068c63f0042 0x314453863f00da 0x31c14488e51236 0x16c52240db81a2))) (q (q (w 0x2cc06d888705be 0x31e03d80d1018e 0x8b446085950401 0x1c1c3c483090dca) (w 0x69c25786ed1356 0x195c0a18149105e 0xb7c33586650cbe 0x1403d88210692)) (q (w 0x8414486ef1352 0x4fc114845c81a3 0x195c3e583430112 0x197c38386e50cd6) (w 0x22637689ab0cca 0x8416f807b08ca 0x309c01e838a81b7 0x262c074c4af08fe))))))))) (q (q (q (q (q (q (q (q (w 0x195c00280d101b6 0xd24063866b0cbe 0x2bc05e807b1042 0x13ac4d540d18042) (w 0x15c16f81390dda 0x3440ea81cf1486 0x3a404440db8042 0x73c521805701b6)) (q (w 0x1ec068800703aa 0x31c335865f0cae 0xd0a003c2df0042 0x2b144008a031aba) (w 0x15400a828711ca 0x254c0578901026a 0x3f416f8021018e 0x2f200ac0070166))) (q (q (w 0x84057822d03aa 0x5400380b305be 0x2bc6708c8e802b 0x1e00380b3002a) (w 0x254c0038989110d 0x229c48d863f018e 0x1bbc4d480f7018a 0x62c01040078042)) (q (w 0x646a08078802b 0x54472891b0612 0x2b141c2895280f3 0x251c03c40898042) (w 0x1bbc4d48089101a 0x1a2c42240798042 0xe0c4c5842d146a 0x254c1b584a3196a)))) (q (q (q (w 0x42da87870e32 0x7740ef899d0e02 0x350405c80c101a6 0x251c3c889e91a12) (w 0x24e442e880d1016 0x10e448d80c5114e 0x5447280070042 0xc2400c807b0ce2)) (q (w 0xd5c4bc4089910e 0x27844228a3b0afe 0x15b433687631646 0x10b434a81e71a82) (w 0x123c2da898b133a 0x2b143508953090a 0x6fc00380211236 0x1ec338801511ca))) (q (q (w 0x22418480190d62 0x1e40108999110e 0x229c03680210d3e 0x6fc010891b018a) (w 0x170200ac01511ca 0x1a5c19a810d047a 0x26a44d586710656 0x240416986ef0dda)) (q (w 0x1ec0108007002a 0x5617a8007818a 0x23c3ae8a030b99 0x24044f48737020a) (w 0x32400382e110ba 0xae424b80c5114e 0xc9437e88e51316 0x2d1c37586bd05de))))) (q (q (q (q (w 0x544d480070dde 0x1bac4d583250d36 0x544d44007800e 0x1a5445c4007800e) (w 0x8612b8018802b 0x62036c1ef0031 0x180c00c40798c02 0x2262f9801880f7)) (q (w 0x802047c2470625 0x1ac00c40af848e 0x2ce12d801880d7 0x1832039c24700e5) (w 0x95400c40bd848e 0x31e12c8018818b 0x6203ac24700e9 0xbdc00c406780ce))) (q (q (w 0x36e621801881a3 0xbb2074c2471a6d 0x1c2c00c40f7848e 0x37612380dc8033) (w 0x1162081c247025d 0x273a084c3e107ca 0xb45ee410d8d0a 0xc41a402d88ae)) (q (w 0xc47c412f904e 0x4e61f885e8826b 0x50613a8b4111d5 0x268410f8cc5054d) (w 0x54e09288748293 0xc4448f82f51359 0x3240a4418b991a 0x52423a88aa8293)))) (q (q (q (w 0x34ec40689470316 0x255c0a981bf0b06 0x5262c88a8b0b6e 0x54e08080bb024d) (w 0x15a42b285330981 0x251c6a082608317 0xc144478191101a 0x2dac17a88a31126)) (q (w 0x22441d382fc831f 0x6ec37588ab11de 0x1bcc1c686ef0172 0x63c454843904ee) (w 0x20344a388011406 0xae40a0419f8322 0x6444068947071a 0x22ac19282fd0872))) (q (q (w 0x67c44986ef0dd6 0x1b120cfc18f1152 0x17942c584670876 0x296c40086810ada) (w 0x228a0d3c8030b7e 0xd2a0e5c1a70b66 0x63c454832b059a 0x72a0e7c19f111e)) (q (w 0xbbc44986a904fa 0x223c0c881cf1122 0x63c45488a7033e 0x1bac455819f0c0e) (w 0x3620c7c18f1152 0x101c2b4419f830e 0x3b402a814c8397 0x63c01988a681db)))))) (q (q (q (q (q (w 0x67e0cf846c831f 0x162c0f481e106d1 0x20c02c41cf8b1a 0x22143c2803c80b3) (w 0x5cc636833483a7 0x75634b832b05a6 0x227c65684b70771 0x18440af83d503a6)) (q (w 0x227431386e71056 0x6444008a05031e 0xca0e9cb6b1146 0x125c23785b7195a) (w 0x148c29b889f086e 0x1ecc17e886903a6 0x224434281911002 0xb7c4fb41d383aa))) (q (q (w 0x112421b41ef8972 0x9f415880fd03de 0xcb438388931056 0x1a140e98315064a) (w 0x63c44e81d51122 0x63e0c888011406 0x74e0c782611555 0x350444783051555)) (q (w 0x644406894703a6 0x74e0c78b6b1146 0xbd445486ef031d 0x22a20c7c1d31126) (w 0x1bac45541d38442 0x20344a381d3031e 0x6465b588a30322 0x63c45582f5156d)))) (q (q (q (w 0x1e5a0c7c1911126 0x63c4534191837a 0x74e2f68584831f 0x22244c68cff1239) (w 0x6d60da818e83ab 0x5264458149000d 0x63a0f7c9050006 0x16dc4ab41fd8a16)) (q (w 0x26fc4018999158a 0x23a40f782751426 0x1bbc4d682610046 0x8362d980068403) (w 0x2562100c20112dd 0x102c4ab8b0f090a 0x1d74501880701fa 0xd0c13083151426))) (q (q (w 0x268409e81bb05be 0x8c4748275041a 0x10aa106c20103de 0x15b408588810e6a) (w 0xcc0aa8151014e 0x247c0c786a905ce 0x260c36080b901d6 0x12742498043028e)) (q (w 0x200c40386a101fa 0x1d744df8a030de2 0x4940f78275037e 0x23a410689ad0402) (w 0x255c18a82df0046 0x1d340aa842a8423 0x20042b6885105ce 0x1dac50180330eea))))) (q (q (q (q (w 0x1aa407e8701100e 0x247c0a382ad0182 0x7ac0f180b9031e 0xa544f48475054e) (w 0x250443282110f72 0x26b40f78275037e 0x255c01188e9041a 0x2a2c16f8343062a)) (q (w 0x251c2df80a48423 0x200440688030de2 0x2c3c4d0838b15ae 0x148448f831508ea) (w 0x263c34c818f05e6 0x121425c84b31306 0x250443289570422 0x80409281ef04ea))) (q (q (w 0x8c474820d135a 0x1c10081bb0b6e 0x29627f81f88047 0x63a011c0230291) (w 0x3ac0c7414988ea 0x15c20e8c5681d7 0x6c60d8818e83df 0x1c220fcc9c11989)) (q (w 0x1cc40d6800106ce 0x604185810b031e 0xb9c6828955014e 0x11448586ab0dd6) (w 0x3f4021814b0d82 0x1d743b188b50de2 0x1dbc13a8a6f062a 0x210400182df11e2)))) (q (q (q (w 0x12740dd85b71242 0x494242849b0916 0x1be462640a783ce 0xa6c53587650c8e) (w 0xbd4481410b86ba 0x42c32288eb0b72 0x79c0018b0f11e2 0x8a0a5c5b70217)) (q (w 0x7142b841818f3e 0x5540a88138838b 0xb9417386c50462 0x4e635487771032) (w 0x188c241820516a9 0x54c2b681ce8403 0x13e43e98199056a 0x296c2df86c509be))) (q (q (w 0x1a8440688030e26 0x54e24b85e50d06 0xe520e7c6eb0045 0x1434645420d82c2) (w 0x193c6a5421189fe 0x105453e808b0ca6 0x14ec2f886b10a9e 0x8862f886190c72)) (q (w 0x88437381910e0d 0x156431c41918c32 0x1b843278a7d0322 0x1ac430c85f10442) (w 0x193c3198a7c8323 0x88635886e50dce 0x1302114c6811821 0x8f617485690a6e))))))) (q (q (q (q (q (q (w 0x884327853b1385 0x105438386b114fa 0x2ef403888f4847f 0x13fc3ce821113da) (w 0x169437e823f0a9e 0x102420a840f0e0e 0x1c635889450322 0xc1c0f382a70bd9)) (q (w 0xcc5bb8bbd18e6 0x1e744d785b30b6e 0x64435f850d05fe 0x39c18286b1128a) (w 0x5e40388b711056 0x9042db823c8483 0x5e40388b711056 0x1df2038c6b1128a))) (q (q (w 0x14ec04586390dbe 0x5e65b8807105d2 0x23d41308b0f16ed 0xc144d780030b66) (w 0xd4408b82110916 0x4c004801106a6 0x39c0bc850d0f3a 0x6ec35889450322)) (q (w 0x2d8c108407180e2 0xbfc3ce86fd135e 0x8fc38384df09fe 0xc140388409082a) (w 0x64435886bf128a 0x15ba073c6cb00e3 0xc144d741178196 0xba41f6822082f3)))) (q (q (q (w 0x125c68a421181ce 0x124c587422183ce 0x23bc5de8c61047b 0x88406681bb06f6) (w 0x14d464589b3057e 0x39c18282110a6e 0x1c42ed85ff00f2 0x19c46a640718322)) (q (w 0x2ef2073c5090972 0x79c1e28229056a 0x176c03880230cfe 0x39c3f789b300f2) (w 0x6462ff81790bfe 0x64424e85b71779 0x6462ff80e70fde 0x176c11481e702f1))) (q (q (w 0x64431489b300f2 0x17fc00480130022 0x65456b40798066 0x1ffc47a818f02f3) (w 0x39e07380030616 0xc2c296872b031d 0x34ec406894705ea 0x19fc01980e7019a)) (q (w 0x16dc5de80710046 0x79c59140e7935e 0x253c338842d0ada 0x34ec24284ed1096) (w 0x87c4df88030d42 0xcdc17e867f019a 0x8c2db86390066 0x1024130881100e2))))) (q (q (q (q (w 0x1e4185818f05ea 0x1b320c8c0e70a1a 0x6e20cac6570cca 0x200437882f1046e) (w 0x2334350831b04fa 0x84641888d10cfe 0x65410882d30585 0xbf406682d7003a)) (q (w 0xcdc020826d0ada 0x16dc31c88d50066 0x63c0c888e1119e 0x2c5c408826105ea) (w 0xf3c28684090616 0x1e4038802301ce 0x8c40294079860a 0x131a029c2e505ce))) (q (q (w 0x186c6a440e78196 0x252411e897a8323 0x236c4bb85b70b66 0x17c43598305128a) (w 0x122c2db894a8443 0x26fc40186a115ae 0x8c606b88eb052e 0x15b407cc0f90d41)) (q (w 0x122c21085b311c2 0x82c46e86ab04fa 0x19fc35f82210462 0xc2c0c782f504c2) (w 0x8860388023060a 0x52e2d9814b11f9 0x23dc47c80d70916 0x25141828221119a)))) (q (q (q (w 0xc2c0c785f10d66 0x88603c800304c2 0x35640a38c0501f5 0x45634e82d5022a) (w 0x1bc44f08c530371 0x35042f3875d0ec6 0x16cc4bd856d010a 0x252413b88f70636)) (q (w 0x236c42489271222 0x1d02118c3050b76 0x1ddc3d5874f0306 0x78412585e705e2) (w 0x19fc665890d13aa 0x15b413e86ab093a 0x11c386423d86ba 0x179c0dc805301aa))) (q (q (w 0x8fe1ae86ab0496 0x5f402384f500a5 0x11e1ae80d50e1a 0x25c120c4f507ad) (w 0x94c02381a10372 0x6b411f835d0d56 0x11e13e831b05e2 0x6840dc84010481)) (q (w 0x6b411f804703d2 0x1f44378875b05e2 0x8f43e687d70faa 0x9f418d88e106ba) (w 0x16ec35f820b0b66 0x11e0bc883111a2 0x200c35080a71419 0x235406b89e9137e)))))) (q (q (q (q (q (w 0x11e33f8305008e 0x1274182814b1199 0x11c466814f11e2 0xc1401e81150462) (w 0x7c03a4047831e 0x18e430d808b0826 0x11c207879b0132 0x1c401182210966)) (q (w 0x17c435989450782 0x1e4185826105ea 0xb1a00fc0330376 0x148c23986d3058a) (w 0x15942b483150c22 0x10540de81590c72 0xb4c13988dd0a3e 0x65436682110c9e))) (q (q (w 0x5f400e84df09ea 0x238406586ab0ada 0x234441888cf11aa 0x8c33f8305082e) (w 0x25142db84ed00e2 0x25e505821e808f 0x16dc2d984ed008e 0x98400f80cd0066)) (q (w 0xc2c0c7867f05ea 0x16ec2f886b3128a 0x7e038802300f2 0x11e0d484b30225) (w 0x71203cc1e90619 0x29e24e89e314b6 0x44e11a82370c45 0x120c5d3811b02b5)))) (q (q (q (w 0x8dc30241158d3a 0x99c64a800a8237 0xcf415a80ad010e 0x15840d581bd0682) (w 0x103c3e9823b01ea 0x74439989f90266 0xc2c21786710796 0x13fc408830500e2)) (q (w 0x218c47e400b803e 0x63a043c917130e 0x19fc17a830b012e 0x13fc40880710046) (w 0x40404a40ad803e 0x31043d980270076 0xe0c69d8801140a 0x28e46208aa90386))) (q (q (w 0x218c51f83610066 0x200c5018a0514b6 0x235446e8d3b1002 0x2b446888e1119e) (w 0x176c0058485096e 0x19fc06682f5128a 0x1ad418280710046 0x2e00f84ff1022)) (q (w 0xefc25582e31299 0x19c400f84ff1022 0x12e40e8400b8016 0x13fc408800b06f6) (w 0x177c21e400b803e 0x2e843808ceb0ae2 0x35406189e314b6 0xd7435085151006))))) (q (q (q (q (w 0x2354355848b0842 0x238420b88cf11ba 0x42a013c8d11062 0x25da01dcd0301ae) (w 0x200c01d89491a6a 0x63c0f3829d137e 0x10840d180328077 0xec4bd894f130e)) (q (w 0x131401182f5004e 0x63c29180710d12 0xdec05285630616 0x984182800b0376) (w 0xee00f84ff1022 0x25ec2e780d71611 0x1a24242800b1022 0xc14038803b0966))) (q (q (w 0x17b204ac01f09fe 0x2540f382f5048a 0x25601d848504c2 0x8c04a82f5004d) (w 0x2c1308811098a 0xec259868906f6 0x7c27f830500e2 0x236a01dc30b031e)) (q (w 0x23da04ac0cb0192 0x2352052c8db13d2 0x87a056c8e11076 0x298c05280ad05ea) (w 0x278c52d812701fa 0x203440189470e26 0x13b418280950d42 0x8c33f80cd1022)))) (q (q (q (w 0x664185818f00e2 0x2c01d818b1056 0x2962db801f09fe 0xd0428f89db073d) (w 0x1b340ca864f0066 0x62c0de80a50bb6 0x13742db803b0016 0x13fc21986b50a66)) (q (w 0x4544ed40a5803e 0xbd4019803d073e 0x1ad426e86cd0c9e 0x7c299843309fe) (w 0x18dc2db803b0616 0x25c01340a5814a 0x19fc1308811098a 0x13fc182830b031e))) (q (q (w 0x3342db84ed003e 0x2c03880230076 0xada00fc2f5014a 0x16dc4c540278a66) (w 0xee092884b092e 0x15842038d4d0ffd 0xd94283897e80e3 0x198c35c847900e2)) (q (w 0x37c3c282650ca2 0x14dc34a84a1090a 0x52038c4a70076 0x1b9a00ac6b90a0a) (w 0x158c383882b0a7e 0x141c5de40a5813e 0xf400a80a509fa 0x14dc03884ed110a)))))))) (q (q (q (q (q (w 0x12a425384850076 0xee169851e802b 0x129c276800b12a5 0x255400a81ce8017) (w 0x7c4aa400b8016 0x1c6106818e802b 0x2965c083e31351 0x1fda056c5df0e95)) (q (w 0x51206fc35d0912 0xa0c5a740b18162 0xec42d589fd046e 0x1bac00f899e81eb) (w 0xc2c0c7410b8dda 0x4fc0fa8c16822b 0xacc1a1837d105e 0x19c4011813d0e0e))) (q (q (w 0x4ce02a80570dda 0x8a0a2c66514f5 0x1bb400f414b8a6e 0x56600f8006829f) (w 0x56e07e80b91169 0x63a0c5c033000d 0x24461f419585f2 0x32c0ce81708123)) (q (w 0x5c403088ba8343 0x304311416b82d6 0x14d4011417181a6 0x48c5968a988353) (w 0x2e254800a835b 0x2fd20dcc2611951 0x19e442f41c581e6 0x2962c180a4839f)))) (q (q (q (w 0x257a067c49f019d 0x12f41fa41f5897a 0x84634886a2841b 0xaca076c2dd01d9) (w 0x10c46aa42218ce2 0x8d606b87c08463 0xb4211dc6811a75 0x15cc119423d8d06)) (q (w 0x2b635680ac8467 0x10fa0d0c4ef0341 0x12a43f9423f8006 0x916346892e8483) (w 0x432054c1010151 0x12744e24101892e 0x91e33888c0821b 0x45a0fdc68d03f5))) (q (q (w 0x17940b341178942 0x626353818882cf 0x234a071c3b501c5 0x12b450c42538676) (w 0x95e35e802284ab 0x8a12cc6970045 0x1ae4011425b8d2a 0x99635d802284bf)) (q (w 0x8a133c3cd0045 0x1b7c011426d8dae 0x9fe36d802284e7 0x8a0afc15f0045) (w 0x187c01142838c32 0xa4636c8022851b 0x8a14ac6dd0045 0xc9401142998656))))) (q (q (q (q (w 0xa7e29e8022853b 0x8a150c32d0045 0xccc01142ad865e 0xad629d80228567) (w 0x8a15bc6e70045 0x1b9401142b98dc6 0x8e37080228577 0x102162c6cf0a8d)) (q (w 0x1b3c19c40418d9e 0x1a6034818e858f 0x63a166c303031d 0x6bc0c742d185e6) (w 0x5ee0bd818e835f 0x63a0bbc177031d 0x14040c7406780ce 0xb76287818e85ab))) (q (q (w 0x63a0d9c1b3031d 0x5fc0c741a5834a 0x5760b0815c82ff 0x1ca037c16100dd) (w 0x58403a407382c2 0x3ee0b080fa80eb 0x1472047c161011d 0xa34045416182c2)) (q (w 0x57c2b68244831f 0x292c22042e18c22 0xba6044863885c7 0x6ce0d982d50ac9) (w 0x158c04f81a50115 0x69630882b6813f 0x116a176c4951639 0x2d8a178c0eb03fa)))) (q (w 0x9543b842f389ee 0x10b4255825b0296 0xbde277811484ab 0x79c06b8a8715d5) (w 0x18c1ad872c85f3 0x21ba17dc5e709e2 0x233447b88fd153e 0x2ff91e2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019703812),(1,1499289),(3,240),(4,128657491853445),(5,13422501913),(6,16175112294),(8,128657491853459),(9,128657491853475),(10,1085477469681352776),(12,8892398116500685881388),(14,30528992835895347489480709),(15,16980516960),(16,11074117676),(17,1126035162746568830),(18,487301465005980005183746575038735158657028),(19,8117553798958835507296),(20,125357748953229),(22,125359158239381),(23,108314244726917),(25,1974374),(26,35666780062882016161636359),(27,51509674140276182596399989975869947908),(28,19949268479188367631859716),(29,118209782366352),(30,13423403111),(31,959367338091905172),(32,1076488965479981159),(33,7969822186296669511776),(35,7932928709694323851360),(38,1414164371814563866),(39,1188989885118226436),(40,65289853400915678338359429),(41,3501383071578177821898116451357111458084290566),(44,7969952817076222763153),(46,900803498022609028),(51,79724055724060),(52,112709673787420),(53,112709673787436),(54,11074297900),(55,918813498284212253),(56,1053963817161850908),(57,918813498283499549),(58,918811848412078109),(59,427415755685924351888863206407067406483460),(60,269901457261869364899290955782),(61,132507057627180),(62,14499631789826468495405),(63,15772442726),(66,3984960646211910934573),(67,767591741024698037442876047385),(68,132507057872940),(69,11678236816),(71,1135009372758712349),(72,99135496273106795925741585),(74,954862078995406869),(75,68915634438302421009801241),(76,999917878492004448),(77,65289927187904619238072468),(79,8191345279403995955228),(80,936832844864520328),(82,130307497607292),(83,8458014896419112340029594753277958),(84,292180448849430019954954149907),(85,2535603288959094407162216759664665),(86,124825649640847370432765997),(87,8412526036265064235053),(88,534854781217969165410344534152),(89,1062942981554798636),(91,609133602644441523650286543000),(94,9298226494919463764013),(95,124824727087445609443172371),(98,15906201644),(99,15905955884),(102,139098422247448),(103,12544200348022356516869),(104,12550840364),(108,311992929976338370547667189790),(109,1085497816954929196),(110,65289668933471092414873645),(111,302088503152122026567689191444),(113,52174369198478483303354660162113683460),(115,1022641234502095135462077472793),(116,1135037413527871533),(117,117108257234972),(118,972877036053012613),(122,234973840184036239229271054241237722562697313996816388),(123,105014837395501),(124,4501537032623136325682),(125,7822230217109191819293),(128,391847256133091353),(129,76169337236240345477152813),(131,562163585931447707731425543044049252958212),(132,9003078579843499704525),(133,132506453008484),(134,102763048585289166102274068),(136,609140252474319156062939545763),(137,1825605051164074658084740332044292),(138,2072604),(139,4353845979293973454873),(140,968378385771700371),(141,16783329044408993428721078199931518982),(142,819742003801809042),(143,963857191877664914),(144,963870386419859607),(145,963870386419851410),(148,4624924244112231561809065065783444),(151,3624075271),(152,40878142403238244656586332739084689557),(153,42041723991977485126709329864309153889),(154,117658012532790),(155,995414827412684896),(156,571695147480755868290649956702293539815430),(158,16980598910),(160,100059115315228),(162,1130507972424163494),(164,360476),(165,122609975935072),(167,16980516991),(169,180357068515476794436651457189655162826755817571819526),(171,427414925790639929054189556803002207272983),(172,2072672),(173,680125461510414389),(174,981886983952621597),(175,132507191197798),(176,9298154428527721324573),(178,139100503080984),(179,2535551293965253971372771740254237),(181,3166850113202586542088909032765238270226497542),(184,2150158270166174214993048353546246),(185,104465954095200),(186,104465953923197),(187,10000375836),(188,3800412125288359960605),(189,14832279580),(190,1182079708640664092088310837836760895400869894),(191,8117288053044910587932),(192,9224457524769951891552),(193,12544195846072802246685),(194,6288235307460345269194200354848786),(196,309520677117961823002120642610),(197,102),(199,1085498912440189054),(200,75566756119536571266883759),(202,12550840348),(205,959366236768223379),(207,31241002605526448710835342701693059638812673097794),(208,10478187529762070798348),(209,463922444504809545),(210,122058542399599),(211,933444573054509164713440854061),(212,122610244370528),(213,10805829728),(214,619044377583625476289812742295),(215,10805780508),(216,88520954478620),(217,8191340771404375916572),(218,10805313564),(220,8321859612),(221,10805780576),(222,10805715040),(223,974901),(226,117110270763141),(227,90715615322165),(228,130869835760325128897200163),(229,8117540282665146777696),(230,487303957693912171352803663774906124353552),(231,990910129817165977),(232,9335079442423094091976),(233,837771242294951965),(234,767598994579615708725048229943),(236,13208400238163494690863),(246,8006571527915635900440),(247,65289890294415920855195793),(249,9076798001594171441248),(250,999909628463685728),(251,102763306844202650837819412),(252,1697912588413018132),(253,1022569605905550898165438816306),(254,121510329843740),(255,139100300984372),(256,127538957889625650828316956870874438612050593268570919500534300676),(260,1324087980348203042),(261,98964368474164),(262,968384433085423712),(264,12617996333166656675859),(266,11363649242107526488089),(267,13208693007324988424293),(268,100616522457190),(269,117112149827765),(270,819750800901554279),(271,11364221272378262659097),(272,1139548160853188813),(273,3800443657084029280276),(274,455616947002018023850313293927),(275,6641512495602214141981),(276,486445391383560228),(277,936850438057238668),(279,1085497266528444583),(280,7969952816526668505235),(281,126941712551537639015440429),(282,15385147555811403669533),(284,886453928529969478109955014690),(285,206715098832921),(286,12618036868861838114889),(287,7895918116411184095365),(288,3984951623619359047705),(289,124826092412243085021896759),(290,495452590436966473),(291,5132001815666784505083005192315028),(297,6288081824961875412781147967905842),(298,968391027940376672),(299,16845856894),(300,16577388670),(301,16577650814),(303,16846250110),(304,2072620),(306,16846119038),(307,16576921702),(310,138004749869182),(313,131406606360702),(316,983017480915911197966488092676),(317,169328347652115),(319,135805726613630),(321,132507192090750),(325,73752592523266994364391474),(326,132507191599230),(328,138003676127358),(330,135804652871806),(332,12819292286),(334,12819325054),(335,122610245099646),(336,12819226750),(339,1531948),(340,108202661276641798750887959),(342,12819095678),(343,8377224483197273067725780792336439),(345,105015911112830),(346,122606217838688),(347,130856783429758),(348,1126035162746306686),(349,1126035161672564862),(350,132501352284184),(351,9335137999113988505652),(352,855785096552431766),(354,1004422578033639551),(355,7047494005754975993983),(356,121504424173621),(357,250093510197292083347362201645),(358,1482780),(359,2474746155116926106275314494128178),(360,1531932),(362,121510732496924),(363,98966247776308),(366,121509792972828),(368,8892407073114956685385),(369,4353845980945388814404),(372,1085498367852281900),(374,84628017435285878737109000),(376,7969952814325564178460),(377,562997787881807901),(379,139094731235413),(380,250093207523047754730945486877),(381,1052279562348547183656856559645),(382,12751937632),(383,68916594038341108921204790),(387,382838407476518937),(396,14610105065593773359110),(398,9335178535360469369041),(418,89070240825411),(419,195720318328899),(420,84122707067025),(423,108312768168068),(424,109412279795844),(425,116009349562500),(431,1085497817693896837),(434,128657491853511),(439,8892321554207039815776),(440,1098978926540390548),(442,95207594317150802842206270),(443,13208332681419566948390),(444,3166831053069703132748883200831401373210902534),(445,1085488469965480032),(446,1026932878649892996),(447,8191322757009625055328),(451,118210990497894),(456,13245158605676031295496),(460,68916704777362242006098016),(462,12101681153886296547396),(465,73752592523266994902179988),(469,4353895527688316682276),(470,31133492715769044853112836),(475,8412530517870297981013),(477,15385071002865149583433),(478,15237542090670196015154),(481,1765436344710070278),(483,76170960707363512788156512),(484,129203489095812),(489,100063880069148),(490,1612349146651205702),(491,126941195970631135958433804),(503,1805968741356404742),(508,9076798001594171441305),(509,132507057823788),(514,1513262256791060496),(516,132505178579040),(517,7416419867933875028064),(518,1085498365838499884),(519,132505178546272),(520,114912455172192),(522,132505178087520),(523,14227767348),(524,941364485729419361),(525,1482796),(546,31133566489239492302782484),(550,604180029024783584518598705284),(552,972895727683575956),(557,990910679573102740),(563,15237560108916392214578),(568,12483272762),(571,6287802012729674287392267459231748),(573,999917878962077846),(582,12544348967910376710169),(584,84628386433217747979804692),(597,119311441764448),(600,119311441666144),(601,119311441272928),(604,119311307055200),(606,119310501748832),(609,977398780306587745),(624,119989614136321549866778630),(630,116561655046169),(637,262472305979671137239836409884),(638,121510733455456),(643,121510330736736),(651,102762421323925919248326729),(653,1765424249142583300),(662,1053962173263855674),(663,12913288357932669026334),(664,12913288357382577635358),(665,122610245099616),(668,122609976205408),(672,999917878022119520),(678,122610379333728),(679,122610379268192),(680,122610378874976),(681,122610110832736),(682,122610110439520),(683,122609573568608),(684,121510599204960),(685,121510598811744),(687,119311038685280),(689,999920078052130912),(690,999920077515260000),(692,990910679237263456),(704,134152566628500),(735,3416445),(744,8117540280463371935840),(746,138550545735732),(758,837725059920863261),(770,262473817026188621641226010630),(779,1648386740300103726),(782,1067478471247413351),(785,262470491963644302907209203716),(806,12581228962302216781874),(841,7969961814379738693785),(859,85837127659278206108901395),(864,12819325072),(867,7969952806079697199254),(888,3383611),(890,1139543212849602768),(892,3514709),(893,37782658519623655907237908),(898,11437373172956055093273),(904,4612217502563220258875),(905,3547417),(906,12819292304),(910,3219725),(913,124825391170226766032961571),(915,31133566412664003778420771),(916,7416419867933875011680),(919,126034501646459158531842116),(923,3210012722242485723161),(925,3514649),(930,3514653),(931,3547421),(934,15385134061506068627506),(938,3252519),(941,3547437),(943,11437841578103627202582),(951,104465953923168),(952,8191327264458147430550),(953,14228562004),(954,3416379),(957,828753601908318341),(958,12751937681),(959,1139532766214004890),(967,15532554870816015695880),(968,3514697),(970,900808995714924616),(972,1107989974287311011),(983,9076798002144061104275),(985,3383639),(996,3514721),(1000,3449189),(1001,8892321552557503938656),(1007,963859390498111574),(1011,819754649057902646),(1018,729666712316706840),(1020,1134996176338190460),(1023,1053962173800874068),(1026,132507124867277),(1027,1396149973036736534),(1031,4320608862524291282464005604655240),(1035,9003078578194030895252),(1037,7933059316282608001171),(1045,11678261344),(1047,11678261401),(1049,959382731456159892),(1054,114359478132876),(1059,118757524668561),(1061,117661167190105),(1064,206715098947657),(1085,4612172462718655569956),(1098,900819991233503286),(1117,2150123604822501335320604474130436),(1131,999913477223743581),(1141,102266795630643),(1146,1053962173263822902),(1149,846786653429897554816791928851),(1162,138552693219412),(1172,169882466033689),(1183,9297974263098257735804),(1185,1387155418031472665),(1186,1139548160517644384),(1187,3547445),(1190,604183656060523896177241456840),(1197,1135035763589218428),(1202,139104060399829),(1203,169882466131993),(1205,1711436585126035547),(1206,212523987742993233192314330481493000021097504961511428),(1208,11437512782895235981337),(1234,531473138232762388),(1239,1053962173263806516),(1244,4612149944718035689517),(1245,414379549934395412),(1246,138551887667272),(1247,3416373),(1251,1697925787183579228),(1252,12751986841),(1257,27918254168),(1258,13134568225872584286281),(1259,25569443928),(1264,3481957),(1265,3416405),(1266,11437841596249796960306),(1267,4381530368342877992108847482986632),(1268,169328482099220),(1271,1648386740300103743),(1278,14647012050793696116740),(1281,3383607),(1282,3383655),(1284,3449143),(1289,1387164214124494893),(1293,1396185707433091094),(1294,463926292795432998),(1295,3449209),(1296,9076770979996407218326),(1297,1139540462795399294),(1301,134702322122836),(1302,12544222866020157857812),(1304,1026909235994984544),(1309,1603338098971279396),(1310,12544339963460102823956),(1321,7932928714643804045465),(1324,4353868497293116940308),(1325,3416421),(1326,828762948495523990),(1329,12282355862),(1330,255046176864330879080394727460),(1340,124826203092707527279206455),(1343,16912957498),(1359,454910296507981849),(1361,103367511432038939215175702),(1363,963857191877664917),(1364,1603340847884836900),(1367,12751995033),(1375,936836693692129420),(1376,48382068801572),(1378,206714696179767),(1380,15385147566807594008612),(1383,1112510068736827588),(1387,206715098931273),(1390,206716105564185),(1392,5071211541165355067697820354396340),(1393,102762421323925919114010644),(1394,106393699810843989130215456),(1397,102762421346442267177754644),(1398,7969961829224420925593),(1400,25233653815),(1405,50583374045204),(1407,27649818712),(1415,454911944567463981),(1423,14351864145614343290884),(1427,12752183456),(1429,9224480056517621768355),(1430,963870387829194903),(1432,103367511405016791560798230),(1437,250093509865183132177553195016),(1444,1071986469458567338),(1449,1135006622973837436),(1455,9298154428528259072029),(1458,14362787959),(1467,1053967671761666148),(1469,4353845980945388576788),(1471,1540282755446382614),(1472,139104127500388),(1475,11585104751532957949978),(1480,99517815881782),(1490,8892398122548403322938),(1499,604183656060523895077528502472),(1502,1053962173263970376),(1507,267425577478563626761878913092),(1512,124825649622825824359596054),(1514,9003002018649968648388),(1520,65289853454972069885542553),(1521,9003002018649834405909),(1525,48382203043876),(1527,982944339723124794798035222532),(1538,7969822190145161576581),(1540,1711436585126092892),(1542,454910296507842580),(1552,9003002016999425630355),(1559,309521886043794948981678317641),(1560,7896030720696392024215),(1568,13208332683068834390054),(1570,102762421346442267177754649),(1571,999917878962077875),(1574,102762421305909871135760404),(1576,1112518866104737967),(1580,1825629815405912092242252031639556),(1585,138550679707702),(1586,309521885785499997353873580077),(1588,138550679953462),(1599,1387210952025743396),(1603,75566645439072129009475747),(1605,1053962173935091798),(1606,3726571098101277630489),(1609,1053962173263577112),(1615,12618036868861838139465),(1619,64987621946024667173355673),(1621,138548666441752),(1628,1765480330611736622),(1636,604183655912936430039031128212),(1637,13134545706773861965860),(1641,9002839869818506780819),(1642,1855542426883342404),(1645,815242252465094680),(1651,604183655912936430035876872329),(1660,30528587061584316315639837),(1666,11585127269531094720547),(1668,169328750534692),(1673,4353854988144777674774),(1674,486444290999230500),(1676,936839442940960908),(1678,9076798001593163866135),(1680,107900688148221015913709590),(1682,1387138925356883993),(1685,1107989974220185766),(1690,206716105580617),(1693,206716105465881),(1694,206716105662489),(1695,84628386433234242399084569),(1696,1387164214527172653),(1704,14362771575),(1709,15237582615918338859061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2313460 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaea180c6eb133d 0xd42181c2590532 0x294c40d803d0432 0xb141068ca715da) (w 0x1054028815d0132 0xa6438a8329063e 0x2d7c22784b90376 0xb14349809b02f6)) (q (w 0xca420a809909a6 0x6ec00f82990e2a 0x26e12c802280a3 0x836132825f16ed) (w 0xea10cc28d056d 0x174002811f188e 0x29742db822d007a 0x6f40d585510426))) (q (q (w 0xcc09b834302e6 0x50c2598122826f 0x154116802b029a 0x3c4094402b800a) (w 0x22a094c2cd16be 0x2d7a0a1c2ad0542 0x6ec16681290972 0x33245f04129803e)) (q (w 0xc2607886791066 0x23c20a80c71079 0xc2e00f829d0286 0x2f2186c3bb12a9) (w 0x7c1f2841b0b66 0xd4c226430f8b92 0x19e400480130022 0xc4627e84b901e2)))) (q (q (q (w 0x21da189c84b0d41 0x43218fc4ed093a 0x1a84065880313c6 0x436444899f12aa) (w 0x1bac401830d133d 0x1a1c2ed801f0d42 0x16cc21c831f0066 0x5bc124804c861b)) (q (w 0xdc409b80b9062a 0x4de16c81dd09be 0x4dc634831b170d 0x162c355835b1176) (w 0x1bc43a38a5b123a 0x2004406880305de 0x34ec00e85bb03c2 0x36c005856d0452))) (q (q (w 0x2944cf895512b6 0x176c4448861127a 0x7f433c868707ca 0xa4c186841709fa) (w 0x4de375801f0066 0x92600f85b301d1 0x2d7c09485ef0621 0xf9400f82cd0492)) (q (w 0x4dc124c41b05b6 0xa4e13e8100826f 0x68c4288643138d 0x52c4ad8bbd1916) (w 0x4dc15b852309a6 0x7c18780330b6e 0x17bc1f285db09be 0x117c5578226861b))))) (q (q (q (q (w 0x19d415b85510a9a 0xd3c3ff86eb03fa 0x444ad82c906a6 0xf944d780090026) (w 0x89e186801f0bde 0xb544c080d70445 0x20aa111c4df09fa 0x7ca10cc5510432)) (q (w 0x23ea186c14b04b6 0x1d544fe82090852 0x185c0f487b30fda 0x8a40e1880104c6) (w 0x28744288383048a 0x1a04186898d0926 0x2554019803d0ada 0x176c00f8861127a))) (q (q (w 0xd6c0cf81a28387 0x67e34184930706 0x29fc0cf82ef11a9 0x79c32186a90d4e) (w 0x2b242c583470d8a 0x200c3d98a5b0b7e 0x15b42dd85db1002 0xb7c18583428413)) (q (w 0x82418982490376 0x7c1f280bd09be 0x70c019868308ca 0x7c1f280bd0b76) (w 0x79c43d420983fa 0xc4c35489c684c7 0x237417782491226 0xf4340830d04c6)))) (q (q (q (w 0x137c0e182090066 0xf9405e85bb0bb6 0xa7415b41c3803e 0x1aa40d18a7f0a46) (w 0x200c2df86c50c86 0xf4186898710a2 0x70c4cf894f0066 0x176c26f80bd0b92)) (q (w 0xca0e1c01f07ca 0x1a94353858b033e 0x16fc36286410c86 0x200440187b314b6) (w 0x1f7c34184930d42 0x445de830d068a 0x2ddc1b280090026 0x137c0e1808901b6))) (q (q (w 0x67e27e83e50bb6 0x8e0a5825b0045 0x70e341842105c5 0x1a8431d863d178d) (w 0x12741ae872f1006 0x8264aa899f1302 0x6fc20b835d178d 0x162a124c63b0c7a)) (q (w 0x296c2ed84df1812 0x137c60442638b7e 0x1a940b842e38bb6 0xc0c47b86c513d2) (w 0x131426984d705aa 0x16340f381e30032 0xd6c20b884905c6 0x16fc1a3826306ba)))))) (q (q (q (q (q (w 0x2034401894714b6 0x176c26f82490d42 0x10540a182b68033 0x6ec0a580990c66) (w 0x124c24e887d12ee 0x82400c84850016 0x7c26f85db033e 0x99412f8bbc8033)) (q (w 0x252c318802282e3 0xf940b889490916 0x98e16488d48493 0x137c2ed8209061e) (w 0x67c00c8949003e 0x29e4068890a84cb 0xbcc2b688f111aa 0x134c16a81810136))) (q (q (w 0x176c10480bd177a 0x20044a484df0842 0x8c4a586830d42 0x9241f2817104ca) (w 0x34600f819f0032 0x23c453c81951215 0x25ac31141958136 0x654291846b0146)) (q (w 0x2104490858703c2 0x6c011894b0842 0xca051c7b306c6 0x176c10480a30452) (w 0x137c4a481c315f6 0x1a8440185bf1002 0x994011894b0d06 0x16ec00c824902e2)))) (q (q (q (w 0x3441e58b5f0112 0x98c00f819f07ca 0x67c10480191292 0x6600f84df0bb6) (w 0xaa401b808d0285 0x26c0c3831511fa 0xe0c291846d056e 0x1ecc5028033193e)) (q (w 0x1a8400d88011406 0x1a0c57d84210386 0x24cc26f8023130e 0x67c4bd894f093a) (w 0xde1f28019041a 0x2b5c16a82351005 0xc3c0af8b7711c2 0x25ec24e80370b92))) (q (q (w 0x67c1048019129e 0xf942ed84df003e 0x29411188e68033 0x13f45de403792aa) (w 0x287c09c40899292 0x2444475808d10a2 0xc5414e814312ee 0x8c20b89271092)) (q (w 0xb540c082b70136 0x137c26984d709fa 0x17bc044863107f6 0x2e92051c3e50032) (w 0x1b1411386a9053a 0x137c42888030b7e 0x34631880190bb6 0xd941868c8b001a))))) (q (q (q (q (w 0x17bc04480a30ffe 0x2602044c3e50032 0x7c04480a509fa 0xef406c40898032) (w 0x2cc412281870552 0xd643d98a05075a 0x200400d80c30346 0x2bec21081c30706)) (q (w 0x240c4c68ad7093a 0x1a04430893d12aa 0x1aa414e8a7e8037 0x2b5c40185bf0d8a) (w 0x1aa414e890a8147 0x28c12489d70d8a 0x26c01186810036 0x135c16a8181056e))) (q (q (w 0x137c00f84c509a6 0x22421c86310bb6 0x7c068895a8037 0x17bc1f2801b177a) (w 0xa6408e40898032 0x120c25982b70326 0xd940a5825b08f2 0x224006409b8022)) (q (w 0x441a9809b1916 0x18c400d835f0026 0x661f280190bde 0x6e41582a10431) (w 0x239a00cc5b70031 0x1bac09b8889022e 0x137c00f85b7122a 0xb5427e80190cfe)))) (q (q (q (w 0x4dc01b800c8113 0x176c26f801f0412 0x6437584fd0032 0x103c0dd8098801b) (w 0x22400684bd09a6 0xde3758018801b 0x23c360841501b9 0x121444482df0ede)) (q (w 0x239c0f38d150482 0x255410481fd026e 0x36c00c85db09be 0x3401b80a5133e) (w 0x274a006c5b7003e 0x2552044c49d014e 0x18441ea409b8b6e 0xcc06f898c8147))) (q (q (w 0xc2426a89810ee2 0x5ec016808f0252 0x102413e86ab0172 0x64c04c891d028e) (w 0x160c0cb82ad0646 0xc48185b712aa 0x6ec16f8343003e 0xb340448980805b)) (q (w 0x218458788e70612 0x25542498683127a 0x71c0594089933e 0x6e420d806f11ce) (w 0x16cc015837d0112 0x25544c6849309be 0x9a41358409054a 0xd0c20a808b003e))))))) (q (q (q (q (q (q (w 0x9ca044c00d0376 0x26431c84d3058a 0x14448140a5801a 0x7c05284090112) (w 0xa9a028c1bb0686 0x9bc04582c701ba 0x3404c86390296 0x1b2044c76f0376)) (q (w 0x76c03881f1011e 0x11e43fc865b18a2 0x11ec623841f021e 0xcc2b6803d0e9a) (w 0x2474015827d0d56 0x50c360826b04d2 0x2242a784150116 0xb7c1a1800d0b6e))) (q (q (w 0xc48186850376 0x3ea038c01f133e 0x6e420d842d086a 0xb42288c050ee2) (w 0x16dc03881970326 0x267c0dd82df0686 0xa5c4734071803e 0x51c20d827d0172)) (q (w 0xc8c0c9802d123a 0xd0c2db807100a2 0xc48181bb05be 0x2632016c01f133e) (w 0x12e425989810a2e 0x137c4f1802d090a 0x7c4cf85b712aa 0x18441c183d4805b)))) (q (q (q (w 0x12cc31c8033131a 0x342db89550ab2 0x34d44c6400d803e 0x255400189030d0a) (w 0x14600f88030b6e 0x240a038c39d04a5 0x7c401800315e2 0x153c29c808881a3)) (q (w 0x239c40380fd0ee2 0x12744c08399085a 0x1f6c006805101a2 0x240c2db89550ed6) (w 0xb7c1a183150006 0x3600f899f0376 0x16cc00689bf0059 0xb614c8342801b))) (q (q (w 0xaea028c4fd078d 0x2fbc1bc40898296 0xb9a068c3170632 0x36631188bb0d5e) (w 0x24fa06dc3ff05f5 0xf540af40fb8512 0xc3415b83810c22 0x96415c410f8296)) (q (w 0x40443641178532 0x9f40a584b911ba 0x233c46685650ad2 0x50c14e8299082a) (w 0x414689411d862a 0xbf4094c8cd10da 0xae408b82670706 0x23742498d510a46))))) (q (q (q (q (w 0x4a209bc2b70296 0xcc249838305a6 0x42403d84b90206 0x97c4d784090c72) (w 0x4dc328866304ae 0x23740d48523003e 0x42615b814b1aa2 0x42409bc5b711a9)) (q (w 0x84c415802c8213 0x1bbc14c82591a56 0x8020a3c8fd0dd6 0x178420f825b0296) (w 0x1b140fb8443130e 0x2ac06780bf01ce 0x215418084f70196 0x1a1435486bf1266))) (q (q (w 0xf4005891704fa 0x16fc4f188011406 0x2ae4a7823b1006 0x692067c6eb0619) (w 0xc542378bd10a46 0x21c08287050706 0x2ac4bd80cf130e 0x8ec4008a030f66)) (q (w 0xa944a7800b007a 0x16dc48b827d0d0a 0x1bbc16682ef0836 0x21e4ce8033028e) (w 0x8345bb807f0cd9 0xdc31c407f84ce 0xb6404340378aca 0xb6c14c8174810f)))) (q (q (q (w 0x5d2055c0871106 0x33e043888305b6 0x287c0a3cad70065 0x25ec4a783b70272) (w 0x105406e84b9097a 0x23420d82cd0dde 0x9f406783150286 0x24cc42a80ab11fa)) (q (w 0x220c177891705b6 0x162043c6eb010e 0x2942b440598976 0x21e043899c814b) (w 0x21e0438305133d 0x2672055c01f1339 0x1bb405540cf8216 0x6fc24d8b7a81bb))) (q (q (w 0x13bc04388e101ae 0x454511897b02bf 0x2aa06ec0dd0156 0x4f20afc11502be) (w 0x2ddc28986cd0216 0x57c4bd867101ba 0x26ec47040dd933a 0x25ec24d82f7010e)) (q (w 0x42c06b81148217 0x2ac4bd808711c2 0x428d839a8217 0x10640608383011a) (w 0x16dc1fe89e9129e 0x77c31c89470f22 0xa0c406880b03ca 0x123c37686a11582)))))) (q (q (q (q (q (w 0x23840df893310aa 0x5c609280870782 0x8b40458419045d 0x2e42288133108e) (w 0x20340ee894713d2 0x253c2518ac51582 0x5c44c384af0b6e 0xb7c47e899d0066)) (q (w 0x9844a283c10006 0x9dc06e86b3022a 0x238408582f5122e 0x259c10f4133810e) (w 0x6fc099888302e3 0x3743598115128a 0x21c470810b05ea 0x42e102872281bb))) (q (q (w 0xe5c10183ff020d 0xdf41c18791005e 0x200440581e506ae 0x1a84560828b130e) (w 0x253c0e884a3095e 0x17fc5c0842f0b6e 0x57c4bd899d0066 0x23ac13086cb0d92)) (q (w 0xc16f82f511fa 0x37447081bf10aa 0x45206ec0ab010e 0x37444182f502e2) (w 0x2ac04388e1037e 0x2ac377899e8157 0x2d40d1807e81bb 0x148c0d480690842)))) (q (q (q (w 0x2afc4c38123165a 0x10541a480470aca 0x40c15681430542 0x1ca4168894f133a) (w 0x19ec37782c905be 0x2384055899f0292 0x1fe0d7897b010e 0xb241bd8147129d)) (q (w 0x27a44df8803133a 0x2384055899f0172 0x267c03f86ef010e 0x1fe4bd88fd0156) (w 0x52c0bf80550161 0xdbc2b1802906fa 0x7f4178899d0fa6 0x1fc07581b10972))) (q (q (w 0x24a44a1402981ba 0x220c13a81bf12f6 0x2f4203fc08711c2 0x414080838313de) (w 0x2c618689868157 0xcc3f6803d0156 0x251c13d827901c6 0x20340f281df0de2)) (q (w 0x245c3508beb1002 0x1f4c4a7800b05a2 0x6d403f81fd133a 0x5240df893310aa) (w 0x21c470888304ea 0x33c47e802901ba 0x6d414c8b268053 0xa606780dd0052))))) (q (q (q (q (w 0x12e41a188470285 0x220c4bd82df1462 0x238405c80c901ae 0x25ea03fc029010e) (w 0xf40bc88510162 0x27a44df8803129e 0x21c470802900fe 0x26742db899d0066)) (q (w 0x52c08f402991fa 0xb0c0a2828f0606 0x6ac415821314c6 0xa64169800304b2) (w 0xa4016c2d3005a 0x22a014c0dd019e 0xae203fc26f0566 0x33444440878ebe))) (q (q (w 0x8c03f82ba8157 0x8e0a5825b04ae 0x102a03fc28d000d 0x16e02d84bd13ce) (w 0x1a1412a89e5021d 0x1641cc81228163 0x6ec25c86c70102 0x2d6283836e80b3)) (q (w 0x25544ad85070395 0x52c0d4898d0926 0x3340288562819b 0x14e11b805280a3) (w 0x158c207814b1095 0x2a066c4850ad2 0x23d2067c4850a82 0x6a4139840d05d2)))) (q (q (q (w 0x12c42a040dd882a 0x1284028898081c7 0xb7c0f74051890a 0xc64270858e81d7) (w 0x11bc02583930c8e 0x1254176821108d6 0x30ba091c691020a 0x4ce4bb894b09ee)) (q (w 0x4e417284f900a5 0x1aa43b58a090eea 0x1bec032816e80a7 0x14bc1d784e902aa) (w 0xf0c1f7871d0f8a 0xbb4091804b0092 0x1d1439d87b30192 0x25c43b189e10eca))) (q (q (w 0x34943ae8a03037e 0x172c0d64049862e 0x1a40bb80bd0692 0x52433d84c1157e) (w 0x4744dc886e80cb 0x29400c80650972 0xcc20a85b70c72 0x6f414c8029000e)) (q (w 0xa4413982950296 0x50c0a482ad059a 0x16dc26080a48033 0x4940de8007082a) (w 0x4740f3822880cb 0x50c0de80070066 0x174400540698bca 0x1940fe8069090a)))))))) (q (q (q (q (q (q (q (w 0xa416681490032 0x50c0a581bd055a 0xba41858c928033 0x50c20a8639081a) (w 0x1a625c80ea80cb 0x19620d8065000d 0x1c26084150149 0x1cdc4d740bd837a)) (q (w 0x37420682e91916 0x106c0328007082a 0x6a40a58299062a 0x19600c814304e6) (w 0x1d2034c1bd00d1 0x37655f823f07d2 0x47610e877b0fe9 0x46e0b3811b1675))) (q (q (w 0xb94202878f0eed 0x188c00082370f46 0xf3c022811b03d2 0x15fc0eb8c93045a) (w 0x10a408e82870cda 0x62439382cf083e 0x1aa413e838319b6 0x21bc438887f10ee)) (q (w 0x17940468873104e 0x14c23b411b8ada 0x244c4a5827d003a 0x15b447c892b109a) (w 0xa1c1128b9080a7 0x10141c88238823b 0xf3c02287a10ea6 0x23d41168b1f0002)))) (q (q (q (w 0x18742bf81d70382 0x23b441a80290ada 0x114225866c808b 0x74054811d0546) (w 0xa4c47887e70706 0x19e408d805308e2 0x37409084c10336 0x18e42b680a5090a)) (q (w 0x1c01984150b6e 0x640ae8065011e 0x9cc1488b650676 0x148c0a581a9052a) (w 0xa6414e83150052 0x6f404682ad0542 0x5ec04f40198286 0x1e52022c4b3008e))) (q (q (w 0x442db86a918ca 0x243ff852d0026 0x121426f82dd03fa 0x2642b281b30506) (w 0x5240038415006e 0x50c0de829d0052 0x2cac10e40538032 0x84570822d09aa)) (q (w 0x1a455f867b00d6 0x2b82010c1bd00ae 0x19627e84530a0e 0x233a010c0210179) (w 0x3474158406b8bda 0x280c035827d14f2 0x12cc17f86a11002 0xcec20d80650042))))) (q (q (q (q (w 0xa0c24285b7007a 0x2642b2826d04fe 0x105401b86810ada 0xc5401480070066) (w 0xab41508299053a 0x14c00c8143037a 0x137c3888a7e8043 0x1a0404c8565090a)) (q (w 0x17940038033082a 0x50c0de80190042 0x235200cc029053a 0x105c1c1864302a6) (w 0x4145bf812908d6 0x1ecc291814b11ba 0x20c434086a11002 0x8a40f3886d119a))) (q (q (w 0xe0c09b40218bca 0x184412d83d511ba 0x281401082b70576 0x1a84114880103ce) (w 0x179412b80330d02 0xb4417782df054e 0x26e42db8894806f 0xb7c153803705ae)) (q (w 0x8201bc2ef0066 0x8c15b80219096 0x1dbc041828d0b6e 0xb4401b82a702e6) (w 0x21f2011c03305de 0xf4425800b061a 0xb5c06682c90b6e 0xde16f82d90066)))) (q (q (q (w 0x14e31c80c70455 0x19643f82e110ed 0x87c46a82e111b9 0x1962db802900ca) (w 0xb64045841500a6 0x11ba029c2b505be 0xabc1c18c410556 0x1ecc43f886f10ee)) (q (w 0xe0c0944099940a 0x26410f88d511ba 0x148c029828d0b6e 0xb6416f814903a6) (w 0x1a8440689471002 0x14e01986810052 0xb640298065056d 0x20344a3814905be))) (q (q (w 0x14e01986810d42 0x7b4436817910ed 0x105c27b8ae280cb 0x19410f809511aa) (w 0xe0423c84b105fe 0xadc331861107aa 0x96c0a5810f0576 0x251c4f1805308ca)) (q (w 0x20044068803140a 0xcc34080370d42 0x74c35482df05b2 0xd040a480290046) (w 0x42430880ac80a7 0xf44264841709f6 0x9f453c86c5034e 0x233c466858b0d52)))))) (q (q (q (q (q (w 0x79c52d85bf11a2 0x1a8411488011006 0x15b43408037011e 0x179416c80230066) (w 0xadc0a58020806f 0x6d4415828d0b6e 0xb6416f8053006e 0xa400380330032)) (q (w 0xd402482928043 0x23d40088bbd068a 0x322c4d78c930026 0xba403d806b0012) (w 0x8c01986810836 0x52c42581a90a46 0x262004c639056e 0x1162008c8710d52))) (q (q (w 0x1aa420f81330cf2 0x200447c891314f2 0x200c52d858b06ae 0x116433182b88027) (w 0x12343b98679159e 0x162c1ab80110026 0x200440189e314b6 0xa42b686810626)) (q (w 0x40c42582b70a46 0x155c31c85db0012 0x6c15b814b0aaa 0xa342db8199036a) (w 0x840b9876f0686 0xa400380330046 0x8aa004c02d0032 0x50c0338007082a)))) (q (q (q (w 0x52c1bf4011867e 0x2554501841103aa 0x22246a08c8d0eba 0x38c4aa4013923a) (w 0x200c4c68d3b0296 0x4410f89bf0e6e 0xa740a1833f0026 0x239c0148685062a)) (q (w 0x2416f888905b2 0x239c58781488023 0x97c12d80888033 0x6424b8051131a) (w 0x28c15b4019836a 0xc340a58381070e 0x125c4c0801b931a 0x34ec4aa86a115ba))) (q (q (w 0x1d744df8a051006 0x239c34282a7043e 0xb7c44480110032 0xa4004890305b2) (w 0x263405880068043 0x2c3c25084971302 0x8e3ae8a03140a 0x64064802113d2)) (q (w 0x239c44482750022 0x240c01482d905be 0x52c02240118012 0x2c3c009848501d6) (w 0x240c16681b911ce 0x6f4150829d062a 0x33e44c040138286 0x2ac02d806912aa))))) (q (q (q (q (w 0x6f4481898d0e6e 0x11c0ad80428033 0x33c04b40218966 0x640a580211112) (w 0xc54481868511ce 0x50c15682a1053a 0xa400480110026 0x37431c8006806b)) (q (w 0x50c0de82730aa6 0x1d201bc41b055a 0x20f42b2823f07ce 0x10540034043837a) (w 0x2ac07580370086 0x6f418a898d0202 0x240c14e891d04fa 0x50c20d8013055a))) (q (q (w 0x137c0538980806f 0x158c02c89550ed6 0x12cc3d781f504a6 0x24f4430802900ae) (w 0x106c0de89030d0a 0x43403c8c0c8087 0x24f4430802912aa 0x11644489810196)) (q (w 0x9544c080e701c6 0x278c15880fd01fe 0x1a8440088031406 0x52c0218889019e) (w 0xd420d803704b6 0x50c48e827d0026 0x240c3428315053a 0x4e00880290012)))) (q (q (q (w 0x1a844aa84970035 0x260450288031a76 0x87c183875d137e 0x239c48e81bb1112) (w 0x106c0a482a70686 0xa400489030d0a 0x284a00dc0130022 0x2f8a011c2750046)) (q (w 0x49c4c08a2b083e 0x1ecc3898aa308d6 0x15543508801101a 0x148c1a181990aa2) (w 0x1fc4154035892e 0xd401bc2b70686 0x8c4738685020a 0x26340a580368047))) (q (q (w 0x6c3b788890046 0x2448180110026 0x260ac802d0052 0x461618c310581) (w 0x1fe2009c49914c9 0x130c5db401b80aa 0xa7c05b877e8047 0x2401e802304b6)) (q (w 0xc47840238ce2 0x14c4049854a805b 0xd638c87c3009e 0xde128816305d5) (w 0x10e03183ff07ad 0x784127809101e9 0xdc0b1815103b2 0x10c08982eb05ca))))))) (q (q (q (q (q (q (w 0x1d6c37c8aeb01aa 0x190c21184250de2 0x1f343eb87d50fa2 0x13bc2b689d5178e) (w 0x1abc326404386ba 0x682023c4230306 0x2784665858b049a 0xd743d887ad0e8e)) (q (w 0x1a024c56d188a 0x6dc075404f8b6e 0x3c07b40518006 0x14e32d880f0bb2) (w 0x13bc17c864b0025 0xa0c043401383ce 0x96c5108bbd01fa 0x252c50189650442))) (q (q (w 0x123c3ae85db1292 0x31fc04284850936 0xbd40f38b0f04ea 0xf446a802d0006) (w 0xae202cc13d0d02 0x4f44e4877d031e 0x2bc10e822c80b7 0x15c4078005001e)) (q (w 0xab40a182a1067a 0xb7c001805b000b 0x1ab40e6823c801f 0x94401b805f0c86) (w 0xe0c0fd82cb0226 0x304007825b026a 0x1d6c14d80b901a6 0x1bc43d98a05128e)))) (q (q (q (w 0x15b42c687cd0fae 0x49409781e70d02 0x128c58788f711da 0x45403580590026) (w 0x23ac0148009009e 0xde001800705ea 0x15fc12d8c870cd9 0x115422783c900a2)) (q (w 0x3a028c0e101de 0x6dc3be805100a6 0x18e420c809d0102 0x259436688f50506) (w 0x19c411080370bb6 0x4f400182df11ee 0x16400984a3161e 0x240278007022a))) (q (q (w 0x7243eb40138052 0x188c0898ccb040a 0x5f406180d500f2 0x1e3402185e70bbe) (w 0xd7405380470fb6 0x128c340856d09de 0x1444d7403784fa 0x74413986cb0286)) (q (w 0xfe44a6805b001e 0x13c01e825b095e 0x10e09e82210ce2 0x3ac05084550639) (w 0x4f40a1833d00ae 0x1bd2023c6710006 0x22c09d8acf051a 0x1df41a1805b0832))))) (q (q (q (q (w 0x1d41be80471392 0x884027800901de 0xc0024047827a 0x41c2ed8cd4800b) (w 0xdf400b802f0406 0xadc31c824706ae 0x1df420c808b051a 0x3c32e80051392)) (q (w 0x23741c182cb008e 0xdc46d82210086 0x23441058003119a 0x128c00982df1062) (w 0x24003811500b2 0x1afc014804f0ada 0x26e40164005827a 0x2c3c631400f92aa))) (q (q (w 0x3e00784a30006 0x3c009c6ef11cd 0x13c0048029000a 0x582007c305000b) (w 0xfe414f830907be 0x2412d84af039e 0x334c00d401785b6 0x8a410181dd045a)) (q (w 0x128c2b68a0506ee 0x87404180728037 0x154018822d07ce 0xd5c66984610ff2) (w 0x1f34554858b03ba 0xdc515856d0036 0x1bbc430893d1206 0x6e07888330052)))) (q (q (q (w 0xf5403e82071971 0x15b450281fb06ee 0x2bfc016c5df0706 0x160400b898d0036) (w 0x9f43b98a2b01e2 0x24f4481891d006e 0x26f425186ef10c2 0xf400482cd05de)) (q (w 0x3c00282db009e 0x1600186810052 0x21bc58784a30579 0x1a82007c00702ca) (w 0x3c25380c903f2 0x8cc07a400f8d02 0x39c0b58a3d00be 0x13bc0d080cb06c6))) (q (q (w 0x20043788a1f033a 0x200c4f1880d0e8e 0x5b402f80d0802f 0x16ec35b88bb01b2) (w 0x259436689af09be 0x200437888d11062 0x19c413e880d0e8e 0xafc21780228037)) (q (w 0x235406d801b0d96 0x884404819d0b6e 0x23344b8801711b6 0x7840f488011406) (w 0x200c52d858b1552 0x21b43408d3d0ada 0x3c41888d105ae 0xa40048005022a)))))) (q (q (q (q (q (w 0x45400781ff027a 0x8e0148009000a 0x4b41b3807d0069 0x34fc0658a2d01ce) (w 0xbe0ce84ef188a 0x7400d81e10215 0x236c11085b711aa 0x4f42b68971005e)) (q (w 0x2004501819d11a2 0x200c4f1880d0e26 0x1a0469e880b0f92 0x8c0ff85e70bb6) (w 0x3c43682d7119a 0x240028029022a 0x49c11080948037 0xb0414f80fd135e))) (q (q (w 0xa0c0c682170022 0x45c18183430c22 0x6c12c829905a6 0x20044068a050e26) (w 0xb5c09e86811a7a 0x454007886d033a 0x1c0148009000a 0x247410a82d0801f)) (q (w 0x34f440689471a82 0x4c34086ef1112 0x140048029001e 0x4aa008c305001f) (w 0x167406c83930556 0x1a3c2b680ad0b3e 0x4e50286f104fa 0x6e13e831908ed)))) (q (q (q (w 0x6a011cae5056d 0x78400b403193fa 0xbc22380610452 0x1c4c27780cb0342) (w 0x200c4f1880d0e8e 0x280c4b8880b0f92 0x1a0425386a11002 0x100c0a18022802f)) (q (w 0x27f4308801b011a 0x280c0ce86b70026 0x2e4248898c8027 0xc200dc45b17aa) (w 0x49c09680ff0096 0x130c21684610172 0x36c00984df0036 0x7a41ab85b712aa))) (q (q (w 0x15b4114858b03c2 0x1bbc49e8861033a 0x1c4c4008a031012 0x200c52d880d0e8e) (w 0x1a04350880b0f92 0x42c009401b894e 0x1d1c38988010756 0x1a8440587c9101a)) (q (w 0x15b400e84a70d02 0x20343a3819d12da 0x179c25386810d42 0x4e2b6801d0bbe) (w 0x1fe407f81c10c09 0x2e407280f3024e 0x8e430835708c2 0x1e445d80bb02d1))))) (q (q (q (q (w 0x8c51d81e1049a 0x10b400984df09c6 0x2554016801d131a 0x6c2f385df0b6e) (w 0x296c00b8a2b0ee6 0x203440187130e8e 0x15b413e86a11002 0x1bbc49e8861033a)) (q (w 0xb343408cab094e 0x8c408c84c28027 0x1243b981c50ff2 0xa643cc85b712aa) (w 0x5e16c86ef04b2 0x240c00982ef1239 0xb3465586ef002e 0x3c0028009000e))) (q (q (w 0x160c580290022 0x14130400f8292 0xd7402789548023 0x239c06b81bf14b2) (w 0xa400780111302 0x2b1404d40138012 0x34244df8803000e 0xc48182a7123a)) (q (w 0x4447380050012 0x6e2db89a8802f 0x10641ec880508b5 0xa3413880c50c72) (w 0x50c1a1882f027e 0x8e16f822d00ae 0x8c10180250309 0x2e406080010e62)))) (q (q (q (w 0x280c502894713d2 0x1c5628801101a 0x24f4430801b12aa 0xc4818275037e) (w 0x22240f181eb03ba 0xcc4d4400191ce 0x2444480170002 0x4c008800f0052)) (q (w 0x34f40044001800a 0x400888e7037e 0x251c153821e8027 0x140008013101a) (w 0x106c008800f11ce 0x600486ef000a 0x133c0ab40058dda 0x280c378880705ce))) (q (q (w 0x179c18a86ab1ab6 0x2143b7891d0eba 0x24f416f82d11426 0x5041e98005003e) (w 0x4014856d0006 0x260038033000e 0x24742db8c8d12a9 0x1400f80ab05a2)) (q (w 0x1bac00480070052 0x1bac00040098002 0x23940a788e6801f 0x2600780090002) (w 0x1b0419080210031 0x23c3b783150646 0xc16f801f1206 0x140048029000e))))))))) (q (q (q (q (q (w 0x26a008c0010dd6 0x26fc4018d3b003e 0xa4000867f042a 0x2400280070156) (w 0x2600086eb0022 0x24472801f0ba9 0x90a004c001000a 0x4c415140118d56)) (q (w 0x176c0ee8c511692 0x9bc1ae89d51476 0x1c2009c26b04d2 0x1f343ea8a030f22) (w 0x194c3288190802f 0x5c4ea80130bb6 0x256c29c80fb0116 0x158c07683fd082a))) (q (q (w 0x12cc013856906de 0x9f417e82db0376 0xbbc48e80031206 0x7c4aa835d093a) (w 0x4e006837b007a 0x4c4c6842101f1 0xc481827d0ada 0x255424e82ef123a)) (q (w 0xcc00f800d06f6 0x2474355867f0052 0x2ac000801f05de 0x339a009c0050012) (w 0x3c40a680f11066 0x4c51587730972 0x2405581bb05b6 0x16dc0224013800a)))) (q (q (q (w 0x200405f84670846 0x7c33f827d15ba 0x10e400086ab024a 0x5e014856d0942) (w 0x22ec30883750099 0x177c0f0824b0c72 0x162c51d85db0bce 0x15b400086ab0cfe)) (q (w 0x192c62640198052 0x1f5437886f900ee 0x6e00080290f9a 0x177c29188d702f9) (w 0xc5400d858b0032 0x20c0de841502e6 0xa41ae856d011a 0x2a414080388033))) (q (q (w 0xe0c06f844504ba 0xec38a898d02e6 0x16dc4aa801d0032 0x15b400b8903050a) (w 0x24f4430867f0052 0x7c177891d0d56 0xb3400980cb0942 0x14000800905b2)) (q (w 0x3fc62c40178066 0x286c68282e7099e 0x200450186f10022 0x9f418d86a10202) (w 0x256a008c6ab0cfe 0x1fe405a820f0222 0x8c429981bd16a6 0x12ac34e81f30076))))) (q (q (q (q (w 0x71414282d9003e 0x10431c40198436 0x6e00083cb01d2 0x115403a8d19007d) (w 0x6c16285650a0e 0xca41938415014a 0x7c00083430e2a 0x71400282d9059a)) (q (w 0x1844690401b8012 0x205c1ab86391476 0x156c2af83a31842 0x2a9c116823103ba) (w 0x298c02e80fd023e 0x6ac41581bd0426 0x644c683830036 0x4448181c50436))) (q (q (w 0xa42b6803d003a 0x2474092893d10c2 0x2c16c82ef059a 0x1dcc2db89550026) (w 0x400480171456 0x1c0198005003e 0x26a004c0010dd6 0x87c4df88031a76)) (q (w 0x433f82a70292 0x7c004841b11ce 0x2ca005c01f1112 0x3843fc806d0c6e) (w 0xac037837d08b6 0x1054045826b04d2 0xd0c2b4837b032e 0x340a480b50ac6)))) (q (q (q (w 0x12e40dd82df0006 0x1c00f80090016 0x254a005c0010dd6 0x984481400d802a) (w 0x4e13088e68023 0x16dc006849d1349 0xc00380d70022 0x19fc00486eb0026)) (q (w 0x56447340038002 0x2420d80028023 0x4454f800c8007 0x13c00180ab0052) (w 0xe004841b001e 0x2c001801f12fd 0x4001800b122a 0x400481488003))) (q (w 0x385b3000a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h60 h64 h84 h88 h94 h96 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z915,Z2024,Z2794⟩,⟨⟨(R u71 Z320 71),Z3953,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1253 57),Z2221,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z497,(R Z4046 u56 56),Z497,Z497⟩,(R u96 (R u94 Z1537 94) 96),Z2359,Z3327⟩,⟨⟨(R u7 Z716 7),Z4138,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1765,Z2537,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u116 (R u84 Z1000 84) 116),(R u57 Z2067 57),Z2843⟩,⟨⟨(R Z386 u88 88),Z3973,(R Z386 u88 88),(R Z386 u88 88)⟩,(R u94 Z1331 94),(R u60 Z2239 60),(R u60 (R (R (R Z3076 u28 28) u52 52) u58 58) 60)⟩,⟨⟨Z544,Z4079,Z544,Z544⟩,(R u96 Z1581 96),Z2381,Z3384⟩,⟨⟨(R Z783 u32 32),Z4157,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u116 Z1856 116),(R Z2618 u52 52),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3915,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1070 u69 69),(R Z2138 u58 58),(R u57 Z2923 57)⟩,⟨⟨Z446,Z4010,Z446,Z446⟩,Z1388,(R Z2273 u124 124),(R u64 Z3160 64)⟩,⟨⟨Z592,Z4101,Z592,Z592⟩,(R u96 (R u94 Z1644 94) 96),Z2427,Z3449⟩,⟨Z811,(R u101 Z1892 101),(R u37 Z2710 37),Z3746⟩⟩,⟨⟨⟨Z264,Z3935,Z264,Z264⟩,(R u7 Z1146 7),Z2168,(R u121 Z2939 121)⟩,⟨⟨Z470,Z4028,Z470,Z470⟩,Z1447,Z2330,(R Z3258 u128 128)⟩,⟨⟨Z652,Z4119,Z652,Z652⟩,Z1728,(R Z2482 u128 128),Z3566⟩,⟨Z871,(R u101 Z1937 101),Z2762,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z938 u20 20),Z2051,Z2801⟩,⟨⟨(R u71 Z330 71),Z3958,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1271 121),Z2225,(R u57 Z3011 57)⟩,⟨⟨Z512,Z4052,Z512,Z512⟩,(R u96 (R u94 Z1541 94) 96),Z2367,Z3334⟩,⟨⟨(R u71 Z736 71),Z4142,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1813,Z2560,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u116 (R u84 Z1012 84) 116),(R u57 Z2080 57),Z2855⟩,⟨⟨Z410,Z3978,Z410,Z410⟩,Z1355,(R u60 Z2243 60),(R u57 Z3112 57)⟩,⟨⟨(R Z570 u28 28),Z4086,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u96 Z1585 96),Z2386,Z3390⟩,⟨⟨Z791,(R Z4163 u56 56),Z791,Z791⟩,(R u116 Z1863 116),(R u116 (R u84 Z2677 84) 116),Z3708⟩⟩,⟨⟨⟨Z156,Z3921,Z156,Z156⟩,Z1082,Z2144,(R u57 Z2927 57)⟩,⟨⟨Z452,Z4015,Z452,Z452⟩,Z1392,(R u37 Z2281 37),(R u94 Z3202 94)⟩,⟨⟨Z596,Z4105,Z596,Z596⟩,(R u37 (R u1 Z1672 1) 37),Z2435,Z3469⟩,⟨Z833,(R u101 Z1899 101),(R u101 Z2729 101),Z3762⟩⟩,⟨⟨⟨Z288,Z3939,Z288,Z288⟩,(R u71 Z1169 71),Z2191,(R u121 Z2943 121)⟩,⟨⟨Z478,Z4033,Z478,Z478⟩,(R Z1471 u30 30),Z2339,(R Z3262 u128 128)⟩,⟨⟨(R Z673 u30 30),Z4123,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1734,(R Z2487 u128 128),Z3572⟩,⟨Z883,(R u101 Z1941 101),Z2773,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z947 84),Z2055,Z2806⟩,⟨⟨(R u7 Z340 7),Z3963,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1282,Z2230,(R u57 Z3015 57)⟩,⟨⟨Z525,Z4056,Z525,Z525⟩,(R u94 Z1546 94),Z2371,Z3338⟩,⟨⟨(R u71 Z745 71),Z4147,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1820,(R (R Z2567 u52 52) u58 58),Z3658⟩⟩,⟨⟨⟨Z87,Z3903,Z87,Z87⟩,Z1025,(R u121 Z2100 121),(R u116 Z2886 116)⟩,⟨⟨(R u65 Z424 65),Z4001,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1364 u28 28),Z2254,(R u121 Z3132 121)⟩,⟨⟨Z574,Z4090,Z574,Z574⟩,Z1590,Z2408,Z3424⟩,⟨Z797,(R u37 Z1879 37),(R u116 Z2685 116),Z3715⟩⟩,⟨⟨⟨Z178,Z3925,Z178,Z178⟩,(R Z1101 u30 30),Z2154,(R u121 Z2931 121)⟩,⟨⟨Z456,Z4020,Z456,Z456⟩,Z1423,Z2299,(R u64 Z3219 64)⟩,⟨⟨Z602,Z4109,Z602,Z602⟩,(R u101 (R u65 Z1698 65) 101),Z2465,Z3488⟩,⟨(R u65 Z847 65),(R u37 Z1910 37),(R u101 Z2738 101),Z3778⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3944,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1177 u88 88),Z2196,(R u121 Z2978 121)⟩,⟨⟨Z482,Z4038,Z482,Z482⟩,(R u96 (R u94 Z1528 94) 96),Z2344,Z3317⟩,⟨⟨(R Z678 u30 30),Z4129,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1752,(R u57 Z2497 57),Z3579⟩,⟨(R u84 Z892 84),(R u37 (R u7 Z1973 7) 37),Z2781,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,Z958,Z2059,Z2834⟩,⟨⟨(R u71 Z364 71),Z3969,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1312 u28 28) u58 58),Z2234,(R u121 Z3039 121)⟩,⟨⟨Z535,Z4060,Z535,Z535⟩,Z1565,Z2377,Z3352⟩,⟨⟨Z758,Z4152,Z758,Z758⟩,(R Z1842 u52 52),Z2594,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1046 u5 5),Z2117,(R (R Z2909 u88 88) u128 128)⟩,⟨⟨Z440,Z4006,Z440,Z440⟩,Z1378,Z2262,(R u121 Z3142 121)⟩,⟨⟨Z583,(R Z4095 u56 56),Z583,Z583⟩,Z1605,Z2415,Z3433⟩,⟨Z802,(R u37 (R Z1888 u5 5) 37),(R (R u116 Z2694 116) u124 124),Z3721⟩⟩,⟨⟨⟨Z185,Z3929,Z185,Z185⟩,(R u94 Z1122 94),Z2164,(R u121 Z2935 121)⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,(R u96 (R u84 Z1431 84) 96),(R u101 Z2313 101),Z3253⟩,⟨⟨Z629,Z4114,Z629,Z629⟩,Z1723,Z2472,Z3519⟩,⟨(R u65 Z854 65),(R u101 Z1932 101),Z2748,Z3784⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3949,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1244 57),Z2217,(R u121 Z2982 121)⟩,⟨⟨Z490,Z4042,Z490,Z490⟩,(R u94 Z1532 94),Z2349,Z3321⟩,⟨⟨Z696,Z4133,Z696,Z696⟩,Z1757,(R u121 Z2523 121),Z3594⟩,⟨(R u84 Z903 84),(R u101 (R u71 Z1999 71) 101),Z2790,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,Z2029,Z2795⟩,⟨⟨(R u71 Z321 71),Z3954,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1254 57),Z2222,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z499,Z4048,Z499,Z499⟩,(R u96 (R u94 Z1538 94) 96),Z2361,Z3328⟩,⟨⟨(R u7 Z719 7),Z4139,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1773,Z2541,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u116 (R u84 Z1005 84) 116),(R u57 Z2070 57),Z2847⟩,⟨⟨(R u1 Z389 1),Z3974,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1338,(R u60 Z2240 60),Z3105⟩,⟨⟨Z545,Z4080,Z545,Z545⟩,(R u96 Z1582 96),Z2382,Z3385⟩,⟨⟨Z785,(R Z4158 u56 56),Z785,Z785⟩,(R u116 Z1858 116),(R Z2619 u52 52),Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3916,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1073 u69 69),(R Z2140 u58 58),(R u57 Z2924 57)⟩,⟨⟨Z447,Z4011,Z447,Z447⟩,Z1389,(R Z2274 u124 124),Z3166⟩,⟨⟨Z593,Z4102,Z593,Z593⟩,(R (R u96 (R Z1657 u88 88) 96) u128 128),Z2430,Z3454⟩,⟨(R u1 Z814 1),(R u101 Z1895 101),(R u37 Z2712 37),Z3752⟩⟩,⟨⟨⟨Z267,Z3936,Z267,Z267⟩,(R u7 Z1148 7),Z2169,(R u121 Z2940 121)⟩,⟨⟨Z473,Z4029,Z473,Z473⟩,(R Z1468 u30 30),Z2333,(R Z3259 u128 128)⟩,⟨⟨Z657,Z4120,Z657,Z657⟩,Z1729,(R Z2484 u128 128),Z3568⟩,⟨Z873,(R u101 Z1938 101),Z2770,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z940 u20 20),Z2052,Z2802⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3959,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1274 121),(R u60 Z2226 60),(R u57 Z3012 57)⟩,⟨⟨Z515,Z4053,Z515,Z515⟩,(R u96 (R u94 Z1542 94) 96),Z2368,Z3335⟩,⟨⟨(R u71 Z739 71),(R Z4143 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1814,(R (R Z2562 u52 52) u58 58),Z3652⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3898,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u116 (R u84 Z1016 84) 116),Z2086,Z2856⟩,⟨⟨(R u65 Z415 65),Z3979,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1358,Z2250,(R u57 Z3118 57)⟩,⟨⟨(R Z571 u28 28),Z4087,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u96 Z1586 96),Z2388,Z3401⟩,⟨⟨(R u96 Z794 96),(R Z4164 u56 56),(R u96 Z794 96),(R u96 Z794 96)⟩,Z1866,(R u116 Z2679 116),Z3710⟩⟩,⟨⟨⟨Z159,Z3922,Z159,Z159⟩,Z1083,Z2147,(R u57 Z2928 57)⟩,⟨⟨Z453,Z4016,Z453,Z453⟩,Z1393,(R u37 Z2285 37),(R u94 Z3204 94)⟩,⟨⟨Z597,Z4106,Z597,Z597⟩,(R u37 (R u1 Z1677 1) 37),Z2457,Z3477⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),(R u101 Z2732 101),Z3763⟩⟩,⟨⟨⟨Z289,Z3941,Z289,Z289⟩,(R u71 Z1172 71),Z2193,(R u121 Z2944 121)⟩,⟨⟨Z479,Z4034,Z479,Z479⟩,(R Z1472 u30 30),Z2340,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R Z675 u30 30),(R Z4124 u56 56),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1737,Z2488,Z3574⟩,⟨Z884,Z1957,(R Z2776 u56 56),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z948 84),Z2056,Z2819⟩,⟨⟨(R u7 Z341 7),Z3964,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1288,(R u60 Z2231 60),(R u121 Z3036 121)⟩,⟨⟨Z526,Z4057,Z526,Z526⟩,(R u94 Z1551 94),Z2372,Z3339⟩,⟨⟨(R u71 Z748 71),Z4148,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1822,(R u116 Z2580 116),Z3661⟩⟩,⟨⟨⟨Z88,Z3904,Z88,Z88⟩,Z1027,(R u121 Z2102 121),Z2888⟩,⟨⟨(R u65 Z427 65),Z4003,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1365 u28 28),Z2256,(R u121 Z3136 121)⟩,⟨⟨Z576,Z4091,Z576,Z576⟩,Z1595,Z2409,Z3428⟩,⟨Z799,(R u37 Z1880 37),(R u116 (R u84 Z2686 84) 116),Z3716⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3926,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1102 u30 30),Z2155,(R u121 Z2932 121)⟩,⟨⟨Z457,Z4021,Z457,Z457⟩,(R u96 (R u84 Z1425 84) 96),(R u101 Z2304 101),Z3237⟩,⟨⟨Z605,(R Z4110 u56 56),Z605,Z605⟩,(R u101 (R u65 Z1703 65) 101),Z2466,Z3500⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),(R u101 Z2740 101),Z3780⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3946,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1235,Z2203,(R u121 Z2979 121)⟩,⟨⟨Z486,Z4039,Z486,Z486⟩,(R u96 (R u94 Z1529 94) 96),Z2346,Z3318⟩,⟨⟨(R u94 Z690 94),Z4130,(R u94 Z690 94),(R u94 Z690 94)⟩,Z1753,(R u57 Z2499 57),Z3589⟩,⟨(R u84 Z894 84),(R u37 (R u7 Z1974 7) 37),Z2783,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,Z961,Z2060,Z2836⟩,⟨⟨(R u71 Z365 71),Z3970,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1313 u30 30) u58 58),(R u60 Z2235 60),(R u121 Z3040 121)⟩,⟨⟨Z538,(R Z4061 u56 56),Z538,Z538⟩,Z1566,Z2378,Z3353⟩,⟨⟨Z759,Z4153,Z759,Z759⟩,(R Z1843 u52 52),Z2610,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1050,Z2122,(R u57 Z2920 57)⟩,⟨⟨Z441,Z4007,Z441,Z441⟩,Z1379,Z2264,(R u121 Z3143 121)⟩,⟨⟨Z585,(R Z4096 u56 56),Z585,Z585⟩,(R u96 (R u94 Z1633 94) 96),Z2418,Z3437⟩,⟨(R u96 Z803 96),(R u101 Z1889 101),Z2700,Z3722⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3930,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1125 u88 88),Z2165,(R u121 Z2936 121)⟩,⟨⟨Z462,Z4025,Z462,Z462⟩,(R u96 Z1432 96),(R u101 Z2316 101),Z3255⟩,⟨⟨(R Z646 u69 69),Z4115,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1724,Z2474,Z3534⟩,⟨Z859,(R u101 Z1933 101),Z2753,Z3786⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3950,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1245 57),Z2218,(R Z2998 u124 124)⟩,⟨⟨Z491,Z4043,Z491,Z491⟩,(R u94 Z1533 94),Z2351,Z3322⟩,⟨⟨(R u94 Z697 94),Z4134,(R u94 Z697 94),(R u94 Z697 94)⟩,Z1758,(R u121 Z2525 121),Z3596⟩,⟨(R u84 Z904 84),(R u101 (R u71 Z2000 71) 101),Z2791,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R Z2035 u56 56),Z2796⟩,⟨⟨(R u71 Z327 71),Z3955,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1265 121),Z2223,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z503,Z4049,Z503,Z503⟩,(R u96 (R u94 Z1539 94) 96),Z2365,Z3331⟩,⟨⟨(R u7 Z722 7),Z4140,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1787,Z2548,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u116 (R u84 Z1006 84) 116),(R u57 Z2074 57),Z2850⟩,⟨⟨(R u1 Z392 1),Z3975,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1341,Z2241,(R u57 Z3110 57)⟩,⟨⟨Z546,Z4083,Z546,Z546⟩,(R u96 Z1583 96),Z2383,Z3386⟩,⟨⟨Z788,Z4160,Z788,Z788⟩,(R u116 Z1860 116),Z2646,Z3706⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,(R Z1075 u69 69),(R Z2141 u58 58),(R u57 Z2925 57)⟩,⟨⟨Z450,Z4012,Z450,Z450⟩,Z1390,Z2276,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z594,Z4103,Z594,Z594⟩,Z1659,Z2432,Z3456⟩,⟨(R u1 Z821 1),(R u101 Z1896 101),(R u37 Z2714 37),Z3754⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3937,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1149 7),Z2170,(R u121 Z2941 121)⟩,⟨⟨Z476,(R Z4030 u56 56),Z476,Z476⟩,(R Z1469 u30 30),Z2335,(R Z3260 u128 128)⟩,⟨⟨Z659,Z4121,Z659,Z659⟩,Z1731,(R Z2485 u128 128),Z3569⟩,⟨Z881,(R u101 Z1939 101),Z2771,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z944 84),Z2053,Z2804⟩,⟨⟨Z334,Z3961,Z334,Z334⟩,(R u121 Z1276 121),Z2227,(R u57 Z3013 57)⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,(R u94 Z1544 94),Z2369,Z3336⟩,⟨⟨(R u71 Z740 71),Z4145,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1817,(R (R Z2563 u52 52) u58 58),Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u84 Z1017 84) u88 88),(R u121 Z2093 121),Z2857⟩,⟨⟨(R u65 Z421 65),Z3999,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1362 u28 28),Z2251,(R u57 Z3123 57)⟩,⟨⟨(R Z572 u28 28),Z4088,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u96 Z1588 96),Z2392,Z3410⟩,⟨⟨Z795,Z4167,Z795,Z795⟩,(R u37 Z1873 37),(R u116 (R u84 Z2680 84) 116),Z3712⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3923,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1095,Z2148,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z454,Z4017,Z454,Z454⟩,(R u96 Z1421 96),(R u37 Z2290 37),(R Z3205 u128 128)⟩,⟨⟨Z598,Z4107,Z598,Z598⟩,(R u37 (R u1 Z1678 1) 37),Z2462,Z3479⟩,⟨(R u65 Z843 65),(R u101 (R Z1904 u69 69) 101),(R u101 Z2734 101),Z3775⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3942,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u71 Z1174 71),Z2194,(R u121 Z2945 121)⟩,⟨⟨Z480,Z4036,Z480,Z480⟩,(R u94 Z1475 94),Z2341,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R Z676 u30 30),(R Z4125 u56 56),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1749,(R u57 Z2490 57),Z3575⟩,⟨(R Z887 u20 20),(R u37 (R u7 Z1962 7) 37),(R Z2777 u56 56),Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z950 84),Z2057,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z343 7),Z3967,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2232,(R u121 Z3037 121)⟩,⟨⟨Z529,Z4058,Z529,Z529⟩,Z1553,Z2374,Z3341⟩,⟨⟨(R u71 Z749 71),(R Z4149 u56 56),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1831,(R u116 Z2583 116),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1028,(R u121 Z2106 121),(R u116 Z2891 116)⟩,⟨⟨(R u65 Z428 65),Z4004,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1366 u28 28),Z2258,(R u121 Z3137 121)⟩,⟨⟨Z577,Z4092,Z577,Z577⟩,Z1597,Z2411,Z3430⟩,⟨(R u96 Z800 96),(R u37 Z1883 37),(R u116 (R u84 Z2689 84) 116),Z3718⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3927,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u94 Z1111 94),Z2156,(R u121 Z2933 121)⟩,⟨⟨Z458,Z4022,Z458,Z458⟩,(R u96 Z1426 96),(R u101 Z2307 101),Z3251⟩,⟨⟨Z609,Z4112,Z609,Z609⟩,(R u101 (R u65 Z1704 65) 101),Z2468,Z3501⟩,⟨(R u65 Z851 65),(R u37 Z1913 37),(R u101 Z2742 101),Z3782⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3947,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1239 57),Z2207,(R u121 Z2980 121)⟩,⟨⟨Z487,Z4040,Z487,Z487⟩,(R u96 (R u94 Z1530 94) 96),Z2347,Z3319⟩,⟨⟨(R u94 Z694 94),Z4131,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1755,(R u57 Z2503 57),Z3591⟩,⟨(R u84 Z901 84),(R u101 (R u71 Z1988 71) 101),Z2784,Z3830⟩⟩⟩,⟨⟨⟨⟨Z61,Z3879,Z61,Z61⟩,Z969,Z2061,Z2837⟩,⟨⟨(R u71 Z367 71),Z3971,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u60 Z2237 60),(R u121 Z3041 121)⟩,⟨⟨Z540,Z4063,Z540,Z540⟩,(R Z1577 u32 32),Z2379,Z3373⟩,⟨⟨Z771,(R Z4154 u56 56),Z771,Z771⟩,(R Z1844 u52 52),(R Z2615 u52 52),Z3674⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3913,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1053,Z2126,(R u57 Z2921 57)⟩,⟨⟨Z443,Z4008,Z443,Z443⟩,Z1384,Z2267,(R u121 Z3144 121)⟩,⟨⟨Z588,Z4099,Z588,Z588⟩,(R u96 (R u94 Z1635 94) 96),Z2420,Z3439⟩,⟨(R u96 Z804 96),(R u101 Z1890 101),(R u37 Z2703 37),Z3724⟩⟩,⟨⟨⟨Z189,(R Z3931 u56 56),Z189,Z189⟩,Z1129,Z2166,(R u121 Z2937 121)⟩,⟨⟨Z467,Z4026,Z467,Z467⟩,(R u84 Z1434 84),Z2325,Z3256⟩,⟨⟨(R Z649 u69 69),Z4116,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1726,Z2476,Z3563⟩,⟨Z864,(R u101 Z1935 101),Z2758,Z3787⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3951,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1248 57),Z2219,Z2999⟩,⟨⟨Z493,Z4044,Z493,Z493⟩,(R u94 Z1535 94),Z2356,Z3324⟩,⟨⟨(R u94 Z698 94),Z4135,(R u94 Z698 94),(R u94 Z698 94)⟩,Z1761,(R u121 Z2529 121),Z3610⟩,⟨(R u84 Z905 84),Z2011,Z2792,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,Z2048,Z2799⟩,⟨⟨(R u71 Z328 71),(R Z3956 u56 56),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1270 121),Z2224,(R u57 Z3010 57)⟩,⟨⟨Z509,Z4051,Z509,Z509⟩,(R u96 (R u94 Z1540 94) 96),Z2366,Z3333⟩,⟨⟨(R u7 Z723 7),Z4141,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1799,Z2551,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 (R u84 Z1011 84) 116),(R u57 Z2076 57),Z2853⟩,⟨⟨(R u1 Z398 1),(R Z3976 u56 56),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1353,(R u60 Z2242 60),(R u57 Z3111 57)⟩,⟨⟨(R Z569 u28 28),Z4085,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u96 Z1584 96),Z2385,Z3388⟩,⟨⟨(R u96 Z790 96),Z4161,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u116 Z1861 116),(R u116 Z2674 116),Z3707⟩⟩,⟨⟨⟨Z154,Z3920,Z154,Z154⟩,Z1076,(R Z2143 u58 58),(R u57 Z2926 57)⟩,⟨⟨Z451,(R Z4013 u56 56),Z451,Z451⟩,Z1391,(R u37 Z2278 37),(R u94 Z3193 94)⟩,⟨⟨Z595,Z4104,Z595,Z595⟩,(R u37 (R u1 Z1666 1) 37),Z2434,Z3458⟩,⟨(R u1 Z823 1),(R u101 Z1898 101),Z2722,Z3756⟩⟩,⟨⟨⟨Z287,Z3938,Z287,Z287⟩,(R u71 Z1167 71),Z2185,(R u121 Z2942 121)⟩,⟨⟨Z477,Z4032,Z477,Z477⟩,(R Z1470 u30 30),Z2336,(R Z3261 u128 128)⟩,⟨⟨Z661,Z4122,Z661,Z661⟩,Z1732,(R Z2486 u128 128),Z3570⟩,⟨Z882,(R u101 Z1940 101),Z2772,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z945 84),Z2054,Z2805⟩,⟨⟨(R u7 Z339 7),Z3962,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1277 121),(R u60 Z2229 60),(R u57 Z3014 57)⟩,⟨⟨Z523,Z4055,Z523,Z523⟩,(R u94 Z1545 94),Z2370,Z3337⟩,⟨⟨(R u71 Z742 71),Z4146,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1818,(R (R Z2565 u52 52) u58 58),Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u121 Z2096 121),Z2858⟩,⟨⟨(R u65 Z422 65),Z4000,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1363 u28 28),Z2253,(R u57 Z3124 57)⟩,⟨⟨Z573,Z4089,Z573,Z573⟩,(R u96 Z1589 96),Z2406,Z3412⟩,⟨(R u96 Z796 96),(R u37 Z1875 37),(R u116 (R u84 Z2683 84) 116),Z3713⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3924,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1100 u30 30),Z2150,(R u121 Z2930 121)⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,(R u84 Z1422 84),(R u37 Z2294 37),Z3211⟩,⟨⟨Z599,Z4108,Z599,Z599⟩,(R u101 (R u65 Z1692 65) 101),Z2463,Z3486⟩,⟨(R u65 Z845 65),Z1905,(R u101 Z2736 101),Z3776⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3943,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1175 71),Z2195,(R u121 Z2977 121)⟩,⟨⟨Z481,Z4037,Z481,Z481⟩,(R u96 (R u94 Z1527 94) 96),Z2342,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R Z677 u30 30),Z4128,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1750,(R u57 Z2493 57),Z3577⟩,⟨(R u84 Z891 84),(R u37 (R u7 Z1971 7) 37),Z2780,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,(R u84 Z952 84),Z2058,(R Z2830 u56 56)⟩,⟨⟨(R u7 Z344 7),Z3968,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u60 Z2233 60),(R u121 Z3038 121)⟩,⟨⟨Z532,Z4059,Z532,Z532⟩,Z1564,Z2375,Z3351⟩,⟨⟨(R u71 Z751 71),Z4151,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1839 u52 52),Z2592,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,Z2112,(R u116 Z2897 116)⟩,⟨⟨Z436,Z4005,Z436,Z436⟩,Z1367,Z2260,(R u121 Z3138 121)⟩,⟨⟨Z579,Z4094,Z579,Z579⟩,Z1598,Z2414,Z3432⟩,⟨(R u96 Z801 96),(R u37 Z1885 37),(R u116 (R u84 Z2692 84) 116),Z3719⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3928,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u94 Z1119 94),Z2161,(R u121 Z2934 121)⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,(R u84 Z1428 84),(R u101 Z2310 101),Z3252⟩,⟨⟨(R Z621 u5 5),Z4113,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1712,Z2470,Z3505⟩,⟨(R u65 Z853 65),Z1931,(R u101 Z2746 101),Z3783⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3948,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1242 57),Z2214,(R u121 Z2981 121)⟩,⟨⟨Z488,Z4041,Z488,Z488⟩,(R u94 Z1531 94),Z2348,Z3320⟩,⟨⟨(R u94 Z695 94),Z4132,(R u94 Z695 94),(R u94 Z695 94)⟩,Z1756,(R u121 Z2519 121),Z3593⟩,⟨(R u84 Z902 84),(R u101 (R u71 Z1997 71) 101),Z2788,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z999 84),Z2064,Z2841⟩,⟨⟨(R u71 Z369 71),Z3972,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1320 94),Z2238,(R Z3050 u124 124)⟩,⟨⟨Z541,Z4064,Z541,Z541⟩,(R u96 Z1580 96),Z2380,Z3382⟩,⟨⟨(R Z782 u32 32),Z4156,(R Z782 u32 32),(R Z782 u32 32)⟩,(R u116 Z1852 116),(R Z2616 u52 52),Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3914,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1062,Z2135,(R u57 Z2922 57)⟩,⟨⟨Z444,Z4009,Z444,Z444⟩,Z1386,(R Z2270 u124 124),Z3158⟩,⟨⟨Z590,Z4100,Z590,Z590⟩,(R u96 Z1638 96),Z2424,Z3445⟩,⟨Z806,(R u101 Z1891 101),(R u37 Z2708 37),Z3733⟩⟩,⟨⟨⟨Z261,(R Z3932 u56 56),Z261,Z261⟩,(R u7 Z1141 7),Z2167,(R u121 Z2938 121)⟩,⟨⟨Z469,Z4027,Z469,Z469⟩,(R u96 (R u84 Z1437 84) 96),Z2329,Z3257⟩,⟨⟨(R Z651 u69 69),Z4118,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1727,Z2479,Z3564⟩,⟨Z869,(R u101 Z1936 101),Z2760,Z3789⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3952,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1251 57),Z2220,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z496,Z4045,Z496,Z496⟩,(R u94 Z1536 94),Z2358,Z3326⟩,⟨⟨Z700,(R Z4136 u56 56),Z700,Z700⟩,Z1763,(R u121 Z2532 121),Z3613⟩,⟨(R u84 Z906 84),Z2022,Z2793,Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
