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
private def s2262228 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131951596797976) (lf 155653) (lf 155653)) (lf 10846928735012479320070) (lf 128107132035271) (lf 9445818464106941382832)) (node (node (lf 1433759) (lf 12214829110) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 5704933395) (lf 3227907)) (node (node (lf 118209782145171) (lf 15034081376) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558581) (lf 140202833862875) (lf 3391803)) (node (lf 12819112095) (lf 106115691372719) (lf 1908937) (lf 3187075))) (node (node (node (lf 1409392645) (lf 126454307012636) (lf 1409392645) (lf 1409392645)) (lf 15637815433) (lf 1794253) (lf 7986798679)) (node (node (lf 11879587985) (lf 12885450816) (lf 11879587985) (lf 11879587985)) (lf 11216124826914795126800) (lf 14430027926) (lf 3162383)) (node (node (lf 87971199107220) (lf 17046683732) (lf 87971199107220) (lf 87971199107220)) (lf 35738222026805) (lf 6510223393) (lf 3162443)) (node (lf 35736342732817) (lf 1581121) (lf 68726792478765) (lf 10201653272))) (node (node (node (lf 581639) (lf 131952938975276) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 15906611405) (lf 14020088513050138345532)) (node (node (lf 29139004465171) (lf 1695939) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 14967087323) (lf 3277083)) (node (node (lf 981886983952621714) (lf 131956831289446) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570810925) (lf 59930162274341) (lf 3277149)) (node (lf 106113677893777) (lf 141300197728433) (lf 69826572574827) (lf 688135))) (node (node (node (lf 7379382255801213173892) (lf 16107044916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707655931444491223180) (lf 62128917192777) (lf 140754602934462)) (node (node (lf 85772108734596) (lf 17047249022) (lf 85772108734596) (lf 85772108734596)) (lf 11363464594523139899412) (lf 68725718556701) (lf 3440941)) (node (lf 8117414157133615939724) (lf 35738356211759) (lf 127558852591782) (lf 3309933)) (node (lf 93469629776035) (lf 55530236715013) (lf 62129856913457) (lf 85772107743256)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469408796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503515811) (lf 936859236700815496) (lf 974931)) (node (node (lf 2214731789) (lf 13087752250) (lf 2214731789) (lf 2214731789)) (lf 12819226791) (lf 5704933397) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 16107044943) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1405158271937331224) (lf 140202833862815) (lf 3309887)) (node (lf 14966579355) (lf 140200686117023) (lf 7449960547) (lf 3416479))) (node (node (node (lf 4630814725) (lf 11543150636) (lf 4630814725) (lf 4630814725)) (lf 127554490237064) (lf 1794243) (lf 2097384)) (node (node (lf 1204243) (lf 13893107776) (lf 1204243) (lf 1204243)) (lf 16174686383) (lf 5839167513) (lf 3326223)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 33539064504365) (lf 1153045214564942032) (lf 3293515)) (node (lf 53330676293657) (lf 35738356228129) (lf 68727060930637) (lf 425991))) (node (node (node (lf 1630343) (lf 12482723892) (lf 1630343) (lf 1630343)) (lf 90671650296583557193433100) (lf 663631) (lf 69826438225983)) (node (node (lf 29138736029701) (lf 14362894422) (lf 29138736029701) (lf 29138736029701)) (lf 3959873587) (lf 1810525) (lf 3522845)) (node (node (lf 85837127663781805736280084) (lf 139654083887216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187741) (lf 13134568224772871192612) (lf 3514795)) (node (lf 123705863905425) (lf 1153027620231151776) (lf 69826438324327) (lf 15033171975))) (node (node (node (lf 95117487743109) (lf 105565330604086) (lf 95117487743109) (lf 95117487743109)) (lf 1433647) (lf 101553901283135817486237712) (lf 17249067233)) (node (node (lf 47832447000599) (lf 117661166649416) (lf 47832447000599) (lf 47832447000599)) (lf 93694038668630720082395158) (lf 123709890977949) (lf 3375413)) (node (lf 2214846491) (lf 69823350956063) (lf 62129454243941) (lf 3408241)) (node (lf 55528894275619) (lf 109964384813188) (lf 13577312605488242360368) (lf 102264782405656)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 1044949476249731208) (lf 1007667)) (node (node (lf 5436088337) (lf 12482936890) (lf 5436088337) (lf 5436088337)) (lf 35737416622125) (lf 6241820693) (lf 3482023)) (node (node (lf 2214797333) (lf 17046683727) (lf 2214797333) (lf 2214797333)) (lf 94905178115550791936065562) (lf 9371954918371161129118) (lf 3440961)) (node (lf 1318945) (lf 140200551866543) (lf 16040960235) (lf 3539325))) (node (node (node (lf 10000375941) (lf 11543273516) (lf 10000375941) (lf 10000375941)) (lf 32438747504683) (lf 5167947789) (lf 8389615675)) (node (node (lf 1812127763) (lf 12885721152) (lf 1812127763) (lf 1812127763)) (lf 16174686381) (lf 6510256201) (lf 3227927)) (node (node (lf 10404368998033204142098) (lf 126458870415456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860061) (lf 1153045214564843680) (lf 3342673)) (node (lf 106113677910173) (lf 11806208975238779568160) (lf 68726792429613) (lf 12482723847))) (node (node (node (lf 110510650499205) (lf 13422362676) (lf 110510650499205) (lf 110510650499205)) (lf 97318390292645) (lf 1712335) (lf 14093884496544365527102)) (node (node (lf 46732801187861) (lf 1597540) (lf 46732801187861) (lf 46732801187861)) (lf 31339638579237) (lf 68725718605853) (lf 3178789)) (node (lf 103914654638235) (lf 105565801365660) (lf 108203214782563847118798918) (lf 3457381)) (node (lf 8265006124671624741008) (lf 581699) (lf 140203907735783) (lf 15435874311))) (node (node (node (lf 112711552966797) (lf 12214460470) (lf 112711552966797) (lf 112711552966797)) (lf 4228243499) (lf 123709085524113) (lf 17248952545)) (node (node (lf 84023517546408279781031942) (lf 131954818023496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 93696104730989123407757334) (lf 1826911) (lf 3506485)) (node (lf 2080595991) (lf 69823216672815) (lf 16175145191) (lf 3539313)) (node (lf 10773132750418740527108) (lf 98530627489893313900199942) (lf 141303419363537) (lf 109961363914776)))) (node (node (node (node (lf 1597603) (lf 10469670940) (lf 1597603) (lf 1597603)) (lf 15637733541) (lf 876611) (lf 13651140118577370775602)) (node (node (lf 14026940557) (lf 126456320278586) (lf 14026940557) (lf 14026940557)) (lf 62126769446957) (lf 122609976533143) (lf 3178761)) (node (node (lf 88520954929289) (lf 819284) (lf 88520954929289) (lf 88520954929289)) (lf 855787295844155546) (lf 6510338129) (lf 3211591)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 62129722712165) (lf 3441023))) (node (node (node (lf 7231862348606289805445) (lf 117659287601196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318601250) (lf 15906513101) (lf 8255266875)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 16174817457) (lf 6376104027) (lf 3424537)) (node (node (lf 102815008792731) (lf 15435874404) (lf 102815008792731) (lf 102815008792731)) (lf 35738221912093) (lf 6778806307) (lf 3490133)) (node (lf 123708011454623) (lf 106115691421873) (lf 131957302051020) (lf 13422362631))) (node (node (node (lf 10268844169) (lf 14362001460) (lf 10268844169) (lf 10268844169)) (lf 130303739125925) (lf 1712209) (lf 141304358887615)) (node (node (lf 86321931657349) (lf 16107724912) (lf 86321931657349) (lf 86321931657349)) (lf 31339638464533) (lf 68725987057741) (lf 3309863)) (node (lf 121508719730837) (lf 35738356244535) (lf 131407277777095) (lf 3424615)) (node (lf 2886000675) (lf 1630403) (lf 8855513644349823500462) (lf 1015815))) (node (node (node (lf 1302673) (lf 123157516910646) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 8855378520966094717072) (lf 1157564758318907584)) (node (node (lf 100615985504407) (lf 1695828) (lf 100615985504407) (lf 100615985504407)) (lf 12752183462) (lf 69825364451415) (lf 3424567)) (node (lf 6375596055) (lf 106115691405495) (lf 15638257865) (lf 3473779)) (node (lf 94569074278532) (lf 8486466157489704943750) (lf 132506789224625) (lf 117657945423896))))) (node (node (node (node (node (lf 286725) (lf 10201563160) (lf 286725) (lf 286725)) (lf 10847144907794593103878) (lf 128106595147913) (lf 9445818463007429755056)) (node (node (lf 1695903) (lf 139650191573046) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 6107619411) (lf 3252619)) (node (node (lf 118209782210711) (lf 819279) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813337) (lf 123710025195679) (lf 3440955)) (node (lf 14966595743) (lf 106115691372703) (lf 1925227) (lf 3219847))) (node (node (node (lf 2483134469) (lf 131951865233436) (lf 2483134469) (lf 2483134469)) (lf 96768164659336) (lf 1925325) (lf 7986798647)) (node (node (lf 14027071633) (lf 13087801408) (lf 14027071633) (lf 14027071633)) (lf 11879702701) (lf 122060220711062) (lf 3211535)) (node (node (lf 84122707067016) (lf 123159664394326) (lf 84122707067016) (lf 84122707067016)) (lf 35738222026797) (lf 12986944728738600452128) (lf 3195211)) (node (lf 53328528777233) (lf 35738356260921) (lf 68727060930661) (lf 10469212167))) (node (node (node (lf 1122439) (lf 11543740460) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 14832738445) (lf 14020088513050138345532)) (node (node (lf 46731190509587) (lf 688195) (lf 46731190509587) (lf 46731190509587)) (lf 3959857203) (lf 14832853147) (lf 3293467)) (node (node (lf 1286173) (lf 15436054630) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 13134568226422340206660) (lf 3318163)) (node (lf 123705863938193) (lf 141300197630113) (lf 69826572574823) (lf 1106004))) (node (node (node (lf 42334217674757) (lf 1015860) (lf 42334217674757) (lf 42334217674757)) (lf 8707709976289488486540) (lf 62127843385361) (lf 1153061708313116862)) (node (node (lf 1237015) (lf 13422420040) (lf 1237015) (lf 1237015)) (lf 11363464596172608667668) (lf 68725718491165) (lf 3457325)) (node (lf 8117414155484147122316) (lf 35738356211743) (lf 1071984270166769830) (lf 3285391)) (node (lf 1351717) (lf 55531042086981) (lf 13577312605488510992464) (lf 94568200896536)))) (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (lf 12282355879) (lf 8560226109437932765320) (lf 974899)) (node (node (lf 3288473613) (lf 109963645616186) (lf 3288473613) (lf 3288473613)) (lf 16040452263) (lf 51132995624981) (lf 3350935)) (node (node (lf 1253401) (lf 16107823216) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 140202699612375) (lf 3350935)) (node (lf 12819095703) (lf 105015911309487) (lf 8255299691) (lf 3441021))) (node (node (node (lf 10000343173) (lf 100067101294636) (lf 10000343173) (lf 10000343173)) (lf 127555161342088) (lf 1925339) (lf 8523849851)) (node (node (lf 1543675923) (lf 12885590080) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 6510272585) (lf 3358995)) (node (node (lf 32437673631771) (lf 14362312790) (lf 32437673631771) (lf 32437673631771)) (lf 33539064504349) (lf 1013431976714698912) (lf 3342667)) (node (lf 53330676293649) (lf 35738356162593) (lf 68727060930605) (lf 1105972))) (node (node (node (lf 1122313) (lf 12885426228) (lf 1122313) (lf 1122313)) (lf 90673421238059478307651620) (lf 647239) (lf 14093884496544902529118)) (node (node (lf 46732801155093) (lf 15033172035) (lf 46732801155093) (lf 46732801155093)) (lf 3691405347) (lf 53332555817045) (lf 3178785)) (node (node (lf 85837127663781805736230924) (lf 17046683772) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103916399599773) (lf 13134568226422339960868) (lf 3375461)) (node (lf 123708011454617) (lf 1153027620231053472) (lf 69826438291503) (lf 15033491552))) (node (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 123709085556881) (lf 17249067201)) (node (node (lf 47832446984211) (lf 123158724870216) (lf 47832446984211) (lf 47832446984211)) (lf 93696104730989123407855654) (lf 123709890863261) (lf 3391797)) (node (lf 2214846487) (lf 69823216705591) (lf 57731273498697) (lf 3441009)) (node (lf 29140078338053) (lf 112163408068740) (lf 13577312604388730732592) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 630851) (lf 811091)) (node (node (lf 5436219409) (lf 117660227125306) (lf 5436219409) (lf 5436219409)) (lf 62125695688749) (lf 5704818709) (lf 3514795)) (node (node (lf 84626873552489231146975240) (lf 17047347326) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 105015911211163) (lf 1843297) (lf 3473729)) (node (lf 18144022470681) (lf 140200551866527) (lf 16040943787) (lf 3359103))) (node (node (node (lf 11074183301) (lf 109962706092076) (lf 11074183301) (lf 11074183301)) (lf 32438613270563) (lf 7315628109) (lf 8523833451)) (node (node (lf 82814444134824463330082835) (lf 126456722931776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766673) (lf 6510256153) (lf 3277079)) (node (node (lf 10404369013426501156891) (lf 131956428636256) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738221977645) (lf 1153045214430625952) (lf 3375445)) (node (lf 123705863954589) (lf 11806208975238779502624) (lf 68726792233005) (lf 12483354682))) (node (node (node (lf 10268778629) (lf 647220) (lf 10268778629) (lf 10268778629)) (lf 103915728511147) (lf 1695943) (lf 14093884494345342271550)) (node (node (lf 46732801122309) (lf 15435874371) (lf 46732801122309) (lf 46732801122309)) (lf 31339638579221) (lf 53332555767885) (lf 3309861)) (node (lf 121506840682651) (lf 103916332482716) (lf 108203214782563847118798886) (lf 3539301)) (node (lf 2617548835) (lf 680003) (lf 132507192058031) (lf 15436144742))) (node (node (node (lf 918828891648401540) (lf 13893025846) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468971) (lf 132505178546321) (lf 17248952513)) (node (node (lf 87421443301523) (lf 13422788680) (lf 87421443301523) (lf 87421443301523)) (lf 93696104730988573316399126) (lf 69825498701915) (lf 3522869)) (node (lf 4228112411) (lf 69823216672799) (lf 16175145191) (lf 3359091)) (node (lf 10773348923200854310916) (lf 127008023060679) (lf 141303419363505) (lf 10201194520)))) (node (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879637129) (lf 12175328519692063703106) (lf 8523800679)) (node (node (lf 10805715081) (lf 131953878499386) (lf 10805715081) (lf 10805715081)) (lf 62125695672337) (lf 14899929286) (lf 3178765)) (node (node (lf 88520954912905) (lf 15435874388) (lf 88520954912905) (lf 88520954912905)) (lf 103366643761306) (lf 6510338081) (lf 3227975)) (node (lf 53330676293663) (lf 9371810785588751483038) (lf 68727060930667) (lf 3473791))) (node (node (node (lf 73735) (lf 123156845821996) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 14027432077) (lf 1711436586065690716)) (node (node (lf 84672462880915) (lf 13422362691) (lf 84672462880915) (lf 84672462880915)) (lf 16174686353) (lf 6241869851) (lf 3490073)) (node (node (lf 102814874558611) (lf 16107044964) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311917) (lf 7181492323) (lf 3539285)) (node (lf 88521223381137) (lf 141300197744829) (lf 130307833036972) (lf 13422878792))) (node (node (node (lf 110511187435657) (lf 15033172020) (lf 110511187435657) (lf 110511187435657)) (lf 130303739076749) (lf 62127843418185) (lf 141304358756543)) (node (node (lf 85772108734610) (lf 1015875) (lf 85772108734610) (lf 85772108734610)) (lf 11363464596172608782372) (lf 68725987057693) (lf 3195179)) (node (lf 6936696433977169445004) (lf 35738356244527) (lf 131407143297191) (lf 3457383)) (node (lf 11208532131) (lf 1613893) (lf 9372026984762365821102) (lf 1106044))) (node (node (node (lf 1433745) (lf 12214632502) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 8855446076609906966672) (lf 3162371)) (node (node (lf 118208171548823) (lf 14362001487) (lf 118208171548823) (lf 118208171548823)) (lf 12752183446) (lf 69825364418591) (lf 3522871)) (node (lf 6375858207) (lf 106115691405487) (lf 16175145161) (lf 3539315)) (node (lf 1368103) (lf 1646665) (lf 141303419117745) (lf 123155503644696))))) (node (node (node (node (node (lf 286739) (lf 139648178307096) (lf 286739) (lf 286739)) (lf 11745419427) (lf 128107132035209) (lf 1007735)) (node (node (lf 927837191354318982) (lf 105565599039546) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 5839151123) (lf 3285391)) (node (node (lf 6715326495144419672198) (lf 1695844) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558553) (lf 140202833862871) (lf 3522875)) (node (lf 10671579287) (lf 140200686117047) (lf 7449976939) (lf 3375485))) (node (node (node (lf 4630618117) (lf 10469998620) (lf 4630618117) (lf 4630618117)) (lf 127555161342116) (lf 1794255) (lf 7986667575)) (node (node (lf 14027202705) (lf 109964048269376) (lf 14027202705) (lf 14027202705)) (lf 106114751783085) (lf 6510272597) (lf 3244303)) (node (node (lf 87971199107208) (lf 14362116182) (lf 87971199107208) (lf 87971199107208)) (lf 35738222026781) (lf 141302345490641) (lf 3244363)) (node (lf 53330676293661) (lf 35738356260913) (lf 62129722662989) (lf 10470088732))) (node (node (node (lf 1237127) (lf 139649520484396) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 8707854109071898083468) (lf 1711436585126035516)) (node (node (lf 46732801122323) (lf 1597524) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 14967070875) (lf 3326235)) (node (node (lf 51129237069845) (lf 139653412798566) (lf 51129237069845) (lf 51129237069845)) (lf 68723570745373) (lf 13134568226422340206628) (lf 3342687)) (node (lf 123708011454621) (lf 869299194305052832) (lf 62129856897071) (lf 14362001415))) (node (node (node (lf 9887797112474236461060) (lf 17046683700) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709974640019669132) (lf 62128917192721) (lf 140203706269886)) (node (node (lf 30238247673875) (lf 13893173320) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 105180088500219139439820828) (lf 3522861)) (node (lf 8117414157133615890572) (lf 69823350956087) (lf 130857387475110) (lf 3309935)) (node (lf 29140078338083) (lf 55531042021381) (lf 13577312605488510992432) (lf 10200973336)))) (node (node (node (node (lf 1204357) (lf 102265050841116) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 1044945627757707400) (lf 1007715)) (node (node (lf 3288473609) (lf 12482895930) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 46734814781461) (lf 3416479)) (node (node (lf 18143619768341) (lf 1015887) (lf 18143619768341) (lf 18143619768341)) (lf 94905178124558541550665770) (lf 140202699579551) (lf 3375425)) (node (lf 14966579351) (lf 105015911309471) (lf 7449960491) (lf 3473789))) (node (node (node (lf 11074084997) (lf 102266124582956) (lf 11074084997) (lf 11074084997)) (lf 127555161325704) (lf 1053962173398220994) (lf 8389615723)) (node (node (lf 1812111379) (lf 117660629778496) (lf 1812111379) (lf 1812111379)) (lf 12953460909) (lf 6510272537) (lf 3178773)) (node (node (lf 32437539397651) (lf 139652339056726) (lf 32437539397651) (lf 32437539397651)) (lf 68723570860085) (lf 1153045214564941984) (lf 3178833)) (node (lf 87046200935750735069642768) (lf 35738222010417) (lf 62129722466349) (lf 12214255623))) (node (node (node (lf 9740205138888510980100) (lf 548916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 90673421238059478307651596) (lf 778319) (lf 14093884496544902529086)) (node (node (lf 29139004465157) (lf 15033983072) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 68725987057755) (lf 3244321)) (node (lf 88521223397525) (lf 106115557073053) (lf 1892455) (lf 3391845)) (node (lf 123708011454609) (lf 1153027620096835744) (lf 110621361574202983892762670) (lf 819207))) (node (node (node (lf 112711552868493) (lf 13087719478) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 132505178579089) (lf 141304358904033)) (node (node (lf 47832447049751) (lf 13422592072) (lf 47832447049751) (lf 47832447049751)) (lf 93696104730989123407855638) (lf 123160135155916) (lf 3424565)) (node (lf 4228128799) (lf 69823216705583) (lf 62129454243913) (lf 3457393)) (node (lf 55528894341157) (lf 1630279) (lf 141303419363565) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 109961632350236) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 745549) (lf 811059)) (node (node (lf 9731940489) (lf 123157785346106) (lf 9731940489) (lf 9731940489)) (lf 62126769446959) (lf 12544200348022960848916) (lf 3547567)) (node (node (lf 88520954929301) (lf 14362001492) (lf 88520954929301) (lf 88520954929301)) (lf 104466222637226) (lf 6510338141) (lf 3522881)) (node (lf 35736342749213) (lf 140200551833775) (lf 130857723322538) (lf 3383707))) (node (node (node (lf 13221666949) (lf 13892943916) (lf 13221666949) (lf 13221666949)) (lf 10994520702001000833058) (lf 14027432133) (lf 8523833435)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 5704851481) (lf 3326231)) (node (node (lf 10404369013426501148690) (lf 15033401440) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738221977629) (lf 6913040483) (lf 3424597)) (node (lf 106113677910169) (lf 11806208975238511067168) (lf 110016382146554406048989228) (lf 12885426183))) (node (node (node (lf 110511187370117) (lf 1695796) (lf 110511187370117) (lf 110511187370117)) (lf 97318390292621) (lf 1827023) (lf 115457101795695841518534718)) (node (node (lf 83418980732527781374738436) (lf 15436636262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 29140480991253) (lf 68725987057749) (lf 3326245)) (node (lf 103914386186389) (lf 105565801250972) (lf 108203214755541699262988326) (lf 3359079)) (node (lf 2885984291) (lf 811075) (lf 140203907735727) (lf 16107044871))) (node (node (node (lf 385041) (lf 12214501430) (lf 385041) (lf 385041)) (lf 4228243495) (lf 132506252353681) (lf 17248821441)) (node (node (lf 100615582834835) (lf 139651399532616) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 69825498701911) (lf 3359031)) (node (lf 6375596059) (lf 96111964126363120197550110) (lf 15638257865) (lf 3391859)) (node (lf 11611185315) (lf 7896134315035445444742) (lf 132507057856721) (lf 13892780056)))) (node (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 15637815463) (lf 1695949) (lf 8523800663)) (node (node (lf 11879456905) (lf 12483264570) (lf 11879456905) (lf 11879456905)) (lf 62126769446929) (lf 122060220711062) (lf 3195149)) (node (node (lf 720660063086346376) (lf 16107044948) (lf 720660063086346376) (lf 720660063086346376)) (lf 104466155389082) (lf 6510321745) (lf 3260743)) (node (lf 35736342732825) (lf 9371810785588483047582) (lf 62129722712109) (lf 3539327))) (node (node (node (lf 188423) (lf 11543543852) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 14832738501) (lf 1711436586065690684)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (lf 132504104607889) (lf 6376087579) (lf 3195163)) (node (node (lf 120409073885339) (lf 1015908) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311901) (lf 6913024035) (lf 3359067)) (node (lf 106113677893785) (lf 141300197744817) (lf 1957999) (lf 1695751))) (node (node (node (lf 13490069641) (lf 819252) (lf 13490069641) (lf 13490069641)) (lf 6936768500368374268044) (lf 62128917192781) (lf 140754603065566)) (node (node (lf 83572884127876) (lf 1597564) (lf 83572884127876) (lf 83572884127876)) (lf 11363464596172608782356) (lf 68725718556749) (lf 3309867)) (node (lf 8117288054694580748428) (lf 35738356244511) (lf 130857454854342) (lf 3539303)) (node (lf 11476967587) (lf 55530505183301) (lf 9372022478413690945710) (lf 17046683655))) (node (node (node (lf 1695889) (lf 126456051843126) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 5839167571) (lf 3187075)) (node (node (lf 118209782161559) (lf 14362992726) (lf 118209782161559) (lf 118209782161559)) (lf 12282282134) (lf 105784551419033653416149022) (lf 3277113)) (node (lf 10805829787) (lf 106115691405471) (lf 1974505) (lf 3252619)) (node (lf 56628540137507) (lf 5436416069) (lf 9445818464107210014928) (lf 10201366552))))) (node (node (node (node (node (lf 548899) (lf 94568469331996) (lf 548899) (lf 548899)) (lf 12282290339) (lf 1044949476249747652) (lf 974947)) (node (node (lf 1187857) (lf 12482797626) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 5704933445) (lf 3293443)) (node (node (lf 7895918115861830975622) (lf 15436734566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953542169) (lf 123710025162911) (lf 3277119)) (node (lf 12819095707) (lf 140200686117039) (lf 7315742763) (lf 3391869))) (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 1044931881714614408) (lf 1925327) (lf 2105577)) (node (node (lf 7674638256168252833928) (lf 12885549120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 5839167561) (lf 3293455)) (node (node (lf 87971199090824) (lf 126458199326806) (lf 87971199090824) (lf 87971199090824)) (lf 68723839311931) (lf 141302345375905) (lf 3260747)) (node (lf 35736342700049) (lf 35738356228145) (lf 62129722662957) (lf 11543085063))) (node (node (node (lf 1368199) (lf 12214255668) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 1695823) (lf 2089087)) (node (node (lf 29139004497941) (lf 14362001475) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 122060556427418) (lf 3490077)) (node (node (lf 51129505521685) (lf 16107143280) (lf 51129505521685) (lf 51129505521685)) (lf 106115557187757) (lf 13134550210374361710628) (lf 3490145)) (node (lf 106113677861009) (lf 1153027620231151792) (lf 69826572574767) (lf 14362402902))) (node (node (node (lf 9887797121270329483268) (lf 102266795671606) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488437388) (lf 101553310987325458780586000) (lf 17249067249)) (node (node (lf 30238650343447) (lf 13422461000) (lf 30238650343447) (lf 30238650343447)) (lf 34638441930791) (lf 105181121531399715726917660) (lf 3178801)) (node (lf 1302559) (lf 69823350956079) (lf 1908841) (lf 3375473)) (node (lf 55528357404707) (lf 112713432342661) (lf 13577312605488510795824) (lf 100065759117336)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 15503646887) (lf 1044949476249747592) (lf 1007699)) (node (node (lf 3288604689) (lf 13893058618) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 6241820741) (lf 3449251)) (node (node (lf 1677910037) (lf 1695868) (lf 1677910037) (lf 1677910037)) (lf 94905178124558541550665754) (lf 8265145767599913156766) (lf 3408193)) (node (lf 14966841503) (lf 140200551866551) (lf 109412288176133265261609002) (lf 3506557))) (node (node (node (lf 13221568645) (lf 105564659515436) (lf 13221568645) (lf 13221568645)) (lf 1400875) (lf 1679437) (lf 8389615707)) (node (node (lf 3422724115) (lf 123158187999296) (lf 3422724115) (lf 3422724115)) (lf 11879686289) (lf 5839069209) (lf 3211543)) (node (node (lf 50031738724379) (lf 15033204832) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860077) (lf 9445746397716005126304) (lf 3244369)) (node (lf 88521357631641) (lf 11806208975238779568176) (lf 68726792429645) (lf 12214919222))) (node (node (node (lf 9731907717) (lf 1597492) (lf 9731907717) (lf 9731907717)) (lf 90673421238059478307602444) (lf 909391) (lf 14093884496544902398014)) (node (node (lf 46731190509573) (lf 819267) (lf 46731190509573) (lf 46731190509573)) (lf 3959840787) (lf 68725718605909) (lf 3277089)) (node (lf 88521223397517) (lf 105565801365676) (lf 61029808365607) (lf 3424613)) (node (lf 8265006124671624773776) (lf 565315) (lf 140203907735787) (lf 1106020))) (node (node (node (lf 95118293049477) (lf 109963377180726) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 132506252353737) (lf 141304358772929)) (node (node (lf 84023517438318590189256710) (lf 126457259802696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 93696104703966975552176150) (lf 121510666272924) (lf 3473717)) (node (lf 6375612447) (lf 69823216705567) (lf 62129454227529) (lf 3482023)) (node (lf 55528894275589) (lf 56630687899719) (lf 132507192074417) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 13892812828) (lf 1597587) (lf 1597587)) (lf 11208532105) (lf 876621) (lf 679987)) (node (node (lf 10805715085) (lf 12483067962) (lf 10805715085) (lf 10805715085)) (lf 35737416605713) (lf 1761367) (lf 3383707)) (node (node (lf 84122774184073) (lf 15033172052) (lf 84122774184073) (lf 84122774184073)) (lf 104466222637210) (lf 53332690051105) (lf 3547567)) (node (lf 53328528793629) (lf 140200551833759) (lf 1941613) (lf 3408255))) (node (node (node (lf 13221798021) (lf 11543412780) (lf 13221798021) (lf 13221798021)) (lf 10994736874783114616866) (lf 14832771277) (lf 8523833403)) (node (node (lf 10403094675) (lf 12885917760) (lf 10403094675) (lf 10403094675)) (lf 12953460881) (lf 6510157849) (lf 3408153)) (node (node (lf 87421711769747) (lf 139653010145376) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311925) (lf 7181475939) (lf 3473749)) (node (lf 123705863954585) (lf 11806208974138999439392) (lf 132507057627309) (lf 12886007872))) (node (node (node (lf 13490004101) (lf 688180) (lf 13490004101) (lf 13490004101)) (lf 103915460059301) (lf 1958095) (lf 141304358887647)) (node (node (lf 86321931657363) (lf 16107044931) (lf 86321931657363) (lf 86321931657363)) (lf 33538930286613) (lf 53332555767837) (lf 3227943)) (node (lf 121506572230797) (lf 1564735) (lf 108203214782563297027211302) (lf 3408231)) (node (lf 6644080675) (lf 1614019) (lf 140203773452463) (lf 16107233392))) (node (node (node (lf 9961593105864873607174) (lf 117659958689846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 8855446076609906966728) (lf 141303419248833)) (node (node (lf 118207768879251) (lf 688207) (lf 118207768879251) (lf 118207768879251)) (lf 104465886920854) (lf 69825498701855) (lf 3408183)) (node (lf 4228112407) (lf 96114251522628260181950494) (lf 1908967) (lf 3424627)) (node (lf 11611185285) (lf 8486430125394151096454) (lf 141303419314353) (lf 10201235480)))) (node (node (node (node (lf 2483101701) (lf 10469802012) (lf 2483101701) (lf 2483101701)) (lf 15637717129) (lf 1679555) (lf 8523800631)) (node (node (lf 14026940553) (lf 139650460008506) (lf 14026940553) (lf 14026940553)) (lf 11215908654132681342992) (lf 14899929238) (lf 3244301)) (node (node (lf 720660063086346376) (lf 1015892) (lf 720660063086346376) (lf 720660063086346376)) (lf 1548349) (lf 53332555735073) (lf 3342663)) (node (lf 53328528777241) (lf 9371806279240076607646) (lf 68726792478821) (lf 10200743943))) (node (node (node (lf 319495) (lf 126455380754476) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 15906480325) (lf 1711436586065559612)) (node (node (lf 29138736029715) (lf 1695811) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497320592) (lf 104576584825608357357961242) (lf 3244315)) (node (node (lf 981871590655615122) (lf 17046683748) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661785629) (lf 57731139018789) (lf 3178845)) (node (lf 123705863938201) (lf 141300197744801) (lf 62129856929895) (lf 1695879))) (node (node (node (lf 13490135177) (lf 15435874356) (lf 13490135177) (lf 13490135177)) (lf 8707709976289488486564) (lf 62127843418129) (lf 140754603065534)) (node (node (lf 85771907383428) (lf 17046683715) (lf 85771907383428) (lf 85771907383428)) (lf 11363446580124630417428) (lf 51132995575837) (lf 3375405)) (node (lf 8117414157133615939732) (lf 69823350956091) (lf 130857454854310) (lf 3359083)) (node (lf 11476983971) (lf 55531042054213) (lf 1974385) (lf 17046757502))) (node (node (node (lf 1302663) (lf 131953610063926) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 6107603027) (lf 3195139)) (node (node (lf 100615985488019) (lf 15033172047) (lf 100615985488019) (lf 100615985488019)) (lf 104465886920854) (lf 123710025195735) (lf 3359035)) (node (lf 10805829783) (lf 140200686117051) (lf 16175145161) (lf 3449251)) (node (lf 56628540203047) (lf 57729796874309) (lf 8892402629997261095088) (lf 126454038577176))))))
set_option maxRecDepth 524288 in
private def p2262228 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bbe26d863e95db0cdc45c472b8e56106a4d0c9a102251d363c4874c95d70b0c19082dc95d30b0417749f585fa0bec14489f495cf0cb45044ae5864e256a571c6110c2a190c570c7510a892b7e2c08add80be103229ec53b0a7a258256dc57b0c512b661f9855c95af0b045434ad581ce03944b64a95864e2a52569c2c105bd2616196898495a30c1c1714ab587be2ad2567c57d158e2522566c63d159726ec2f54ac981d218941764ac78b4624fa562c3ef0aa92b0e10389c092ab0acc1528084853f0a7c4aa8076940b18f44fcc5430ea328143a846bb93f21aea560c5a30c791ae63bf86b88deb0c1c45c46a38d4601da34bc6f50d2e1c341d84abf87de2af629a855092cf259c1704abb86ae0f2a55cc0fd02452ade08082fc8e4b1c9420d4ab58a6a150a559c0fd09412ac61ef856f0a952abe2598804955b160447a4aab896624da554c4b111e92a9e0d483b0954b0d5c17c4aa381fa0bea550c05902492a7e08c82228e83081c17c47278e821a1620d86850e4d1d2603882668d231d2435d468f8dda1bbc34786910f161d44321860d0a8926660db8998953b03f417e4a9b853216ac54a4a998c620dac30f8a210c792a5e03d82b3073e0f2a54ac63106b218f44be83ae952700f401f82ee8f0f187431584f509aa193c50f863e8e9b1d343c38a918a8a2a3e306863c951b06a44df863c8e431174232841b00ca1c843c0869a9517032c1714a8986f20c5a543c34105b52a160e382b707951ab60c180a10109035600480d50cf61e043564a8381f6127a540c0f9010929fe0c883b094fb16f42af4a7b86ca0eba53cc2090abd267e4cf86fe94ef262453547938f261e5437444ff89fe127a154c2a9010929d6107855e94e7028414080848cfb19f4390841a94e30b0c19082da94df0a7423285ea94db0fe42bc83f494d718ac31e4a6985860cb41708a67931218f2532c77f0f15194e0c484c50a21194632986050ca1298e31b830c94c301ac5294a5f92ce0b6a52ec4d50e71296e0de81bf115d281e145828104551ce634982e10c22185c31f84950f161cd63bf87348d271bb4378868f0d261e2c39c8a068a4f05fc2934a35855a28d251ec3351479296630f836b05d9295e308863e94ab141c0424a5394820214528c139071a0c5a520c23b1481293e15383c5149b0a241154a4b88fe133c24a4a498b86178a523c3f30945291609d80ba8e471c8c20d4a4385920d641874a4187160c5251fc5090cc11b1e34986c6947b0c043754a3b87220e4c0424a398a0a198251bc36b117128d60fa8222946708f418d4a31871a0bea4fec37b13f928be27a864e82fb05f4509c317063606045094a2d85460212515c38f05f528a62c08628944f09241278587047128961c183c494470ccc190882c9443193c50fc9b30f0928761c383890109271e11581db04591d564e3875494370de417d4a198416021250bc3371005285619983371085284e142808494230ac41164a0f872e0bea3b1c20f04511bae171868d8d1a1baa38ec7630e3926f61f984a08d1b1a344de4a0d8c5616c431e4a0b84fa08a2504c6310c7d281e24a860f0c7d149e29381ce940b1dbc3c64a03840e0bf2500c3850cbd27fe4f2801a8a8f259c2a349fd86fa021239bc7510ede1cda4f9c20b13e527ee10382f693f31d243c749f784fe27d60c0808493e70e0417b49f1854e082c11546c988a2114c20746958d2a1b224f7c78d0dc71dbc37149ed854e02124f5c76913d31e243a649e7845a08ac0ed81f893cb0f5c1ec840c93c71d3434687690bd52786207840d086a0faa4efc34309b6052a4eec23b0635276e1a189d989c2190a357c6af0d7b1e0c35e49d793ae0ab415888b493af20bc15c884093ab256438746db8f061b6a462c8c50035274e3e188f9010927463f589cf8ce618a23a7c77f0e9d222644487b30035273645881cb125d272e0e581249393245c33489208a9f153c32649c78f2a1d9a4e2c36b0c9d17162e285bf138701dc20d86a30f061c8a4e0c2f905fa062c08349bf92fa0eda3a3c7490e8d26f638783b6937725ec3b449b993661d9a4d2c9a50f251d663bf8758936f03d417d46fb8d2a1bea4dac74b13671e543c949b1830a02e408249af8b8617924d6c4f10c9526ae3cc86f98efe1be24d4c20f0ac1269e0c384c6934b1e5438649a38d2a1bca4d0c6eb0f121ada3b9c6190c7e1dcc4cfc7950f092676270863e9337078c11649998392021234cc7730c31013603b804d0d421e0434c46a980d6099a345c0770d161aa24cbc341132b07b416d499383be08524c8c1b9039a02124c7c2bb00b208aa4c6c57d0c51262e161864305ba26264ae878a930f1a4c39c498585860b724c1c57d0c050776133826303ba09124bfc1a912fd26064be83b092ff0ec431f897d8e1e25ee3c4878692f307ec4bbc1e3044925d63a589738f2a1d524b8c70d12df1e5437a496d801201dc33f87830d4525ae0a5814900ce04b434f868380121a06341868092d315144b3c6ef12cb1dbc3a8496385820b7238ac6950e290e6603c807b07312586004841b0d021df4392495f885613ba4aec68f0dd9256e318863c8d130024345868892b31e24375495780ee0a844aac6a10f021b9a4a9c34b0626098a0d9c1c3036602124a8c573041e08aa4a7c1ff0b8a154a4a6c299075d0c1618083050fc9) (q (ReplayFast.packedGroup 6 0xe0c4aa4bb391522eca5b0c00f16c12f4e57583210d192f1e5e384a097a316f42ae4bcf86ce0da43434bb590aa2ed25e6c2f905fa062c05a8106979706a40ce881c979327ac2f24bc78206144424d4bc58c6e2ef25e1c55d0ac20a2c2ed4bc18b7a187432644cb8996134c3954bbf8c6e0d7c1d789a5177928be30e8a2e977b186c2e1864c977711642f54bb98aea157a5dbc4f309ee270a5dac019002e003c3ba4bb38032005c0078776976326ac3264baf81960b725d6c5a715612eae27883ed09391b762c6823780121b7411b46af816204c435780ee975326cc3264b618032005c3af47cf80321f3a5afc2990bd52c2e30f82ea95ab136c0d281489537061405c810894db0d2c035825c94d30a542cd89c2932707ec5b082ee91c30d2c35448dd8d161d1246cc2af05462dda46ac379068e234615683c4919b299400b48c98582204c16e88c592b21bda460c38f063922f616282c70d05228e02780a6909f0d1c15282b3109d21b629b8698909f27f404281390631204e16082ec8fdf0b0417547d791f208f4120800f0f9f005c3c147a5847608f421680848da32c2c34186d10e4a16bc0f947959152090400788a9047a090400b87768f130d2c5af417d8c6229a203fc07f02f9006e3eb801a8eff1f2c3bf477d8fb61df23bdc7a10ef51de63d787788eef1edc3bb47758f561dd23c1c7c311891dbe3e3876e8edb1f4c3b6475f8f4a1d7a3adc7cf0eb51d0e3ef87428e471eec391478188a629b21ecc04907b117b614685ec8e17011c4c943f988a60fe21fac45307e90fde22983f6885b1efc38543f188960f441f84019803210b2007c00f0859005e00b842c8037236400d477f919a006a3bec8dd00351dee3f7801a8ef321b400d47779146006a3bac84f00351dbe464801a8edb235400d475f9026006a3adc8d100351d0e470801a8e4722f400d470b9182006a214c42900350f661ec801a883f107c00d43d787ae006a36ac70b0da91b1638586c48d6b1c2c35a441b8e86106a03bc74300ed00263a180088d871d0c36146d78efa1b5a358c77d0d611c6e3be871a8e2f1e0c391467f8f0619fa34ec7830d391a863c086a08dcb1c5c37246a78efe1a9a352c7890d491c063c487008e7b1dbc3b647298ede1d6a2c7c7950b1d12fe3ca84be81671e5405946198ef21862355c77b0c311a9e3bb86188d4b1dd430c458f8ebe163a25fc73d097d106e394841a81671aac05940778d4e01da350c6a100ed1a1e352807680131a1c00445ed8cb216442f685da952f00f456a472188921c82530c079152d14f61ea853c93cb0d2c53049e186762a6a0bec08302f901364f289e0807700ec026494f8c46253a5adc1af16b52c562bf8b1494db0f6453645278146149a52cc2c914b1080601f8200840700fc1014469889211a22e6c44f0b9913f622684fc87e301041f844678892119a078c03d01e103be01e80ee962f15cc58b4ba7871e19925d2c67115b529ce22b8a728d5b115435640618086018223cc45108f111ee228847a88ef114423b4107808a041a084c04502110416022810493270a0c4c945d988ae176210ac0470429144622a851087d30f5c1f445db88ae176a287c4550a1d0fe61ec83f887eb0f641fa45dd88ae17721fbc3d907ed194e22a8652936301144d84b9788aa11445cb4ba38b862e8629a85528cdf0e1433783ca973f14142964add87e62b72594c4e1165119fe33f8008973b08ec18a4b9b809e088a5ccc22f0b2e097a5cbc52b120128d602c8a34972b2b9c0948791061e1c1638b87048dff1e5437f49f7814227da516c2af14592e4e30a85449723040417d467b801207cc33d87810da12e3e09d83168d331e5434c4b8d847a0c5211fc23f03c12e2e06986818262002434086be97130a340424b8780a604925c2c64b170713c424d4b8182060bea4c8c2f9041626425bfc4c10cc12df6220844304c52dee31f898905c52de607e849c96ef02145bac045008e0bda5b9c34b14cb090418a46ed94ca1bb2529c34b14a52dc61a1832d10192dbe09f831696db0ab41e644f989f613e44e146cb8d9601da5b5c5bd0ac91b2e35087810d952da603d8079073d2d9e56c87fe96530d0c0688b2896cb1154228853096c718ac31f4b6181c60482532ca6515cd2d7e261831696bb01ac0ad46f38e2e0b0437982dc87d70f5c1f54b5b81ae2d66079812096af03dc24f4b5588ae114c2b14b5396820be25a8c20b05f12c963158b24969f00cc06f4b4d86ae16f43264b4b831602125a4c05f024926b62de89ac968f02f45a2c05f024d2d0e06c812696830e0c1c08084967f0adc4f64b3d872a0e5c0424b3b81fa049259cc20f15392cde02c80a692bf108c4af4b3580b2049a599c45708a21802598c5b10b5624ea597c42b09d92cb623085ea8baf08342eb855e96570be4105808501f20bea594cb2505b92c9e071849e964b1bb4532863e96470f6c2084b2180be08b258fc0e3163b13c424f4b1b83ea08f412e4b1983ea082411e81e0962f08342e9855e962b0aec589c05d04552c46161832d05c12c3e315864e961b01ac0dd816496171e0433d8008961309ac1754b07841e157c32c82f8960b26241704b0380be08aa580c58115ff017c2084afd8ba2157257dc9450c46220a57cc92d0c4a220a57bc9730f092bd61ef8a5c95e719e43144af18c62) (ReplayFast.packedGroup 6 0x168c28a863a83e718ac4bd895905b60b745358c6d0c7e009c0e984cd03e51b562c1886705821c3c4bd8959113a1ec4443888d185e0b6c16e802703a631ec1b0836506c6227c3348667112a226c36a8c83899a1c4e317863e8dab1c3c4bd8c6d03a61c4c39e81f30c8a136439289c30dae29bc2b6820283e7168c2d585a903e61b543954c7b8e1e25ec386896f0b06219c44e87b1110e223417680ab0d061a2463d889f0cd2199c44a889b18da31f4317872b1903136463fc5a90c8931f631f863d086613343924c7b8e1e25ec38689b30c562c3c3268a6b0c7e12e42c284330e55145e31586f70df225ec3cc863f0a2e2c3a3b8c5eb15962b343b884cd09b218b438a8c7698f3063c24f4c77875e0edc61983610356270a4d0c30713422b4263acad105b6032445e4c4f8d461a1c33f88bd017e0b725c9cb9305b5160e2c188908bdf17bc5004c39838206c45a08c4e95972b2c32245838b0618a42bb85830c5215f461c889b113a160c44b85a3113230bc31485670f66160444583f7156a1d3c3c58c5914d6225444f8c3b188b308c4494c398b06221463a88931872227c1c28a3905f6225407e8c449873160c314857718ea224c2c188970c52159c44e889918ee226c2d18c470e962ad461c4c778b062632623c9b312e6226430d889d0c56170c3258c47170531d62c18c3b0c512fd62de8bf498e702f40934c7186ce0da44e14c6d8b3631b2637c29514d2270c636c62d0c7931ae2e385c1138531a601580330451319e230856d1491158e2bb856287371964146839a98cb168c2b78acc98c7168c5c24bd192f629aa5c2ca1f14d5160e5e8889b0ce222543338b850742160c3f48891094a224c07e8aa3093e0bf4144818f07352f4644e8b85185e0e842c187e918c62254334889f0c4e225c2d18a6b0f0a25cc5e883ed157a2264107855f05fa0be414680f907352af62b4861b0b862af25e8c5a314d61e144d989730c562acc449861d17a20d5c17c81fb135222645d1c56917452f465de864d17a2226255fc61d0b862afa631c5df170a0e8428986790b061fa444884a51126318607e82fb0cb6127a5c2c89d110a19cc44d8c6118be2e12630c675112a222c62ec4b111212e1644e88850cd6227c3158675112a19cc44d85830fd2160444884d5094a18ec449878515462f1c4d98357177a22622c1c89d0b0630bc62e88848b072e1444d889d0b06317e2d188968b072e1444d889d0f62221c44685830c8a1e143c8878b0f1a26cc38a89a30e6a1cf444b8891109212cc06584b5112a19d43348885113e0c1c568862b175e07bc3058617117a1254397853f07c6318414e829518bd31861db85eb034e119a2c1cc5d110a160c183884898bb19d462e4583970a226c2c18848970b19c462e4583913a1ec4443888d0bbe3174334889f14d61e143c8878b1366268c3a78b85112e224425484b5091e2ebc54584cf09ba224c4458615058a0b1c0f785430d0615a439288990b060fcc5e14b85913a18ac3d985810aee222c1fb8899095e186c2e18b851125317662e889498bf1a1c5e78beb07613176259889098b729ac1b2898098b322446178c5789aa191262ac403038e0492629c33b075d3146355869913461ccc3c282e1092a15043214c4f92aa0f1a3aac755154d31365de860d0aa11a6e350869b00c92f863198c4c8b3316645f04c4d8c6a270a625c0e30939312631a864a988f22642b383ed0aa214d444b4c4589661fa2621c4b11129304e0d280d1076e1d564ea82dc81c31d542a840db81b6003407049ed9882304c5a081b113da0f1a620c1c1056e0f3261fc0cb119130f634c86e898771604253888a9873160444546418c8226ec2f34c3790ce18c44404c358d4e1e2a619c3631863066c1d84c2f866e0c9c4244c2d853216ac1d9897d0c79301e603888483bf0a0c0ef42bb83de0b7a121cb8f171a1df20efc1df04850aa615d82a898571604614c4b511e526464c883ca984f0b041b282ec984b2f242a141738292052c0b980670d3a1a8a540c4b31269084e5a082f905f6084c54042cd890612144b042cb85960b3433f4c238a0a126a4dfc9bf0c8926e632589b90bc530865358c1f9376179260ec9650f1a18f260dc61d09ea192a60cc63d1376178a60bc30f01621b16186830f0b0e04c4362872a973f19a45cf4c1590760d3440e41938256064c0a445c58bd61794232845d0b892f1e1f9855d0ac22f1c145842b0bb5304e5a083c892ff13544bf4245850a0912602c8ff18091aa615986a8982313c45874c0d86ba30341d842cf859e12043524c0f8c620cc44ce4c0d82d20c3a5f1c71706e22f8c4e14c0b8422157a604c5851385301e193832d10951d861b5864c8b6b16d420d8760980b1f2446589c28e4f069c1db44e58e4e13920b8c171061d300e26e85a90c75300654987ac97ff1cb42334bfd8b7e15425fdc1a70d0d1cfe1f8855489cf1cfc2734bf9921e006400780170ef92fde2de8ad88f9f23e43e74bf583f6154a5f9c0e305f52fc61618bae86e30dcc1b886a297df22f439245e98892113c2f44bed81962baa5f5c16d02de193a5f4c44f089a192a5f3c3d307aa1a625edc63709ee2f6a5f2c63706da2f8e2e3864c97c316943924bdf86be2f125eec5c30c36192a5edc36f0c9d2f664dc85e497af275416d47cf801e1f3a5eac3cd0792))) (q (q (ReplayFast.packedGroup 6 0x11c420845838aee083c5aa89a90abe0bf417c8049051a062c04285ed03c6160c07a8059045627dc5a781268bdb089404e82288b0715dc10789a905f2157c1468b5500920bf40c580850c522c1c1ab85ed0b060de440382af16320894115802d00ba0f6408083f4900f038c1aa8af10bb619c42f98b150456012c4d087e1103a2064404880f104e201c4128307066618ac4bf49a19342216c42b84b30fc9268664b8c9b19322bd40cf89a1193b12cc4554af58fee1fc43fe8af5100532663fd88af033a2682578c42b0b260c6c05c813e8bdb0c2c10782f90aee157c1468b551352012417e818b010a2c1c2f6839b0cea19cc1dd83bd0bb608ac2c9805d012a098c64e8c99194a0b0c5784ca590ae1f94651c4b510a12bc61958c9b05c225743c58af11943247c64fc4b111e532763f088191012208c4038825019616ac0be4c9b81a2031c3fb4c998ff620ec49a892f10b624cc06385a702f9325e1a18335116d2bbe3158aee992b0c1c1d84b6191ea12c44904817902e2d82649c57713510786142828903c1167e316859f0c7932463098542991f0adc1538b41010a0bfe07c82fe8e272b8450644d189a21c4a646c6110c79322e07c81249913049c0bf8122990f09bc1358552990b083c1124c63841e0be2060c1e903de22f433f80c105b9317e0f4868298b3070462c4c5d85621d2262cc1b1010901ce09b815f02b6110c0394c25837a0f32604c5050cda19721ccca1f0c9907ce2c1886703e60e64181884894d31bdc4b7897b0e1a0ec43d9c36106c61a2c35086e70f66133426c8c6f0e560a8444dc62d0b4218f23d9c6a10dce18fc322862d0c5e29a44e185b3054113960d483b6873307cc2c18867113a223c3d9889b184a22146178c0909ca224c448884905822ebc4ae871114f6227c33485050cc2197424f839903162e22604cc091129311e15b82a70cd628741e486ad0cc131162b486d4984b07cc604889516da160444584b51121226e0f9889d051e224444d831f185e22144248b71184a310e33a81c50799309625988949137225c6048895112207cc424858310ce0b045d7895d0f161bbc4b28c250c52227433886691136227c61dc5a314d530962b3857718c6160444c8ab51115302644884b303e52f663a88a6a89cb224425481f289730b0430f862b01d22b2446486f70df2031c4bd879914d618fc587864d097210cc2c284e4934b2c3c4d28aa697630a74534c5a914d12db633a8628949f038c4c9c3ed0941223632689ab05e1221e5ec864c905b1e5c4f485428fd3168c61247b1899e270a36acbbd0b862f6228ac61f0ac215740fd85bd17621fba0f9c6d50a2a22540f9888b0fd228a402f85810b06219c44e884905821ec4416889f0cd6221462c8301185e1e444d182db05ba078c05e822d024e0a3c0c889be905b1ec442486d50fd2160c433889d0c5618ec3c887151346221c323888d0b06219c16087e903e6222c02f85811326049c05e82e103c608b4156889703da20b24c9c1f311161fa45148647111a160c43382c100be16041e181bd045a20340f182e101a22242446c7e903e6222c02f85810b06264c44e47b190921b540f9888b0fd228a402f85810b0622743d8889f0c56223431f8993863e30bc1a08b71110a20b40de88d1024a293c0c5839e911b1fa40f9888b14521ec444f88490b06219c3c8871518be221e442830113251ec644e866718111b5628a8895113a1354448451583e6222c3f48a290b02160c433889d0f62221c44686d50cd219d444f88850c5630bc1b2884913260b04386870f12de26cc4ac897b05b60b7431f8b6d0c7907ce3f481f31092227462e88950daa15f444d8c3b11260fec3d9857707ee308c44f862b18c6160c4338301110a19d428a863d188e1e1261dcc5d112a1b5461d88908dab160c43386290cea2214180884883e71fa40f988910daa31143348c42988b22441fd87b309622254314857718760fdc6224c6398c6227263dc57d139d1b5644f884913261b544424c5f913a317c3148c638afa302262fc89d0ce6302662f889a96db10cc013861f0c561fbc4098b0f0c9a074c05584b90b0a25824c9c8490b06219c30f889d0c561ec4443888d185e0d941d783b1132615f45b6889b112e318c32649938322023c14782c10c3e18ac63d863f14d610cc64286e905b60b740f180bd044a264c37c8799161e19345f584b904de3022642c4330c3e18ac4b789b30fde2c3c3268beb04ee12e46044c7b85821e143c8896f13461fbc4bc82da8dab22442c188670582227c30f889d0c562ca440681bd0daa132426a88950cea14cc314852d08b2159c2be8b6d09e2226c44b85a313711b5644f889d0c5612c42538895112619d428a86290c7e15dc2be8785188e226a0f9c70f12f61b540f9884896db15dc2be88990b86226a36ac58310ce227430f8623113e22642bb8629112e19a4333866b112a226c44285a318b107ce2c188670e1e1c344b787e903e61fbc36a8c7b110a0d9444f866916d931ee33a8b6d98ba225236ac9e90daa22720f9c70f13d222740f986d5912e18a42b385770afa226444d85a3156a224228ac31f185e0d045b88885105a06f45b641f38b06219c160870f12f61c344d9889d110e223436a88850cd619cc33a889f1136225431581f3063e0d045b8882d037a23441ab8897161e) (ReplayFast.packedGroup 6 0x4d64558299106d036e6708a2905a6036c0f1828f17820c1c6758cf1026a330c45580cb0d8622e433486c9896622ba361c5df0b022fdc32386791162168c0be81f30d8622cc10780510abe08ac17e82f913820a3402e8cd48d872fdc30d85c30dfa0dd43a58343068225cc407882f18f2294c16bc1fb162504d65e08ceb19e20c1c0f1867519ea2d4c09a80cb05ae24641bac5a317b21bf209ac28f19fa078c09a817d1622168c4ae878b15ce135448c413583c62e241478cfd05ca16045fb81f305f2085c105813506ea1b2467d43758966206209ac5c30c3618ac0cf84db068618fc3c287911366268c34a8bbd0c960b840a4826d02f613cc163813506ea1b0c3844cfd8b022fdc0f18901122e032c5c48cf902fa07cc17c81fb041633ec40e84e1198a24ba67dc34918b20f1267cc5a3125d2e26315835706f22ef40f98b890f392d4e14786750b022fdc67b84b312022d4c4984cf78b022fdc47c8b53123533d633a866b19e72aac4904b53841e08ac02e8b5299e3333448f8675150133be45b8673128d33b666988b90cce22d2675cbc1060e333c67484b319a133a633886751169339e456867312512f0642b8bc110c22e946584bc190c6215c5e088650cd232c25e0c5df0b02191c3158ce707420e9c1d6867910ba168c535878513662ef442f820f00a2157c5e0885899cf215c4258675196133961f9840c99c72194181888299c30b4c5148cc10cea32ec2598cdc99bf1e2c5064cdd90ea0c0c42b4cbb90b60c0c43c4bf78086011c1154b8993462c4238ec30711550b4e40182d3100a160438e880116cf199c314471d85a620143fa87a1051e160438e87ff0f0e1fac18287e7041e08ac02e8b3d05f11e1e2c087388e3b036c16988050fee160438e87eb0e7319ac314471d83c60eb418282990fce1f8c0fb81f50ffa1dec2d186fd0e9e1e2c31e86450c6213840f987e1071e0d2c5c742d385a61fda37ec5a306110b4e51482d30fce1bf44008673060a1faa37ec5811452036c16987e7100618ac30f81e3051e0c143f586750ff6135437e87e303ee07d43fe87e50ef6168c31d87850f221e2c4d986950e9e0c243ff871d145e19345fb87f88e3b0d5c1b581f3068e0c5c5c783c502521f840c8834301a2052237ec0db14520b4c3f38803060a1fac33a87fb09aa18ac30f87ed0f3e1fcc0f185ab05260a6c31d87850f2226cc4d187e505820d0417080d3018a0dc433f87fd0a72121a1b8c61f06e21a8c27b864e890f18ec3c5874f0a9212343b943098a6a15a42a242d38ffa1f9440180db0fee28a43fa87a103c60a3c2c0862b05a620042d183090ff62db43f583a7075a29ac3c289b3177a1ffc10782fd05f208ac2af818b00ba2e22184c8010b4616043fb862b05ca191c28984d515e618ec1d08785061225cc37e871d0a2620043fb86470b020fec65d84a5178e0fc455e87fe85a718ac5d286730ff61fac26a83a7075a1e1c31f87f90f0a26cc1698b0f0ca2186c2de8b6685a718ac26a863f0f0a26cc3c387f90fda1e7c3f984f109e6126c1f987ff0c3614d432685c9090e1ce424482d30d31121e249848707ca0f8c5f78c5099b708ac4e3821499b30c143f34cc58b4618ac6624cd78c362e8a37ac6f510c9335607f808499a719ac339894899a322bc3398932999f22ac339891c999b218c18388b6999715a44bf4cc989522162663c8770606216257bc62b198e0c0c30f885710b6217c42e84d515ed331e315887510f221f443d84d50c362bde2e185a318f22bdc31d4cc58c7632d630d8cb49987215418388a8998332a4657886899530c1c6544cbf88ae115432e4cbd90fe0c0c4304cb58b8614663c2897318f1036e1478581044a08b45d480db0a3132b6164836b05e531e629a85690aa514662c08c79195618a465d8cad195e19ac5b68673196a1fdc40288030ff620043fe861f0c5613542d1863b0a321ffc1f989bd031a126a65dccb716da22ac3f584a9115932de65b8cb9122e12b448a4cb9896612a44914cb78fee1fec25287f8995b16040238c79195618a46568085041a32bc3358b6d0ce632d43fb88050ffe200c3fe87fb1002187c31585a309aa146431d4cb5860632ce42b8cb18966216a657c84b06061faa63cc057008e16041038c7904160214656c41d08a2114c017840698f332b465787770fd603fc25482fb18f222b2657c08316da2d045c082fb01fe1dbc252877e995b020c4558783168203fc17d4cab8fce21a45b686a790f212cc43a40db8b020a3c116822517520e9c1d680db0d4e215a654c305108d1a9e1478ba90b02089411683a7075a036c35384a90fc91a9e02b804710b2215418287e5108e12cc103820b0eea0214080885b0a0e127a06dc057008e0c1c18087f30fea1fb43f382070416083c3bd80850ffe1ff4054816701fe14d417d8a0f0fee200c0c78187071a201424f80bb03e618dc30d87f901b60b0c23e81430ee61a6435384dd099e1e1438186c514d5329e2c08b20994b0fdc24d4c9989621fea5d4c58115eb01741164107830a041a578c5010cc126861f989bd1786126c07d842b0a2114663c6873d0f0a26cc2b485c314921464325497f8c56186c2e18a6b18421e141d38ba88a4b135431f402f805e0faa028c3f3137a2b6424d85611786011422b828b0a0e14942118085081e101c02883ea900f)) (q (ReplayFast.packedGroup 6 0x304a683c3cf1a0d30e61a68c3898d7113c63544f9889a13e25dbc44d176d0f4e1808d2684870d2c12142cd87a60b324facccd13e92b0e0098ac2957f15a455f4c5d8b6e317256ac33d15a92e6e1578b9a956b15ac55a4cad8c3e32b257ec57115f9301e6178c068d530d34354407f80f201fa668cce919a11e06024878087f301241fc43f780920fda69ac34b02ca057c037813b0e8534ce1d783b706b606ac3434d199226003c68c4bfd88fe1204344871f0e560fc45fe4d31816a0492697c6990e9534b625389209a5732240844d2984820c6a693c32106b22322692c05f024e103c293812299db2524676898c9a47136c32246978d2e1fba690c57d0ce218a268fc9890c89347611083ca9a3701e402c8109024934664898019002e1d0a2a2c5d907ee11c429885290386257a222c5350ad6151212cc069001a00dc016825704a2096418b80a7088a054c09f4d178122023c2f342b7856e2bd25e2c37905f12e6e0fb8b9a93e3011402484a08eb31d643cc8bc480c327c410582a700c200b41124d158b4e343c4f58a48938333344e043f580920fd2030c07b00c227c2689cb4117020212688c20b07160be265dc4b71975343e0f685a7061132ee08580db197534362d1887a9a170f1c1e482a718b134262d1863a9a03287c5e24ac3802a2b0a678ccf1131a19c406d8d011a07340c4734d0199e2263433880db1a0212d4678c0db0fe226343388cf0958b15ac29a8ac49a0f0f741f0896099b30bf40c582f89987330c3fa4cc1998233643f54ca5994a200a682c62b0c953296181888093230e3c32f4967879a0f1c1c38c588f87169c0f6896706110c161828cbf194a036c3e187bb10a232bc473830310de2d341c2866105f6063404282b71322340625988ea8f870c1465f8ca51a021f0c38e8cdd169a0e1433082fb031a274c15b89911a0712dc48b4d01896a329210ec21d05f133fe1a081ed05c133f62bb862899f7181431e4ca58fee0c1406d8cfb0ff61fc43d084a70c521fe42bb8505194933ee06d8ceb99d61fc2070c0e10bc533de2788522860b036c18287f10cd233c63fd8ceb89621fda666c045008e0bf2665c4b5122d32ee25988e6969b082c1ca82f8860b19a43358b4d060932be452830710a132ae2d18c1d0df932a6112802d04553116157804f175307dc1164807816a0bea182c85b060e22ba06dc0db060a16044038307175232a4622862899531bd46708936988b11a433588ae97530c1406d85810c522bdc3358b4c95ef12cc490480781b60c142c0886510ae32c4234c6690c51036e18280db0c56333448f8ce11501036e1828581100e32a406d83031955036e182880701b6331c254885681b7201c423861f060a3304234851301b61604314885d19ba218c33984d5197a168c31d8785136626b442f8af705ce3112403c30508d2201c5a6c4b30e39201e5148469060a036c2598806937726ec4318329108526ee196832f105125de0f28682900f0e84667891f100e0ef44bb8cf6900f247c17c820f100d25de4d78918820f02e4083471d8e3a215a403c919135e246a234c9bb0c8e0c142c0846912ee2e945b6862919862a24028820f192628642af82f905fa01241c585db031627042118085001a0fac02e88069513217c18388b29433083c2af82f905fa062c1cd49778b02216c48b87cb120224c418380cb041e160c45789d103e622bc49a862919a224bc2d182f902fa0ef44bb49bb860a160465d8b6d198111a618280db08d2216c4dd892e93a30de41a482fb05f2082c67d82b7010a061454449bb926a26bc183858119a218a2234c581174a2db43148ccd08d226bc430830719d126be30d85c30b4615a462285e506ae1d9c384c2f912e607ec63c446990ba0c1c45843058b021f9423487090ff6177c5b686290fd6200c3348305066e20143f3862b0ffa168c5358785136626bc66587fe935f2014028820f0ff20be42af861d169911a606d8ceb100a11a44d789bb0c56200a4ddc8010ffa144c2c089bb0ffe26a41f98cb693771fdc2b485c31006168c26a85e5137618ea4d7c46910021ff4675880501b616043f3861f0fee200c26a862b0b4618ec3c2878d136633c439e89ad0ffe15a44d749ad87e62b644d6849a88d3160423487e7060a273c6574469900616044e887f70fca1ff467588050a261fd43d0879f0fe6036c19b8cb708d21ffc396c3f3192511a626a862b0c7e1e4438a8a19094a1e3c3a3878b0e9e1e144d989730bbe0fec30d85350b961cb41ab846905f22e042d783e304160aa42a4808503c62ea2396cb0f0a360eca234c61b06ae0ea41b48bcf05f21a8438d81fb0e5a0fc42ab84690c92148a50cc08703560ecc1ab82f9170228622e5c61b06ce172c3264cf18a2632da675c7e50fee33ac4008a290cd61fac401833709aa33f43a7878b19e133f66758801145219ac3f583050fce200c3fe85a319fa144c3fa87a10b022c1c3ff830903c608945d48cb70416021459e8b8099fb28a433587eb060a1f9c3fb880309aa1f9419b8ceb1002036c2c08cf10f221c543fe8b070b461ffc29a85690a862b2c1ed84590a4210441d9821b154933c632285a30ff933ae2c08b66988b18ac2d18c4499c316045b64cd58ad22e225e0c4a912552e262d18c2096a716f42f3470990022e943fd46c386762832169c43f07d5) (ReplayFast.packedGroup 6 0x1f62298457028e241c03e827710e501f642a857300fa223c31889050b4618f43c889a30e2a1e1437f82c3117e1ef4223830106b22a544b18d7b181a0c3c14e8295004e07a4056896c828f24142b9807d111e18c42d1863d0f221c5420e814708aa115c21289010cd2198c5b2835714fd109642a857300fa223c31885a30c7a1e1437f841d05861e4438a8c0d0f1a1cf44d18cab03d207bc2b488bf0f7a111c53784250fea139414a8c4e884b15cc2b4807d111e18c42d1863d0a6a1e2c3a7854307b6114c22884551602239424d84ab11f9107642a807d111e0b0c318857307420c0466188730b7623f431089050b4614d431e87850d3211f447c414780fa223c2b98913084a2f7a03ec85500fa244c0a3835706ca21cc489841d120e186c2b985c3120a168c59987090f09109e2668bb0828f215403e89130c5615cc0a38425177a241c20e8873060231f462d4425922618ac2b9879712f631f431e414790aa01f40a3441d841e15dc5aa4147828e21cc489857318fa18ac2b9845308ae2ccc3c289b3177a241c13bc20f0ac5051e0c889130c56051c13b863f09922e5a13bc61f060218ac2b987850f2225bc4d9871513461fbc3268a7b1af6258c13b829d1ae1051e489861f060215cc1d085df0a26145c33c881301c6114c22a8a2911ca12ac24e407d88a6115422b8ba710e60c04485807d0f4a0ec40a38625197e23f43348901094606a407b87f4828f15cc22b8455174e21cc180890b0f4a0ec43aa88bf0f7a111c0a38963119225740b5878b083a32fc334890109b213343d941478ae6115c22a8ba710e60c04485807d0f4a0ec43aa8299106a0a5414e8147083a1e143c8896f134635c46bd441d8ae631f43224147817a06442128427083a13240a3881702760d2c0af407d8ae6115c22a8ba710e6242c3aa8299106a0a3c180807c9ae3009c18088bf0f7a111c1d888130fde02ac0b5842d83a625b203ec41d0c8e15cc2ef84271b1e1e9433489010b72107421284270762069440b834b085a07dc03e490b90e60c042b9870d0e1e25bc4ac897b1af6258c65f890b19f631f62d1890492170c043d280270ae631b445f87bd088e204c3f780ab03a61a0c334890118fa18bc64087248eab0c043d283ae86e70dcc3aa44e38b52138c32247bf8b5618f22fec1bd0789033606682e28b77114c22a8b788ae7242c22b84510b7615cc45486730afa17f22b9c9050b76242c22884570ae615f42ff85fd051e0ac43388667106a243c4808913067616c46b8862b12fa0d5c54688730fea0bec07e8d928ae7242c2be83a1120a16ec485845108ae17fc2fe8667121e244c42a8cc306020ac443988350ae616c40f686c3120e1e2c29a874f0a9211141ed8b0111c91e9622a84571b15020e07a82fc80fb1efc212808300fa109c20e83af07620a3c0d2825f04ce205c03787a49b3706ac3454d4983ee35226ccc1f70062099a216c7bf010601f421687a503ea097a6a9c2c91aa5365e22984550935365607182e89b23072c5b24b33866e29aa2ddc90b0b760ac42be8b330ce224046c3c45308aa36446c34d9391fa364625288f89b1f32fc4894d8d852e270a2ddc427083a16ea585c30105820d945854d8b86ae19926c4c71705220a5c351439d8c8e0e7224ec49d11f925f653d897d14d515ce2b9820f16a9361e24d88fc9b0b12cc3ff49e38ade11844f14d8385322f226c0c839095620ca6bfc33305820c0452fcd0f03da297a5e4c5a71a1e15a45e44d7d869231044fe8d0a9af70b0418082da9af3336468880849aef12cc4014d75956215bc3a7876b08c2178a6b9c281044935c619d8c5312fa28326b7c57515b1353e6a783089adb246406587fc9ad7247440089d5896624ca178c9d512c50ba6178860b05d135a6377895d12ca1e2c5484bd997b22ac26b3c7970c9928b630e885884b70d2c11e825b145a04e418d4d6592e626cc55e8bdd07da2e0a5ffc96f1366309c58fcb1f0c9d0a0614085da971b19f45ff4a33866e21a212dc34b04b62e32516c013145a2c6a204c411081215d41fc409d813a049a517c62b145d16561608ac884b708f40098a33069601c4035801913fa28ec18d818714a60e740f0828d04b616526b1c9290b4624926b0c861177a217a6afc5a30a95357633488449ab71f7433487c89ab322e433488ae9aaf220c33488789aab1fec33488049aa70dac5854b2f88462cba52bc95912f6295c16e40cd819a22f2519c34b027a28ca6a8c37b0631353e2e18bc89a8b19cc6a24cdf92ba337a6a6c4d51a8529de53b82e29a970b0c67f4d4980de099a6a3c4b310f1351615c83cc9a870d042d881ed1a8318c458889890c852d2e11d825c8d6704f418b427f80860f341e4827f013a2d2a078c6b301e134fe49f836510f531d619b8c749a7b13643224c0b8c56167c535863f0b5e254626689c28ba7246433889170ae2302c2f985df123e333c2e889210ba608443a0895103ea33641ab8857106e274c19b8a0d00b21e443fb87151a7706a464a46cb8d9606b269cc3570cc134de1a58316984f187c6134d27827a058a637c4b1123d30fe09e84c68eab187c3aa454580f61512616c303187d2fb619d8c2c94eb15dc53a4be3860e2fb23d9c29d18dd1d565f48be28bd30e943d94545809215122e2c5e90b8917de18387548bdf17dc2f74c13866a)))) (q (q (ReplayFast.packedGroup 6 0x33c42f98a311006089426a8834962f35f458ac20f0aee324c5798b1700920fd466c8b15010936f606b877693f30f7c2b789f91ae136ee33885710c5136e6402861d0ff120d60f18834946319e42ef8061063e1a9c4548755117e18746668a171b7203f451889e513d6127c0dd86530a2213040b04db992560cdc6734a17942e1faa6becd7d0c3618744934db7900a186c3ff45658aca1e042af4db588d62fe26d5cdab1b670cd4190880c9b63247c196889088a7114c16d4daf91560cdc48f4dab910a0cac4074bab81c62eaa4e8c9d1008e2f126d1c22f04b936860428d9d8a1a127a0e8c20b0109058e0af816302fe025c0e84d0386562092679c00f002e00643b74c09802e003c00c877e9557174460448559ad20b6a108c21113811e1e6ce88f480c32154030878707ee368455587871b492aae2598d8b0f0f33cc3c3806199e601844908aab19eb12d447a4aab99c22aaa679c061021633cc42a8cf507ee368c6818da19846316425a8cbe9a07340c67ac5811b462d9c6d58da313e221546d08669184628e42828cf49b4336bc6d18da10d931b244554da18b02042c6b58629066e01843058db109662ebc6d08d909b630cdc2c0885500c218144e488f7118632a43e0891912362d342d18d7119562a343c881e303de07a41478295053a268c1168c4f00ba059c4e94daf9b46160448f84691501368e03089211b4636b62598d21126d36ae2c0885500c235f465f84b308d22f5a6d4c5d5010933d624f865d03160a342a2808490ab15dc314885500c233d242ac06102162154679c3050de921562bb80610c522154338866719e521562bb86291b4621546d386691a05368e030860b129624fc49086a71b4625226d3c3f31ade126c32b80510cf1340e6d284b31a05369666588ea90ab215467e4da3975e36864c48d718c0a2b0242ac0610216189c6b8830510a935c631380610216181430588550cd6199c5838d7111ca2e9c61c85a30c7a1e444d18baf1b3f2454312887490ab1f7c496862511062b0c1078c930abe0be44e08cd907ea0a340068855010935c618f890b1ae222a2592cb2514fd367625a89209b2f24bc55a89309b27361c6ac4d91927e19a44974d8f8b2e23826c5c4b711cd35f66be89449b0f19d433589369afb18844964d79929619a449a4d71871e0bec689c107062d342e31188ee99cb24c4311887899870a642724cbf9236188448a4caf9286188c4404ca990ea188c48d4c8f8cba15145294bc79272188c43d4b7796ee2f1a63ec8ad0c4222ca62cc8ef188f18844744c3990f618944924c07928218844944bd7926218844914bd5924a188449c4b778c462dda5e3c87d0c4a249a5d3c87f0c4a24a25cbc87f0c4625025b2cb6512552dde310887696cb18844a1407d80fa35f25aac07d1af109fe03e827e967f01f459f496780fa259a12dc07d04b52d0603e8c8e967b01f468549d180fa2742595c07d1a2527b603e89ec964b01f461c4aed80fa311a544c07d18b129fe03e8bd4842701f410942a980fa0aa2007c07d001d005e03e8016919b01f4466495580fa255246cc07d11b1213e03e884e803301f400c4a5580fa2d024fbc07d13ed294e03e8b3c947701f451d4a1d80fa2872519c07d1655284e03e8b7693eb01f44fa49e580fa27924ccc07d133127f603e8a1293d701f452949d580fa27f2042c07d010906ce03e81b292d325a416d494d92860cdc459491380ae0f9c672490f94662202485c8e5066e2412483c8690c4622ca482c8690c4a22b2480c8450682252a0a0c15b02ca130c0a048fd80e209745be803302c923e64058625103523964408625125522fe50a88b7068220ba454c1f3180e0c8445b4755992e209419b880e8d4f2bb44a545d383d21b42030c07d0c3a187c30d810b0c0a182c03087af10fa21dc43a85770ba62db4660886911020cdc5948baf101625743c58b6316661324686887f0ce22c5c0d985330a5a11d452a45d38c3e1a9c030c61b00c2246c49c85d31a4225044a185a30eaa223e6708873896a23ba3aac61b0c1622cc5448337166626245d745d38c36018449884998966246a030c10b10e6018424c8c931a420fcc48e852b896a23c224cc07d00c2042c4398c9314ea15dc1078629199a0be466c828d010a17b424c89d5123912661078ab707e615dc53a85f319520f642e983bf896612d4475406180fa042c43986470bbe01843aa8c9314ea15dc107858316da18a466682f905fa286414684991af206cc2f681e3077614ac264888f077e12d438e43bf896a22ac1df891e911f229465788f3077f0cdc41a43bb813e0294115406180fa177c08588730c8e29d42bb820f0b061ef43148ccd15e60be455b8cd9167e01841dd83bf168208ac65485db012a0374597816490e701f46498577041e2b0c02483f513822ee417c8cd9001a0a3404288558bda01740fc82af045520d63058817964a0b6a3fac3bf05f51ef62ba8bc68f4b13a461f47558aea1c26314857500a11b4e065891e8b7726344a345738c16158e5eb83b6894715f44a0449d956a27ac2f1445793d2343a03ec07d121d115636b8bce88a707a4627445186662532223c1ab084b0a741db441d837a234203ec07d1152361c480867519c2365c6c888e511fa12bc3fa427781d230b20f8c0090da607c203ec07d066e21520a3c5c31841) (q (ReplayFast.packedGroup 6 0x3166105822298ab0ec41d7808f05221b2a61fc0d9187d035601380d4987f035c3bf4c1f83c60b8260bc05301b2305a08fc059023d305e08e8bc7835e31625ddc1e3045107465ba81d105ed1a9629d85c90d4a359a5d3c1af02b52e5e0218c1e96bb004409d8b5d010905060a0818702b52dde06c877496c302ac06a413383ee1e0a059c13301652bf60ca81a10d0d033606682da95f301bc3c14ae1942a218c19d88289447288c4248323105128c661788a910c528b666689ea9437035c06c877c9417035c06c876e9403035c06c878293431c541d740af8c560cdc26a863f0f22268c3c289b305b60b8c05782c501a619fc34186a3179e13dc5874951837627d2485c33505c505c60b88c16881700b401b840a920f06240c1815a842300541084905808e28b443248e583d219fa3fac05304451ef6421834d1049047e0dd811e8ec716ac565466f80b228722f7c1c714aa0bea292c20f168208aa21ecae10c791006029812685a710f4276421d841e0bda030c1c7036a0212023c2d300c2011c67e87630a4a17bc31481cb043a2ddc2828c230a6210041fb421d839618a41c2821d0cdd17be16980470a4a018467e87630c5217bc6548ce5145212c44a845ef870a333417d8a0105f2198407e80f90516143c042842b038e17642f783ca8a4b018467e87630a4a371c1c28a3900c21fec03087f70c0f18a42c086068ec736dc6be8af901fa18a466682fb1566295462a83f68c3b06f440e404785a6018433580471b6e35f457c80fd094201241fb82fb0fea295402d8124808f0b4c02380610cd619cc33a86270c3a2ce44d08b608c3b1d8c3fd87f70f7a181e25887f0884f03f450d40478cea19ac303804700c236e45188627199a109c1094607926e18744914427884e181c30e88d5894a2482305c05b024d181e0308db9038e182c496891509aa12c45b188e90f22016c4d18127017a0b840f182b6808f19ac21380611b7228c4196834103e62f140238213038e2354480861d1071109e4a5861d12550f9e07b812285a70f9c1698427120e2ddc3038a2919520fdc4a88c2309623392303c66919ca181c4a884b11951181e65783370cce2e5c030852516ee2f1c6b8878d0e7a1e2c3a787910b46181c472830110fa0c242b488f983c6150c65383db051e2eec58048e580be16044d1860b05b630fc0f18a0b194d14963f386230ffd109e1f382d30c8e15dc21389050c5222ac3338d591b4e3712213c57707ce0b4c485862911f223942bb86470cce19a457e8dbf0602175c5d38c3f0f22109c2b98d711b21109e2928426987f27c4305871513460b7416d80bd03c630e40c883b7051e08b402c81191b4130e6090812701f601640424c0786c20a541d744278602181448e891911ce23dc46187c11ae2168c2b78461084e1e4460c8acd03c607bc0f487150b7a0a3c14e8295186615742af822d0d0e0824029868301520f625d3cca11af12bf60308ceb0ff523e62bb862911ca0fcc57e85771b4d23962bb862911ca191c3348dc1180d23962bb8061187e2394514805f08d2199c6cf8ba7187235c42eb8791134623e41808877094a21e262cc1bb010923e60308c3f0c0a182c59482dd11f202f45c38c89024601140424c3f8fce18943fc490b8aee0f9c1698647066e242c61f88f30c5236bc2588d78987f15dc03083f3100622fc02f8adf08d2103c21a804d188a2bf423d49519a1621ba2b9c6670cd224ca213c6050c160b6c2b9895d0e221e2c619863d084e18fa3c4c789187d15ce302860b05b615cc4ae819b03561c443c583af0c7a18fc63683610b522542292c6050a49195e32b849a980f355c312892297af31cc1704bd58b7a15921f3c2d307ce2f545eb8ab3106a18a25ebc3e717aa01843fb86290b0220d43f88c2319312f561f38c6107ce191c0308803142e35543138061060a181430587f709aa18fc3c889a305b6078c3fe899709621f8c3f88ccd169a28145b2c05d055e08b2502c08514a62e021f3c6070c0a2c1c63e83e70cd234843148a29180e2f545b28567197e31642d1833707be28121f3cb0717ae0f9c5148dc09b9333345298a3287cf2c1c33380611b8e189c5eb83f9197e12c462c805f15be103c026803507ce34945c3847a960f15dc3148577160d371e3fc86210ffd371625888a49b8337046e1c4a5096223a26e0c9150956239a5c3c05b170d307e02d8084970f06ec09345dd983e18f2169c2d315f228c430385770c522e1c2898d211b4e36fc30f893f124235e435388f50bba25226dfc60710f621d4487888110de177443f4b8795f215dc030876314622bcc2f88b61970e2d8449b4b878c3e21e458bc87515f712c443745f18aee18a41f9805f1ade17c42074af995f6186c30f887c94632be430f861d10ed1d8e402861f0fcd17ce0298b87024627dc019822285a70b4c2f9876301fa2ce466689f9953a2acc10583f713322d223b1cd211afa15dc1078583192606fc02483f50aca0be466c805f051a02143b181270bb60eec01985ff88460fac58045f385a601843038db71b7234843fb8803142e1cb43fe88010fe217762d189f885a72c5c2f980fd0942012441a8af3153a0bec24f820b041e063c1fb8511010a0aa42158473194e1774580803705a617fa41ac5770b020fda2f9c0611b6e15dc3fb8a75041e20143fd862915e6) (ReplayFast.packedGroup 6 0x23fc23e847f0902248c6e9892f0dd21e14361859f057635ec2e98b328a2f0c0431582c116520cdc1b286a50a4e1ba438687851af6258c28b8b3316c6009c06284cf09ba1b4429e81d30d561bec585452785820d944b789b30d32153c585451b8dd21e144b1849116c5145e1b283b118aa05ac5f589ab184d124e1808335075e0ec4603808f089b065406043e78b8625cc4d98c4c859707d41048226839f18dc1908bdf177e1e7414e82950e2a268c38283b105ba303406886ca819b337c4cb40c18d461a1c06080cc81ab073c42b81cf1156087443a8365123e230c3e0810b066e0b041808dcd05962454517879d13461bec4b182db05d6035461342cb843a073c43a88ab06020b0448f833706ca23dc46187c112320b2c3868785075e0ec461981ab0a2e2c2460542cb91560c0448f862b17fd073e0e782cb10960c7c45b84a5115a22c426a8b630f22268c315821d10d20b046e28a2900be19e42f888b30a6a1dcc2448cff05c220bc0f18ce48597073c18f821d059628a433c83e710c613542528b630f0a25bc4d9884706ca2c3c27888590b02017c5ab87ab0be2127c07180fb0552342c65389c703f61c2c3ba8215195a00cc0fb828903e6049c226835487cf0b2c0e7821d07ce1294657887687cf0fec18f821d092e0f9c31584d516c61e14249830117fd124e10e83fb092e0f9c18f84d516c61e4438a8785136628a433c85f100be21ec43e851b06ae360c249882b19ca376412b8b570ca60c72249c53509aa2d8c3c787470f161d3c3c889a30f0a25cc2c0805f145207b42d8854907b6124c5808adf05c611642fd83ed075208ac29181fb0c92155a28dc9f10be2160402f831f161e13c428d8b57093e0ecc07d828f1a16329c4e3870b1bb21de410a8355069e03641448127089b054418e43e787ce2202165cd67195e087457d41cf8596212c16587b7043a129425888ad114a28a402f85810cf217c42268ce5056207dc0fa822b13fe085407b812300f6020409280d7039d113625288ad0962229445885f1116614d445b882f117e28343a88de085972b541b284a5096232bc431885909aa0b2c0a181a5067a2bbc3c2879113661c5458783b309e20a3c5ab844d10a2017c2c08ca7138e2fdc0fb89fe889b2144514805f0b02329c4f38033006e127c093852716010b2e42c880905961eac4288a2900be160433c8ce503ee07d46ee89fe85972164431862b06ca20a45708b630f0a1e444b789b30e2a1134587864d09e213dc28d8bed07662184147826f052e1ea442688510afa1a8c02f822b13ce127c0fd801d01c60b2c1794caf896212941b2830107ce135419b8b6312db1e143c889b30e2a32bc58743e786ca375c412892b11e628a402f85810cf224f44b68ce503ee07d450d83e70ef925b648687d911b60c041b28843117e25b40f6896f1af62c2c4ae81fb0e2208ac14783ae9baf06941784ad5843a220426a8847121e2d8c3c8878b13461a543a78dd7094a202c43b80d115aa04a443d84b110de28a402f85810cf217c443e85351bc220ac1588ce50456078c3858b11063607ca6ebc21d11021354423890f16c61e2c3a78dd710f612c44378a2900be19e42f8887d0a6a37846ef882a9bc3160402f8a2903da16c42a483db09262c046a685fb03e6271c115870b042a0a2418a4ddf99ca37646eec0d707cd2d7e2b785a708c22d7a178c30105e1376e2bb8af292db1ba43868963186603144b642bb81a60aea226c44f089a19424b6c33306021ba438689631af60ebc06981e5052e0a444b64bad8b862f224f1c1ed0b4e0a644f18bac9bb307dc0fa87789baf129443b4dd585462d2a6e9c96f13662c7c40940d583a603ac06a4dd189e22d5a6dfc3151b7e0c6a5ffc36517fd373e0d2833d076137360d284db1b41372e37b8b271025371e0f1830897c331ac5f0864c9b7f061c09f4dbd827634a400b4c4b87da312a178c33501a20bc41d84db9809a00dc2064b6b8c6e07ca174c9b312de0fcc52380e305d20bb40fd861116d61932261c0d70985368619e8da09b6f03444b14d9b8336366a6d0c98116c5367e06c8dbc898703dc522409181221b2a169c06f02ca056c01c84c305a5364641e83df1065360e1b2835f10cd35f60fb87428807100c1fb4d59839e049258ac4a71159102e25388a4843b08742058b151246356402f88eb1af3129c48b4d59843a102c10e8b1507f2245c6bc8d5911d535e610e8b151ae3129c4914ce58afa284258acab319ca017c1fb421d999a087458a4d67896221426acca290b022b7c579804d081e00dc2fd8ca69a4b129442c440b8816017c1fb8ab31b81102e2058ce507f23704514858115be34946abc0350099339607e8ab3024a20d41fb89f5093e01e405080a30a2208b45808421006e0faa205cce50816017c6e0440b99ca0fe46668dc10b02102c5794d0b8afa342a4a8c97b15cd087610780fd15662adc10e8a030be60f62205c951081601324a8c9510249339665f80d719c935562e18d829a170aa41154ceb8086048a239c57f08e5339607e8cbf1566280c06c83d892d31844306896888e711cc2074ba782722e9a65fc0fd0246048404d89f4995f146c1d84ca983ea088c15182af0109102e07c805f055208ac11682f5081611cc5194325864a0c844044c9990b20cd440d4c7d8016014c60b82a303ee))) (q (q (ReplayFast.packedGroup 6 0xd943d78357074217c410b86c9024e048c4cc81bf05060c7418a80b91bb20d52364c21703b600cc35b87790e1602dc18e45f186ca17c436446eb90f615dc35d887c8d93348443f87af0dd61b2402c887b0d7621f41068209133202145ac87788d93348443f87af0d911bae690887f0f5e014c364c1271332083443e86bb10f517c61b28d2110fe21ac3d6862b06d20d5c1d080bd0be21b2402f886f10f6168c632856f07be29ac231845b17121e2c635873514951b261b28d2110fe191c35b887d1a7e1aee2e18cd48d6f1ebc1068209133234c43bc45f1817a0364015880b09c218fc3c8878b0d2a1d3c0a4812908d616042bb886f10f621f42d18ab488d708b418b831d04a60d5208ac6bb06ae0e9c15a811505f60be407a81db08d600cc344446b9a42083c00d86c90eb5077e2538850822b0d5c15a86b70d120d7c0f9835705f603e407a82f916ea0e9c32385f1022a036401883150506021469086eb03be0abc1338b3708d616e2375c42b16dd1ade1ab82b50d120d5c17c82fb01f203d407e82b516ea18ac1d183a707420454375835501be00c46908a33041e23646228ca7166e159c22c86b70e3a24e42518c6511dd1c7625388ed135e23c235bcd630d6d1bae1ab82fb01ea0be41d3864701b217c66908741041e006c2f886c9935e1db235dc3a706ae33c440082f9041e1ffc4d787fc8d6f24a44bf89268d132dd451980590392049a329c43f00710ad632383a100960ad442d45fb834e1a8a2fbc2c903e50ad632383a1056917c61ab8d3f100e1d6a135c26b04de22322dac7ff0e5a1fc22c2c22f0629154e46e84fc856b12cc15a451987aa0f3c2a488ce88670fcc3968561148e211c0fd8d94856b012c06a87e48097035402586c90fd5058e2d48c6a811f09d42a9404b81aa023c3fb89170e3a36bc48f81a9056a0d5c1b2835f10ea07cc219891d02c6078c025883703da2462025c2fb01c6339402585191032031c57786bb022514665b9834b18ba1acc3e741638fee245c38e8daf123e0ad41b2887506be07cc1b3836906ae23dc46187c11a220bec28c895d0e221e2c2728aef16662d8c14788190b2e132426c84cd0b0a20dc0b1834b1b3202d406e4585913636320b1c8f70f8220dc4ab834b010e058c09c8a128a330d9443a83570fee23dc46187c118ea2f3c0438a13170232da219c08f01aa1fdc48b871d1b5e247c15a836510ea0d5c2ef82f91232376c0fd85a30a32246a15ac62b11ee230c3e08aa7134a1c3438784f3136625644bd864d16662d8c2c284330e561c9463a80af0b6a07940f582b50d1116d639285b503d207bc36882b5917a02fc2fb40af8b462462047c08f015e194c49a8933056a0d5c1b2835f10f207cc2f881e30d6e17ec41d46b785f6038c19b80cb060e339402586eb103a2f2c270811314ae1ada375c34b16e631743598c088be30d9443c8357066e032c1838a8b0de21a442f881a70dd602345f981128be30cdc4ae878b16c6133c59984330dd226cc1b383690c561f2447f868b180a1d142c285f10c950ad619b862b12661f2c3e488cb11fe032c18387df12da2f8c545896303e6078c43c899b10760ac42e989310b9232541d781a70332255c2e5879712f62ccc2cb82b48b930cdc315870d0e1e26cc4bd8a570c9a2ccc26784dd0b9216d40f786aa93370cdc183896d0bf62a2a4b6c3370c560c1c374895d13661c443c5864d192a0ebc5998b6304de069c0cc84330b0a133c60247df903a2f2c3d8c4e11b410ad64f582b511c11b0e26787168ca7023c25980af81aa1fec4018a171002194c1ab836506ce1f9c2be8cf1199a02bc1af81f2815f1d0425287f90f3e1fb43f98d1105f62e04080808505521dec043804f133602ba329c4d516c62004678896c811f023c1ab83650ca6177c49a88791bb624bc17c89310b4607ec28cc5c30a322cca355c95914ae0b742678bee8d4b0cdc31580cb060e2a2c375895d034e1e2c5b18c0318da1ec2329c08f06ae0d9425985df0cf203543fd88030fce135467e87fd05f21ffc0fd8cc4811f035404784b3126a18ac2ef8ddb125e24c42d18bbd0c93287c599408f8fe61fb43cf87fb1006285c31584d516c61e143c8896f13661c544d1864d0c9e2ef42de84f70ffe29d466087e712c6023c6bd45fb83da24ba2f8c4a909f9174e2bb8c848a4f2ef432687ff0b7a29d228ac61105c1120631a84f30c9d0876619848081ab035443280d51296248449b84d511720874441891111be1f7435382c106021454387895912f6295c6bd863f0c8a034c062862d0c5e24fc21685d28a2b03544908937096223d4252892d043a220c45c83010d4e252c3ef85150f22268c6bd896303c602f45568ca700be2bcc64482a88a2b24dc44188b90602135448888df0fba2b9c31f8645113e18b43178515108a24fc2d785a318ee2524147857b194e017c0fb81f5045617c43a18215098603dc03d80811ab1145661984d50c8a226c2d984819b1231da216c9970b62347a047c027102602ac18083af07621fbc047826b0859035606a885b01aa087443c88af126a245c31583650f92232c47f810b06020cdc2408517126215dc28a852707ea14f4374870d1af629ec2abc1e30a9f0a3c653453d86ca25bc4d98b0b0c9a07ec5ea4527866e0c043158bff0a35120619b8301058218ac1b287c91196) (ReplayFast.packedGroup 6 0x1e144b1848b16c503c606583370c56170c5de879d0f2e1c544bd8a57075e03c41d8467d924a150625388ec89cf18d4319860f058214d42b485c30196243446d87d900a20ad428984f1095224ac61483fb111a1ba438687330e961d9c16f890f092616942a0867d09ce1252487c5430bca178c1f1829d171922364b783e718960bb2443c2c1177a1e743cd86fb0e520bb45648abd01c6264c49545fb833217ea174c8870b4618ac0288a6b0f0a1e443c589b30e2a268c3a78be9111a193458783af0762171c2f084f1053a06641ea84b50f620ba40658a8b12c607bc0f487ad189d0ba6423885105d23322446c36506ce0da442387ad10d61092443c5a30c56170c2b4853503e20cdc4238365177a1e5c3cd89e90e521cf455a8543157a178c42883db07da11642c08406900f0b045d747b18fa2234c42f842595162ebc0f781e9117a313c2a98424874b168c315854d0ad214d40f88337074a35843cb89e912f6150c247863a874b0cdc1b283a5135e211a3d7c25b143606fc1a5812700a608d43be44df81a2113439d879d177a184430786330c6a0b744ae8711075e0ec414e8295032a270c1f184df0929113638a89a3075e0ec414e829508991d1625388ee8e6307c418f8337067a2b843f2880904b606fc20ac7df024e105402984550ee907c62b485c30b4618ac53583750d7630643c2829d052a11244b989b31746193401f81d306ca07c2364c4a912511ae62d18c2f0c791aae0d389568d4b374c374459b8626056a2c7c28f1341154e0cc8bfa89fb0d2c40344f983b2080a1eac3cf07aa150a22fc1b302c105be31587850f2226cc38a864d161e0ebc1d885c702de0a74365441584b605940af806f02761dd211ac13b08aa057a078cc03099e0a540cc8234800318ac1b3836900020a745e7868b0e8a03c45d88b330f0a26cc25484fd17b908d65d8829d0d461b6c14c87b30e2e1e143c8853b0b1e268c11a82c5175d03c606584cf09f22dea000c36906ce032c2e1862b0002105426e85a914ae1904254879708be154c5ee400186d20d9c35280cb0b36069c1db870f0e2225ec1d68a570d7231b4000801f099e1a1425480f10225166e1b483670d4a170c3158bcf0d161cc427c8c710b3631b4610878d0ada1cf423385e689f3032c267863f0f221e2c4d18735175e292c01488bc88b7145c5de879d0f2e268c4bd8963091618fa22ac4e909d636f21d6c97b18da1aaa1d4c19d0f61073e161835f039d07c622a8200826f01545a140f38afe0aa4079820b044902ee07f8137017503ce2bf82a915ea0212028c051060e042c06d8ca2819f15bc37540c39332049c090805901e6021205cc56f0b460f7c36a84e1067a1e2c37587350e9e150c3098539092a033c06181f10d062bf45f64051856a02e41d486c913f2191c6dd85770c52266c4d2897f0b4618ac1d6899d00be0144446845b06021eac235822b0abe0a3c2de8a070bb619344cc84230f36049c39e8c690bce0fac22c8b0088d715dc3d5862b074207ec10682091332049c09287df01c62a6c05a88090eea042436a803303161e14235896f195a212222dc62b0b460ad41d087ad10d61ebc423890f16661e143c8878b13661c5439a8b0f0c9a16f42e085c70abe08344cc8127017a1adc27c80d910150eb615a857712fe36ec4d2899b0b460fec1ef856f142e0c043d588870b7a171c2ae855f07ea08341048999187202f422d87df075a202453584e10f161cd43a78a1f99221252443c62b0c9a221c3cb83ad17a1285e15a8577133636ec4d2856f12fe18ac2d183a10f5e211c4878b330dd6129c3c281ed111a26cc4158b0f0c9a13c42de849f16ae157c07d820d04120214622877893f30e8466046c987520ad469089a50d92217c180887c934b2184180887e8d9302e41d486c8933b21bc18088508d93266c364897e93372174180887a92ff218c1808880911b2164180887687530ea415a864707422234140cccd041e348459c8c930b0615dc1fa81bf0c52017c5dc8127143208ac1408c6916aa02942ff488d875202e415a888d1a4233344b683f90f9e23b447888f30d9223ba3e7c58100be2b7c6dc804d194e08a401a827d0f9d25b607e89f8911b0fec1fb83a915662234253892a911b1c7415a8d210172223446ec4a712492236364852689f311f4270849507c613e40d0829d0765116e1ef8853109a1ea431580bd0fbe202436a833d0f0a1e443c58c6513661c5439a845b08c60ecc525819517c1201e5868a2c8fbf035c5bb47cf9332048409380f9172d1c7625389268dd70f7c2d18c1d1abd1b262b485a30d911b5619e899c8d9318ac4bf83ad0da91a2608a892a8be3129c4784527894e24a21e8c3d107aa15421d4c0b90fca200c67888010c560cdc3fe85a3170a149a141c4cf0c7d02e61b280b9050622021d1c86f094e21da141c0b910060d5c15a82fb05f203f407a892b0e821a24107877d07f200d456f8115894e23ca05cc35f03e60e8c1d383a906ca0d5c15a83a1022a33043d78d2110fe02e4375828303c617c4364805f10de34345ec887a8d9308ac0938999037e09ec1518355062917c614181e30dd6211c05e887b0b461aec535887d0f221e2c3c689a30e9e1cf41708ab10c2a21bc2af85490b7a0f6c2f3845915fd0a0e375822900be21bc43d86bb0ade2e2453e887c8173)) (q (ReplayFast.packedGroup 6 0xa0402380010742191c06a8daf123e246c328cd2103e224722fdc5fb10ad19263f2804700021fda0f8c61b03e10106020803f0aa918d62bd83f71565188649580fd1005037609d831301ba00cc5364609971e1db22fdc5fb0c8e0004023861b0c3e211c42f8905041e15dc2b083f3194517ee2fd80010c3e186c3238047108e217c59c89048bf7000402387e48be702442f545e181a20cd44b145a587c6169450f44b988fa12e22e4c61f1b9509de1818276889b0cd422644218602172212cc42104b1146e180851a8b9715e456e44b98c122ff213bc277097117260238bfe84b301e412c458f808e314229ec5691a9d12762b6849c8a37011c34b409188920242216c3410859145e1a58b5c89cf002c2f944df999a2d52249c25b1a6911ce2b48d1488d7011c4644235869608d222dc00b182d11560098ca884ef189413b44338af2244a1e9c04707a510961968d40882b011c61643e7869611521dac05d08e50ea63108ac4874b0d2c6de4369808e204a1b3c0470fdd0d7e02c8222858f031416382dc85d30a740d0c1a1076d0b5e1518084858b069c14e83b4856b2ef429a882c84d70e8451841cf96ea28ca078c4a710b1030e25a87e4817312a443b405186ca18ac53d83b104d61aaa000c0011a420ad2000c001128e24ec430862b066e02e4065805110fe03c4061894080a3032c028836504ee258c35289288187218419b862b11ae24243ea80510186073c374895d13661c443c585cb07622ccc5b1859f0bf616bc36141cf80a2218406183a91046333406583370c56235c48487d517c62ebc54581f3058a0b1c0f181ed03de17243418841075e0ec44f2834b051e154c13385cb0b2e1922061cccd066e18ac46b89090faa0d5c1af836706d20be40f9820b018625743c586d5141a2ccc5b1859f104621042d784cf13d6021c63840c3866e235c48487d5175e2a2c16281ef189e021c5098b810d9102e619b862b1276235c48487d500a20ad432383a1100202e44a0828110fe0b0420a86e90f0a258c6bd899705762ccc5b1859f018a07a426786d08173200415a854d0a2e21fc666896d12520fe43e785f08003014415a8513017224f43e688cf1206217431583370186032c000893901e221ec4b184150dd103c62bb8ccd041e0be466c855f06ae0a3404285bd0c9a17b43ce81e313462b42000c33701e20d9400040f1866e18ac0788bbd0f262fc2061c85d066e18ac02882b50c8e0e843fe80c312720a0443d84150a35030e3fe83370c56240c46787cd00a20ad42898647018621ec69f845a82cf122c4b140c38a9a33344b6892507f21f3c2a040b9874202e40618167128615dc25a88f3095224ac6d3862882cf030c05c80510c56168c0b3833716660ba43c2879113661c544d18be91516078c0e7864d075e0ec42e3828f0332174c3d841cf86ae0d9c1b482f9041e1ec20b3c0c301720ad4323885f0aee12a442c84b50e122142061c0b900a2170c1d28863018622041b2888709ce1944254879d0f3624ac37d87291026293c55e40c3856a02e443180cb1aaa210c3ed890d11b614d42b485c30216014428983a101860c7c3aa8a31148229444f581b3055e059c1ab81cf177a194430886330c6a13c416b86e90e961d9c16f84b503c6363c48742d78ad225cc1f38ba307da07ec24d8bcd16ba27020e7c79b096a1ca44798ba30b020b5a0b3c7db13d60abc52081b313ca090c5b986b31b6a228a061c90d11b61f642b480510186073c3ce858f02cd073e2e18bbd0ca218442788baf0dd20f9c1f6849b1781059e3ce879b096a268c39488f315162e8c2c08978818701441ab836706d20be40fd8ba30eba1c544d184248173014415a85130c8e0e840e780b90fb2236c48687db1006218c4a18577050222042198167063e28543aa8a31163206fc50d812700a61df4061813b13b910ce1b2857712de26cc4098b0b01c607ec2af85610b7a1944278849f07ea017c0928a071331059e1b286e90e1a258c6bd8a7b180e124c1d880bd03c60a3c14e8191024e08943658059041a059c042441597fe14f205cc1cf00a20ad4289862b0b4602e4599878513662fa420a846b0aee10cc0b784df1b0505be31585a316661e144d98be90f161d3c3c8871512de0cdc32683af0b7a17842af83d503f61fbc3d6816e89bf168c599879113460cdc315836506ce0da43d6886b09be202c35b805300be21bc2b786eb094e07b443b882b09862c643bc46b7837e049c05e80d905c61adc5dd44df866e168c27080c1053a06844df44338c56168c599878513662fa43c883370f3e1fb421987e688d718ac2d18b330f0a26cc5f48791066e1f44469887d08670d940b7c44d02dd105631585a316661e144d98be9066e014415a85130c8e0e8466684150502160c107879f02860be41ab816e882b1ffc4b6892707f21f3c3a240b9839e0ad43f2885f01720c7c19e8ae1101230bc0df8b19082902e61d08647056a1f94140884706ca15dc42987a9109a168c31580510a2618f44be878502de0a544b789b30172193458788510b7a13c4219805f08d6157a0e7c051056a144c1d0854d0e621f6446d890d0fb6200c43181cf1aaa07cc42187af0eaa209426f8365110225b41fc892b0f9e0452398c2b503e21cc46174517856a0cdc31588d712121f5402885130a2e11f44948bff0dd2) (ReplayFast.packedGroup 6 0xe2c00681c30bda145c0fc40b9851a000414b89491296237c3ee89110aaa24fc2d18865019602e418485350ad207a40f7854307c60eb43878c95075e0b140cc829508da257462743bf900e257438880b9082a039c14680011292237c48887dd0b6d0a5e0008dad051b118c1468cb9051a12a42e7428d851a2a0414683bf017215142e88505093e01142828513092e0a5c6118669191d1516282886311022c9c20a43bf8bbe0a3433385ba851b042c1df828d1ad61adc2a284b31962232c47f87c90f9615545a68a05160e1a362d189311b2e1bf468788eb03c620ec2c08b648a8b02e46588d470966201c20a80e7119623fc3e4895d08da1c44603428d877e141437d8c230cd2127c0c580490cba0a3404285450ab218a21dfc68d077d1b26333898c877f199c56d83be8d6f12cc497468d9556308c5d283f68aab02e43a9874f0e2a1e2c2aa466d907623ac497865383da2ac2316c0e307a5181616082c310cd180631886b68b6f301c2364593871e0be22c8c9810c7915561d883af03321b5414187b28173155400080b91295155605c83570aa915ee364814d0c59155625984a9052d13fe44a835910f111a61ac8880850f164c14385d8852f24ac37d8934834f135c0a440b980020e8405c87dd1222219446f86a7096624dc0d3835b06ba2f8c4ae846d1a4225220d3c4a9017200041ab8865096624dc023892d096a23d40d38d211292227c688872d0b022e0417c893f128a284c0fd85a30ad214d4238805d081e10441f683db0aaa25d42a141a78172000447a8865096624dc1d086f5125a032c35388df12221f74441836106c6201c378895d0d221c443c5846d129219c4237857b127e000446f89110fba1c4c0d383b7051e0a5c04686030c02211408985910b6e038c27f8d1888c7042c18240b98952181432984b3066e23fc46587c901720d6c1ae8be312ba1e2c234866c8173181405c865309660cdc183835700021a3425a88eb03e6248c2318d110b021d045c082fb142624bc08085a30ad21dfc622873103da35a454546c980da23646a4843911451a36302866d8966042c6b585731319194e3028cb08c5b01ac02788d903ee194c3a4460589520d5c37d85ce8ba319a467e45cf876a16ce25a88e888db1e2c234c283066e0c1c388878b0f2510be3c587b2876b160423442a98506258205cc0b905520cdc65842a98172351c1b183610742042c6608357055218bc316810b076a35ac65884b3100e23fc46587c912ba1c443c586d50d190ed633386610cbe173c2ea84b30f9612a4491850b0a1a3024042842f010e3012154c0b91a8e0d8c1b083a10216330415483b50966201c47f88cb0f922574388878b18da1b5414187b30e4e30121dac0b919610aa605c8d4701720d5c658810b074233046b584b3100e1f2c4ae85730f16198432f84a90c7a173c2ea89230b2e142c2868c09010a11b415440b9876a0d5c2d9866d06ae02e430286110a260e840858cc106ae00041b083630ba2201c374895d12de1c443c58c010daa12a4384868d0df623ea346c62f0c5a1db22d9c3570cda0ed41d0810b19820d5c2d980b98df602e22d9c35706c20d8c334851314721ebc63686d5050618f425480010dd61c2442c88fb0b662ec440381a70d1916ce47d85b285530aa44c1466d866e174637d8cc8876b144c1ab84b509521bec364873311d217443d883f9076a19b2364c3570df61b223d8c0110016004c254876e8f5f1e444d184a9100e2162336c66d0cc2197c2848da88f2731b436a876d93861ecc3934745894e21ba2d9c8c70f8a270a032c4dd0b65008e126824b00460192233c0db19e90ffe03a82790bce17941ff84668e13232c38488de8b6716cc32247338ae6197a398c83b1072357451c47138506167c4e184dd0b5e1912384c8c70df719a451c46eb8fba1f246ad8a390f891b5626e8c7e850718bc14146c397d218ac486447588ea228a0fec33d03f91ade1618c3d13091aae12d876c8d070d942fdc0d303d60b8a1b2c683117a079454341ff90be0fcc42c41fd866a218a0f8c0d112150146008800b0ef5012e17582ed03fe07f454b4001809601440b783a10bf6011c000891f123236bc0f883648733096c0f9414b8116052a025c16f0742012c000804719650ad62b482b486cb2e9448e41f18c56011c00083071582168c3c2879112de268c0f8891b073221d41b2836918b604344b1404b90ae011c323804b10ad1a9626685a18b661684395469783da194222fc07108bd166e035859b14d914ee29d85508b93011c025455383f6335a231cc631261108614e846318c909de4d9896f0c6e2c7c52c405182de191c1d08697008e0c1c02580010a261f0447b88c3123e24646d7862b0d4a246c1cc887506ca0b0413b89150b92258c6bd8997017e03240f486830aa6108438683b10332043402845538b4625f462d82950aa5172602386e912b226cc60885c8873315dc31580470002191c1d0804b1a42083c48e82f90abe168c1ab85bd07322cca352c047000207c448e80470c8e0e84690804a8d2f05bc65188568ca316c4389464980be15fc5084281806e0f5a0b7c6490bf6011c0008919123e011c000828110ea0c041b28647074203542898651123634842bb816f1239194619b80470002191c1d0865101a90a0602380011232011c32383a101aa))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c544823b1aa10446000892101722012086c36d061a09cc3264107868229da082c5a3195635a428a410192e626cc66b8bbd03f62a9207fc2c11651032606a8047109502fe1038454811b34ac0914077808a33aa027c1c900c20352025c3610522314a01dc8350935007e05c83a1123e007c02588571b5e02e405e810b08da215c64d80c9017e00ec1ab8819009e07cc46187c111ee091c08885b68077191c08580b908da215c40c804f03e600ec48a88c30f8223dc12380770b6e06440d48917139217441da8a3f1236239c080891900d60bec17c810703f605741d484c912a21d5a03bc647021602e40f9803b158624541618631103211b41ad835d01fe06a448b89c9011a1e0c03b891881ff02e40f9803b122a18c446187c111ee0d6c1ae80ff0cce24740eb86b9123103fe1ae835b021602e401d8ac3122a0b0c318846d123201dc3c180ff020219840c682fa82032d344e940ff988a04042be891c811b28fc0378b75169a274c0d982af08ea040448e40778172230c3e088f708da091c5a68c6305f60be448d80ff03f6274c04386a30d4219fc37381e905b61ba4377895d12e6259438883a90dfa239c15083b509ca245a01dc2c30c6202e446187c111ee11b4123803b122e06a42db835706b60d745ba874100ee199c48e8b910f0607dc0468a05020307dc46187c111ee021c15786a30ba619fc48d891903d232aa046c0b90546082c046822480ef02e401d891711861f0447b898d123224742d18ac1151a1e4414e89a308a5013e1c78d110226096c1a58ccd0d6628145c781010f05012e00f80bd0172247c46187c111ee11b4123810b10ea012c2dd8c9b1032013c0f9811106b216da027c6470172096c1a58077032206a448b89c9009e08d41c883930f06002c0fb82c480ef02e42dd83a11b5e042c18880b9122a03a403b83ac809f013c33040778696096c1ab8d39171e1e0c037804f00ee241c287407796fe349a027c25b06962e3c3c181f700de375457885090202274a025c0b910ea007c48f88c30f8223dc2368247074216ec0238daf0582012c0f983590b6e06440d4810d122e0bb45cf86f709922542025c0b9021602f42dd8c9b103201dc02581a9122d012e05c810b017a21d42dd8c9b10320b040648047118623dc12d8077122e04141ab8391072634ec1d6851b13a61c3438780e303f6021c157896f12b229140258d7b0f06246c0f1804f0aee089a082c34b04b62e3c3c1806f026626c4082817f02b504ce12d834b171e1e0c0fb806f1baa08440808d9d13a5040603781f7055e23840cc8a6d087e1f5a03bc34b04b6308c28286fb00921e941c88393058a0a34099401f8172247c00f8077122a12b40804113871e28ac1a58d12820302e403b8915122e0ed42aa407788da02e42dd88c30f8223dc123803b122e06a403b8667123a04042db835d085d040601d891703e60e3c6888a2b17021d0450981010f063114046c5811b1501de05c803b122e06a423685bb11861f0447b824700ee07cc2db835d131a10bc48e4077871e3444515866118c626345c0865f0202142c2ec8b73048204fc460403b8ba2308c1da83f6803f02e41d0891f0b7636bc22f8915095a11b405c891f0b7621d41d08daf08be245407483d303e6258c374896f0b2a0d5c3238917139234e4284801f017206440ce88190696096c5c78783001607dc0378dd513a60abc23a8296803f02e41d08daf123e258c374896f0582011c48a80e905de16541b1836112ba1c4437789650de21a443e088f7048e0edc08984af011a00ec4ab80770006007c48c86d90dfa080a22fc0b90b7621d44b1895d0f161c4446187c111ee15140d484e5192a0d5c2f4845f010e247433386610cbe14342ea89d28a8b21d43238917139215122ddc0b910ad0c463348cb683af0b0c02387850f221bfc38a89a3076e0b6c14e86a3189e1af40eb81d50d320c442418130885f0cdc4c2859b17a6257426c84cd085d16de1618631066e0ec4386870f0dfe25644bd830d061e26145388ae70c7a07542c380ad0976032436842d78bda0b5c112459b95ce26244c2457b8b0220ca2aac4af11cd1516282849f1a72038c235446d88ce02e4236891f0b622462236c0b9123e1b2405c8919067624742a2891708da215a2a2c91d12320cec2e8891b0ad2215c0f68969195514be0f68d7a88db16c466182990e1e2a344ac8611132d119e05c883688c7074c33d445f89ca111c2f443e783da11121dfc1ed19550eb61d8897106d1090e0f78c5e8173090c00080b907421a9c43242c5810a06cc157859a84870b145e082c501720c7c1358ae103fa20943ed83ad0b02090c1c88a3b077e2a02121c7db04860c5418b81f7047604e45b28084875b30a4162c0b9066e332405c8ae104d607f419b880904b61eac18f82c507590efe33484710a0a06cc29843ad81720cdc0fe88090f562b84135831f021612cc42d8669147214143d2849f07260a3408242c5871e27ac5288b73171e1acc18b8bb50af61dd214bc1f700de37540d9825d04ce09042dc843909d6228c297850901090a3609d83e7171e0e941c8845e8423142c24f4199809e07dc01c40b9851a000405c810b08cd02e6000828d0742042c14b84b31296219449b83bf110612d447a8aad017218a44a2820f0e5a160c1088c6314322f3466c89c109be) (q (ReplayFast.packedGroup 6 0x7562a6870a80ef153410a40518abe0022024c561001101162ae8008808715341fc40138a9a0fda008c5710011002e00580490086004402887ba802301144f887c70026002c00884ab0efd01462c0804c808b004c008800b0f06010c02280770f6e272c6708051096a1eea03bc0130022002c3c18043008a02e43d0812500ee06fc06f4031865636da00fc43b08f10026004891a803b1d4456040099286128c2ea88b3076a24c45b68567048a116422188990c620074004828f0bf2250456685a312710076318867b0baa22cc251863d181e20841a6883f0b6224e2004c5d511660ed4498801f039616dc1e5835708862264318885f0586116433d8b6d0ace128c46987d10f0a1e444b786ff13460c3c186822f001220fc1a6882101a204b458881e303aa08c44e58127016a037c00e803104c2165c2fa894118322b3413786dc8463217c2ea88b3088622643c289b3076a24c45b680470fa6027c202840314aa2874477887d128a129c2ec8b83124d00261ab885f0586007c2ea88b3076a24c40e5804711a61f4c3e88231046613bc05e80d3018a0484093800901c6027c36c8a5510fa13e417944ef90be352c49c44438cf6007c1da89310baa22cc5b685b710be128c0e58349068e208441f84e101a2110c1e585cf06f218fc43e87910582268c67f8938888711642b384a3051e17e43b18940848b250c00f83b5126217544598b6d0b6e072c2998531099213c435282451a3a217c25185d51166011c1ab85cf06fe18fc5108944848b1a942db83b51262007c2ea88b3039614cc29884c109e213244a1867b10be011c3e9889915ce1e143c889b313460914090818d0d420f2c1ab8b0f0cde2512122c899003e175445985b712860ed449881cb10be02f401581591622037c4af84ef06a6078c00a844108860ab41e5824504c11a962db83b51262007c2ea88b3039614cc29884c10cf61f4c4e58127031a02d40ac80df09de00cc01884410d4a0d4c4aa83cb014e098414280848d4b0ed4498801f0baa22cc0e585b70a62272c0c687d30d420f2c05389d48d43175445987d3167d19ee00f85d5116616dc1da893103961f4c1e68b3f03960f241e68b6d031608844e544a38baa22cc00f83b51262217c3e9831f12861a841a08343065a20fc410889909462e9c4aa8c428bab246c0008945076a24c42ea83f711de308c38e45d58b6e28a22e8c6310ba9007e48d87ff0ba2007c45983b5111e24c22dbc3b5126219d433485b68c1302f423545d18ffe036c2e845ef80be03f42f78b3a8af318dc05540278c6e009a251c25b0fa6182224cc4d51411109e02c8dc8876b15e442f867b11de12643ff83b512361294493842711660c0443e805f1571109e48d84a5124e12643ff867b11de15e442f89430d4a20841a180d1084d0ed62bc84a31282144c42f89391286246c26a85a3094a12c449388ef076a32fc43e86a510420d0c68f8db6876b250c42f80471166253406a80010c8a1e444d183b5057a35ec44c829110f91a960de8b448d2307dc6ea414d829a044a159c3cd07920acc4ea4579923602f434889430d4215e421384a5124d109e02f858109aa128c4a0851310be24e42d186450f22268c35288990d56109c43e86b3058233fc41f46b3868e0ab40cc8cda8d57217c02388b301aa000414883b51af621f2352c4a31282168c42f8d4d02fa20fc0f18ca7055a22cc00083b48d43217c19683410686226441f882101ae036435546919b0a246a15ec2c3065a0b6a155c349057a070454489d505550af61e483cd057a2752251c6911166177c25189ce8bfb0d241bc85fc8c1301ac03789d50c11098e54481130476053c131469180022514333867b145223ba33dc4b1123518d631784cd0c7517b601680a68bb318dc4e245d5865e1efa2e8c8731235173e318862b11320dfc4a245c9854e0f1a155c2ab078d16ee1e683c907062cfa2dbc945000222ca2bcc4b111dd151e103835f1b91151607a811f1b9114ee187899f0c7914561a5811302c1007e000801f1289143626a842c876b25140f1850d076a217c4a18939123624c426a8ca703da20fc1d0894d12861f4c15782b105462504042850b017a168c6e4864510fa1e4418086f28a1b06a43ff450b80be3222272c63f0d4a18f2257c5a30ade150a154c2c7055111d645488bf04b6367c1a5825b02ca057c037813b0eed11b602f85790451117e2b780c880cb226c03282830e49114e02382c30c6e1a6221ec0f70941075e26d81d6885f0f341e381c713a9074e1d08ccf131a24720bbc2ef05d605dc0774027821a009c531830f0c9a16340ea80ad046d02ae086802706d629646a98a630c9a02ac0e986dc834331b426884e313861ecc0d043a986020b043188a9515821e143c886ff0e2a1134606815d07610cc61988b711a050cc6431833110110db629a827286b702e400f8920862321544b4861508790b1631b8760852303f451540c981920a42150c6310d310a5e1a080cc8523263445a4253862e094c18e428d896a1faa139c54705c108d62e488b8844f18a42b88634842312cc3f540c999d222d43338cd1019232743f54203894a22b20ebc5ab068a19120d9c10b03530c1400f419d862a0a1c32f419986f62e720bfc36f061e05d4327415d853a0a54365413f8b7e14ea099c4d1075e0ec40ca87b28227) (ReplayFast.packedGroup 6 0x257437f878b061a2e643c94187858624d4196863106ae03341a6824711961f240d4806b0baa19bc49b8879015613240af8129030e14ec18780850b2e1c0c142895d04be078c15e40ab85860cb4318804715ce166c40b878512de1bfc4d980aa83530b0c196863102ca056c2648b948283003406c806f028106761c7819c82df216c02383a103521fec06a8935066e09ac499816f122e1864169881d0aee1e443c589a30e9e36dc43c8593041e37242ba892e85a7216c02383a103521fec06a816f019a096c1a58c3f0c3a23ac6bc892309861dfc0fb82d28c3b0d2c2858b87010a175c5ce4619926a09ac67c893289ff0a4443c42d380a601bc1698dd50dcd09ae135885a875303d4515426b83521fec02383a10d9203520b7c1a902de24dc364861909fe21e444a885b126a06a413588ff11961f2449983a9125d05a63188a950a7616440b4815c8753168c1d44619835205bc49b885b0ff6187449a88950c6209ac06686591266372448b892f055e18642b2878b0e9e15d232cc42719c9187649a88950c6206a43fd826b0742078c42d892f008e035415e895d0f161b2430cc935158224ca308c13901090336066885a85430b241504491838e2cd216fc3c7038e1752113c48f0c1a1522109c0590459033606682df10f2084c4998573044e2b6c3928916888b14d46978444842724bc49a883b0b56033416f8879068207b410988eb0ade35a448b8659019e1d3c308878b19fe1244322421383da24d42d58341008e084c06a8a29122e0bf46e486fd0ad232ac3a78d690c221e2c67f8577017a2e1c40e42138742084c245cd931451084e0f689350b560d04315837514d608543c5874f0425033616f883b019a23ac66587fa819b122c49987fb01b624bc43c85810c5207b449a85ab06820c442b4820f035222bc6c98bc5019a0b0c44a45b9837a0f2a16fc2df0917177c35e42df858224d441d893305be1fec181892f132e1bbc4b2870b122d0b7e49a883b126616ac16f82c1068223fc46587c909160c0414c836306c224bc0f689970dde257437187110f16245c12783b701121c4a245c48b10750b7e41d82df06020c0c3fd85b9091724bc0f68935126616ac45782c10682011c30e85350dfa0dd43a9874f12ca361c4d1878b19fe245c068881d00fa225431886190916190a30ec935126622bc16083410462245c3148d93141a18ac3c880cf134623ac67f870901a2187238ec0cf11d516e61808c7b115d0b7e160883b05be257438885b908a21db22dcc83b05820b7c3778965126a24bc2d881ed0b720c243b645b9925e0b0411888af0e3a0a5c49a42df926a0d044ca892e81bb20742db81c106fa0dec1a4825b00d603740ad851706261dfc0fb8a6c81bb037440e825b06fe24dc2db837910f20d5c61f885b0ff62cbc33982df0d5211042dc42df86060b0405e89350c3e078c01982df0efe1ba405a896f13662b245878b1d1245037640e85b700d6096c0e0834902ca145461f80dc84ab19ec3508255027214522bbc3430aed1e4e196895a85cf24d442d857315821e143c889731366268c16e83011b262ef41738cd68d1f1a3c170476d92661af64c6857399a215cc00089368353042c00081a9126d027e122843c812b081c3a086bd070219bc4e38061012a027c59b476380c204923b0c01315651d262db83168e67158402c866e8e6319bc1e543bd877a0bfc2c1466d806a049a32cc92f1076169c33642fd841e0bf417c80fd0cb21572396c20f00111c9e07c80848e4b35c4475445388a61d2c687432b86560b8222bc4570ead1c2e3fd8d0f03da0d0412385a30cda0854385895d0f1629ac05c88af0e3b361c314421386822b043c889a31a1e07b412385a3122e19b4385821300b61492385c7fb01b62a2a384c2c1168e33fa37dc9b31aca1bd610a84a28de70d0c577442f856610bc0da86a0802b005411e825b1b7d16ee2c183c480ff16dc042807f0789002e00585ba8bdf002c2f7414d80160532159c00b05651bae0058b248557002c15542638016098a28ac00b0a29013e005804e8227002c08946e780162f1a140c00b050110be005842e85af002c16b40f3801603ca36ec00b1a15018600580608db3002c61c45258016149203ec00b00f91b4600589668d7b002c5a046b980162cf235bc00b16551ace00589ec8d5b002c57646ab80162a22352c00b14fd084e00582128d43002c4aa43d780160f5a214c00b08511a3600589fe8cf7002c427441f8016107a337c00b14a917e600589f68beb002c52945d7801628ea2eac00b1439174e0058a728b9f002c35645cb801627f22dbc00b13a9021600580848b07002c59f457789c21912057c0af1239054e005834b086e1104037813902a6255447e826712a608ec12c80848a9b02e43c1446d818e0d0c4b142878a9a0a1a0cec54d0339002623680088aeb1534346457194f200222b2c5d300110b2e16580088ac3318c004455f8b960022292c525001115762b28008886710cc004455b9ade00222accbb9001113e667e800889df2c6400444a3935a0022221ca19001110ee6498008880b160c004440395b200221fccbc30011084e109800887ef175c00443f3935200221dac9bd00110836106800884c3156c004420984120022122c3f30011083e10780088467156400442318aee002210ac5750011))) (q (q (ReplayFast.packedGroup 6 0x3541b8466981aa1dc232cc0d514d1194e06a869a8c33035463b45e981aa17a20b8c0d502e10b3606a82cc8c070354362417381aa05ca300c0d51385106e06a841a8bfb035434245e181aa1c5a2ecc0d50e55165606a868a8af30354351457581aa1a1a2b9c0d51761155e25888328a8f01ac2db453b885e126a299c6b70cde2d4206ac0d510a511be237860285b3082416c4531885e1972297c61f0af104ce19e813284ef187c13b43ff84da0ffa296c6310a75043631b810c82ff18dc0bf43ad86020eb2294c0470c01144e1a086968a230c042f0450f8b4e194a162c61f0589142630f85d88a0f0c0c2ca4505866614ba281c303100d01ee3398ada809f01ec027433186160cc2280c5130cf113b628984ec88f7144c23d44ff8a261442275c5130a1d033629880cc89d314b406644d18a520332261c533019907260e480cc839b073406641b7836e03320dcc1b9019911de27480cc8397072c066447188e20332237c46f0199116e28380cc889f1424066444b8a060332224c501019910be28280cc884b13ac06641bf837e03320e1c1c301990e0633b80cc86e719c4066435b8cea03320e2c1c501990b9e33480cc85b3091402441d180222d9a06ac90d03a208c406a87f30c520b6417380cc81ab240c0e882310c5223dc02382d9019a13541ad891101aa18ac36186730f2e24244bd8d0886b7074447b82d9019a135422784490cd6199c4538909066e168c258864511c61e443c682fd13461cf44388d7b0aae179a0e8c903121a113c2258449008e14d40e889090b4615a407041d19a4215f463d8b6703a10b9e25988f685b319a433a89110002229a169ca870682299a128c583079504d609a891c846b04f469b41d1808e03540888234836300041ad41a9868e10ba0bcc3470cf609720b1c34703621aac3508b4a8283094433d410f95c61a3a06ec66b070a0f2a066c0cd0ff6043c06d8da4819b058c40e810f019a091c42d817903a221e418088af14b630541e683c501ba19ac5b4814105a61dfc0d4828916b602120d4c93502c62074066885b02f2043c0e888790602296c12388af182a0f141e680dd112a0cb46c9862b0ae624bc0d48231122e089458181e30e390b4e49a8163103a033442d8179021e074443c830114b6091c4578c15078a0f3406e8895065a364c0fa82d9044a0b4c11842d9819a24d40b1881d10b605e408781d110f20c0452d8247115e30541e283cd01ba22541968d9304120b4e0d4892e83a305e40b1881d019a216c02382d303a20b6406a82e70e821dfc61f81f700a601bc01c8659194e088c10586e7010a228c21a847685cf058c40e80cd10b6011c16c80d505a607441ca85f500b202fc3bf845b05ea2e6a16cc163103a033442d804705a607440bc8247182a06f42fe83c5028219bc3bf82071469074607a80d7023e151404281d107020352169c17902c62074066885b008e091c04081af01f2116c169877f187e151406a8c1514490b4e07c81f513f6151c1c180d482f3033442d8047021e0abc15688af02f20352135c2af0546021212fc06104162a7c4f941a9926a18ac42d82c10ae60b9c16c837482c7216c48b89350686050c27080d102c6248c65b84a711d628a42b981a919f215da0d4c92308fa043c06687910f16268c39a849507b62b7c021840510f20c0416088af05c20ab40ccc1e3194d058e068893509c20d0c4978199112a06a40b186290c1a183c2c0857d11d624cc1ef84950e6e12ba0d4c10f125e24d402385730bbe168c32287850f161cd43a7816f11d6036c2c081a91b0e18ac37d41a9915e2bcc18084fe8333043c49780d1126a1384066863102c615cc60785df0b461e2c21287350e9e078c0b788eb01b6160465382af055a22bc57981799b920c0443c416f87be125430984ae82c724d431482310b0215f4475892f12660f7c29a85a3095e1d444ed410f821e207449a8163112a18c442d82c31652245a0b1c85b02c624d4087881d068605bc45780cd068e0ab41bc83c70ac22f142b98d9303f605e43c2897319ae24ba0bcc1a91269058e0bc8935021e20741a1816f115e03341a382ad10f206643fd80c712c625743c5825f010e058c1e3837f126e18ac07f891682c724d41a1896312ba1e2c37489b311961f242b98d9309a2138c63681630c560dca12fc16f115e03341a382ad126a16dc1e385731b2606a661d892e833305bc4578061019a05bc4578187868e06620bcc16f115e03341a3810f103a0ab449a88cb0f9235141e683c51266364c1ab83790b6e21e40438163017a031c24887fa82c718ac1a1804712c611ac374895d13661e2c327864d09a218f40bc8162821f03340b788af055a050c1a6810f112a061c1e680dd0789061e066825b069a1aac089813b029e1a443bf410f819a05bc457834d03521ae40b788af019a0d340d482ad126a216c196810f03c60af4497895d0f161b4449b898d187624ca087c93504d6216c023835702de22bc066834d03521acc43c82c9030e1fec156825f0b2e1e4c3c2879112de268c176810f130909ae0b788af019a0d340d482ad050a1aac1e641a990b60b0c49a832d030e1fec0d487930f22268c5d78916835324bc49a85a30ae5061e066816f115e0d340a182ad126a296c20e8c2510b60d5c06e88950c620cb41618187017a30fc4c281f50dd2) (ReplayFast.packedGroup 6 0x24541f480f303b624a20eec00d00da091c0fc406d86560a9c04a883904360ea417b8dc9169a0abc17f8423087e01b41a881dc85ff00341f5421b90720cac153842705020f5c10d8223173609ac2fa82fe843720e41538427065600d410d83e70433086440d43e7924a20e4153842719ca24a410785690a6a07ec19583db07ce216449580470b46150c3a5874f12e61e2c63c86450b7a136c173899087cf083c19583db124a224c1dec92b003b15a429a85a30c6200742a143bb854e020c2138dc919b22e6c05f876e86570a9c6e4832b0afa24a43c08adf11d208c449282a7012a01641dd88390b4e067440d81bb077a1d4c3a789a30f16049c42c892b017a323467f43bd87ce21620cec1431252189c1aa8915033a076a1ddc05900f215f4494878115be23a41188925054e02fc15783bd173601a448a84b107760b9c0e482f51146197c49584590b7a168c24e43bd80b223a43b780f50776245217bc2f7054d0eee09283b989620722195c32b06f30a9c474891509620b9c314432b854e372402f832b041e0eec208432b80be010c20642f794161512153c095115a0004496425f871a021402c804e81772a7410580ba809f013c092421b8546316210cc6e7024d085e0298ba883b72164449881b124a20e4068811c838f129440d411d85861aa206ec1cb024d025606e81c70dd6239c04a80fd042d02560e380dd11da071c06e88e908fa214410d85250a6a047410c872303b607d43a08095178a20cc63d8385155a222c22988f0843303d410bc9f30ec5047629281c701ba311c10d803303ee047407c858318f623c40e380dd10a220cc47983410a4a14d410d81e30ad2343c1ba874b11ea25cc1c2866b0b720f1c3518352838f086c292805f0bde16040218db8823b27cc030811c81bf0b0c19540dd81ba03f410b40dd8dd603740e386ca81bb0a9c63d821b024e00cc05e821701f2160c07a81e30a4a042c06e837904322f140f980df04be07d44dd82f681bf086c019821701ea037a1bcc9c704be037a153c127042e03e42c182a7070a0de417a822b0afa086c01980bd042e03d40f1852502160d6c00580df063e1a2c17bc2f71a5a24b217bc68305ee0dd41dc892885ef1884253891e854f0d6c361421793e60184092821b042e016433782f684bf12ac505421b84be0a9c10d81248773129c48e421b8772097c1de805904361cc2153c3b904160ef415343b9877a097c00585170b060ee417f42a781f20bd4542808484bf0a9c12f46c38e2e0f2a1dec66b077a07ec103820b0e120184385871307421b0c46a8d928d870d6c1de81fb040e082c38480610e161c4c361871d894a247a361c3bd03f6081c105870900c21c2c389862b0d860e842528cce8d870ef40fd820704161c24030870b0e2613d429285df09562f743cd87290d86017c65387179916160a389c5250742282c3358ce706b6206c496892b124a136c662470b81fa2a84299470980c212443938120877b0ef411186eb80b21b2e33781ce8d8b247448c8819123e168c69146c391e223b466b88f48d530ca43e145258e6608c4292468390ba24f444b883d166205f230ac033024d151e42e893d112e20f459887928a2f088c12f80590e6114560e481b70109141e4bd868300c913061a580d7171e175c1c883930376145a21cc1fb06fb038c35e425984b60962153c2a700c10ace10a873884c722e429a8231129624840b184d510ca00ac30a8ced0962168c47a864500be1e444d18179055a160c422850b04ab02f467f4179845608b410681e300c22f5a0b1cd930c51054e09086d901f6083416b414d8b621b0a0a0c20f178900ae19683431202227c015882682270d6c159402b84b600ac211842b04820e943a1806f03ee05e2015c34702820954089814d0056346409e851500d61d22015c25b00e2058409d81390e8600cc47e802b04ce08ec21c80a70109044e0a0825b0926044c0a7813b1afa058a0a0c34702a6044c0a084411a32130413187890a8e056a131c1410882346423b892104b61aac5574141868e050435485b7055a1b120a0c1530226096c1a381e302820d5c2db837d06f201ac441815b017a00cc432874301ae02d44028ce315a61ba44b78507125a098c68c842509fe127a131c4c1093d054e09e81531a3105061a3814104c60f120a9c25b0276054c3a146c584b6099c0378b8f0e851b0e0f683108d7b011c57446b7967603f402789f4817703d406b811f01760212341c2c70d051aae06c80d70e8510d6207843508191a8e4c88bf517891346278845909a116862d08d3c8d3708243c1421384260212096c12d025e19ea34bc3890b051a461ae8c308d1f06cc3fb41b983720734042468b869a1baa2bfc631131511be2bf846e8d0f10bc330468584d60e4c332818904a515266bd86ef12ba25943c58a8f0a910c4e314835b1392000445542b3868e0acc1e381cd0b6d09665008684813708ec3eb8313010a028c04d8259007210fc133468584b6057c0b2813b15f105a63a3852281ab03540b444e581aa1392154c0d50551057606a815c80cb0354032459981aa16620d0c0d5034104ce06a81328b4303542d0467b81aa2582226c0d50899030606a80c0843b035410e467981aa366a33bc0d50d9512e606a84b8853f035414f467581aa34ca338c0d51a0d132e06a84ca86e3)) (q (ReplayFast.packedGroup 6 0xb0c3c982190f0a1e2c3c681e903de25cc4d98be70d321d3c39e80410a86068c49085690401025e049809703a20d3415681e70b4618c40ee87850c76135442b41dd90ca170c4d9810103b908662b485a30c6232ac37e832d0e961d3c426886512e626cc3b5820198ce0caa0f3c35b05ed077643282c5108d024e2b485350b4618c4197830b0b86144c0ee86510d76086460c87a904ea0dac1b781e701260bfc100430b865e18c41df886485bf19ac35686d0838f129c40c4131903e209404bc8090616025c1a98131104e19ac0e3856f145220520e3c8270cd613e419686310b460b0c02388110f4614d43c98cab0f0a1e2c0f481ef12e61a643a785431032068e29a83df07c612e2098c2ad048e0cb42d182c3008e20443d183a118761e143c8878d12de1bfc4d989a30e7a04340bf81a302620ad415e82dd0b8614bc202880a8347159c2b78569102a101440588190a061f8402f8178812f18c42d180470f26025c3c2856f0ad2205440c8a2905660d6c41380dd8df6071a04bc5a305861e4c3c8878b13461d3c04b82df03a2343c0d18cff080a0f6c05e880b06061f8440c850f102a017c2af81c701b90b7e04b83a1055a04c4413866b060a0b7c1a84131848e168c3c9878d0e7a1e2c3a7878513661bfc19686310586011c40887a302fe2f9415a85bd0b8617042028231101615c41b5850906060c3c25e87e1042e20643af80a902621afc36082430bfa0f8c6af40978b461e4c3c6873d0f22268c3c289b30dfe25bc19686310586011c40887a30742053415e82dd03a2078c04b882702fe2f9429782b51016170c2024097855a19ac1a883c706ae175418680971b450de61b581dc86a30f2434b83cc8657186c29a804117b618dc2e18be5157a0c9460d82b507e21c6c2cc4329868e2272192c4f3189106ae0cd81ab0af1023e13c808e864700d443b41a383da152a0c4c4c5031213aa0cbc1a3032e0a7a174c36305d903064d18715066a11341748c0706c6030217fc6d70ae90aa636a8c6d05510ad62f282b50bc50bde0e283cc804f0af4013898485b30e04237426d8bca178c13682b581260a7a153c5610aa60be2140c1fb1742083a10dc21505b107460e8821b096620da10dc21b06b618a42bd81d1096a20da12fc35b1319086e0e88467105d07463f1821b03a22114313825e83a3074410d883d0a6a16042be8841106a159c00085c3105e0a040e5835b106e364442185a30c561fa415a828f15750a0642085c30c3620cc2308d811086168c3158b831371086e10d81d1108620f4140882f106e0a9c42282f7108201ec2ab42f789aa18ac25885a3198a20cc31d81fb00be1e2c114874f1b8d0a9e335825e8503210c41e81d10a6a086c000884504be199c42088370962168c2b484d510662b84322878b0f1a1d3c39e88f90611074641e8231043620dc42184d510621e9c1408833145220a402382a7108a074439c82fd108220bc45f882b0b460aee32282c106021e4438a89a3180e30cc2238d7b058e0aec4728578854f1354000862b105e19cc42085a30c761e1437d84a510710a0641b82310962086e31482e706b6086a12fc4f9106e28a4419801304be20e4258853a84bf28a441984a7106d086e4228001105d086665a8c3a83f315ac28941df865207b413941dd9a0217420edc3cb078e07141a9419d841e08542b083830cde160c5894181894e00d208fca01103103f601a885701fa28a40ef411b8b7a083c2ae40fd8002219403282e681e7129401a4065806a129442b404f95be16046ab8122806b00d45598035023603f450183d916ae03cc65f8a9d041e004c4fa80a3017a01b42fc80f500ca013c0008a29194e2c0432d81e307b6252c4328a5d1241046e01a8ab300da03cc2fc8035197e046c0198835045903ce036803501fa049402f8059153a082c10780f3010903d6036803501fa2a74105820f017627d40428b4901e7063c0098b78817701640e4812480db2a8c01a4065812a00d407e8a0300ca1ddc03688a51156014c0928aa309ce060410583b9010901b60298b3b197e00cc55185f9194d019601a80951096011c07e8b9100ca017c35b849f0cb628a2032c035156e1d84107404f809e03f404a884b008e01944428aa31456344412f4065809e03f4501809506160ca46d5882f017631f43bb404f81fa280c027830b06420c9451180bb18fa1dd2027c0fd1406013c4248a231b6602ec63e8888809f03f4515804f066a0004432404f81fa2a8c1c68d11010a01645158a0300ca011c027406590121f7c08f4035812a22b401a806506662162032c2a7012a22b401a806d112628ac07c806507521dbc6e4838f063e20e453288d900d207dc64c8267141608d427e844119e501b6190885880cb00d41538095115a081c2c983bb11260c8c41c4035854e0cac01a8207084e164c66c889300ca0f6c49286dd077a24a2032c035040e0a9c2c98cd90e8202542ae839b09f100d619582a700ca020c1eb8035084e0a0411181270bf20be2032c32b01ea0f5c01a82a7084e083c105806d012a01941bc80f30afa24a2079c2470bbe067410c4065854e372403c832b01ea0a04492820f0a6a07ec03683db118e0fec0798915125215a42d385430e961d3c4b9878b1256019467d871b0e7d03d6107806d048e0cac153800d01ea0ea417b8a0f03ba) (ReplayFast.packedGroup 6 0x91c1a7414b966229aa039c34d0839006e03988b506a606cc4008947123a24ec43083370296208c00d81df09aa079c02f8b87024e048c6e4819101c621fc1d6830105820d6421681f30c3a07420f3c91d03ce077e48e8073068e0d4a00dc91d128e01cc1a988610296208c49d88b50366200406b80d900360b7c43f803503be13541738a290be10b7e03988b506a606cc400891d128e21840a5882301ae036400d80bd066e24ec18082c105ba25743c582df068f0b9c514862911e220d41de42df866e143424c8207873207420efc0bd040e280c66c8593022e07cc05f8d4303a101ce0e981df10020e840398823068e21820f3c4b111e1077e0e9810b077e28a4295407d818e0c0c235407383a601cc1a481f3128e200404a887f10c2050c1d081df19a601f41ad41df80e60d240f9894710c20d340e88801012a21fc1608a2911e218c4023862912762cc42b3823103da0f7c29a84450912077a039c8010742074c16f807319de079a16fc35b03cf079c35c407385be2524315886103a601cc400809510fe0b040de81430742135403e81f307d20d04252863f12521e444d1893b19fe02f41da84910b0616dc1e243e983a2096c20e801b0b6e0364248407d8c560b04400804711ae1f541b5832d093212943c2879112de1bfc4d989a3061e040c0bf84810d5e32b40ec83e900fa0b8425889d703c6329c47843e9818a2e2a0f3c1bd18823094514858311e2063c25880cd819a13a421b847880fb353449d4073801a0fa4620807d100230940de80d7055a01cc2c1407d87d21acc65e82df129224ec4a386b300fa18141d082970966275c0f343e986b6129449484b310020f9e0de80d701ee04821dfc801017222d4259835a868f22d40688347077e21fc16083e919de0f9c1a1879113460b840f1893b096233fc47889d7194d0fa61a384b1145223c21f3ccef0de6334a1dfc09511690d1e04a893b06b618a406882310a6a28a447883df0a4e0d6c314883510fe0b042b381cb087a251c29d84a1068603ec139858303c607b41e683cb03a20d1c1cf81e105121fd400d414b916a052c51483bf09f1052e05c880109c20d0c06888d70faa0b9c25281a5006a21fc160851106020bc4378895d18261b1c3c5814b0bd10efe478801309620ef6253853b12510eee22b8cd687731d6466b43b5810206d436c423b8476074212ec25d03a10ea601a8868805700ac35340799536042403c874887371ad42ec438386b228da05ac125016a049a1c0c675052a15d21b7c4a70fe1077e16181de84df17ac13785e286a7252400080c886a324fc1a2c00111610cf60df88a908ea096c23b8425074a1dda198c35706d60f1c1a381f285a716ac16942bd8dda0af2197c0b90ff90cae19d889b09ca18bc2d08618861b1fe405c89148093091410a83b508720122185c497008619cc1ad84ab11e6160448f830b00be028c207843508f50c2e254880285ef12d451488f28593239c26a88f28557271c03b40ab89aa18ac055831f0c7e1e444d1809705561f841a6834903a207cc16184b10fe2036c4cb87fc81570e843f287eb055602ac3f042ab808e13543158343094a18fc3fc87850ffa12c43f8807b0df62002055c7f70fd60b7c3fe80ab13a21acc0f986731002129425880290b6a1fe2055c7fd05be2014315804709aa1f9c05588010b4612c431d87f10f0a129437d87f881570b043f6879f0ce633c4155842d03e60744055834d05be201212fc41f085213b2119cb2d0be5040e164836b14c5030e26a863a812f040c42b80970185086614785e683ff168c59641fd8b3e180207ec34703a103c6315878b0ed61e6431d85e30c9613242684097812e03c407e884a81e3025404bc103108e218c42b80f11096025c1ad862903fa07fc11842018f321e2c30f836b161e18ec27884c909d107fe42e88610b46072c1ad83fb00262ad43a5874f0f1607fc315863110ca07cc1bf86610796113c2c141ff8c4614d42d1835b03fe2124164869908fa216429d802883ff06a403e81d110120d144ec41fd81e2212c081809704bd03c60ff8103000221940fe885701e20004432810307f610bc29d865d002608cc31441ff812e040a0fec85709620b9a0eec1fd09b60802081c8510b02040a051c40f009a1034051866c8207218c42e81031096000443281dd0cce218442b82e709aa02e43f2885104320bdc252885903fe195c2ad421990c6040c425800110ca0c7c6178ae1043208ec17fc39106290bde2b4853500be168c13ac6450f161d3c37e854303c60f6c1168b01051e116456542198206212c42b80b90fca218c000886510a22b8419e88090dce130412d87df0eea01540934201834a26fa081cc7b0206211c430885103ba19ac431835b10ca18ac30f885710ba13542d1863b0f0a1bec69241dd94522142081c8510b02218c430862910ae19ac1ad885d10ca13542d1862b0c761e140ee84a510b207fc1da849b07f2040c21584fe83bb12946b28858812f12c442b409386a201841c385c88053168c31883a10a6a15a4049809706622b043c2878d12e626cc39e80290b86186c3268be500820dbc15a40298c62025c1988cab0ad2168c29a8ac10f161d3c2a1802907aa1e144b987dd10ca011c16181e90d32068c49040978126074415685690a6a168c31883a102860d3404b81e7008e)))) (q (q (q (ReplayFast.packedGroup 6 0x28a4653800904fa07ec16a83a10a020da428a86f706fa2d2216ac1950022252449f856f11ea068465389211296159c4328081058222e40b1850d0559089e0ca8011129215a449f4111900a04442598162834300444a4893f10ca252c01580810582078c16d895d0f16248437789650b4618f4113864482671c443c58c0709c606841b18132832b24844a582e905aa201416e81951172364c0e58163127e0f7c45c8865005600444a480810582098c11884af14be1d4c15689a3079a36dc177c34701b90656432802b05ba0b5400889490102237c3ee83690e1e0cac60382ef032a0d8c178436980222524432802b01020b0446f87dd12b225ec4b182db058e1b541418c6d01a619ec0f4893e86570374432802b100a020438786f706e60cac1b1816b06d10dce0df83a10022252404083b707620a641ab8383113e096c16f86ab0822049c212847700a60efc3a1432b80222524432802b01021c3c60387690fba05740488ac70bd50ba6174893e85df14444c481a085d3252c47a82d5100a0b7400889490102219401585a3155a017c0b18311029a078c1168229051e09f41358a950a2a227c5a481850316094a16ec2d5100a00444a48865129600ac25888f5127e168c0a6831103c628a465382ad0a010b5625980b91b2628a467a42d184b6037201cc06f00710aee619857481eb018405a40819106020407a88b9124202e40798804852f12ac01a40f58102220c04a8af710090206432894b0056220c008801b052e201404a80f5117224fc16982bb017a0b340408d110416227c3188cab03da004400d88650056011c3ee81e303de07a416a82d7027e2ab2166c515024e048402c8726827f0fbc29a85690b462b94318801d0f0a0f744b98699027e0b3215dc883127e0b4c29a8011003615a407a84970086168c04a88b910ca00ac02387dd057604140f482d105ba227c5728631003a1e141ed89730d322b7c241848511ea19c41f7813e85bb220c16980f5092e010c688851505ba34b447a41058ad2041216ec58100be2b7c6ab8b4485a703d424b80950022083c21d840504620be42ae83f5037e18a4221838b168a137c2ed80d908e217fa15dc88301ea125c04a8011057618a4169820f0876110c20284df0aba0fd4688805d08e22e1c2ed840901b2108c1f542d391062484432802b0022006c49f85a3056203d42b48535029a0c4429484a703c6227c47a8d11194e017c28a8c8b04d50aee44180f51a5a2ab214bc10b052e044445c42b18c2e183c53382dc852f0d6c514878684eb0b0c31882d2821f0d0c27080d1021d07160e280dc843703f418b409f842a017c10d809f0d19071e31c886c82630a2403b40dd903e004441188110f4603744078131038e10144058819104a168c26a80970eaa0aea0e3c0111046207c2b4853501ba203c0988001104e06cc3f08819096220542c0805f012e20943aa85a309aa09d2098c0dd101e000441382e71452205440c8629106a129c29d881a81bb03741ad84f9103e00444118131101a037408981c706b628a440a8535104a07e404b4113855a044a0e3c011104603741ad8a29102a04c4406882706fe1a1c0e3881a81bb037440a84b11031037640f8581104a206426a80111046168c04b80470e72209c315863b01ba1e12077ccbb05820a5a008c5df01de1b2408880970bbe004400080ef98f60322008c6c90bbe33b4364857d124218a41b98aa90d9224fc0088301058215f4490894b0c520dcc28682b1042e00ac46f80470216017c235822b138e078c0fd868d05b60cac05486e912ba25bc388878b094a0bbc619859f05060e6c07740ed81da0ba2195c5af07c6152203dc679065501961968096802300441b9898c80231b242ef806518f603240008883002218a41078443131e137a032cc7b00f607cc36485df01920d4400085351106019401a894b124211f423c407b8d92177c03d80c90002220c46a803480f71b24339807b0352025c04a888310f621bc440853503f111e619082c3008e18c426a877288eb200c05c891e88df1fc405c88e685570aac115406d89661ff200cc79f00da1eb2007c019001d0cf637d891483a3074448c432f896223b20d1c3e50345005e1228202801f005c007854d0ef5074619788b080e701cc0e84331867a0742123c33103a1085e10b81d083b7091c0ed432986520742235c64903a1119e34281d088af091c2a3425984b2074204dc09b03a1115626081d08227044c0e8415382a607420d4c1a903a1005600a81d084a7094c0e84235846a074209ac247026909ae13581d085970b2c0e8445389de0742222cd3703a1061e0c381d0817f02fc0e8423f847e074221fcdd503a10b5e16b81d0887334a40e8442d9bb20742214c24715c1109e22a81d0874b0e940e8441d848e22fa12dc25b03a1104624981d0881b31140e843f98d4a07421f4c79503a10efe46681d0877b23440e843ad8d4207421cccb7d03a10d5658d81d086a729940e8434f961a07421a6ca6103a10d2e12389e680d701ac0e8406980d20742152c2a503a10a8e15181d0848309040e8406f80de074211ec23d03a10ab615681d0857f091c15f426584ca0742038c07103a1099e13381d083ef07dc0e841f583ea074212bc25703a10abe15781d085630ac40e84347869a074216fc34b03a1079e123835483bf) (ReplayFast.packedGroup 6 0x404b8047005200cc31585a301861e143c5878d12e626cc3a7873d006e14d42b485c31a1e01045ee8bbd1492179427b808f08ca0a7a01bc02900c200dc0328011046201cc280862880e708c415682171b86017c58182cb041a03d43464061806e00ac01480450066168c032862b01861e444d18785136612c404b80470022125c01a82310c52140437a82ad10de085c160807301ba03441a182e102f2078c02c8225041a082403080850e462d5c278818f15320ef4046c0fd03e501ce11882ad042e1bd403983e706ae1c8c32685bd0ae100de0158065008a00a401980370962025c1a084a50b4618ac061878b0e9e07b428c879113461e144d984d5008e004401a82310c52140425187b910de0b0467f80bd01a603142438491076a14e4042867f04d208341b88051053611942de8640806f12c404b84a50b4618ac06187911346000447488ad042a18a404a805f001a21dc1e182c1044d00ce015802900ca01140668103193e000445b80951452017c00683c30b06049407d84a51255003602f82310696329c0068033006e157c0464103812e07b42d385c307762f246ba81fb051e23cc2c08b02819b00ac0148065008a03340818581193d040e00088b7055a085c04a88810c520c2c495810304560aac0fd818703e60dac1dc410380be004c250843d0232045c07d877d0db207d410282d6819b000445b8c9f055a08c410b805f16060b2c10680f50ef900a60158065008a025c0008029116e04441ad81a903e60b0c31b86290ace072c46d87d9008e004404a82ad145208c4440834d079a0f2c12388f30a6a170c066831f0f7a0f7c278818f01a2195404282730f3a1e5c13481ef03d21c144f482cf02062ad42c3823680530444022815306b618a40d481f3005208c20a9c02b008a044404b80010f6a095461d87850f1a1cf40a98869136601142d1802b0c56000416980350ad2170c5ee8bbd09f609b20a9c045005630ec3c889a300ca0b040a9858100be062c0f181f503ee0b8434680d104c602d20c5c58100be30ec3c2896f0002329c114826b03f606dc5a480e30316061465682531109054e0158001008a30ec3c5874f0e6a168c3158065114a033c0f1815301ba0344270816e82a70114032874f005600044528ab5046200440df815301ae03643bb8571041208fc6b941538e9e229455a8153162909563aa81bf066203642004111808a00ac0888065012e0d0461d8791134607b41ba862b019e000412a88a505a6017c43482c105c202f4068812704c706fc06e425583da0d041ba81f8822300ac00088b706b618a4118802b000222dc1ad81cb008a019404b81ed008e170c687874b0ea625cc4d989a3157a0fb408888f3094e0254495888109360b04278845b0b060f341e5831f06ae0b8432a80bd0c6e1b641bd81f2822300ac000821f116d01161a88111008a087e1ad8a28808b025c015806502220684023893d094a249410f80dd0de61e143c889b313460114278805f16ae037449e80470222019413181b50d6e0d0c068887b05820b840f1825484c7049c0928b4f01f609562c18ca6843f068449e862b07ce06f409b875b043e1e144d9805f1676049443d80fb04aa170c5de82c506ae07cc1a485ba84ab0854122804c843f13540618ae70b56081a022c62b17ba341410a82450b7a01120d0c01112750446008801b06a2068408881f986b613e20d0c02b127a04440328001002622c44e6835b02f619f20cac059016a346a0bdc62b093613c422d8bdd0b061e5c1e6897b063e18f45b185ab09c20bba088c32f00c9020654d831a80cb247c015800100ca22aa03fc17b05690196032885706b618a40158079145208c44738919005214d40f981f9022501e6008801a80cb0194008802b00022474455862900f207cc040823080f30004455862910ae004448e81a90b560d04535878b0e9e004448e88570462343c48c406580560044280806503e600046678857012a21d416080470f8200443158919015e04443c287910f161e344b989b313461d3c39e819500f208c447384610ade07fc2f1828f0b7a0114028857107ea083403086d9017a280467f80dd01fa0d0c03f805902f101e604a858100be1bd448a8c1b0b7a15642b8820d00c2049c05a812514022d3c03c83c1194d06562e185690a6a2f74687894f09ee0ad2088c62b15821bcc31d831f0682037426481bd04b1019642b802b0002333c008850100ca0206014891880cb00ac0008ccf0102239c23080110a02025443a82c300ca18ac1188919015e30ec2b78c65153230643c8828f09e213d42de89a3122a01142b8817916ae014c1ec40818022140404a8875008e01940158001199e18ac48c80af18762a643c284f5067900ae490894b127e06840ca84d500222194015808102220c0c40283011172252416084b10b4623d4556864500be1e443c589a30e9e087c1e182ad044f0954093421f80be2c846e38178834306545148aa8832b2194015808102220c0c402830111720b040238d930396058c49f8567046220d45678aad07be098c55a84a70e9624b44b784a1087a038c07d858307960d5c17981fb032a078c10f8c7304e50656432808102220c0445c858306062014111805900a602140f08742822306542b38921022206540088949044e24fc2b788f503422484432894b0102)) (q (ReplayFast.packedGroup 6 0x17ec163897705b502a6160804709a6132c28f859d0bce16342c5858900461b7c370869912ba059a003c01111ae02a4387845106b2001a054c9590a0a233a003c2c10022235c14c8c130832104c0038333180e111c1db81ab0d3a1b6c11c88db09aa16ac32289ef004500f601e803f0d7a1eb2052c3210d21026e1ac82ea8123164c015408385be037201cc5ab0e221dac09983b7009602442f3402190ae2464008891d010615a401c85a7074204d44618daf03da343c3a9874f0dca1e2c3b5824f01362f242f585bf123e041464181d700421c8204dc0010072004448e8083123235fc43a81ed074236bc015809b123e04145a680bd0599026e000868f0055020e01c8919002224742d3800100560e8448f833b10ae07b40d982310fee0c4c04188e71452017c17e83f710ea00342a482bf014a2c8a041c33b0b4e2d7c2b7874d0ed1013e11d82fe807305b43fb8919000200ac1d08011012e24746d7804f0072159c2b7856911ce017c514831305fa0fdc43a830101c21b9c092812701c6182201cc3a1012e36bc0088001005605b43fb89190072239c48f80af00be28a42c082e701060bf41fb88750602038418886e703c602d409b869b0011020e0b687f70072239c000802b0b0228a402f808318c2372402180a281070004015803911ce05b43fb83a10022246404b891f14520b9c2c0805f015e36bc43a830101c20c440f18ca704520a3c1518077152a081a01cc91f010616f41d080971b5e011c008891d000200ac0b687f7123202bc01c8313106a08c429d8535122a0fbc0bc40838022025c000802b02da1fdc48c809b0152247c057865f0cba14c40c781310392016405d80b51a360bd40414131802224741d08daf000200ac46187c10bae17d40f9887501eb0c0407a408384d60e8404b8daf0446109c0f181f706221e0c180808310e902a648f8011123a118404d83a1012e36bc0238001005605b43fb89190f820634054899109f200d40f9801d0c620b0c1f08cab03d204fa054c3a10022247448c8097015e013c6d7816d0fee230c3e0887505820c04188866903c607bc0f4829501c202a40f9863115ca14b42c887910356268c33f80ad12c502a604b887506020e846d780010056096c054865e81c30c0448e891911861f04070409b809e00440b68919123e02bc04d40e181ba1b1406087908153000401588c30f82038402980590f06175c05481f30cfe18c40d5859081c308b411181310461026e3fb8097000200ac008891d074236bc48f82e7031a026c14b88748137004448e800100560b9c23083a1012e247c6d788c30f820c043348295053a026c37b865912f6066c31a8c8103f9026e04b83a11b5e247c180831103c60d9c0fd86270449013e1d080971b5e00440b687f7123200040158357123e02bc0c382e7009e03840c288e7007200040158011123a0e8404b8daf123e0d5c0c288e7031a118433284f1029e247c26c84cd04f20e84008891d012e0d5c6d780010056230c3e0809b03e618c41ae83590842180443a85bf0ac1053e3228acb0f1e0eac0b4409b8992136c06e823508aa096c16f844514021e0c18a82590272053c04d418d88c20a3c632863108ce07ca0c2c0010056017c3328185054609ac2e7818d024906162c0805f0742025c6d78ca7042e271c0f1878306220c044db887481c3000401582e7002224741ab85670ade15a447382fd0cca100c43a818906b207cc2338317063a095c653404f800200ac0c382e702da1fdc1d08011123a246404b891f015e0d5c6d785bd0072239c02f80e10ad20bf443a835903e606b42a481e30012329c130826b04a6061402741ad8ad2160402f85bd07b614fc5808adf1af6116413086ef04561cf410c40e18b7a011c0d685dd0c1a03841ed87e8835b0a3c1d38ca703c60c42070c5bd16022b7c22c83ed0bc603843b4826113d225ec00481e31521061e0b687f70742004448e8919012e247c05783571b5e011c000802b1452239c2b7865f0b7a00e43438313122a08c41f7853502f303842a8875713d20ff42a140399232004448e856f123e02bc23085e318321da4306863113d225ec0f98a910a861b1422a825b03c60f6c3c18a0100a600e20b6c001036600aa0b2c0470c620b0c5f3415d986a18f20a9c42f00550466318870d0f0a0ec41d7863f0f2605742668572808b01143358a29065e2462049c093022f191c0144093805619ac049411182ca037207fc62b01fd041e2d58106820703741a3815e81fb0dac13b40f585820d643c980d5089a1e42066c44b134d023e20588ac80eb116c541407380e600444004073800200ac18288030b560a643f6879f083a0194387876918a60edc0b680730f22268c37285fb058e0d9434f807503ba111c2ba827104f2008c22e85e680eb01cc3c889a30bf61fb43cf82c706ca1cbc366878b0e6a1b9414c80650e1e314c1db816d0ed216ac03a81ad0aea138464d827105621254126843107fd01d603987910fda1e7c372829900ca1c3c1db85ab0112093c0f681d080e70a643cf87ed00ca1c3c62983b702da1da42d5800118da19142e886d5050615dc2fe841b09aa1b3c3838765035a01d468b83770b9a35fc0e8406592b2141a030c00100560f5c1ec853b0ede2b7c2538722806f09ac0fb825c806707dc21f40298022006c02280650056) (ReplayFast.packedGroup 6 0xfe443d893d10ba0cb431882c3119e0d5c0c380930ffa35b41818503082a166c374895d01ca039c26784dd0dfe180c0a7418785de07140c383ad079901560e78001039e020c01081d90366004431480550461076642e80250ffa098c041818d03360214035826b00b20d5409380b501b201820e7c1131161062618b8561031200aa0e4c07f0795070e0d68250831705b40d9406f80de1d6a07ec0fd124906161e383c9054a06e20adc4b511d9046e0bc82f881ff063407840a38336028a078c08302720c5a066c3cb0b0606b40db40c9824e32240dd81ce814f11a444e406980d2110421b85ed04cd028e11d8314811f1e443c589a30e9e2e4a03fc187030a0212029c0530c2a088a007c00f176501c60b581b6805f101c017840e80bb06f41e6405b8f22268c09a40578b7a170c0b481b2805705a40158055850e0c52021c5a30c7615a428e85e28077170c3c2878d12e626cc39e894f17ba01fc5de402b82d200aa002c0050135008e2de81b2802b015406c8126800b001445284b1109622c400288a507be0054011803b002614d422f80470192189c0fe88b70b86168c257874f01e100ee29a80c90c5222dc6c984af0c5635943a54023802a212c4588005114a032411888b7096218a46c9862b051a22dc2588075002e033c20e802304d6085a00bc1e303da0b5c135820d04250056002808e8013054c6c9803b0c5100160028009002a0844434858114520ea402d84970086110c0b48560802b032445888b70b46001426a80091096005402d805703da1074322878b0e9e0c2400b4057802a017c002805704d6017407d820280bb0a8c09285cf093e080a02bc01500be212c16080c9116222dc2d180050b02329c4e3821703c61ddc02b8123017a07dc64b8b050aed015e07b8202806706ec042401584220012004c0050022072451440059162212c02380c9116e168c00288691452364c31580090f0a1e4c2bb8a6b110a0c7c20e8015062e34441c6826b010a070c02e847100d6029a004c97313661bec15383570c9a2ef408d4005819222c445b85a30b02212c160800501b6058c00480d1192e15dc3c889a319fe0b840f1818a8013017c45b8263168a02f406c81f7138e0a3c0118c3b0d761e4410489a3183e0022011c41d0145001617288b71162212c06488a10f6a00cc02b8023110a22a4245836b18761e143c889a30009015e07f8a288067212c16080c9116222dc2d181ed083a2a1c4ae878b14d6122a011c083002a0c5c18d828500460fa403881f502b60582011c1d9098e03341ce8022802b020c09c813b027a09ac00a877700ae01bc0198085038611c405340ff9096364c07f88b683fb054c24d41f781b2035c3bb41cf839e05e4042405b80be00445148581086a103c6c9805b08f5079e0bb81b682b7070c2e541438286079a06ec15b01b905860b080dc82bf057c06e41c3838603720fac42501b9076623b80dc835f06bc06e406b80d60372037c06f01b9036606c80dc82b3056406e41c1838203720ddc1bb01b906f60de80dc83a70d2406e40d781ae0372038c07101b904f609e80dc82a3054406e415782ae037209cc13901b904ee09d80dc82ab055406e41c98c8e14020dfc647073d00ae332802a836f198401541b38cbe00aa0d8c663005506b6227802a83570b9c015419b872200aa0c6c3930055061e1c4802a830b0e1c0154179872a00aa0bbc397005505b61bf802a82d70e140154169871e00aa0b3c66b0055053e3188200829b184c25c40c186020302032c34100c9028e198875480b7016c051413f800e152209bc32d0afd04d6181846c81db189407641338ade07fa03ec34300f90076193801c82630d040a64119800e146a070c2b905b102c60038d7a80530acc01440a9852200a204cc1d30135007e04c801e81370084455408985820094003804703ca1144386870f12de256403282ed16c2258a027c2c1004a001c02383590c62013c3868119076230340b587030df20bb2027c63106b20b04003804712de1bfc02782ed0162290a03dc0071af625743888c070f161bbc37182c1004a0a64228824f0ac60d8c044807b0ced018e0038d7b12ba1e2c37486ff12de0b0402383590c620af45218ae505da12ec2d48170809f026c4f08462806f138406880070a22257434983cf0265000e18082c1008e2a4c0014027980e0aea012c3070361008e224802a800f0cd406e833706660c7c1d088a90046001c01280290bae013c3088444804b096c50d806b00b20d3c0dd82af02b6029c09e843717f1001e1d088a9066a037419b833304b60c7c211842b048210e41d28139000d008e19b8474800f1df40378036800b26cc37f82c3065a011c01340038042025c003833300061c3c4ac850500ca24f2001c0110042025c0038333058200141ac836106c6000c4ac80e10036111c2ba40058022114400d40038022006c14c8021012e001c19983b706c20b041b184470aea03844ae878b00f61bbc3718769000600140f6893c800b0b04199836106c6111c2ba80e10dde1b8c37889870532304c1db85950af21a7405486db144e00140698063004a1254290847f043a1674011858d0bcd00162bc86db144e04c432984170471000e1b083630aea1ac4160829918260ccc02380b9000600140f2813103b212940bb4131849609242d6865281c3))) (q (q (ReplayFast.packedGroup 6 0xb40a9807f009707340ca804b0ff100b66c3816b005a0942025c1cd032a012a022c04504a2072c025c21f06de1fda022c7f90396094201cc32d0c622564380897b130a0c3c32180bd025205142648102806f0d5c0b685f71591008e2548554803f001404d80b9003e008c03980b90fc9008e04d801f004600140058037006a01e40d58a29012e10a427c803903da0b3425380bd020a23ca01bc079000a002c04b81ab145218a41188d7f0745007e0058005003e008e0d58629106a07f200fc1ab0136007c1868a29094e11ba00fc09b003e00d45148115007200dc04280bb00b209ac16680bd0c52159c04b8007008e13e403c85a3020a078c03085770f0a088c17a897300460a0201bc1ad03cd00860418036803f025c0088079145218a42b38231003e1a2400384e10b4619143c8878b13461d3c2888ab510dd007e00f892b1452045200fc01b04c6025c00380470172168c022847d145218a411885350042132427484c3035a007c02581f30c0a18c40ae404b84c6020c0518161010a2a6c05d402188fa168c00380470c8a129c3c287b910de22ec1508301004101162d18097000e21dc46387c5060203d418881f30c52078c04182d101fe08c4051826b00ee0d7c04240398416046a01bc0a301fe021200ec631058614d400380470b4600740ae848d05610086160800708fa00840f481ef006e1ba44ae896f0f1603b414186d518da17f433d86c1018a03ac059403783de07a42d182c1000e0b1c12182a90f0a1e443c6896f0e2a1cf40768c070aea0a741db83af1a2e0d5c01140218b46001c058813f12ba1e2c24786448017002c02280208017217445880250ffa008449e800b0f9a01e448c84a5006a21ec1808036804300e40108001043e22c201cc039009622c404a87fd11da12d448c404b8002008201cc021127a2174005834310f60d140258039009e1ff409a895d0f16018c535859701c1013e08b8020807323b4025802110f60d14005885d127a004401c806300b61ff2025c021068a087c43d88ed00420d14156800b10ba24f41ad8113048e225c01c87fd060604d403e86e901d203f201cc93d004201e41ad83a1139a246431484a7046220d40bd8924805b05ac5a881b8804300840d58a29123223b40168095096a1ff2016c91903020742010c87b0356008448c8a2911da002446e402180f2002c49e885d0f9a0c0401b89188017012c005802d10ba24f40108341007218ac00088b1012a071406d801100f20d6c47684f91662018c2b68785028e26cc1478abb1779002e005804b809e00044588045808a012c3fe400b809e00b442e893d00420d0400080111162018c0e2809506b61e443fe800b134624640e98bf1112d013e48c8039005a12cc07987fc807300b401c8d87038a05ac0664039923207440168035035628a42a0402d90ba21ec027802d06020c0c45880450ff900b6016804f068a246401c84b300d9013e42e804f0ffa0084016887b06060b0449e834112322ebc4ae878b0022018e42e893d0682052a027c02d10f6217449e8021009e0c04458809306b601e40e98629112e0de4118404f805a0d140498039805a0d140e988971232004443d802d06d62174160893d00420d0446787cd12762cc413a8a6b153214b40f581e50f2212f40ba89a3058e1a02016c87b10ba00b4180830311621ff40de8167012601140b1883503fa00e406b81591a3613a403f81c28073049c2488221039100b601687fd0072012e259891880731ff442e8919004a22c46c38a2902b500b6085887b10ba24f40108341005a013c02580bd12c62574388885d127a0d0446787cd002206ac49d829908a20d5c1b181b30b7a00e2027c91910ba21ec49e88cf0f9a019437b8002809700b448c887b04c6042c42e893d00420d0446787cd002206ac49d8b31053201ec03281eb0e1e1da45a28089076e012c31488ed06c6159c119402d90f600b40d0885d127a00841a080bd12c625743c588b10bbe115c0e98092805b22c402288b102ce06f40108163024e048413f81d30922088403f81da8057020c0b4802b01e213aa010c063005a217401287fd060221ec01a804f094a008204ec05f019100b60318001123224f404e889710ba00b40c88063004a1ff4003804f09aa12c424c82bd11da1e440f187150a9e0eda04ec85d00c600943fe802d00df06ec0d780850106028a02ac16906a500b642e8063004a1ff4027893d0042135401688970962166c5a388ec805b217403180250ffa0b4401680d901ae1d6a016c2d1009e018c42e80250ffa01bc02a80d502761d6c06a813d09da11040ab81390106027405f808504f60994016812681ab020c18b40bf810604f409c84ed010a08ec1cc409d81060274034406f8106013c0c6819b010a0abc034406d81261ff2034c06b0222037409e813b09da0e64034823d04bd018e0278919116201b4177809280ab020c0af8111027601ba027c04f03560d6c1a2404f80aa225c07288b10002217401287fd002224ec49e88cf0f9a0084031804f10f60bec17c81b301f20a2c030404f86b2013a031c85d004a1ff449e80111276233c3e68357009e21ec0bb817900c30214166805901b2035c05f8060809f0094196863105860c0403180d5009e16a40698aeb07a6166c37484cf0dfe05c2072c89705de061448c82ef038a) (ReplayFast.packedGroup 6 0x2426d800b0b4619143c787470f1a1cf43c286ff14521f04473856f08c2319413785e30b7a00ac1e581b1032233da015c3a106ae01fc187808702560a7a007c0030012003c0b38606801f0034001800f003707cc0b381a8801f009c004800b001a003c00140158346150a007c01100360ab40b380d10b4605f40f18095096200b41a18c570f161d3c39a87910d2a1e140b2897312de07a40f782c3008e136c00a8191036a069c01585a5001e1ee43148231025a05340e3402b8ace15a400b401587960d5c03f8059044600540924019801a000c0b38018804f000c004891f02ce28a464f402585de0ab402e401985de0ab400c40218022251a00fc09510e9007605684be801b0034001816709f100661e383cd038201fa006c00b012e07b4023800d0006002400c833f02ce01e42b48d0f0e961d4c3a7897313461e2c0eb8803018e047417181f3194a2f1402b82808033025c0b380790b4e343c3a7878b003207cc3c9811d0da6200a00cc16d03a6062c0db83c9078e060c2e9400d812e0064004800b00f2343c3a7878b001a075c650400d80160064001800902ce06f4687874f0ed61e2c2d3800d11ce247c0998793051e07cc0b683ca801b343c3a7878b0b4e003464f401581c6005200cc003001f059c514400d8682315a001c0030009001e52682aa8007001c04b8025000601cc04d40038136001c0058009000601e414c85df0286025c0f68339034a03442588a3d003a0034437800f003d003600485df0006001c0a18339034a00340078018801b28a411881f30886003200ec5df03da041408e8881001e07ca001c00300f100560fd82f2800700240038097000600140128429013601cc00e81df01e6001c012809b00e6002c00489e303da0a642d3888110de315c02f87910f161c54372874f0496343c11780210322049c00a8125016a055404f8109031a0c72010c3b3094a0d5c43b831d013e054400a401d8012001c04b8003000a009404d80730016278c214801d03e6003401a801f08fa14d408e8479017a0274479400d801607b42d3888110de30dc0be805f195602f4006850b024e028404285d304fa156200ec007004a026c039800b0012278c0f682990b4e177c007888110de006462b805f0b0206443c8878b002a0494372874f009a092c6878245045e020200cc09b001607b414c85a71102315c3c887150dca0ecc12583570b09003e05481690311000e00580050a0a1ba44b78002800f001400380b90135001e0078803012e00140038301110200d400484a50135001e002800f012e001c00580791006002404d8021003a159c2b7856911e600646db84a50dd224ac4b780488043026c0078009100603cc440401f806a125c11883f3088628a41fa401d812e001c401807911b61f64160801d034a135c06084b101a236dc2528c1305e21cec3a988f30de224ac1478295053a16942c086c7194e085c0b981e3013e0f941b6401d812e200c25888f30b02006602f801904d6142c0d780ff017a049431681f28033017c1728217138e08ac00c868d03f6029c05a81910231006616880830efa035c03780690041003e03c80050012002c04b800f0ade15a400c87f101b6026c3cf87ed000e168c26a8c570f221c544d18447058e00743f3820f012207cc00f82bc803b001c2d18c570f22268c1638715088e007200cc00b001e15a42b78567000a025c2ef800900320c0404d84a5006a0c8c437809f048a10cc206847b005d006604b80070b46006426d81dd0c8a0a3c3c889a30136001c2528db703e200d4011c1e30059006604b8019013500760588243004d006601580070b46315c3c889a3058e1c54223878512de011c16080b11526009c4b18017048602f428588ba801f00140058009012e001c2d1809b09aa12c462b87910f161e3438a89a30d2a1cd43a7873d07aa29bc00781a501a2043c2528511034e16944ef81e303de07a409480670d3e006401180350f5a00b44b5826b03e6063412940198a22001c6e782c706ae0064121400f813612c404b800f03e6007418080230057001c07985a318ae1e2c3a784b110de017c015826b035e049407d84a5064500ae437858100be00b411581e3085a0c2406b80b5041a142c019401d8b46001c62b878d0e7a29bc3c5874f07aa1e444d187150f0a25bc2588311058e00740f1801f007a1ee4396879e803f029400382430701003e04d84b1012e177c0078301003e008e06d846e803f020c01582d110de007c06c80d70ef1003e04182d10b46025c003809b18ae1e3439e8a6f0f161d3c1ea879113461c543c2896f09620c4416380370f3e11bc1218581004e1f9c0b4805500460c5c010800f0276103420f40378106177c01b802b82d2008c054802b0ac100de0f18007007a090c013802d01fe09aa016cca710dd008e0b4813d062d007e037860b0041002600f80230742002448f821f0d11008e005801f0046361c0388d87036e0e84004807f005a00e4025402d8742002410f805b006e016c1d08009005a013a01bc0370089016e03f804b874200240254039843e025c6638cdd06061d1201bc4a910ea215c01b81ed118a2b5a016c16d03e601fc0e6835700f2168c04b8605007212a437b8ac910e9008e00f802d02a6013c10f8022809f087c022c5b3122900b60a981ad003e361c022801f035a)) (q (ReplayFast.packedGroup 6 0x4340bf82b50b8613e2004c003000200141ad8009001e0bdc401400f8012003404b8003000200141ad800f001618ac03c85a3002e034427089db0f0a1e2c39a874f02de087c3f883030056040427c4009801a025c0018001000a0d6c00581cb001206a42b381f30586005404a82ad043e004c012883504620f2c479831f01a214d41ef84a704e624ac0f18075087a06fc14481e100a61df200ac00d012e000c000800506b606a40f982c30c6e00242b3804700160cb403c85a318761e143c5897302ca1d3c00c80d109c2043c0f482310a6a010400a858e8033000c0068001000a0d6c012400f80060004002800d001e025c004835b035207cc00c8021012a0ab410f8231004a220412388f30062129c374802712550066006800f012e000c000800506b606a40f982c30c6e2ca4012400f80060004002800d001e005e17781c5002d005629a8014802f0d6c009c2ad0799003e0018001000a003408981f30016003c270809701a204dc2d18078801f000c0008005100630ac0044007801e001c0018001000a003400582ad00f2025c2d180170fee32ec00c8875002615bc00d81410aca07cc6d881e3011e1e4a00dc461001615bc02385a3000618ac2e18c6718321d9c6d8897305022f12009c01711ce067400b88e7008e002c2d180030c5615a42e18013122a306c3cb879b12f61ca45358281178a36c2009c00b0ad2160424b801303c60adc29940198006001c0008005001e005c3fb84b70006001c0008005001e025c00b87f71976239c00c80470c5612b448a804913561bd200cc8e700f2000c00687c1008e002c2d1862b000214d42b485c30076010c3b389b318360cf200bc01b0005003e0038d77123d001e00180070c56003404b8001000a002c156809500f2168c007802904622c5c10b80170f82239c2b784610032114c00e878306861bcc26d8c1918ca1e3c2e381970e8e148c6e88dc0803308c40f98db1153213d400c8914803b06f417783bd055a114c2db878301ae01a200cc62b03e636c454c8c1909e216f45ab85710f05005e0068097058208c4014800b0b460ab4001862b0962030c3c287911366268c00c834301a2129417088e9002e06d407d849f09e2063c284808d0789006600682ad0462085c0148097008e000c17781bd077a12941ab88e90c9e193427885bd09362d5c2b883d8801f001c00580790b46000c0008005001a0ab431580970a6a15a400787c1003e00ec3798a6b05de06f46d883bd0b6e01ac0348355023d003e00585690a6a168c0028095001a0ab4001862b09aa12c40618cc50f1600fc3a7803b00461bf2003cc6f123e000c00088f3000a00a42528003000223cc04b800f01a2000c00080050032001c4954019801a0ab40cc40078006000400780790b02017c0018001000a025400682ad012e002c10b8007160601344e381fb03aa0f6466b80f70eba048c4d180b701be07cc19483188027002c29a80030b860c2429e874b0e9e25cc4d9876b157a0f440208c87064a29241f8845d08ca0062007c005012a003415682ef037a0ef4479805f0b02001a006c003000200140058079012e004c315800d03da0d0465581f8801b025c0098079000618ac0078001000a002c006801d0ade00b4098801f19761fda00ec8e710de025400dc4b30155003600580790b4e025c0f68003068229ac3c5874f0a3218ac00d800d0ade00b43e0801c801b002c03c85a700060d04535879113460b0467f80bd0c5607b46558231000200143c5874f0a321e3439e87851366011c00787b911ce0b243f884a5001a03140698487037a23a429c86d90cfe09a4106837100a20a6c2328b528027000c0008005001e004c48f88f31102025425a88028027002c04b81ed001e000c000800500f20b0401988f3123e143c3a5875312e6268c004823100260cfc06882e08027000c0008005038a0d6c00581ed008e003c03c8013157e24ac24d84f108b6160c12883cd06ae074c5b5802e806731bc00788f2803b01e423080030c56002c2d381ed0682144c1608a6b1ad2319430985370a721e143c58cff05260a6c4d9874f06e2152c1ee83e1176e178433f84cd003900be00580790b4e000c2e18309136a1952016c1ed0682033a006c2c10019009e00185c30c6e187c005896f12e626cc52c8abd17561952007c00f00f2000c315800b012e07b41a08ac119561e444d18001000a00a406d827515ae041c0f9814110ea032c3f3401b8006002c0778096801f000c0008005043e247c259880307f6000c0008005001e00a4005809703da011c00180790b4e11cc2e1853506122eb4232845d0e960a4c4b989b3157a01041e8832500321c741f840198e321c7c2f085950c6613dc5ee400f9006002c03c8569000600040148004801b16c406889db131233fa004c35b0c51000e04b800f004e00340018009001600640638343033e136c08580790b4612dc322879113461a5409a81490252059c00d802b02d600cc016821b03e500b626d83430b4619143c880c7033e1a544ef81490f0a011c0b28193025e00b4017403381b61ee2017c4db0b4619143c6873d0f0a25cc1d084f90a6a1714643808b053d00b62b485608057042c06d886e803704dc0f9816d0435003e00c8097001e1fdc0078079001a000c00d8003004e0d0c1618167004e18c4001800d055a) (ReplayFast.packedGroup 1 0xe002448f8009001a025c0238003000200141ad809900221f0400580af043e044c47388911b6215bc16187930f0a1e3437f89b30e7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2262228 : (runProg 6 (evenMask 217) (s2262228,get4 s2262228 0) p2262228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h44 h58 h60 h64 h84 h92 h122 h124
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2262228 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3956,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z938 u20 20),Z1850,Z2910⟩,⟨⟨(R u71 Z330 71),(R Z4048 u126 126),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),(R u57 Z2074 57),Z3321⟩,⟨⟨Z535,Z4119,Z535,Z535⟩,Z1395,Z2411,Z3591⟩,⟨(R u71 Z739 71),Z1584,(R u124 (R u84 Z2693 84) 124),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3975,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z1015 84),(R u101 Z1891 101),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z368 71),Z4065,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1205 u20 20),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3382⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4139 u106 106),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1501,(R u44 Z2453 44),Z3661⟩,⟨Z772,Z1606,Z2762,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4013,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1058,(R u101 Z1939 101),(R Z3182 u64 64)⟩,⟨⟨Z446,Z4084,Z446,Z446⟩,(R u57 Z1239 57),(R u101 Z2304 101),Z3446⟩,⟨⟨(R Z651 u69 69),Z4158,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1518,Z2560,Z3746⟩,⟨Z798,Z1647,Z2808,(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z189,(R Z4030 u90 90),Z189,Z189⟩,Z1125,Z2028,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4102,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R Z1313 u58 58),Z2348,Z3530⟩,⟨Z702,Z1558,(R (R Z2644 u113 113) u123 123),Z3816⟩,⟨(R (R Z859 u89 89) u113 113),Z1728,Z2866,Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3962 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z947 84),(R Z1866 u108 108),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z336 7),Z4052,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1172 71),(R u44 Z2121 44),Z3327⟩,⟨⟨Z545,Z4124,Z545,Z545⟩,(R (R Z1419 u20 20) u60 60),Z2418,Z3611⟩,⟨(R u71 Z746 71),Z1589,(R u37 Z2712 37),Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3999 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1898 101),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124)⟩,⟨⟨Z387,Z4069,Z387,Z387⟩,(R u84 Z1215 84),(R u44 Z2227 44),Z3390⟩,⟨⟨Z599,Z4143,Z599,Z599⟩,Z1505,(R Z2482 u108 108),Z3668⟩,⟨Z777,Z1612,Z2767,(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4018 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1097,(R u37 (R u7 Z1962 7) 37),Z3231⟩,⟨⟨Z454,Z4088,Z454,Z454⟩,(R u57 Z1248 57),Z2329,Z3458⟩,⟨⟨Z675,Z4164,Z675,Z675⟩,Z1529,(R Z2566 u58 58),Z3763⟩,⟨Z802,(R Z1655 u92 92),Z2817,Z3925⟩⟩,⟨⟨⟨Z285,Z4035,Z285,Z285⟩,Z1129,Z2034,(R u124 Z3296 124)⟩,⟨⟨Z503,Z4106,Z503,Z503⟩,Z1362,Z2359,Z3563⟩,⟨(R u7 Z707 7),Z1563,Z2648,Z3827⟩,⟨Z873,(R (R Z1762 u106 106) u114 114),(R Z2884 u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,Z958,(R Z1870 u108 108),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z343 7),(R Z4056 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1184,(R u44 Z2130 44),Z3335⟩,⟨⟨(R u44 Z559 44),Z4130,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1472,Z2432,Z3616⟩,⟨Z758,Z1594,(R u101 Z2729 101),Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4003,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1025,(R u37 Z1912 37),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z398 1),(R Z4073 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1221 84),(R u44 Z2234 44),Z3425⟩,⟨⟨(R Z621 u5 5),Z4148,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1510,(R Z2486 u108 108),Z3696⟩,⟨Z787,(R Z1629 u64 64),Z2771,Z3907⟩⟩,⟨⟨⟨Z180,(R Z4022 u90 90),Z180,Z180⟩,Z1103,(R u101 (R u71 Z1988 71) 101),(R Z3235 u64 64)⟩,⟨⟨Z459,(R Z4092 u114 114),Z459,Z459⟩,Z1290,Z2339,Z3488⟩,⟨Z681,(R (R Z1549 u90 90) u126 126),Z2615,Z3780⟩,⟨Z809,(R u37 (R u1 Z1672 1) 37),Z2837,Z3929⟩⟩,⟨⟨⟨Z293,Z4039,Z293,Z293⟩,(R u7 Z1143 7),Z2055,(R u124 Z3307 124)⟩,⟨⟨Z519,Z4110,Z519,Z519⟩,Z1366,Z2382,Z3569⟩,⟨(R u7 Z716 7),Z1571,(R u124 Z2678 124),Z3832⟩,⟨(R Z885 u20 20),Z1787,Z2893,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3971 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1000 84),(R u37 Z1883 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z364 71),Z4060,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1197,Z2214,Z3351⟩,⟨⟨Z577,(R (R Z4134 u106 106) u114 114),Z577,Z577⟩,(R Z1497 u125 125),(R u44 Z2440 44),Z3644⟩,⟨Z764,Z1600,Z2754,Z3883⟩⟩,⟨⟨⟨Z87,Z4009,Z87,Z87⟩,(R Z1049 u5 5),(R u101 Z1934 101),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z424 65),Z4078,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1226 84),(R u37 Z2278 37),Z3434⟩,⟨⟨Z628,(R Z4153 u114 114),Z628,Z628⟩,Z1514,(R u57 Z2497 57),Z3713⟩,⟨Z794,Z1634,(R (R Z2800 u114 114) u126 126),Z3915⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4026 u90 90),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1109,Z2011,Z3246⟩,⟨⟨Z477,Z4096,Z477,Z477⟩,Z1302,Z2343,Z3505⟩,⟨Z697,Z1554,Z2626,Z3787⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1698 65) 101),Z2855,(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4043,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),Z2060,(R Z3314 u126 126)⟩,⟨⟨Z525,(R Z4115 u106 106),Z525,Z525⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2394,Z3575⟩,⟨(R u7 Z723 7),Z1580,(R u84 Z2683 84),Z3839⟩,⟨(R (R Z915 u90 90) u114 114),Z1817,Z2904,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3958 u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z940 u20 20),Z1854,Z2911⟩,⟨⟨(R u71 Z331 71),Z4049,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1167 71),(R u57 Z2076 57),Z3322⟩,⟨⟨Z538,(R Z4120 u114 114),Z538,Z538⟩,Z1397,Z2412,Z3593⟩,⟨(R u71 Z740 71),Z1585,Z2700,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3976,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1892 101),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z369 71),Z4066,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1209 84),(R (R Z2222 u105 105) u123 123),Z3384⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4140,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1502,(R Z2459 u64 64),Z3663⟩,⟨Z773,Z1607,Z2764,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4015 u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1072 u69 69),(R u101 Z1940 101),(R Z3183 u58 58)⟩,⟨⟨Z447,(R Z4085 u106 106),Z447,Z447⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3447⟩,⟨⟨Z652,(R Z4160 u126 126),Z652,Z652⟩,Z1519,(R Z2562 u58 58),Z3756⟩,⟨Z799,Z1652,Z2811,(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z266,(R (R Z4032 u90 90) u126 126),Z266,Z266⟩,Z1126,Z2030,(R Z3262 u123 123)⟩,⟨⟨Z493,Z4103,Z493,Z493⟩,(R Z1314 u58 58),Z2349,Z3531⟩,⟨Z703,Z1559,(R Z2645 u123 123),Z3823⟩,⟨Z864,Z1729,(R Z2880 u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z948 84),Z1867,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z337 7),Z4053,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1174 71),Z2124,Z3328⟩,⟨⟨Z546,Z4125,Z546,Z546⟩,Z1447,Z2420,Z3613⟩,⟨(R u71 Z748 71),Z1590,(R u37 Z2714 37),Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1901 101),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z389 1),(R Z4070 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1217,(R u44 Z2228 44),Z3401⟩,⟨⟨Z602,(R Z4145 u126 126),Z602,Z602⟩,Z1506,(R Z2483 u108 108),Z3670⟩,⟨Z778,Z1614,Z2768,(R Z3904 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4019 u90 90),Z141,Z141⟩,Z1098,(R u37 (R u7 Z1971 7) 37),(R Z3232 u64 64)⟩,⟨⟨Z456,Z4089,Z456,Z456⟩,(R u57 Z1250 57),Z2330,Z3469⟩,⟨⟨Z678,(R Z4167 u126 126),Z678,Z678⟩,Z1534,(R Z2567 u58 58),Z3775⟩,⟨Z803,(R Z1657 u92 92),Z2824,Z3926⟩⟩,⟨⟨⟨Z287,Z4036,Z287,Z287⟩,(R u7 Z1135 7),Z2052,(R u124 Z3297 124)⟩,⟨⟨Z509,Z4107,Z509,Z509⟩,Z1363,Z2370,Z3564⟩,⟨(R u7 Z710 7),Z1566,Z2650,Z3828⟩,⟨Z881,(R (R Z1763 u106 106) u114 114),(R Z2885 u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R u37 Z1874 37),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z344 7),Z4057,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1186,(R u44 Z2132 44),Z3337⟩,⟨⟨Z567,Z4131,Z567,Z567⟩,Z1487,Z2435,Z3617⟩,⟨Z759,Z1595,(R u101 Z2742 101),Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4005,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1028,(R u37 Z1913 37),(R u57 Z3116 57)⟩,⟨⟨Z410,Z4074,Z410,Z410⟩,Z1222,(R u44 Z2236 44),Z3427⟩,⟨⟨(R Z623 u5 5),Z4149,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1511,(R Z2487 u108 108),Z3707⟩,⟨Z788,(R Z1630 u64 64),Z2773,Z3908⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4023 u90 90),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1104,(R u101 (R u71 Z1997 71) 101),(R Z3236 u64 64)⟩,⟨⟨Z460,Z4093,Z460,Z460⟩,Z1291,Z2340,Z3495⟩,⟨Z682,(R (R Z1551 u90 90) u126 126),Z2616,Z3783⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1677 1) 37),Z2839,Z3930⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4040,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1145 7),Z2056,(R u124 Z3308 124)⟩,⟨⟨Z520,(R Z4112 u126 126),Z520,Z520⟩,Z1367,Z2385,Z3570⟩,⟨(R u7 Z719 7),Z1572,(R u84 Z2680 84),Z3833⟩,⟨(R Z887 u20 20),Z1799,Z2894,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3972,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1002 84),(R u37 (R Z1888 u5 5) 37),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z365 71),Z4061,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1198,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3372⟩,⟨⟨Z583,(R Z4135 u106 106),Z583,Z583⟩,(R (R Z1498 u89 89) u125 125),(R u44 Z2442 44),Z3645⟩,⟨Z768,Z1603,Z2755,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,(R u101 Z1935 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4079,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u84 Z1227 84),(R u37 Z2285 37),Z3437⟩,⟨⟨Z631,(R Z4154 u114 114),Z631,Z631⟩,Z1515,(R u57 Z2499 57),Z3715⟩,⟨Z795,Z1636,(R (R Z2804 u114 114) u126 126),Z3916⟩⟩,⟨⟨⟨Z185,(R Z4027 u90 90),Z185,Z185⟩,Z1121,Z2023,Z3247⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4099 u126 126),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,(R Z1310 u58 58),Z2345,Z3519⟩,⟨Z699,Z1555,Z2639,Z3789⟩,⟨(R u65 Z840 65),Z1712,Z2856,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4044 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1158 71),Z2061,Z3317⟩,⟨⟨Z526,Z4116,Z526,Z526⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2401,Z3579⟩,⟨(R u7 Z725 7),Z1581,(R u124 Z2690 124),Z3841⟩,⟨Z917,Z1818,Z2905,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3959,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z944 84),Z1863,(R u57 Z2919 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4050,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1169 71),(R u57 Z2080 57),Z3324⟩,⟨⟨Z540,(R Z4121 u114 114),Z540,Z540⟩,Z1400,Z2414,Z3596⟩,⟨(R u71 Z742 71),Z1586,(R u37 Z2703 37),Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3978 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1895 101),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z370 71),Z4067,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1210,(R u44 Z2224 44),Z3385⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4141 u114 114),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1503,Z2469,Z3665⟩,⟨Z774,Z1608,Z2765,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4016,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1075 u69 69),Z1957,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z450,(R Z4086 u106 106),Z450,Z450⟩,(R u57 Z1244 57),(R u101 Z2317 101),Z3449⟩,⟨⟨Z659,Z4161,Z659,Z659⟩,Z1520,(R Z2563 u58 58),Z3757⟩,⟨Z800,(R Z1653 u92 92),Z2813,Z3923⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4033 u90 90),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1127,Z2031,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z496,Z4104,Z496,Z496⟩,Z1341,Z2351,Z3534⟩,⟨Z704,Z1560,(R (R Z2646 u113 113) u123 123),Z3824⟩,⟨Z869,Z1732,(R Z2881 u64 64),(R Z3942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z950 84),(R Z1868 u108 108),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z340 7),Z4054,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),Z2126,Z3331⟩,⟨⟨Z547,(R Z4128 u126 126),Z547,Z547⟩,Z1469,Z2427,Z3614⟩,⟨(R u71 Z749 71),Z1591,(R u37 Z2716 37),Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1022 84) u92 92),(R u101 (R Z1904 u69 69) 101),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z392 1),Z4071,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1219 84),(R u44 Z2230 44),Z3412⟩,⟨⟨Z605,Z4146,Z605,Z605⟩,Z1507,(R Z2484 u108 108),Z3689⟩,⟨Z780,Z1617,Z2769,Z3905⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4020 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1100,(R u37 (R u7 Z1973 7) 37),(R Z3233 u64 64)⟩,⟨⟨Z457,Z4090,Z457,Z457⟩,(R u57 Z1251 57),Z2332,Z3471⟩,⟨Z679,Z1540,Z2594,Z3776⟩,⟨Z804,(R Z1658 u92 92),Z2832,(R Z3927 u114 114)⟩⟩,⟨⟨⟨Z289,Z4037,Z289,Z289⟩,(R u7 Z1137 7),Z2053,Z3298⟩,⟨⟨Z512,(R Z4108 u114 114),Z512,Z512⟩,Z1364,(R (R Z2376 u106 106) u126 126),Z3566⟩,⟨(R u7 Z713 7),Z1568,Z2653,Z3829⟩,⟨Z882,Z1765,Z2887,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3968,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u37 Z1875 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z361 71),Z4058,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1191,(R Z2142 u58 58),Z3339⟩,⟨⟨Z573,(R Z4132 u106 106),Z573,Z573⟩,(R (R Z1495 u89 89) u125 125),(R u44 Z2436 44),Z3619⟩,⟨Z761,Z1597,(R (R Z2748 u113 113) u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4007,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1044 u5 5),(R u101 Z1932 101),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z415 65),Z4075,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1224,(R u44 Z2238 44),Z3430⟩,⟨⟨(R Z625 u5 5),(R Z4151 u126 126),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1512,(R u57 Z2490 57),Z3710⟩,⟨Z790,(R Z1631 u64 64),Z2776,Z3909⟩⟩,⟨⟨⟨Z182,(R Z4024 u90 90),Z182,Z182⟩,Z1105,(R u101 (R u71 Z1999 71) 101),Z3237⟩,⟨⟨Z462,Z4094,Z462,Z462⟩,Z1296,Z2341,Z3496⟩,⟨Z684,(R (R Z1552 u90 90) u126 126),Z2618,Z3784⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1678 1) 37),Z2841,Z3931⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4041 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1146 7),Z2057,(R u124 Z3309 124)⟩,⟨⟨Z522,Z4113,Z522,Z522⟩,Z1384,Z2388,Z3572⟩,⟨(R u7 Z720 7),Z1574,(R u124 Z2681 124),Z3835⟩,⟨(R u84 Z891 84),Z1813,Z2897,Z3950⟩⟩⟩,⟨⟨⟨⟨Z35,Z3973,Z35,Z35⟩,(R u84 Z1003 84),(R u101 Z1889 101),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z366 71),(R Z4063 u126 126),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1202,(R (R Z2218 u105 105) u108 108),Z3373⟩,⟨⟨(R Z593 u92 92),(R Z4136 u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1499 u89 89) u125 125),(R u44 Z2446 44),Z3647⟩,⟨Z770,Z1604,Z2757,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4011 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1054,(R u101 Z1936 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z440,Z4080,Z440,Z440⟩,Z1228,(R u37 Z2291 37),Z3443⟩,⟨⟨Z635,(R (R Z4156 u114 114) u126 126),Z635,Z635⟩,Z1516,(R u57 Z2503 57),Z3733⟩,⟨Z796,Z1641,Z2806,Z3918⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4028 u90 90) u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1123,Z2025,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4100 u126 126),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R Z1311 u58 58),Z2346,Z3524⟩,⟨Z700,Z1556,(R (R Z2641 u113 113) u123 123),Z3792⟩,⟨(R u65 Z843 65),Z1724,Z2858,Z3937⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4045,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1161 71),(R u57 Z2067 57),Z3318⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2404,Z3585⟩,⟨(R u71 Z733 71),Z1582,(R u124 (R u84 Z2691 84) 124),Z3854⟩,⟨Z932,(R u44 Z1829 44),Z2906,(R Z3954 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3961,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z945 84),(R Z1865 u108 108),(R u57 Z2920 57)⟩,⟨⟨Z334,Z4051,Z334,Z334⟩,(R u71 Z1171 71),(R u44 Z2119 44),Z3325⟩,⟨⟨Z541,Z4123,Z541,Z541⟩,Z1406,Z2415,Z3610⟩,⟨(R u71 Z745 71),Z1588,(R u37 Z2710 37),Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3979,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1019 84),(R u101 Z1896 101),(R u124 (R u122 Z3089 122) 124)⟩,⟨⟨Z386,Z4068,Z386,Z386⟩,(R u84 Z1213 84),(R u44 Z2225 44),Z3388⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4142,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1504,Z2481,Z3666⟩,⟨Z775,Z1611,Z2766,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4017 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,Z1958,Z3211⟩,⟨⟨Z452,Z4087,Z452,Z452⟩,(R u57 Z1245 57),(R (R Z2325 u105 105) u125 125),Z3456⟩,⟨⟨Z665,(R Z4163 u126 126),Z665,Z665⟩,Z1528,(R Z2565 u58 58),Z3762⟩,⟨Z801,(R Z1654 u92 92),Z2815,Z3924⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4034,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1128,Z2033,(R u124 Z3295 124)⟩,⟨⟨Z499,(R Z4105 u106 106),Z499,Z499⟩,Z1346,Z2353,Z3545⟩,⟨Z705,Z1562,Z2647,Z3826⟩,⟨Z871,Z1751,(R Z2883 u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z952 84),(R Z1869 u108 108),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z342 7),Z4055,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R u44 Z2128 44),Z3333⟩,⟨⟨(R u44 Z550 44),(R Z4129 u126 126),(R u44 Z550 44),(R u44 Z550 44)⟩,Z1470,Z2430,Z3615⟩,⟨(R u71 Z751 71),Z1592,Z2722,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1023,Z1905,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z395 1),Z4072,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u84 Z1220 84),(R u44 Z2232 44),Z3424⟩,⟨⟨Z609,(R Z4147 u114 114),Z609,Z609⟩,Z1509,Z2485,Z3691⟩,⟨Z785,(R Z1628 u64 64),Z2770,Z3906⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4021 u90 90),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1102,(R u37 (R u7 Z1974 7) 37),(R Z3234 u64 64)⟩,⟨⟨Z458,(R Z4091 u114 114),Z458,Z458⟩,(R u57 Z1254 57),Z2335,Z3472⟩,⟨Z680,(R (R Z1548 u90 90) u126 126),Z2607,Z3778⟩,⟨Z808,(R u37 (R u1 Z1666 1) 37),Z2834,(R Z3928 u114 114)⟩⟩,⟨⟨⟨Z290,Z4038,Z290,Z290⟩,(R u7 Z1139 7),Z2054,Z3300⟩,⟨⟨Z515,Z4109,Z515,Z515⟩,Z1365,(R (R Z2380 u106 106) u126 126),Z3568⟩,⟨(R u7 Z714 7),Z1569,Z2659,Z3830⟩,⟨Z884,Z1773,Z2892,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z999 84),(R u37 Z1876 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z362 71),(R Z4059 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1196,Z2170,Z3341⟩,⟨⟨Z574,(R Z4133 u106 106),Z574,Z574⟩,(R (R Z1496 u89 89) u125 125),Z2439,Z3620⟩,⟨Z762,Z1598,Z2753,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4008 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1046 u5 5),(R u101 Z1933 101),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z418 65),(R Z4077 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1225 84),(R u44 Z2241 44),Z3433⟩,⟨⟨Z626,Z4152,Z626,Z626⟩,Z1513,(R u57 Z2493 57),Z3712⟩,⟨Z791,(R Z1632 u64 64),Z2795,Z3910⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4025 u90 90) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1107,(R u101 (R u71 Z2000 71) 101),Z3245⟩,⟨⟨Z467,Z4095,Z467,Z467⟩,Z1300,Z2342,Z3501⟩,⟨Z687,Z1553,Z2620,Z3786⟩,⟨(R u1 Z821 1),(R u101 (R u65 Z1692 65) 101),Z2850,Z3932⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4042,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),Z2058,Z3310⟩,⟨⟨Z523,(R Z4114 u106 106),Z523,Z523⟩,(R (R Z1388 u89 89) u92 92),Z2392,Z3574⟩,⟨(R u7 Z722 7),Z1579,(R u124 (R u84 Z2682 84) 124),Z3837⟩,⟨(R u84 Z902 84),Z1814,Z2903,(R Z3951 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3974 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1012 84),(R u101 Z1890 101),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z367 71),Z4064,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1203 u20 20),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3375⟩,⟨⟨(R Z594 u108 108),(R (R Z4138 u106 106) u126 126),(R Z594 u108 108),(R Z594 u108 108)⟩,Z1500,Z2450,Z3651⟩,⟨Z771,Z1605,Z2758,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1056,(R u101 Z1937 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z443,Z4082,Z443,Z443⟩,Z1232,Z2299,Z3445⟩,⟨⟨(R Z647 u69 69),(R Z4157 u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1517,Z2557,Z3742⟩,⟨Z797,Z1642,Z2807,Z3920⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4029 u90 90),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1124,Z2027,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4101,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R Z1312 u58 58),Z2347,Z3527⟩,⟨Z701,Z1557,(R (R Z2642 u113 113) u123 123),Z3801⟩,⟨(R u65 Z849 65),Z1726,Z2859,Z3938⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4046,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),(R u57 Z2070 57),Z3319⟩,⟨⟨Z531,Z4118,Z531,Z531⟩,(R (R Z1392 u92 92) u123 123),Z2409,Z3589⟩,⟨(R u71 Z736 71),Z1583,(R u84 Z2692 84),Z3861⟩,⟨Z935,Z1830,Z2908,Z3955⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2262228 ok2262228)
