import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 106115691372703) (lf 1572928) (lf 141839281831940)) (node (lf 7822230220957885309060) (lf 1761367) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8338730055520019054755) (lf 1108016365720846502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35737416622125) (lf 16980599005) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 40134926082057) (lf 125908377247941) (lf 40134926082057) (lf 40134926082057)) (node (lf 84628054252200188107210760) (lf 14967070931) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8412526040113556504708) (lf 139104396091621) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12282388643) (lf 3211535) (lf 12282388643) (lf 12282388643))) (node (node (lf 1433745) (lf 1794253) (lf 1433745) (lf 1433745)) (node (lf 1286173) (lf 6510338135) (lf 1286173) (lf 1286173)) (node (lf 1384489) (lf 1974385) (lf 1384489) (lf 1384489)) (node (lf 1107989974220161190) (lf 3473719) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 29139004497941) (lf 1008921229187940496) (lf 29139004497941) (lf 29139004497941)) (node (lf 35736342732825) (lf 15504007331) (lf 35736342732825) (lf 35736342732825)) (node (lf 837765199746654370) (lf 1859763) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12953542837) (lf 3457383) (lf 12953542837) (lf 12953542837)))) (node (node (node (lf 10872832132) (lf 11806208975238511067168) (lf 1835104) (lf 10872832132)) (node (lf 100615582834835) (lf 1108007568553951382) (lf 100615582834835) (lf 100615582834835)) (node (lf 55528357437477) (lf 57731273498665) (lf 55528357437477) (lf 55528357437477)) (node (lf 106114751783081) (lf 1024113) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 92919001391241) (lf 56630687899719) (lf 92919001391241) (lf 92919001391241)) (node (lf 88520954912905) (lf 9224371956933029675162) (lf 88520954912905) (lf 88520954912905)) (node (lf 56628540153895) (lf 139104396091565) (lf 56628540153895) (lf 56628540153895)) (node (lf 12148170917) (lf 3424537) (lf 12148170917) (lf 12148170917))) (node (node (lf 14026940553) (lf 14027432133) (lf 14026940553) (lf 14026940553)) (node (lf 10805813397) (lf 122610177982622) (lf 10805813397) (lf 10805813397)) (node (lf 89464347826477860678565896) (lf 132507124990160) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35737953558581) (lf 3440955) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 99516071190675) (lf 14698586323) (lf 99516071190675) (lf 99516071190675)) (node (lf 123705863954585) (lf 130307497435301) (lf 123705863954585) (lf 123705863954585)) (node (lf 11068532859376786243596) (lf 1024085) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12953493661) (lf 3449251) (lf 12953493661) (lf 12953493661)))) (node (node (node (lf 13221568645) (lf 106115624206496) (lf 2064508) (lf 13221568645)) (node (lf 118209782145171) (lf 48934106603545) (lf 118209782145171) (lf 118209782145171)) (node (lf 125906229436579) (lf 62129453998121) (lf 125906229436579) (lf 125906229436579)) (node (lf 106114751733905) (lf 925761) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 900803498022609028) (lf 15436792007) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 87971199107208) (lf 139103053766869) (lf 87971199107208) (lf 87971199107208)) (node (lf 127005875314855) (lf 9298226494919463764140) (lf 127005875314855) (lf 127005875314855)) (node (lf 1499191) (lf 3457321) (lf 1499191) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 13758931085) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 10671579287) (lf 123709958095008) (lf 10671579287) (lf 10671579287)) (node (lf 792726454291169416) (lf 132506990543024) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 35737953558553) (lf 3375433) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 117108525703317) (lf 1744981) (lf 117108525703317) (lf 117108525703317)) (node (lf 123708011454617) (lf 1062975421309026468) (lf 123708011454617) (lf 123708011454617)) (node (lf 11879702695) (lf 696373) (lf 11879702695) (lf 11879702695)) (node (lf 16980025517) (lf 3383707) (lf 16980025517) (lf 16980025517)))) (node (node (node (lf 1122313) (lf 117111747322053) (lf 1122313) (lf 1122313)) (node (lf 963870386419851410) (lf 48933972287513) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 125905424130181) (lf 1941613) (lf 125905424130181) (lf 125905424130181)) (node (lf 7084346957107568115856) (lf 3252619) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 24740957888517) (lf 110514207752328) (lf 24740957888517) (lf 24740957888517)) (node (lf 32437539397651) (lf 139103322218653) (lf 32437539397651) (lf 32437539397651)) (node (lf 127005875364007) (lf 132507192090799) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015642742935) (lf 3473717) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 12013707411) (lf 132506252353741) (lf 12013707411) (lf 12013707411)) (node (lf 14966841503) (lf 15504023779) (lf 14966841503) (lf 14966841503)) (node (lf 96768365985928) (lf 2023603) (lf 96768365985928) (lf 96768365985928)) (node (lf 35737953443865) (lf 3490135) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 117108525670533) (lf 120960574963860) (lf 117108525670533) (lf 117108525670533)) (node (lf 11208532131) (lf 1612349146718330918) (lf 11208532131) (lf 11208532131)) (node (lf 12819226791) (lf 16980599019) (lf 12819226791) (lf 12819226791)) (node (lf 4362592315) (lf 1409068) (lf 4362592315) (lf 4362592315))))) (node (node (node (node (lf 1204357) (lf 864796144299262110) (lf 1638472) (lf 1204357)) (node (lf 1237015) (lf 1540282755513507910) (lf 1237015) (lf 1237015)) (node (lf 1351717) (lf 1071983720075411622) (lf 1351717) (lf 1351717)) (node (lf 35737416605737) (lf 16980484317) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 92918464454789) (lf 125908377182341) (lf 92918464454789) (lf 92918464454789)) (node (lf 84628054252200188107194376) (lf 16846151899) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1368103) (lf 132507057823949) (lf 1368103) (lf 1368103)) (node (lf 12282388627) (lf 3244303) (lf 12282388627) (lf 12282388627))) (node (node (lf 11678236816) (lf 1925325) (lf 11678236816) (lf 11678236816)) (node (lf 18143888236565) (lf 123710025195735) (lf 18143888236565) (lf 18143888236565)) (node (lf 89464347826477860678582308) (lf 7584210993) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1107989974220161174) (lf 3506487) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 46731190542357) (lf 1080978823225868432) (lf 46731190542357) (lf 46731190542357)) (node (lf 53328528777241) (lf 15772442787) (lf 53328528777241) (lf 53328528777241)) (node (lf 1053944579064430763) (lf 1728691) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16980123835) (lf 3506535) (lf 16980123835) (lf 16980123835)))) (node (node (node (lf 78582687194285503361908741) (lf 12953575601) (lf 1867876) (lf 78582687194285503361908741)) (node (lf 100615985504407) (lf 1108003719927611542) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517145063587) (lf 62129454243913) (lf 99517145063587) (lf 99517145063587)) (node (lf 132503030849705) (lf 1024097) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 110511187435657) (lf 127008023060679) (lf 110511187435657) (lf 110511187435657)) (node (lf 720660063086346376) (lf 1810525) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 100616656707747) (lf 139104127590605) (lf 100616656707747) (lf 100616656707747)) (node (lf 99517816152213) (lf 3490073) (lf 99517816152213) (lf 99517816152213))) (node (node (lf 11879587985) (lf 14832771277) (lf 11879587985) (lf 11879587985)) (node (lf 10805829783) (lf 1843297) (lf 10805829783) (lf 10805829783)) (node (lf 97318121824421) (lf 132507124990128) (lf 97318121824421) (lf 97318121824421)) (node (lf 31339772813353) (lf 3375425) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 117108257235091) (lf 14295916691) (lf 117108257235091) (lf 117108257235091)) (node (lf 123708011454623) (lf 129757741859012) (lf 123708011454623) (lf 123708011454623)) (node (lf 11879686309) (lf 1024053) (lf 11879686309) (lf 11879686309)) (node (lf 16980123829) (lf 3219847) (lf 16980123829) (lf 16980123829)))) (node (node (node (lf 11074183301) (lf 1613893) (lf 11074183301) (lf 11074183301)) (node (lf 118209782210711) (lf 53332287348809) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517413531813) (lf 16040960235) (lf 99517413531813) (lf 99517413531813)) (node (lf 132504104607913) (lf 794689) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 900812294115631236) (lf 1646665) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 87971199090824) (lf 123709890928845) (lf 87971199090824) (lf 87971199090824)) (node (lf 100617059360931) (lf 1957999) (lf 100617059360931) (lf 100617059360931)) (node (lf 1396149973103861798) (lf 3457325) (lf 1396149973103861798) (lf 1396149973103861798))) (node (node (lf 1204243) (lf 15906611405) (lf 1204243) (lf 1204243)) (node (lf 12819095707) (lf 1013431976714698912) (lf 12819095707) (lf 12819095707)) (node (lf 96768366002340) (lf 2056439) (lf 96768366002340) (lf 96768366002340)) (node (lf 31339772715033) (lf 3195211) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 99516071190661) (lf 12544200349672429617172) (lf 99516071190661) (lf 99516071190661)) (node (lf 123708011454609) (lf 129757741613220) (lf 123708011454609) (lf 123708011454609)) (node (lf 16040468655) (lf 16577781975) (lf 16040468655) (lf 16040468655)) (node (lf 16980025501) (lf 1245208) (lf 16980025501) (lf 16980025501)))) (node (node (node (lf 40133852209157) (lf 125907840344261) (lf 40133852209157) (lf 40133852209157)) (node (lf 1253401) (lf 53332287234073) (lf 1253401) (lf 1253401)) (node (lf 125906229502117) (lf 132507057873125) (lf 125906229502117) (lf 125906229502117)) (node (lf 12282405043) (lf 3391749) (lf 12282405043) (lf 12282405043))) (node (node (lf 918828892453707908) (lf 114362699792520) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 50031738724379) (lf 139103053717709) (lf 50031738724379) (lf 50031738724379)) (node (lf 819750800968704162) (lf 132507192058031) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 135802505322663) (lf 3359031) (lf 135802505322663) (lf 135802505322663))) (node (node (lf 10403111059) (lf 132506252353737) (lf 10403111059) (lf 10403111059)) (node (lf 1318945) (lf 15772459235) (lf 1318945) (lf 1318945)) (node (lf 32438747504683) (lf 2056419) (lf 32438747504683) (lf 32438747504683)) (node (lf 172627486793770) (lf 3227993) (lf 172627486793770) (lf 172627486793770))) (node (node (lf 117110136283269) (lf 117112082825364) (lf 117110136283269) (lf 117110136283269)) (node (lf 11476967587) (lf 1612345848116068390) (lf 11476967587) (lf 11476967587)) (node (lf 16040452263) (lf 16980599003) (lf 16040452263) (lf 16040452263)) (node (lf 4362592311) (lf 1474612) (lf 4362592311) (lf 4362592311))))) (node (node (node (node (lf 1335429) (lf 860289795624386718) (lf 1736788) (lf 1335429)) (node (lf 47832447000599) (lf 1540279456911376406) (lf 47832447000599) (lf 47832447000599)) (node (lf 29140078370853) (lf 1108012517094375590) (lf 29140078370853) (lf 29140078370853)) (node (lf 62125695672361) (lf 139105000063196) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 92919001325701) (lf 954875284611965060) (lf 92919001325701) (lf 92919001325701)) (node (lf 84122774184073) (lf 14698569883) (lf 84122774184073) (lf 84122774184073)) (node (lf 30239321546787) (lf 132507057823917) (lf 30239321546787) (lf 30239321546787)) (node (lf 1482805) (lf 3375385) (lf 1482805) (lf 1482805))) (node (node (lf 10805715081) (lf 1925339) (lf 10805715081) (lf 10805715081)) (node (lf 18143888236557) (lf 123710025195679) (lf 18143888236557) (lf 18143888236557)) (node (lf 89464347826474012186542088) (lf 132507192107217) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1107986125593821334) (lf 3359035) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 29139004465157) (lf 1080987069898653840) (lf 29139004465157) (lf 29139004465157)) (node (lf 35736342732817) (lf 1876069) (lf 35736342732817) (lf 35736342732817)) (node (lf 1417261) (lf 1126035161941164210) (lf 1417261) (lf 1417261)) (node (lf 16980074677) (lf 3482023) (lf 16980074677) (lf 16980074677)))) (node (node (node (lf 10000343173) (lf 12953575585) (lf 1884262) (lf 10000343173)) (node (lf 118209782161559) (lf 1108007568553853078) (lf 118209782161559) (lf 118209782161559)) (node (lf 125905424130211) (lf 57731273269289) (lf 125905424130211) (lf 125905424130211)) (node (lf 132504104607919) (lf 1024065) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 110512261177481) (lf 14362935495) (lf 110512261177481) (lf 110512261177481)) (node (lf 87971199107220) (lf 123709890978005) (lf 87971199107220) (lf 87971199107220)) (node (lf 127004935774371) (lf 139104127590573) (lf 127004935774371) (lf 127004935774371)) (node (lf 12148056213) (lf 3375401) (lf 12148056213) (lf 12148056213))) (node (node (lf 14027071633) (lf 14832738501) (lf 14027071633) (lf 14027071633)) (node (lf 12819112095) (lf 123709890896033) (lf 12819112095) (lf 12819112095)) (node (lf 92919941079177) (lf 1085498367919390896) (lf 92919941079177) (lf 92919941079177)) (node (lf 31339772813337) (lf 3408193) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 117108525670547) (lf 14430134419) (lf 117108525670547) (lf 117108525670547)) (node (lf 106113677861009) (lf 129757741858980) (lf 106113677861009) (lf 106113677861009)) (node (lf 11611185293) (lf 827477) (lf 11611185293) (lf 11611185293)) (node (lf 16980123821) (lf 3416479) (lf 16980123821) (lf 16980123821)))) (node (node (node (lf 13221666949) (lf 46734143692805) (lf 13221666949) (lf 13221666949)) (node (lf 819742003801809042) (lf 48934106505241) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 99517145063557) (lf 16846250155) (lf 99517145063557) (lf 99517145063557)) (node (lf 132503030800529) (lf 3195139) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 900812294652502148) (lf 99135754527523827993837576) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1269787) (lf 139103322218709) (lf 1269787) (lf 1269787)) (node (lf 127005338427555) (lf 7584211047) (lf 127005338427555) (lf 127005338427555)) (node (lf 1396149973103861782) (lf 3375413) (lf 1396149973103861782) (lf 1396149973103861782))) (node (node (lf 1812111379) (lf 15906480269) (lf 1812111379) (lf 1812111379)) (node (lf 12819095703) (lf 123709957996704) (lf 12819095703) (lf 12819095703)) (node (lf 92919873962120) (lf 2023651) (lf 92919873962120) (lf 92919873962120)) (node (lf 35737953542169) (lf 3391829) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 117108257235077) (lf 121510330671253) (lf 117108257235077) (lf 117108257235077)) (node (lf 7084274890716363292816) (lf 1892455) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11745452199) (lf 16577781943) (lf 11745452199) (lf 11745452199)) (node (lf 864793395117523100) (lf 1277980) (lf 864793395117523100) (lf 864793395117523100)))) (node (node (node (lf 40134925950981) (lf 125908377215173) (lf 40134925950981) (lf 40134925950981)) (node (lf 84628054252200188107210772) (lf 12691792317210438467608) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 125906229436549) (lf 139104396091627) (lf 125906229436549) (lf 125906229436549)) (node (lf 12148170915) (lf 3424517) (lf 12148170915) (lf 12148170915))) (node (node (lf 148437157003280) (lf 114362699776136) (lf 148437157003280) (lf 148437157003280)) (node (lf 120407194820755) (lf 139103053717661) (lf 120407194820755) (lf 120407194820755)) (node (lf 1035923583082487970) (lf 131957436268718) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 135802505322647) (lf 3408183) (lf 135802505322647) (lf 135802505322647))) (node (node (lf 7748434236364146507923) (lf 132505178546321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35736342749213) (lf 15369789603) (lf 35736342749213) (lf 35736342749213)) (node (lf 32438613270563) (lf 2056403) (lf 32438613270563) (lf 32438613270563)) (node (lf 172627486793754) (lf 3514795) (lf 172627486793754) (lf 172627486793754))) (node (node (lf 6641530511650192507012) (lf 990909030104334484) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12013838499) (lf 13208364209916567142438) (lf 12013838499) (lf 12013838499)) (node (lf 16040583343) (lf 16980598971) (lf 16040583343) (lf 16040583343)) (node (lf 4228341815) (lf 1490998) (lf 4228341815) (lf 4228341815))))) (node (node (node (node (lf 1335443) (lf 1581121) (lf 1753174) (lf 1335443)) (node (lf 87421443301523) (lf 999917328870719638) (lf 87421443301523) (lf 87421443301523)) (node (lf 24741763391493) (lf 1108016365720617126) (lf 24741763391493) (lf 24741763391493)) (node (lf 35737416605713) (lf 210014103650366) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 110512261111941) (lf 1026932878649892996) (lf 110512261111941) (lf 110512261111941)) (node (lf 88520954929289) (lf 16846119067) (lf 88520954929289) (lf 88520954929289)) (node (lf 30239724216359) (lf 139104396091597) (lf 30239724216359) (lf 30239724216359)) (node (lf 1387139475112755220) (lf 3408153) (lf 1387139475112755220) (lf 1387139475112755220))) (node (node (lf 11879456905) (lf 15705260236) (lf 11879456905) (lf 11879456905)) (node (lf 51129505521691) (lf 123710025162911) (lf 51129505521691) (lf 51129505521691)) (node (lf 89464347826477860678582280) (lf 132507057660081) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1107989974220062870) (lf 3391803) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 46731190509573) (lf 14430150867) (lf 46731190509573) (lf 46731190509573)) (node (lf 106113677910169) (lf 130307497681061) (lf 106113677910169) (lf 106113677910169)) (node (lf 26941055131685) (lf 1024101) (lf 26941055131685) (lf 26941055131685)) (node (lf 12953493677) (lf 3252619) (lf 12953493677) (lf 12953493677)))) (node (node (node (lf 11074084997) (lf 12953460897) (lf 1966192) (lf 11074084997)) (node (lf 100615985488019) (lf 48934106603593) (lf 100615985488019) (lf 100615985488019)) (node (lf 125905692565667) (lf 57731139051561) (lf 125905692565667) (lf 125905692565667)) (node (lf 132503030833321) (lf 925793) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 110512261243017) (lf 15436677319) (lf 110512261243017) (lf 110512261243017)) (node (lf 84122707067016) (lf 139103322218715) (lf 84122707067016) (lf 84122707067016)) (node (lf 100617059377319) (lf 130307497500845) (lf 100617059377319) (lf 100617059377319)) (node (lf 99517749035156) (lf 3424553) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 14027202705) (lf 15906480325) (lf 14027202705) (lf 14027202705)) (node (lf 14966595743) (lf 123709958095056) (lf 14966595743) (lf 14966595743)) (node (lf 97318121824393) (lf 132507124760752) (lf 97318121824393) (lf 97318121824393)) (node (lf 35737953558569) (lf 3440961) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 117110136283283) (lf 14698569875) (lf 117110136283283) (lf 117110136283283)) (node (lf 123705863905425) (lf 125909249589412) (lf 123705863905425) (lf 123705863905425)) (node (lf 15906218149) (lf 827445) (lf 15906218149) (lf 15906218149)) (node (lf 16980123805) (lf 3359103) (lf 16980123805) (lf 16980123805)))) (node (node (node (lf 13221798021) (lf 46734412128261) (lf 13221798021) (lf 13221798021)) (node (lf 963857191877664914) (lf 53332287332425) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 125906229469349) (lf 9224444023324234498218) (lf 125906229469349) (lf 125906229469349)) (node (lf 132504104607889) (lf 3227907) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 24740957921293) (lf 936859236700815496) (lf 24740957921293) (lf 24740957921293)) (node (lf 32437673631771) (lf 139103322218701) (lf 32437673631771) (lf 32437673631771)) (node (lf 127005875298467) (lf 132507192090855) (lf 127005875298467) (lf 127005875298467)) (node (lf 105015642841255) (lf 3391797) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 10134659219) (lf 8707854109071898083468) (lf 10134659219) (lf 10134659219)) (node (lf 14966579351) (lf 123709823778976) (lf 14966579351) (lf 14966579351)) (node (lf 96768366002312) (lf 2023635) (lf 96768366002312) (lf 96768366002312)) (node (lf 31339638497305) (lf 3359063) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 117110136316053) (lf 120960574963908) (lf 117110136316053) (lf 117110136316053)) (node (lf 8264866511433774596240) (lf 1612349146718330950) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12819226795) (lf 16577650871) (lf 12819226795) (lf 12819226795)) (node (lf 35738356244535) (lf 1376296) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 40134926016521) (lf 125907571875973) (lf 40134926016521) (lf 40134926016521)) (node (lf 84628054252196339615170568) (lf 14832853147) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 6641602578041397330052) (lf 139104127639781) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12148170899) (lf 3482023) (lf 12148170899) (lf 12148170899))) (node (node (lf 1302673) (lf 181426532859980) (lf 1302673) (lf 1302673)) (node (lf 981886983952629915) (lf 1826911) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1035927981531652258) (lf 131407344877742) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 855784546461073558) (lf 3424567) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 1220629) (lf 132506252353681) (lf 1220629) (lf 1220629)) (node (lf 18143888220177) (lf 15772475619) (lf 18143888220177) (lf 18143888220177)) (node (lf 58827831877675) (lf 1859795) (lf 58827831877675) (lf 58827831877675)) (node (lf 12819325099) (lf 3359079) (lf 12819325099) (lf 12819325099))) (node (node (lf 7822230220957885309074) (lf 120960574849172) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11476983971) (lf 1108016365720846534) (lf 11476983971) (lf 11476983971)) (node (lf 1450033) (lf 2072701) (lf 1450033) (lf 1450033)) (node (lf 106115691372719) (lf 1523770) (lf 106115691372719) (lf 106115691372719))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x142e037807b00111166111845881cf03b4073450986460c6c123441588ba1052283c04f069514161598246860b04dc18245038056010a24ec43f048d1256224840081df127c24a800880f304c40e081a308f61274077406d80da01e2280c31f05e113fe09884c1093d13f616c8465093e0d9227dc2ef0443088412344f985ba0d921d0c2b50741109609b842489ef03e409d4315862a040200ac277002a09e227ac2b10576091a077c2d9038e03bc26444f38092013c0ab42a385460d92278c37906f6091a0f6c1ed07f113be1c7840e89db07bc1fa422b881a101c201822b081513ae20283f5057a1042141c229050513a6088811d09cf09ac00440ff81fe04ea272c0890389138e08281a6824f045c09344e1878e0ef226fc1cb07f90cf60b9833c89bb0e24207441d881e0cbe1c48410821f043c197841c89b707f40d944d984460c1a257c17d06990f8618d82ec82ef03540e0810102ee080a1d7c3af095d0c3e18783e088db0ac41c243ef84ce0fba0dac1cd036903be23680ee84370b6410d44d78646086a217c377085d133626683f689ab0c8422144d381fe04f204cc03f0052026405842498492098a14bc40504ce101a149c29b05260a5c1f9840705161012268c3d705091276236849d038112ae09883750955133e1bb84cf0972132c004836108f1133e0c884b680f301e400444cd83ae0fea265c48f051a010a264c47f00620552011c19100460562263c3fb039a0ff2242c0070909034e069820281ab071406a81c0802300440a844c584d6105c1b181ae898709ec13c824d044d13060a9800f02ad12160d0848488f7068423d4027804e12fe08c8158849f093c1a844bd822e110225dc27900de002225cc1a3091e010c04781c2896f00b40ac44b583ca07ac1ff81f9080111fe0a9804702a910be0d1847e838f046421741bf838e06fa252c267056a1292259c327063a091a128c25504a10b7e04580b0824f064c0a94125866e0b7c1804087810e02aa000c127024a0002258c00d002605521d0c267082506d61d081b487630d441a48173067d020611482f680ff01fc001808082930ec40a443e3819e0b221d1c3a307c512be1e78208895b09a41588278895306bc20f819f033a12a2255c2d9060912a6111800888bb065422e44a7803600021cec39d0781129613b8279002a089a251c2b304b20b5a250c19b03890a2e1bb808d0515127e0d0849d8346002223ec1d900c6038423e449b833606ba24cc3390699125e1ba82e1026e0c021f8c2d905d90fb619083848437086c17543e986560c7c12343958382071406a831180ae025a10ac395028505260108311029100760338039042a0074083839a87cf021404f43a582b6000204fc09f074a0e6422a43e582ba076a1f0c10902910f761ae8278850f0a1c1448373045d0f6e16d8364860f0d8c13e430386060d5418343d987ce0f6a005c3e900150e6e1f6839a878f0fb41e343a387ba0f621cec3e507c100f61d1803c80170e74005439b8736002a0a2c12902890f161f883c4892b02440e1428d86ee024c0e14205808200fc1024287850e0d5c146449380220bba226c1c30382022c2264491825e0702247c20103fe010a218c191086111b6013846c891b0654245c02d02ad12260418284890f0d4c21cc327070902a6022800d015200c2219c1c5038605e421c441f835e0d8c13d41f783a207dc104841f09050ec621983b0890b04ac2124483810a06d21d4c3e907510e9e1d380a2873f0e7c1d84481826207021d7c3e9075d094612882f0872b0e541d742ab855609ca23fc091038911f614c80210145029e053815088f704ac0e0441d84420bc21d5c3dd07550d6e1ad82db083a0e1223cc21f05dd03be232811902aa0bb4177824f00220892074c0e901dd08ae16c8373045511de09481b288eb08141084473861204a40a1447182520c340a24469856211a21ebc3f107ad11be0768191042111b608c815488d7088413b446984d209f2233c2d9086d119608c822305dd118e16182ce88c30cdc16f82fe88bf09a413b445d8316010a22dc31b05b60baa22cc07504f5086610c827688af065c0c6804288ab07f40da4453843a0baa228c2dd05d9113e0ab80f902b11136097804288970e34208444987261022223c3fb088b0dc4202444385b20baa220c32105d903d616782d7019e03d221fc24f049a0e1221ec26b04f510ee1aa82ec886f08741774359825e10dc0ff81c786b2071a21cc0cd008510de0ff81be81cf039c0214435831204bc0ab4433873e0ee21d9c3e5076510c60c48042885f0434004442d83d61042215c26904f110a61c8840e845708ac18243eb80de0faa213c25b05ad0fae135805c8473087411c43d383ee10821ddc39907590e8604e83bb07e20e9211fc03d047e0e841f583d2884b07040e280d5012d0fbe15a82788517099c14543bf87e20fba04ac19f033a002202dc0d100b602521dbc3e9077d0be609482f8874f0edc1f683a6884701ac1358278864b0bbc176824f044903be077804282370c9408d82ec87bf0fc41ef4421839e060c09482090366107e1e5839987e20eea1cac3e9079d0006000803d072a0fac1d0439780020e641cb43d587da0f5220ec2af056e091a20dc2b5070910661f683b6882f042c08a8008882b04c40ab4413843a09da0e4c1c907f5) (ReplayFast.packedGroup 6 0x425a81f103e60fe41fa80e10722103c02a80a3064203a41fb818304120f3c1d4847d080a0ad400e841a80ab0e442078001089607cc1fa80e103e20fe425a80550806026c103840b013a034c1fb851f056a0fbc25284a3035a096405480f5032a0562069c02101b9028e22581e500aa000410381d103b20ff41fb80af06ee077c202850b01a5027622581e500aa0a04000809b040e07440ec83fd07ee02bc1bb8405052e034c15a81ad002a04ac08d4055872610242258055013a0fe4196839106b6103c07282b508360de41bd824704420964178816d04ad0276051809d08960154103816503ea0ae41c8840f07da0de41bd824704b20b3c1f182d681cb111c051c44901ca02741ff81f9089601542018001080e0a540f881f307f20fd40708391081e0c8407483f70042060c10483cf075211f4051840500be0ad420d835d06f21482072c44b00aa00040e881d903aa02bc1fe83f707f6101408b819b035e01ec037800905ba1104214409d88920394225837d00aa0e4420783210836111a02ac40b0206112422581070806000420382950136081c07283ff03f2147c21481f103e60fe41fa80e102b60ff40e8808503ee120c0c08187076e0f0c1e483ab03b60774050809d02ba02dc02a84a682b70ad40cd815b098a06bc13e8115044e0c9c2438259051e070406a845d095e080a0adc07b00de06b4004812b0991043e1b68404820f112c201800107ee102c08383ff03f2040c01081d903e207cc1fc83f501c20372083c40b01ca040e1b783fa81cb0794225401d86ba0de41bd801c81bb060c1d7830e81b701841d381a6819b0c8c1754015802a12ea063c2db07c103161568504817701ac28c40ab80ce108c004407188260d7405a402b88ba113a000c3f300560004103849508960ad421180ab00ce002405d8391081e00641f6807103ea0de41bd810f048d02ee0158207092a112c15a80ab06fa02d61f6842880cf088c03340ab800202361fd807386de102a033c07504fd014e16c83f105d605d401ec017001100ae0008446803b088413b4019895a0ad425983dd083500060d28001071a0fcc202841100ee081c24a82b5095a0f741c8840f09660e12005c073023a06ba000c33907f60074206838d08220e44207827100020fdc25e851e800310342248391081e07c41fc81e507fe07cc1fa83f3015e081c0a0818300560ff428882d90642135413682ed04261434081851d0352014c00081db03ba056c0ae80b500160ef41cc83cb0412036c01e80c3018a0e5c1cd80190165002e22a84db0106048c02e835706ba09bc092849c8003060c1e483c5076e0f2c22a84db0412020c06d80dd01ca02ac000801900ce00e4005402b83ca066c066401d871a10442248391081e0fcc0578271011a0ff411d8391081e07941ff82f503e20fe40f983f507e60b2c1038141030611dc1e983bd0782037407283c707aa0e7c0ed81dd02b605740af80b90176030c063803d047e0f641cb8217020e0074139847308060a74205802b050208c2046c38d08220e44207844904e2023411dc23b07ed023617a8391081e112413882070282147c0cd81e501190ce61fd84b50895077e08681de85fb0dd417e428f82620a3a0efc1a103bd01e61ba807881df0ddc077430586ea13f217ec1a10849043e16e810e82f30ddc0bc417586ea0c1207fc17501fd0a7e1ba840c828f00840a3428f825e052c126c34f06a20c7419f40af815e07641fb81d507f6112c22482710722103c11dc0e90a3d0726006815082ef11740bb812f02a505de22e84b7008504e61bb847b01dd046e25884c8815f02bc09c8391081e11241c6841107fa072428880e9822e0a3a057c20708920e441c684110a26103c1f980af01d205dc12640e9833609c420b823305fa147a057c1e5033602bc066c37502ee06bc28880e90a3a022408d80cc839f0e14169837b059105de1ba850d035a04dc1708176815f07940cd8511011b073c0d7851d015e00ac0468230815f066c0d7811d0222033409e8041006602ba066c089033606bc0f984a1037e0d5c1a980cd00ba0fb414f80be839f0c841ad81ad05d904e610381ce81d30dd40cd80e9035e04e4272851c82ef066c0bb40e981d202b4059808b0a05046e08d81c282ef07940bb411b819a04e4101402b8642096c1ad83b1023608ec1a8834900560ce40cc44178336100c207802f04b602bc11d8417046205641bb843285fb045c0d7850d05ba146a147c32106b61102142c28f04520a141d182fc8903105c1fb445186ea1202136c11108a105e613680910511034e0cd81af022a042c20b80ef012209b4217805d02f2034a112c3ed044a1352274c21d08ce09ee274827a80d3067c03481ae8a030b6c28044bd85b212f2294c2b10441149e1b584108a4b087c17945238252136a290c37b044209f20e7c3f70802073c1fe451f8a22101228ec11d0222002228dc117035e01cc19241df825611ec16e817703be0402057c069011202ba219c45d032a022c21982de8a3301d4004451785b60c5a046c377011a02bc0568045086514561c584108a2709c4223451186da102a269c17509a509361ba8131094202240cd8417035d00f606e80e50079089612684d50642089400b83f0819b00fc06680ab0a1f003c019450d80d201cc004430585c20c12212c0070849)) (q (ReplayFast.packedGroup 6 0x127c18380130391011614f8131008a01541fd836f00f2102a022c201091e10c4245400b87ee039c1198045001600940464045826201e411d848f038e11fa012c1eb065d002e1fb813101ce103c005818f0002100405a815702a6130401884f3031e05bc1a8400b87ee103c14f81310116066c06a845d02a6120421781d702620a7c0cd80d508ba054c08b8181004a002c247804509e607ac208835107160cc412980d881170fdc207813101ce0fec0008401016a064c0a984c1024210bc0454121853e1214116817f0241043e1b08119093d039e1fb80a7800200bc200405183ca0142052c201033d010e07880b2805f0504021802f09020fec045c1c700e500be045840301120d64073802e81170294045843501cd029605380890466010c0078029014a123c24f8009089a04341ab840b0986043a045c0a7011610c412081b902ad029e1ac80e70162010c0a68029091e06fa021c0a7008602c40a880a70052053c0d2402f805e02c2021c151025e010a0a8c1510862082c0cf4043811606e42378042814f0654053424184220b7c21840bb817610120a8c151014e00a40d240d98482075410180d90591085e10b820284ab071421141958312039a0c5c0e908ca06540044119823211e20bac0f104210556028835104aa00ea062c377091e12442654025833604c406a8174801704c40924005822e001401280c5001605540c5810684cb07141c242618402023c0df40878066021a12fc1cf0709096e07580f3008506ce00e83ec81b704a40e980db077606ca0bbc01d02ed085e07980eb042d096606384fa84af09a40f98412830b01840c2424d83360a7c1b2401d803a075a11fc1eb088d047e0ea81f8800f000c003811e803b07ac00e8446847705fc098842f045908c60f581d7800210020c2c1d702930614082814909c500761c0801c845f0764101422b85420a8a112c2a5054e0d9210dc0eb008508660cd8117030204c4105815280d3045c03440ad81e202b20fdc0e908a5033e0fd81f9019e03cc10bc04308ae050c1a740b983ae02e206dc30d01b5012e120804a839b073424140f7859603da10ac2cb04c108261658264840f0b54204420385a610220ffc2d1081107ee167840883f30b5c20440f381e61022075c0eb081107de161840883eb0abc20441f3855a1022078c0f1081107c6166840883cb097c20441df858e10220ecc2c50811075612c840883a30acc20441cf856e10220e2c2b5081106d618f845282bb0cac0ae40a781ce04bc0538358833b01dc0d74109885e07fc084410b833a042c0d7417182e213da05ac1310326123424780b483530b74004417d81d20d9204bc1d30a4501be04b806f02f9002e0cd800a834f08740af4011807a0042057c3e5015d04f609e829f03420d920d2c48f0421028e0c280a2833f022c0df407d802601f20ccc26702360d920cac12d0205006612e8018819b0bd406640b5816a103204bc0970819005e00b840c830f1184206418385ea0932029c05308190606228840c82ff12ac206417d89d210320bbc225081901e603c840c82eb10542064173860a10320b6c2f509a505ae221840c824b0494206415f89aa10320aec21b0819056e1f8840c828f125c206414588ce103209ac135081904b6096840c826f04dc20641438676103209fc337081904f6170840c826304c4206411b86e61032084c2f50279041e17a813e82070c0c20640f98602103207ac2ff081903a616c840c81cb0bd411840e185ea0cfa06ec2f5045d036e010814481a70dac1fd40cd82fa0cfa064c2750165031601284be81730a6c01080da816f067c1f540238232008a05ac4ff08a102be0ee81db016e02e41d240a986c612240e240a3820a050a04ec30d028d025e28e846680e3032c04b4063822e056202ac19b0381012e11080cc805702140da4019805a08da00bc43f0656110a000c0170896006400b80550002102c038844a8003040c00b844b0002006615a844880031124000844b03e60fd407081e507fe07c41fc806307fa005c02a809b040e012c1c88385081e006412d842700de01ec16780a301ea033c0228009080e00ac0fb818307ed018e000809b00aa112c00b80630892087415a83a1013a104c13f836306ae09ac13483e905e2004c00480f90729018e224844b06fe005c138806309d60fd402a801708960e4420780190192109a031c44900020384060840b0896005c02a809b040e0ad40258391081e006412d841b084e03d416780a309660ca4067804104d20fe4081800101360c44225801700aa081c0d684b503ca00540bb820305fa0fdc0df840d03b2060c084812306120854104404b856a0d7410c84f0802f112c02a8233000210141c8840f0a3e0b94190801707fa07440fd844904b60d6c0258351069211041fa817f02e605ac070820907f20f2c1cc837107f609b407483f70276120c210822a802f01541c8840f0a3e112c00b83f50892012e190835b0572135c27883ec802f112420285130896147c02a84050722103c190835b05d6084c220801704b60d440b5834902e605fc000806301c202bc10384b504da03a40f2820903320f3401f804b07aa080c0778407039e0a4415540a389660e0c231409d86be0b6c062841280ab112404e844b056a015400e80b480ab0154046409d888e0156224844b0806) (ReplayFast.packedGroup 6 0x4dc0a3810100ba07840a180e4807f01b4065819b0a16126c0f0811d0a3a03bc04880b7040201f2019c41103ae01b41fd807907e6036403b80950716047c0788043023a00cc02381e1008200fc23a409580da01dc074846500d2042c00440798822075c04a83fb02820e2c04d80eb071201b4074840f00f2044412c409b87120056036850b022201bc074840f04b2056c17781f304d200541a380ce80f3103c03680c50a1201e409d409580da026c07483fb07ee119408b8095028a06bc06b84c880ab0ddc0cd848f099604cc02a408984c607e2035c06b011202b2046c1ed065d00460fe83b507720f141df83b300220e1c1a1816880db01b40008401085a0232014c0f30051035e096850a81ab07d407880d6817f0dec2364047808e143a03ec225017d0186083806100f900c61a7815903ca00c2066c0e90499022e083808b03e601fe03f84048117094c123831b011501e60c6811280e708fc03981a7019901ce07e8073002f041c00e80d50642005c09f807881fb07ac1fd40c184520a5411a403b818200ea05fc0c1017d028e0e580a281530d5c05440c3803a046205dc2db036902861bc831f0a2d024e1bb809303be0a2200ac0150446022e045840a802b02ec1fb8095044e03a4061850b04ea09b40888509019e0d14050811b03ee0052061c0bb044e02540d7851d05d2030c075c1f3085502ee0ea824e80b303f413880bb00b1012e121804a80c3095c10e845b048e012c1af8114808b018402283f4810f115c0cb808680f301e41a4407d882201b61b3840a80b303f40368059035601f2066c1eb0119030e0b5815b01d20884062813f0696030c07a845702e208b40ef817881870d4c14f80ff062d0286074822d080e03d4081829f024604841fe8403023e0fcc14a8021010a07841ff84db01d603341e183ab014207a406183f481f303cc0284015842e0d1400a81ff01f204d412d412187fa137c0e983fb033a0fca08fc077095104661f48264806f07dc01b82a8822b0744235408b820e022a089c1430695041e0eb810703ea07ac0d9808c820f041c0eb410f84b607c424c4107820e0c741bc81eb04ca111a083c4b3048e073c0ea811f041e0d42007c361001e124a04cc51d035d015e19e8152805300a402b8098814704a405183ad07be0be2012c17f01d205cc232802481b3087403b843d01b1038e13d849a8173041407180b881ef000c019805681030c3404040eb83a60f9a003c165000d00ee0b2803a81cf05940b040e582ca058a059c1170951015e05880570165036603b851d083d035e0fb81fe804b099c13584e7045a071c01240d582be06cc294817681a3079c1fc40cd83fa115427081dc819707a41fa40c581d21424229816b0442049409f811b045a040a05ec21509e60104024844f020d02d60fe81da811f0aec21c40798a0e085202dc35f04d61474176404d898e0fca022c1ef080100e600583fc806f016c143402d803a05f2013c1a109f1009616e843680330ac422f4011807200dc057400b87ee00940eb8011025e002c00c825b004e044c0a68115085a0e24108840f091e07a40f28154804f075c1fb8011001604ac0f58411008a008e1b484048033002c0eb8013871610b2005c3f7001600940eb80110a2610140978079011a00640098071004614540d9818305760852011c0710a2a084402681828027144c0468405025606ec0db848f004600241358013003a06cc1ed84f48033144c202821d0032123c016825d0479006609580270012144c202821d025e04e4072801909720d5421b814d047101e61fb802503ae004428984dd082210141fd84ef025e0714038825b037606dc247836f017a102c00e838507d209a41b282e702b101c606a821b0421004603c8011088d004e0478410802301e41fb81d7004a039c05a8411019a06fc06880c50346068424f8071012600440098211057a03dc0e24071834601c40df40c5837e070406283570422032c18880d7038a09e206bc0cb03de03da068c0cd07f6104403980d501a213ba06ac0f30421033620883fb091e0334277836f0816034619084f306a1033624780f302ae02f60e2804903f102d603c80d280e301c4108408f87160e2420781e5069e0d4418980cc80f30fdc0eb8079022e102c0f5808b86ce104203fc369082101e6012815307ed0176171831506c900960eb80250806002c07383f7032610c40c4819100f2022c095814f029607ac1fd836f0816043c05a80090972023c1aa8357087610dc1f480bd00ba07bc03f40b58402133c087801d043e149408c80e5046e0cac1f4835506be08240ec81c303ea0344154408b87ee009420180790862080413081bf01ae03440f583fb06de102c087801d038e03541ab843b07d20e0c15440798822064c26e402580160fdc11981d7032610c40c8840f040200941fd807904c206fc06b80cb016a03541aa808a816b103c1198361011710741c7836f0816071c103824904c60cac17840798326103c0c884310246052c03c8361065e103c119838f01d60dbc20582ed05de0e0c12481f880f3103c1858201046610741c7833501d60dbc20580790492098c19582f280f30a342038079038610ec1c1822f07d101e604180d7050a080c0e28404804b0fdc0eb8193004a103a022c50b0935002e0eb83f701ce011400584028027))) (q (q (ReplayFast.packedGroup 5 0x115c1a682150092010407680c901ce03ec06c40118a2a005c0d8800907e60fec20180110071005e000851507f6005c004840307fa0fdc26f84ed03c607b41ff810503fa148c1de83c108320f1c1cf84e308e2019400f80ae802f0e3c0008009081e011c08a819306a2092c05e401189da02e40f64009802207ac00484470022001c00e810300da0992004c01700110066000810901dd005e0f580108013111c277803f00220074023808f00de02fc00440118822004403f401582f60382008c51500c21372004c04b048d00060eb800103d60022000c4110002008a004c3fb00021112003c01d00f2097a000c01500020a7c015801b0066009400e802d045a002405b80068003000400a804d02320714033801907f6005c2078255004a0ff400e81d704ca03c427680c301aa078c18c81ff01d608b41ff82bf00be01141fb810503960044271404d84620052019c015001202dc019402d800203a4133819901ae127a004c29f003a000413482b1027a00b40d1800900ea0432022c24500120404096809500ad006600a803f01fe02ec00c8246804b075c0f680148037029c000400781ea001c029400180360a7c0d88015003a0fcc01280390002075c01581eb00e6100c1fd84cd081e07b402281488067007402d80cc805700fc08580fd016e09a423480590059006e00a801d00660ff400081d707e604640e280ad04ca13b40f58403016e078c02683fb008a00dc1ff840703fa021414a81cd0056027c1de80df00360f1c0574119802a075c03984ee815b042c08180ff00db02b4123403784d200da019c1ed03ad005629381d7082200cc1fd801509b9005e00b806c822f06a403640cd819a01b208ac1b300d9044e08f806c8223045403640c3818601b2007c00f00d90286050806c821b136403640c7818e01b204cc09900d90096012806c81c7038c03640b3816601b2013c02700d900b6016806c821707ec036405b80b601b200ec01d00d90016002806c8207095c0364101831601b2034c06900d902ee05d806c81ff057403640e981d201b207ec14500d903d60ad806c80a7014c036406380c601b2055c0ab00d9019e033806c81e7147403640e5864a01b206cc50100d9035e22c806c819f049c03640c584a201b205bc3e900d902b618f806c81370bbc0364095821a01b2048c11d00d901f6088806c80f30cac036406f85d601b202ec2dd00d9012e16d806c808f0c840364043822e01b201fc21d00d9005603680e900960d040cd8219053e00fc140838b00de0054116849b030e03d428e8247028607cc11584b903ca085a01fc06d0336034414f80e904e20a5c203803f0222) (ReplayFast.packedGroup 4 0x100a008c013000d003e00181b100720504003807d01220064079400d818a00ea001c003000b10b400340038712000c0a0838b000e002400280f103c2103c0068091035a03cc0438175040a03da006c007000a044c011400b8196001a002c003000e002420183fd07e600140f0800a800b0344003400380060e24002400387120e2c0038009081e0fdc02180c7019e064c03180110062000c006800f0131004600a8000801700040e9812907fe025c0fe83bd0782036c1e3839f016a059c04e40058002001c1fb8069008600242078005022e039403b80b2800f0044005801700360d041978447000e00740788009038a030c05581f904d2009c13180490082013c05881bd00e1005e000800908060fec1fe801b066a0c2c04680a30022002c00d838908220d041fb8447000e03c40048017038a00a4044401b80220fec20781070a4d002e004840307f600441f9801b0016034c208810703da13b40c2840e803700041f983fb0012100c00883fd01a6104400e8107081e078c19a830b07fe07f422381c504ca02dc01b8407045207341ce82f6802f035406140118a2610140008515002e06c400480dd00220a2c2018039080e0a4c1c782c1081e04540f181ed09ea006c199808107460a0a00dc001003a023c08a8047005e0024050816d014a)) (q (ReplayFast.packedGroup 3 0x101c1148007000606c401c83f300420c340a08009006a0064091800d07a20304109801d0006001c24d801b04d603ca006c00700060f5c054801b035a142c02e800d002a06fc04184d0801b001c00680d080370044003800301a2126c079826108ae09e404581d103e600ec1238015021e084200cc001000606c401c8407000e0fcc010830d00320f440608213003600760d6850b00ba026a00dc00701c6000a00cc0010452000c0d88039061a0f7c17d40178016003c01140158022000c247820b041a0142007c003000e003c24d81b10072050400880d10012099c285807b0126044402a803508ae00ec07c40138012) (q (ReplayFast.packedGroup 1 0x1c0018077022601ac071807d00790006009800b07e613740008299052a101400784068003004c00580170046000c0038001012201ec24d40018002) (ReplayFast.packedGroup 0 0x3ae001400080230022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 5 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h60 h63 h64 h92 h94 h108 h116 h122
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u124 := (R (R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122) u128 128)
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1585,(R (R Z4076 u60 60) u124 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z492,Z2170,Z492,Z492⟩,⟨Z859,(R Z2642 u116 116),Z859,Z859⟩,⟨Z1184,(R u94 Z3194 94),Z1184,Z1184⟩⟩,⟨⟨Z161,Z1755,Z161,Z161⟩,⟨Z571,(R u101 Z2313 101),Z571,Z571⟩,⟨Z915,Z2790,Z915,Z915⟩,⟨(R u121 Z1276 121),Z3384,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1891 101),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z652,(R u63 Z2388 63),Z652,Z652⟩,⟨Z970,Z2859,Z970,Z970⟩,⟨(R Z1389 u92 92),Z3577,(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨Z452,(R Z2059 u103 103),Z452,Z452⟩,⟨Z770,(R u121 Z2529 121),Z770,Z770⟩,⟨(R Z1070 u69 69),(R u121 Z2943 121),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u94 Z1527 94),Z3789,(R u94 Z1527 94),(R u94 Z1527 94)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1627 u30 30),(R (R Z4150 u60 60) u124 124),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z522,(R Z2219 u108 108),Z522,Z522⟩,⟨Z877,Z2651,Z877,Z877⟩,⟨Z1213,(R u64 (R u63 Z3266 63) 64),Z1213,Z1213⟩⟩,⟨⟨Z184,Z1773,Z184,Z184⟩,⟨Z583,Z2325,Z583,Z583⟩,⟨Z926,Z2794,Z926,Z926⟩,⟨(R u94 Z1319 94),Z3434,(R u94 Z1319 94),(R u94 Z1319 94)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1932 101),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u94 Z690 94),(R (R Z2434 u103 103) u127 127),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z996,(R (R Z2906 u116 116) u128 128),Z996,Z996⟩,⟨Z1395,Z3593,Z1395,Z1395⟩⟩,⟨⟨Z469,(R u121 Z2096 121),Z469,Z469⟩,⟨Z791,Z2586,Z791,Z791⟩,⟨(R Z1102 u30 30),(R u58 (R u57 Z2952 57) 58),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u94 Z1538 94),Z3861,(R u94 Z1538 94),(R u94 Z1538 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1657 u92 92) u128 128),(R (R Z4165 u60 60) u124 124),(R u65 Z65 65)⟩,⟨Z535,Z2227,Z535,Z535⟩,⟨Z899,Z2666,Z899,Z899⟩,⟨Z1225,(R u64 (R u63 Z3273 63) 64),Z1225,Z1225⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z597 u92 92) u108 108),Z2361,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z952,Z2804,Z952,Z952⟩,⟨Z1341,Z3512,Z1341,Z1341⟩⟩,⟨⟨Z386,(R u101 Z1938 101),Z386,Z386⟩,⟨(R u71 Z742 71),(R (R Z2484 u108 108) u128 128),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1017 u92 92),(R (R Z2911 u116 116) u128 128),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1400,Z3652,Z1400,Z1400⟩⟩,⟨⟨Z479,Z2117,Z479,Z479⟩,⟨Z803,(R Z2592 u122 122),Z803,Z803⟩,⟨(R u71 Z1161 71),(R u58 (R u57 Z2956 57) 58),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u94 Z1544 94),Z3881,(R u94 Z1544 94),(R u94 Z1544 94)⟩⟩⟩,⟨⟨⟨Z141,Z1749,Z141,Z141⟩,⟨(R Z545 u67 67),Z2238,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z906,Z2753,Z906,Z906⟩,⟨Z1229,Z3322,Z1229,Z1229⟩⟩,⟨⟨Z264,(R (R Z1868 u108 108) u116 116),Z264,Z264⟩,⟨Z605,Z2371,Z605,Z605⟩,⟨Z961,Z2836,Z961,Z961⟩,⟨Z1384,Z3568,Z1384,Z1384⟩⟩,⟨⟨(R u65 Z421 65),Z2051,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z751 71),(R u121 Z2516 121),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R u121 Z2938 121),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1411,Z3722,Z1411,Z1411⟩⟩,⟨⟨Z484,(R (R Z2166 u108 108) u122 122),Z484,Z484⟩,⟨(R u65 Z840 65),(R (R Z2616 u49 49) u59 59),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z1172 71),(R u121 Z3136 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u63 Z1557 63),(R (R Z4014 u60 60) u124 124),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1603 u127 127),(R (R Z4111 u60 60) u124 124),(R u65 Z21 65)⟩,⟨Z493,(R (R Z2191 u41 41) u59 59),Z493,Z493⟩,⟨Z864,(R Z2643 u116 116),Z864,Z864⟩,⟨Z1193,(R u94 Z3204 94),Z1193,Z1193⟩⟩,⟨⟨Z179,Z1758,Z179,Z179⟩,⟨Z572,(R u101 Z2316 101),Z572,Z572⟩,⟨Z917,Z2791,Z917,Z917⟩,⟨(R u121 Z1277 121),Z3385,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z1892 101),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z653,Z2409,Z653,Z653⟩,⟨Z992,(R u64 Z2868 64),Z992,Z992⟩,⟨(R Z1390 u92 92),Z3578,(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z453,(R Z2060 u103 103),Z453,Z453⟩,⟨Z771,(R u121 Z2532 121),Z771,Z771⟩,⟨(R Z1073 u69 69),(R u121 Z2944 121),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u94 Z1530 94),Z3791,(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨Z61,(R u94 Z1634 94),(R (R Z4155 u60 60) u124 124),Z61⟩,⟨Z525,(R Z2220 u108 108),Z525,Z525⟩,⟨Z892,Z2653,Z892,Z892⟩,⟨Z1215,(R u64 (R u63 Z3267 63) 64),Z1215,Z1215⟩⟩,⟨⟨Z185,Z1799,Z185,Z185⟩,⟨(R Z593 u92 92),Z2329,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z945,Z2796,Z945,Z945⟩,⟨Z1322,Z3437,Z1322,Z1322⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1933 101),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z736 71),Z2435,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z997,(R (R Z2907 u116 116) u128 128),Z997,Z997⟩,⟨Z1396,Z3614,Z1396,Z1396⟩⟩,⟨⟨Z470,(R u121 Z2100 121),Z470,Z470⟩,⟨Z794,(R (R Z2588 u116 116) u122 122),Z794,Z794⟩,⟨(R u94 Z1113 94),(R u58 (R u57 Z2953 57) 58),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u94 Z1539 94),Z3868,(R u94 Z1539 94),(R u94 Z1539 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z538,Z2228,Z538,Z538⟩,⟨Z901,(R u101 Z2729 101),Z901,Z901⟩,⟨Z1226,(R u64 (R u63 Z3274 63) 64),Z1226,Z1226⟩⟩,⟨⟨(R Z190 u67 67),Z1818,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z598 u92 92) u108 108),Z2366,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z954,Z2806,Z954,Z954⟩,⟨(R (R Z1363 u25 25) u59 59),Z3531,(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩⟩,⟨⟨Z387,(R u101 Z1939 101),Z387,Z387⟩,⟨(R u71 Z745 71),(R Z2485 u128 128),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1018 u92 92) u116 116),(R u121 Z2935 121),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1402,Z3663,Z1402,Z1402⟩⟩,⟨⟨Z480,(R Z2139 u41 41),Z480,Z480⟩,⟨Z804,(R (R Z2593 u116 116) u122 122),Z804,Z804⟩,⟨(R u71 Z1165 71),(R u121 Z3039 121),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u94 Z1545 94),(R (R Z3957 u60 60) u124 124),(R u94 Z1545 94),(R u94 Z1545 94)⟩⟩⟩,⟨⟨⟨Z156,Z1750,Z156,Z156⟩,⟨Z546,Z2241,Z546,Z546⟩,⟨Z908,Z2780,Z908,Z908⟩,⟨(R u121 Z1265 121),Z3330,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1869 u108 108) u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z609,Z2372,Z609,Z609⟩,⟨(R Z964 u67 67),Z2839,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1385,Z3572,Z1385,Z1385⟩⟩,⟨⟨(R u65 Z424 65),Z2054,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z758,(R u121 Z2519 121),Z758,Z758⟩,⟨Z1025,(R u121 Z2939 121),Z1025,Z1025⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3727,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z486,(R (R Z2167 u108 108) u122 122),Z486,Z486⟩,⟨(R u65 Z843 65),(R (R Z2618 u49 49) u59 59),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z1174 71),(R u121 Z3137 121),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u63 Z1560 63),(R (R Z4031 u60 60) u124 124),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1605 u127 127),(R (R Z4137 u60 60) u124 124),(R u65 Z22 65)⟩,⟨Z503,(R (R Z2194 u41 41) u59 59),Z503,Z503⟩,⟨Z875,(R Z2644 u116 116),Z875,Z875⟩,⟨Z1195,(R (R Z3205 u122 122) u128 128),Z1195,Z1195⟩⟩,⟨⟨Z181,(R Z1760 u97 97),Z181,Z181⟩,⟨Z574,(R u101 Z2320 101),Z574,Z574⟩,⟨Z919,Z2792,Z919,Z919⟩,⟨Z1288,Z3432,Z1288,Z1288⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1901 101),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z654,Z2412,Z654,Z654⟩,⟨Z994,Z2888,Z994,Z994⟩,⟨(R Z1391 u92 92),Z3589,(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨Z457,(R Z2061 u103 103),Z457,Z457⟩,⟨Z772,Z2541,Z772,Z772⟩,⟨Z1076,(R (R u121 Z2945 121) u122 122),Z1076,Z1076⟩,⟨(R u94 Z1533 94),Z3830,(R u94 Z1533 94),(R u94 Z1533 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u94 Z1635 94),(R (R Z4159 u60 60) u124 124),(R u65 Z63 65)⟩,⟨Z529,(R Z2221 u108 108),Z529,Z529⟩,⟨Z894,Z2657,Z894,Z894⟩,⟨Z1217,(R u64 (R u63 Z3268 63) 64),Z1217,Z1217⟩⟩,⟨⟨Z186,(R (R (R Z1813 u67 67) u97 97) u103 103),Z186,Z186⟩,⟨(R (R Z595 u92 92) u108 108),Z2356,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z947,Z2797,Z947,Z947⟩,⟨(R u94 Z1331 94),Z3508,(R u94 Z1331 94),(R u94 Z1331 94)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1936 101),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z739 71),Z2476,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z999,(R Z2909 u128 128),Z999,Z999⟩,⟨Z1397,Z3615,Z1397,Z1397⟩⟩,⟨⟨Z473,(R u121 Z2106 121),Z473,Z473⟩,⟨Z801,(R (R Z2589 u116 116) u122 122),Z801,Z801⟩,⟨(R u94 Z1119 94),(R u58 (R u57 Z2954 57) 58),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u94 Z1541 94),Z3875,(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1727,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z540 u67 67),Z2232,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z904,(R u101 Z2746 101),Z904,Z904⟩,⟨Z1227,Z3319,Z1227,Z1227⟩⟩,⟨⟨(R Z191 u67 67),Z1842,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z599,Z2367,Z599,Z599⟩,⟨Z956,(R u63 Z2811 63),Z956,Z956⟩,⟨(R (R Z1364 u25 25) u59 59),Z3563,(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨(R u1 Z392 1),(R u101 Z1941 101),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z748 71),(R (R Z2486 u108 108) u128 128),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R u121 Z2936 121),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1406,Z3708,Z1406,Z1406⟩⟩,⟨⟨Z481,Z2161,Z481,Z481⟩,⟨Z805,Z2594,Z805,Z805⟩,⟨(R u71 Z1167 71),(R u121 Z3040 121),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u94 Z1547 94),(R (R Z3977 u60 60) u124 124),(R u94 Z1547 94),(R u94 Z1547 94)⟩⟩⟩,⟨⟨⟨Z157,Z1752,Z157,Z157⟩,⟨Z569,(R Z2248 u60 60),Z569,Z569⟩,⟨Z910,Z2781,Z910,Z910⟩,⟨(R u121 Z1270 121),Z3332,(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1870 u108 108) u116 116),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z638,Z2374,Z638,Z638⟩,⟨(R Z966 u67 67),(R (R Z2856 u103 103) u127 127),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1386,Z3574,Z1386,Z1386⟩⟩,⟨⟨Z436,Z2056,Z436,Z436⟩,⟨Z761,(R u121 Z2523 121),Z761,Z761⟩,⟨Z1028,(R u121 Z2940 121),Z1028,Z1028⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3763,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z487,(R Z2168 u122 122),Z487,Z487⟩,⟨(R u65 Z845 65),(R Z2619 u59 59),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z1175 71),(R u121 Z3138 121),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u63 Z1566 63),(R (R Z4047 u60 60) u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1606,(R (R Z4144 u60 60) u124 124),(R u65 Z31 65)⟩,⟨Z520,(R Z2218 u108 108),Z520,Z520⟩,⟨Z876,(R Z2645 u116 116),Z876,Z876⟩,⟨Z1196,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z1196,Z1196⟩⟩,⟨⟨Z183,(R Z1761 u97 97),Z183,Z183⟩,⟨Z577,(R u101 Z2322 101),Z577,Z577⟩,⟨Z922,Z2793,Z922,Z922⟩,⟨(R (R Z1309 u25 25) u30 30),Z3433,(R (R Z1309 u25 25) u30 30),(R (R Z1309 u25 25) u30 30)⟩⟩,⟨⟨(R u71 Z366 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z656,Z2415,Z656,Z656⟩,⟨Z995,Z2901,Z995,Z995⟩,⟨(R Z1392 u92 92),Z3591,(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨Z458,(R u121 Z2093 121),Z458,Z458⟩,⟨Z790,Z2574,Z790,Z790⟩,⟨Z1077,(R u58 (R u57 Z2951 57) 58),Z1077,Z1077⟩,⟨(R u94 Z1537 94),Z3854,(R u94 Z1537 94),(R u94 Z1537 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u94 Z1646 94),(R (R Z4162 u60 60) u124 124),(R u65 Z64 65)⟩,⟨Z531,Z2225,Z531,Z531⟩,⟨Z897,Z2663,Z897,Z897⟩,⟨Z1221,(R u64 (R u63 Z3272 63) 64),Z1221,Z1221⟩⟩,⟨⟨Z187,(R (R (R Z1814 u67 67) u97 97) u103 103),Z187,Z187⟩,⟨(R (R Z596 u92 92) u108 108),Z2358,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z948,Z2798,Z948,Z948⟩,⟨(R (R Z1338 u92 92) u122 122),Z3510,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1937 101),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z740 71),(R (R Z2482 u108 108) u128 128),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1002,(R (R Z2910 u116 116) u128 128),Z1002,Z1002⟩,⟨Z1399,Z3616,Z1399,Z1399⟩⟩,⟨⟨Z476,(R u121 Z2109 121),Z476,Z476⟩,⟨Z802,(R (R Z2591 u116 116) u122 122),Z802,Z802⟩,⟨(R u94 Z1120 94),(R u58 (R u57 Z2955 57) 58),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u94 Z1542 94),Z3880,(R u94 Z1542 94),(R u94 Z1542 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1730,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z541 u67 67),Z2234,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z905,Z2748,Z905,Z905⟩,⟨Z1228,Z3321,Z1228,Z1228⟩⟩,⟨⟨Z261,(R Z1867 u116 116),Z261,Z261⟩,⟨Z602,Z2369,Z602,Z602⟩,⟨Z958,Z2833,Z958,Z958⟩,⟨Z1378,Z3564,Z1378,Z1378⟩⟩,⟨⟨(R u65 Z415 65),Z1957,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z749 71),(R (R Z2487 u108 108) u128 128),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R u121 Z2937 121),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1408,Z3716,Z1408,Z1408⟩⟩,⟨⟨Z482,(R (R Z2164 u108 108) u122 122),Z482,Z482⟩,⟨Z806,(R (R Z2615 u49 49) u59 59),Z806,Z806⟩,⟨(R u71 Z1169 71),(R u121 Z3041 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1554,(R (R Z3996 u60 60) u124 124),Z1554,Z1554⟩⟩⟩,⟨⟨⟨Z160,Z1754,Z160,Z160⟩,⟨Z570,(R u101 Z2311 101),Z570,Z570⟩,⟨Z911,Z2784,Z911,Z911⟩,⟨(R u121 Z1271 121),Z3335,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z649 u69 69),Z2382,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z969 u67 67),(R (R Z2858 u103 103) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1388 u92 92),Z3575,(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨Z440,Z2057,Z440,Z440⟩,⟨Z769,(R u121 Z2525 121),Z769,Z769⟩,⟨Z1032,(R u121 Z2942 121),Z1032,Z1032⟩,⟨(R u94 Z1475 94),Z3784,(R u94 Z1475 94),(R u94 Z1475 94)⟩⟩,⟨⟨Z489,(R (R Z2169 u108 108) u122 122),Z489,Z489⟩,⟨(R u65 Z849 65),(R Z2641 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1182,Z3158,Z1182,Z1182⟩,⟨Z1584,(R (R Z4062 u60 60) u124 124),Z1584,Z1584⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478513 ok2478513)
