import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2479895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 105015911309487) (lf 16040943843)) (node (node (lf 918828891648401540) (lf 15436284006) (lf 918828891648401540) (lf 918828891648401540)) (lf 103915728511141) (lf 647245) (lf 2007267)) (node (node (lf 118208171548823) (lf 105565330604086) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 999917328870719638) (lf 9335178535360133824700)) (node (node (lf 10805829783) (lf 17046683727) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 15504023779) (lf 3277089))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 1441187619047702560) (lf 15906676941)) (node (node (lf 1695903) (lf 126454307012636) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 7315628109) (lf 16443547829)) (node (node (lf 828746454143238280) (lf 14362820666) (lf 828746454143238280) (lf 828746454143238280)) (lf 9002857885867424759972) (lf 1810525) (lf 9445881521099733975230)) (node (node (lf 106113677910173) (lf 139654889193596) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311925) (lf 134706081079493) (lf 3391797))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (lf 97318121824393) (lf 9445602264933327044768) (lf 16040911023)) (node (node (lf 1204243) (lf 126455112319016) (lf 1204243) (lf 1204243)) (lf 97318524526761) (lf 1695943) (lf 966760)) (node (node (lf 1286173) (lf 139650862661696) (lf 1286173) (lf 1286173)) (lf 105015642841255) (lf 1135028616763637916) (lf 3219847)) (node (lf 8265006124671624773776) (lf 106115557073053) (lf 108203214782563297027211302) (lf 3440961))) (node (node (node (lf 92919001391241) (lf 17046757502) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431523) (lf 1026932878448541828) (lf 1153052362330144944)) (node (node (lf 99516071190675) (lf 16912842876) (lf 99516071190675) (lf 99516071190675)) (lf 7084346957107568115856) (lf 679955) (lf 9372081034554964132026)) (node (node (lf 121508719730837) (lf 1753288) (lf 121508719730837) (lf 121508719730837)) (lf 106115288703145) (lf 123710025212113) (lf 3244303)) (node (lf 10773348921001831055364) (lf 35738356211759) (lf 15638257865) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (lf 1368103) (lf 140200551866527) (lf 9224444023324234498218)) (node (node (lf 385031) (lf 11544002588) (lf 385031) (lf 385031)) (lf 6936768500368374268044) (lf 12175328519692063703106) (lf 2023651)) (node (node (lf 6715326495144419672198) (lf 13893025846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363464594523139899412) (lf 9076798001593970114710) (lf 14093884496544902529086)) (node (node (lf 12819095707) (lf 15436791910) (lf 12819095707) (lf 12819095707)) (lf 9224227824150620029082) (lf 15504007331) (lf 3227943))) (node (node (node (lf 4630585349) (lf 1245191) (lf 4630585349) (lf 4630585349)) (lf 8486322024707362447494) (lf 106115691421873) (lf 15906480301)) (node (node (lf 2214731785) (lf 98967321215016) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 14832738501) (lf 974951)) (node (node (lf 10404224882845128286226) (lf 138550948364346) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9002857885867424645268) (lf 8389369885) (lf 17249067261)) (node (lf 123708011454623) (lf 106115557187757) (lf 8707908163813707907236) (lf 3522869))) (node (node (node (lf 1237127) (lf 1105999) (lf 1237127) (lf 1237127)) (lf 128105521160357) (lf 811075) (lf 140203773452463)) (node (node (lf 10403094675) (lf 12215222326) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 123709085556937) (lf 8389615707)) (node (node (lf 85837127537679366701088780) (lf 1695939) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 7010591510958326464662) (lf 123710025195735) (lf 3293443)) (node (lf 6644097059) (lf 139100905971885) (lf 8781695141208057757862) (lf 3260743))) (node (node (node (lf 6198790635083801870468) (lf 12080840756) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 7896134315035445444742) (lf 1153051262549885104)) (node (node (lf 99516071190661) (lf 105565196386356) (lf 99516071190661) (lf 99516071190661)) (lf 3557187619) (lf 761939) (lf 1711436586065559612)) (node (node (lf 8117414157133615939732) (lf 16913072252) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845495992488) (lf 141302345490593) (lf 3162391)) (node (lf 99517413499043) (lf 34638576148527) (lf 15638241449) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 9371810785588751548590) (lf 1639370194860933196)) (node (node (lf 9961593105864873607174) (lf 105563585773596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709974640019669132) (lf 1925325) (lf 2056403)) (node (node (lf 101715631349911) (lf 126456051843126) (lf 101715631349911) (lf 101715631349911)) (lf 11363464594523139899412) (lf 6107586587) (lf 141304358887647)) (node (node (lf 14966841503) (lf 15436873830) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 57731139264549) (lf 3457321))) (node (node (node (lf 13221568645) (lf 11275395112) (lf 13221568645) (lf 13221568645)) (lf 57727649128487) (lf 141300197744825) (lf 139104127393965)) (node (node (lf 10805715085) (lf 11274838056) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 14832738445) (lf 7986798647)) (node (node (lf 120407194837147) (lf 13423345728) (lf 120407194837147) (lf 120407194837147)) (lf 65424633159703) (lf 139103053766813) (lf 17249067201)) (node (lf 106113677893777) (lf 103916399665309) (lf 1892455) (lf 3473719))) (node (node (node (lf 22541129293829) (lf 1835015) (lf 22541129293829) (lf 22541129293829)) (lf 8560118005452542083208) (lf 1859779) (lf 16040960209)) (node (node (lf 7748434236364146507923) (lf 1597612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686313) (lf 14027432081) (lf 16980599019)) (node (node (lf 121506840682651) (lf 1835203) (lf 121506840682651) (lf 121506840682651)) (lf 9076653869361651826838) (lf 123710025162911) (lf 3449251)) (node (lf 11476983971) (lf 9298023808194401697948) (lf 1908841) (lf 3342667))) (node (node (node (lf 95117487743109) (lf 1245251) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064422562) (lf 128106595147973) (lf 1007715)) (node (node (lf 810733704834072708) (lf 13893009460) (lf 810733704834072708) (lf 810733704834072708)) (lf 3691405331) (lf 761925) (lf 139105067180221)) (node (node (lf 2214846491) (lf 1835087) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 1153045214564941984) (lf 3326231)) (node (lf 95119098552453) (lf 106115691405487) (lf 1925227) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 9371806279240076607646) (lf 139104127639781)) (node (node (lf 1695889) (lf 13892812828) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 1925339) (lf 1728691)) (node (node (lf 101715094446217) (lf 13087752250) (lf 101715094446217) (lf 101715094446217)) (lf 101716973625493) (lf 14832853147) (lf 140204578693311)) (node (node (lf 35736342732817) (lf 138553766936676) (lf 35736342732817) (lf 35736342732817)) (lf 33539064504349) (lf 13134568226422340206628) (lf 3244337))) (node (node (node (lf 13221666949) (lf 12214255623) (lf 13221666949) (lf 13221666949)) (lf 101716168335525) (lf 7121298999747529801888) (lf 16040943847)) (node (node (lf 11879587985) (lf 13892911144) (lf 11879587985) (lf 11879587985)) (lf 1450033) (lf 647239) (lf 16577781975)) (node (node (lf 120409073868947) (lf 15033958464) (lf 120409073868947) (lf 120409073868947)) (lf 11437512780695877238806) (lf 139103053652125) (lf 141304224555201)) (node (lf 123705863905425) (lf 139100906021021) (lf 108203214782563847118798918) (lf 3522875))) (node (node (node (lf 110510650499205) (lf 15435874311) (lf 110510650499205) (lf 110510650499205)) (lf 1342130966160039970) (lf 112713432342661) (lf 17248919729)) (node (node (lf 29139004465157) (lf 1753260) (lf 29139004465157) (lf 29139004465157)) (lf 106114751733905) (lf 15101206673) (lf 17114816731)) (node (node (lf 121506572230797) (lf 16913031292) (lf 121506572230797) (lf 121506572230797)) (lf 101717107974297) (lf 140202699579551) (lf 3383707)) (node (lf 29139809902627) (lf 35738356244535) (lf 7047258153) (lf 3473749))) (node (node (node (lf 95118293049477) (lf 1695896) (lf 95118293049477) (lf 95118293049477)) (lf 95119232770189) (lf 8560226109437932765320) (lf 679987)) (node (node (lf 87421443301523) (lf 126455917625396) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 122609976631495) (lf 9445872513900345131228)) (node (node (lf 2080595991) (lf 15435874383) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550600218) (lf 1859683) (lf 3391773)) (node (lf 125905424130181) (lf 106115691372703) (lf 7449960491) (lf 3211631))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (lf 6641602578041397330052) (lf 105015911309471) (lf 16846282987)) (node (node (lf 253969) (lf 16912679036) (lf 253969) (lf 253969)) (lf 130304812916909) (lf 745551) (lf 2007251)) (node (node (lf 118209782161559) (lf 13087719478) (lf 118209782161559) (lf 118209782161559)) (lf 12550824083) (lf 1108007568553951382) (lf 9445872510601273245884)) (node (node (lf 12819112095) (lf 17047347326) (lf 12819112095) (lf 12819112095)) (lf 138001260044443) (lf 15772459235) (lf 3293473))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (lf 127005875364007) (lf 1441187619047604256) (lf 15906676909)) (node (node (lf 1695919) (lf 138548935098396) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 14027432133) (lf 138554908639412)) (node (node (lf 828750302635278472) (lf 15033909306) (lf 828750302635278472) (lf 828750302635278472)) (lf 9002857885867424759956) (lf 8389369947) (lf 9445881521099197104318)) (node (lf 123705863954589) (lf 68723839311901) (lf 130307497435301) (lf 3424565))) (node (node (node (lf 188423) (lf 1597575) (lf 188423) (lf 188423)) (lf 101716168335497) (lf 9445602263833815416992) (lf 17114718383)) (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 1827023) (lf 2056315)) (node (node (lf 51129505521691) (lf 1638467) (lf 51129505521691) (lf 51129505521691)) (lf 100617327796375) (lf 1135030266232406172) (lf 3227907)) (node (lf 2617548835) (lf 139101174472877) (lf 131407143297191) (lf 3506497))) (node (node (node (lf 110511187435657) (lf 10470227996) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498147) (lf 1630279) (lf 1071986469257216176)) (node (node (lf 99516339626131) (lf 17047060606) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 14698602707) (lf 2072701)) (node (node (lf 121508719730829) (lf 1835208) (lf 121508719730829) (lf 121508719730829)) (lf 106115288703129) (lf 141302345490653) (lf 3260687)) (node (lf 95119098552483) (lf 69823350956087) (lf 15638257833) (lf 3342687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724216359) (lf 140200551833775) (lf 1941613)) (node (node (lf 385055) (lf 98966515908636) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 1695949) (lf 2023635)) (node (node (lf 7895918115861830975622) (lf 14362787894) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141674136125476) (lf 6376104027) (lf 14093884496544902398014)) (node (node (lf 14966579355) (lf 16913186940) (lf 14966579355) (lf 14966579355)) (lf 9224227824150619963546) (lf 15772442787) (lf 3260711))) (node (node (node (lf 2483200005) (lf 1245319) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 141300197744829) (lf 139104127590605)) (node (node (lf 3288473609) (lf 100066832859176) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 15906480325) (lf 974903)) (node (node (lf 10404368998033204142098) (lf 139650460008506) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 68725718491165) (lf 141304359002337)) (node (lf 88521223381137) (lf 106115557187741) (lf 9003056068993060733092) (lf 3359031))) (node (node (node (lf 1368199) (lf 1695879) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 1614019) (lf 9372022478413690945710)) (node (node (lf 12013707411) (lf 12483657786) (lf 12013707411) (lf 12013707411)) (lf 12953460911) (lf 14027432137) (lf 8389615675)) (node (node (lf 85837127663781805736230924) (lf 1753155) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9076653869361651925158) (lf 140202833862875) (lf 3326211)) (node (lf 11208532131) (lf 139100905971869) (lf 9076843046387410583718) (lf 3162443))) (node (node (node (lf 7379454313395251101828) (lf 12215058486) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 837765199746654370) (lf 8486430125394151096454) (lf 1007735)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 680005) (lf 14020088513050138345532)) (node (node (lf 8117414157133615939724) (lf 17047289982) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 833265998702641304) (lf 123709890896033) (lf 3211543)) (node (lf 125905692565667) (lf 69823216705591) (lf 128108474212521) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (lf 96218610196643) (lf 9371810785588751548574) (lf 15906726117)) (node (node (lf 1187975) (lf 13087506460) (lf 1187975) (lf 1187975)) (lf 8707709976289488437388) (lf 1794255) (lf 2056371)) (node (node (lf 101715094462601) (lf 138550679928886) (lf 101715094462601) (lf 101715094462601)) (lf 1387141674136010772) (lf 14967087323) (lf 141304358887615)) (node (node (lf 8191210140627843104918) (lf 16913268860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026805) (lf 59930430971973) (lf 3195179))) (node (node (node (lf 10000375941) (lf 1409031) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331929636) (lf 141300197744817) (lf 1957999)) (node (node (lf 14026940557) (lf 13087604776) (lf 14026940557) (lf 14026940557)) (lf 16040452263) (lf 15906480269) (lf 17114783975)) (node (node (lf 102814874558611) (lf 12885549120) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579116744491030) (lf 139103322218701) (lf 141304358772929)) (node (lf 123705863938193) (lf 139100906021045) (lf 61029942616163) (lf 3522871))) (node (node (node (lf 1188959098322862084) (lf 1835143) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 8560118009301034123400) (lf 1613893) (lf 16040960177)) (node (node (lf 1220629) (lf 1638572) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 15101206729) (lf 16980599003)) (node (node (lf 86322065875085) (lf 15301640259) (lf 86322065875085) (lf 86322065875085)) (lf 9076653868811560468630) (lf 140202833862815) (lf 3482023)) (node (lf 15235113123) (lf 9298023808194401632412) (lf 7047274597) (lf 3211601))) (node (node (node (lf 95118293082253) (lf 1597592) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 110514274869385) (lf 1007699)) (node (node (lf 1237015) (lf 14362771508) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 761877) (lf 139105067049149)) (node (node (lf 2214846487) (lf 1835215) (lf 2214846487) (lf 2214846487)) (lf 34638710399003) (lf 9445746397716005126304) (lf 3195163)) (node (lf 125905692598437) (lf 106115691405471) (lf 7449976939) (lf 3408231)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 1581121) (lf 130307900350637)) (node (node (lf 1302663) (lf 14362574876) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 1053962173398220994) (lf 9224480056518695862450)) (node (node (lf 6789122479188201341064) (lf 13423296570) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 134702591025301) (lf 14967070931) (lf 140203773386943)) (node (node (lf 1297054836638056464) (lf 139653278580836) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 68723570860085) (lf 13134550210374361710628) (lf 3260721))) (node (node (node (lf 13221798021) (lf 12214919222) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 9445602264933595545776) (lf 17114718443)) (node (node (lf 14027071633) (lf 14362673192) (lf 14027071633) (lf 14027071633)) (lf 35737416622121) (lf 778319) (lf 16577781943)) (node (node (lf 981871590655615122) (lf 125357211287616) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512784544503480342) (lf 1135030266232520908) (lf 17248821441)) (node (lf 123708011454617) (lf 106115557138605) (lf 108203214782563847118798886) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 15436144742) (lf 92919001325701) (lf 92919001325701)) (lf 96218878664867) (lf 125907571875973) (lf 15906513073)) (node (node (lf 3557007381) (lf 1835180) (lf 3557007381) (lf 3557007381)) (lf 12953460905) (lf 8265082710607389065360) (lf 17114816699)) (node (node (lf 88521223348365) (lf 17047249022) (lf 88521223348365) (lf 88521223348365)) (lf 106115288719529) (lf 8265145767599913156766) (lf 3227913)) (node (lf 55528894275619) (lf 35738356244527) (lf 15638257893) (lf 3490133))) (node (node (node (lf 112711552966797) (lf 1753240) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125925) (lf 1044945627757707400) (lf 13651140118577370775602)) (node (node (lf 100615582834835) (lf 138550545711156) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 135804653068487) (lf 9445872513900345131196)) (node (node (lf 6375596059) (lf 15436734566) (lf 6375596059) (lf 6375596059)) (lf 94905178115550791936065562) (lf 6913040483) (lf 3440925)) (node (lf 99517413499013) (lf 140200686117047) (lf 7181459499) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (lf 8412526037914533249156) (lf 140200551866551) (lf 16040943787)) (node (node (lf 385041) (lf 17046896766) (lf 385041) (lf 385041)) (lf 130303739076749) (lf 876623) (lf 2007219)) (node (node (lf 118209782145171) (lf 13423263798) (lf 118209782145171) (lf 118209782145171)) (lf 6863008549520194945170) (lf 1108003719927611542) (lf 2089087)) (node (node (lf 14966595743) (lf 1835222) (lf 14966595743) (lf 14966595743)) (lf 7010609527555859234970) (lf 15369789603) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 1441187618913386528) (lf 16980484301)) (node (node (lf 927837191354318982) (lf 139648446742556) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 14832771277) (lf 2023543)) (node (node (lf 828750302635262088) (lf 125356808634426) (lf 828750302635262088) (lf 828750302635262088)) (lf 9002839869819446395028) (lf 68725718605853) (lf 9445881518900173848766)) (node (lf 106113677910169) (lf 68723570810909) (lf 9003074085041039229124) (lf 3473717))) (node (node (node (lf 319495) (lf 1638407) (lf 319495) (lf 319495)) (lf 128105521160359) (lf 565315) (lf 140203773485287)) (node (node (lf 1812127763) (lf 139649252048936) (lf 1812127763) (lf 1812127763)) (lf 11879702701) (lf 1958095) (lf 8523849851)) (node (node (lf 51129237069837) (lf 1638595) (lf 51129237069837) (lf 51129237069837)) (lf 105015642742935) (lf 1826911) (lf 3252619)) (node (lf 2885984291) (lf 139101174472861) (lf 9076870068535266394310) (lf 3522881))) (node (node (node (lf 110512261177481) (lf 11275534376) (lf 110512261177481) (lf 110512261177481)) (lf 129205167038635) (lf 1468216364241534982) (lf 1153052362329948336)) (node (node (lf 86321931657349) (lf 100067638165556) (lf 86321931657349) (lf 86321931657349)) (lf 3691421747) (lf 14430134419) (lf 1711436586065690716)) (node (node (lf 6936696433977169445004) (lf 15302459492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101716973658265) (lf 123710025212065) (lf 3293455)) (node (lf 99517145063587) (lf 69823350956079) (lf 128108608430249) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (lf 56628540153895) (lf 140200551833759) (lf 68726792478821)) (node (node (lf 647199) (lf 100066027552796) (lf 647199) (lf 647199)) (lf 8707655931444491223180) (lf 1679555) (lf 2023603)) (node (node (lf 88520954929301) (lf 15033876534) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136125460) (lf 6241869851) (lf 14093884496544365527102)) (node (node (lf 12819095703) (lf 17047404670) (lf 12819095703) (lf 12819095703)) (lf 9224218816401005428890) (lf 1876069) (lf 3309863))) (node (node (node (lf 10000343173) (lf 10470088732) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 106115691389105) (lf 139104127590573)) (node (node (lf 3288604689) (lf 102265856147496) (lf 3288604689) (lf 3288604689)) (lf 12819226795) (lf 13758931085) (lf 8523800679)) (node (node (lf 10404369013426501148690) (lf 12885450816) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 30239992635415) (lf 139103322218715) (lf 141304359002305)) (node (lf 106113677893785) (lf 139101174472891) (lf 9003074083391570215076) (lf 3408183))) (node (node (node (lf 1630343) (lf 1753095) (lf 1630343) (lf 1630343)) (lf 8560118009301034123428) (lf 1630403) (lf 16040960233)) (node (node (lf 14161191059) (lf 12886310976) (lf 14161191059) (lf 14161191059)) (lf 106114751766697) (lf 114912724066449) (lf 8523833403)) (node (node (lf 88521223397525) (lf 1753283) (lf 88521223397525) (lf 88521223397525)) (lf 9076653869361651925142) (lf 123710025195679) (lf 3350935)) (node (lf 11476967587) (lf 139100905906333) (lf 9076870068535266164902) (lf 3195211))) (node (node (node (lf 1155085) (lf 12483493946) (lf 1155085) (lf 1155085)) (lf 1053937981860438178) (lf 8486466157489704943750) (lf 974947)) (node (node (lf 702645114753925252) (lf 13423247412) (lf 702645114753925252) (lf 702645114753925252)) (lf 3959873587) (lf 679957) (lf 1711436585126035516)) (node (node (lf 8117414155484147122316) (lf 1753167) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 864792845495894168) (lf 1153045214564942032) (lf 3227927)) (node (lf 125906229436579) (lf 69823216705583) (lf 15638012073) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 9371810785588751483038) (lf 16980484331)) (node (node (lf 1302673) (lf 13423050780) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 1794243) (lf 1859795)) (node (node (lf 88520954912905) (lf 139650191573046) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447589) (lf 14832853203) (lf 141304358756543)) (node (node (lf 1318945) (lf 17047486590) (lf 1318945) (lf 1318945)) (lf 35738222026781) (lf 59930430971941) (lf 3309867))) (node (node (node (lf 13221601413) (lf 1409159) (lf 13221601413) (lf 13221601413)) (lf 10920940888539839889416) (lf 141300197744801) (lf 69826438324327)) (node (node (lf 10805715081) (lf 13423149096) (lf 10805715081) (lf 10805715081)) (lf 16040583343) (lf 8707854109071898083468) (lf 17114783959)) (node (node (lf 120409073885339) (lf 13893107776) (lf 120409073885339) (lf 120409073885339)) (lf 11437512784544503578662) (lf 123709890863261) (lf 17249050849)) (node (lf 123708011454621) (lf 103916399599773) (lf 61029942616103) (lf 3359035))) (node (node (node (lf 84122371432581) (lf 15301640199) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034107016) (lf 6778560517) (lf 17248919785)) (node (node (lf 29139004465171) (lf 1409103) (lf 29139004465171) (lf 29139004465171)) (lf 12953460909) (lf 123709085524113) (lf 16980598971)) (node (node (lf 103914386186389) (lf 15302418532) (lf 103914386186389) (lf 103914386186389)) (lf 106115288719541) (lf 140202699612375) (lf 3514795)) (node (lf 8338730055520019054755) (lf 9298010295745849426076) (lf 57731273498665) (lf 3391829))) (node (node (node (lf 112710479126669) (lf 1638552) (lf 112710479126669) (lf 112710479126669)) (lf 97318390292621) (lf 1044949476249747652) (lf 1007667)) (node (node (lf 10256632915856606773254) (lf 15033860148) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12550840499) (lf 565269) (lf 139104664527069)) (node (node (lf 4228128799) (lf 15301640271) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550665770) (lf 1153045214564843680) (lf 3244315)) (node (lf 99517145063557) (lf 140200686117051) (lf 7315742819) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 11806208975238779502624) (lf 139104127639725)) (node (node (lf 1433735) (lf 15033663516) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 1679437) (lf 16980549861)) (node (node (lf 720660063086346376) (lf 12482895930) (lf 720660063086346376) (lf 720660063086346376)) (lf 103915996881045) (lf 14967070875) (lf 9445881521099734106334)) (node (node (lf 1297071879269629968) (lf 138553901154406) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 68723570860061) (lf 13134568224772871192612) (lf 3309873))) (node (node (node (lf 7231862348606289805445) (lf 12483354682) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402149) (lf 9445602264933595545760) (lf 16040943791)) (node (node (lf 14027202705) (lf 15033761832) (lf 14027202705) (lf 14027202705)) (lf 35737416572945) (lf 909391) (lf 16577650871)) (node (node (lf 981886983952629915) (lf 126456722931776) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015777091751) (lf 1008927827197264028) (lf 3162371)) (node (lf 123708011454609) (lf 106115557138589) (lf 108203214755541699262988326) (lf 3375425))) (node (node (node (lf 110511187370117) (lf 16912539772) (lf 110511187370117) (lf 110511187370117)) (lf 102816082665643) (lf 125907840311429) (lf 17248690353)) (node (node (lf 3556941829) (lf 15302230116) (lf 3556941829) (lf 3556941829)) (lf 11879653521) (lf 1728595) (lf 16846250171)) (node (node (lf 103914386137229) (lf 1638479) (lf 103914386137229) (lf 103914386137229)) (lf 106115288719513) (lf 9371954918371161129118) (lf 3162383)) (node (lf 29139809902597) (lf 35738356244511) (lf 128108608659657) (lf 3244383))) (node (node (node (lf 774704907479523460) (lf 1835160) (lf 774704907479523460) (lf 774704907479523460)) (lf 130304812884139) (lf 1044949476249747592) (lf 2023669)) (node (node (lf 118207768879251) (lf 139650057355316) (lf 118207768879251) (lf 118207768879251)) (lf 12282388643) (lf 122609976533143) (lf 9445872513900345000124)) (node (node (lf 4228112407) (lf 16912449615) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 7181492323) (lf 3490077)) (node (lf 125906229502117) (lf 140200686117039) (lf 16040960235) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (lf 8412526040113556504708) (lf 140200551866543) (lf 16846250155)) (node (node (lf 647185) (lf 92369446043676) (lf 647185) (lf 647185)) (lf 130304812884109) (lf 876635) (lf 2056439)) (node (node (lf 118209782210711) (lf 12214460470) (lf 118209782210711) (lf 118209782210711)) (lf 1482805) (lf 1108007568553853078) (lf 14093884496544902529118)) (node (node (lf 10671579287) (lf 15302574180) (lf 10671579287) (lf 10671579287)) (lf 9224227824150620029098) (lf 15772475619) (lf 3211559))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 106115691421881) (lf 16980484269)) (node (node (lf 1187857) (lf 11544100904) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 15906513101) (lf 1040503)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (lf 9002857884217955877012) (lf 8389369933) (lf 9408965512754617893054)) (node (lf 123705863954585) (lf 106115557187765) (lf 9003074085041039229092) (lf 3506485))) (node (node (node (lf 1122439) (lf 1638535) (lf 1122439) (lf 1122439)) (lf 101716705222821) (lf 680003) (lf 131407411994799)) (node (node (lf 10134659219) (lf 12081004596) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 184723389923404) (lf 8389615723)) (node (node (lf 85835946946058649289785356) (lf 1597519) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 135802505322663) (lf 1576312102422429726) (lf 3285391)) (node (lf 2886000675) (lf 103915996946589) (lf 9076870068535266394278) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 1409176) (lf 110512261243017) (lf 110512261243017)) (lf 102816082649251) (lf 127008023060679) (lf 1153052362061512880)) (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 14698569875) (lf 1711436586065690684)) (node (node (lf 8117288054694580748428) (lf 15436677222) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288604825) (lf 123710025113761) (lf 3490065)) (node (lf 125905424130211) (lf 69823350956063) (lf 15638241481) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 7084410014100092207262) (lf 68726792429645)) (node (node (lf 647215) (lf 102265050841116) (lf 647215) (lf 647215)) (lf 8707709976289488486540) (lf 1794253) (lf 2056419)) (node (node (lf 88520954929289) (lf 125356540198966) (lf 88520954929289) (lf 88520954929289)) (lf 1387137825643986964) (lf 6376087579) (lf 14093884494345342271550)) (node (node (lf 14966579351) (lf 15302656100) (lf 14966579351) (lf 14966579351)) (lf 9224227823600260169882) (lf 59930430972003) (lf 3326247))) (node (node (node (lf 11074084997) (lf 11274616839) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 106115691389089) (lf 130307497500845)) (node (node (lf 82209907429036952849055752) (lf 105564391079976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452267) (lf 15906611405) (lf 8523800631)) (node (node (lf 102815008792731) (lf 13087801408) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 123709890977949) (lf 17249067233)) (node (lf 123705863938201) (lf 103916399665325) (lf 9003074085041038983332) (lf 3424567))) (node (node (node (lf 1122313) (lf 1753223) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 1728707) (lf 17248936173)) (node (node (lf 10403111059) (lf 1409091) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 15101206733) (lf 17114833147)) (node (node (lf 88521223397517) (lf 1835075) (lf 88521223397517) (lf 88521223397517)) (lf 9076626847213796245654) (lf 140202833862871) (lf 3416479)) (node (lf 12013838499) (lf 7084401006900703232156) (lf 9076870067985174806694) (lf 3244363))) (node (node (node (lf 86321394720901) (lf 12886147136) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064430763) (lf 114912455614661) (lf 974899)) (node (node (lf 810731505810817156) (lf 12080242740) (lf 810731505810817156) (lf 810731505810817156)) (lf 3691405347) (lf 6241804309) (lf 141304224768189)) (node (node (lf 8117414157133615890572) (lf 1753295) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 864792845361676440) (lf 1013431976714698912) (lf 3277079)) (node (lf 99517413531813) (lf 106115691405495) (lf 1049465172316979368) (lf 3539301)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 9371810785588483047582) (lf 15906726061)) (node (node (lf 1433745) (lf 10469629980) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 1925315) (lf 1859763)) (node (node (lf 101715631349909) (lf 105565599039546) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447573) (lf 16846135515) (lf 140204578824415)) (node (node (lf 35736342749213) (lf 126459138850916) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311931) (lf 57731139018789) (lf 3178801))) (node (node (node (lf 11074183301) (lf 12080701492) (lf 11074183301) (lf 11074183301)) (lf 97318121824421) (lf 106115557171377) (lf 13503516619794991923246)) (node (node (lf 11879456905) (lf 11274936360) (lf 11879456905) (lf 11879456905)) (lf 8781505959783715651750) (lf 663631) (lf 17114783927)) (node (node (lf 102815008776339) (lf 14362869824) (lf 102815008776339) (lf 102815008776339)) (lf 11437512784544503578646) (lf 139103322218653) (lf 17249050817)) (node (lf 106113677861009) (lf 139100906021037) (lf 61029808365607) (lf 3440955))) (node (node (node (lf 92918464454789) (lf 15301927012) (lf 92918464454789) (lf 92918464454789)) (lf 1400875) (lf 125907840344261) (lf 17248919761)) (node (node (lf 3556941843) (lf 1695916) (lf 3556941843) (lf 3556941843)) (lf 11879686289) (lf 14027399313) (lf 17114816747)) (node (node (lf 121506572230805) (lf 15436636262) (lf 121506572230805) (lf 121506572230805)) (lf 101717107974313) (lf 140202699612319) (lf 3547567)) (node (lf 1351717) (lf 1564735) (lf 7047274537) (lf 3424597))) (node (node (node (lf 112711552868493) (lf 1245263) (lf 112711552868493) (lf 112711552868493)) (lf 103915460059301) (lf 936859236700815496) (lf 811059)) (node (node (lf 1252017190627065862) (lf 125356405981236) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12148170915) (lf 1531274456344330260) (lf 139104664395965)) (node (node (lf 6375612447) (lf 15302516836) (lf 6375612447) (lf 6375612447)) (lf 94905178124558541550665754) (lf 1153045214430625952) (lf 3326235)) (node (lf 125906229469349) (lf 106115691372719) (lf 7315742763) (lf 3178861)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338427555) (lf 1441187619047702576) (lf 16980484325)) (node (node (lf 1433759) (lf 125354795368476) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 7315497029) (lf 16980549813)) (node (node (lf 828750302635278484) (lf 13893058618) (lf 828750302635278484) (lf 828750302635278484)) (lf 6936804533563976614036) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (node (lf 88521357631641) (lf 139653412798566) (lf 88521357631641) (lf 88521357631641)) (lf 35738221977629) (lf 13134568226422339960868) (lf 3375413))) (node (node (node (lf 1105927) (lf 12885426183) (lf 1105927) (lf 1105927)) (lf 101716705222823) (lf 9445602264933595480224) (lf 17114718439)) (node (node (lf 7674638256168252833928) (lf 125355600674856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1369121227842846736) (lf 1712335) (lf 974953)) (node (node (lf 981886983952621714) (lf 138551351017536) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015777091735) (lf 1135030266232520860) (lf 3195139)) (node (lf 7084274890716363292816) (lf 139101174472885) (lf 108203214782563847118569510) (lf 3408193))) (node (node (node (lf 110512261111941) (lf 17046683655) (lf 110512261111941) (lf 110512261111941)) (lf 129204361732267) (lf 918844288368394372) (lf 1153052362330144976)) (node (node (lf 86321931657363) (lf 15436447846) (lf 86321931657363) (lf 86321931657363)) (lf 12953460881) (lf 745555) (lf 16846119099)) (node (node (lf 121506572181645) (lf 1695944) (lf 121506572181645) (lf 121506572181645)) (lf 101717107875993) (lf 9371950412022486253726) (lf 3211535)) (node (lf 55528894308389) (lf 69823350956091) (lf 128108608659625) (lf 3277151))) (node (node (node (lf 918820095555379332) (lf 15302066276) (lf 918820095555379332) (lf 918820095555379332)) (lf 130303739125901) (lf 1044949476249731208) (lf 2056437)) (node (node (lf 100615985504407) (lf 102266795671606) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 1108007568553951430) (lf 9445872513899808129212)) (node (node (lf 10805829787) (lf 16913129596) (lf 10805829787) (lf 10805829787)) (lf 138001528610971) (lf 6913024035) (lf 3178785)) (node (lf 125905692565637) (lf 140200686117023) (lf 15906726059) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p2479895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a0c1fb8a898d1a0d42543c2a7150b060c0524a8387ee0d22540c123034a29f40524a7f858e08641294a7d897e130423e4a7982961dec3a887a30fae0c44539c67909ed292e079804f134a233251ec2c7014926961b386eb945a236a198c8170fd10cbe1b289a4865b07941904319889611442d5420f85ee0c8208bc12701e602ac0548051010a020c01380250052008c010820f065e0cc419686eb116a21945398a4b1152229c53c88bf022e17442f088c10af6166c3f4874f0f7e108a18bc6270df5045e0288025004e02a40558083010a083c197832d149622a443288b501e6029c011804f004220c445c88b3117a134c23f8461095612a42568a7d022e04740d380a5058a198c157828f062a0a3208bc83111660c6418b811701c20a442bb801f04c21cd445688c3072a28f253ec1230242069c07080a5003e0b140f4825b051929ee23e847b0946118253cc83111661a840fe8a7714aa169c31688c3074628f62948a3c94ef1a5434b8585003e03840684a7380a222d40418085041e0cc40278021114e29cc52a88af117a22cc53ac2d509a61cec23f86690c521182539c05101060214107833114aa014445a88af117a29c631182d51493134c39d86688dd7020c0428051041e0cb41978209015602a40138025009e1bac5258a4910ea219c43485ed14df07bc168824e9493009401380a90156020c0428051041e0cbc1968a4b06620824079804f1492295c47688d306ca07bc168824a94af17b452b83650d8223d42e984d311f223cc233847c94b31ad42814a5784a6094416888d1106a295c4634a49809e08240128027015202ac041808500a2083c197832d14960cc451bca370d811bae0278029004a009c053805101e608240418085041e0cb452c8a4910ea219c43782cd14a221fc18787a30f4a1d443a988190fda29b42cec87d09a61cec334860b0c4e16744418671074a14a43754a6d8ba217942cd857b110129260278029004a009c053805101e608240418085041e0cc4010832f065a2964524830f0f3e1e943ac8753103a1fb4526893111a60d9c1668a5504a52936526836714da17442f2859b0af624f2536ca4d06ce29ae49c8a5f108224d4497858d09a611fc5348461014a12ac25481a70cc619a42b786330e5e1514387894094d324bc2c6847f08c212ac3318641137a24f2526ca4d14ab17443604a4d860e094c5268935108223341608a5c949b0b3452a4a49809e009401380a700a203cc1048083010a083c1968a59061e1e8c3d387510eaa1dec3ed8a4d148f013c05380f3024e02a404180250052008c0018001148e17ac5248367126a210446681f3049e0b040528a4309ee052c288839901ee04b43b588110ee529262f5825104a607cc41a88d71492233252cca5910ce21bc530886894cf0be4532c0e10645298e191868301a1298616681ef06c2092a52fc2d105b6233252ac58d0282233452a8207003203c40904a599476296452f81ef11d2048c0dd88f494bf092c16682c1126a210452ec0a514b7048c0d3893894b328ec46688c711a220d452a8a57935a03840904a5591ae20d4524824a94a71a7431686fa94a307cc2f5824e94970e7c5258309149f26ec3df4a4d926225944698367059a07cc1254a4b873e1072524c2c7014a06940914a4792760d9c5184a4590221e4a521c935125e1484294893f12721a7431685a70b5e1a3c34a858308ae126c2a6851e94831a7c1904a3d829610744f2c9e50ef128de51f8a3d146d28fe2e88251049e0d9416888c6947b28f447b81f3118d28f651281ef11b928ee1b2836711d128e6269847c946f23b40fb8964946b134c2bb4a33923220f400f4a299452048a518c123145f24ec0dd898e945b06ec0914a2b916a17a44b24a29915e06ec45e4a2786c60d944574a258bd60d940fb825094471ad438e4a2185b6199a107c0050006000407a820f0ede1fec3c54769901e1da250fc09109121d7c40887cc943b1b3c37d49d593c610923d9c9d5083d1d5e3ab87b29437207c40e4a19901a208a2ddc7f10b75285e17c82f7003d28562a287069427073c508c2ff003d283e41187af901a1eba506c5350a5e126a505c7570f51282640f8812940b1a84423894501d2038400f85850b5628142d34a078a521ba2502c4ab08bd280e0dc80a49403175c4b349ff8eb213744fec8030cf519de35885bb0cee0ce24fdc073052527e603980be93ef04dc00f49f583a208aa4f9c1a9037a02924f8c62303fa169a4f7c1df061527b64e0881893d71d543ed49e985ce0c320e6c293051e073413849e793c610824f2c8170f7d278e3df8815902e20524f0c4d90ae5277e35486c093bb0d8421d49cd939a1bea4edc7e713b3207c3f849d78792234a4eac3350f7a274e40f87aa8e7f002c048873f10221d7a3a1c00b0e8a1d0a4e8c7a5139f20043f649cd8c4e234a4e5c2e506191f163ab87c4939314b4299849a938f002c244874310161f3a4e2c3bf0df5270e24c854093831d443d149bf8d961b9a4dec5d30d8126ee40b87a08f2f024415f875d101e1e5a4dcc1ef064126de1da837d051d26d636b86d9093526ce0d981a3014926c61e081b5087d26be2e985d912ce087445a49ad83ca07d400f49ab8bc608741294497892e007a4d4c0e1003d269e29885390935269619083231347038407481e5003d) (ReplayFast.packedGroup 6 0x1196010804f0046009402880a9015603cc0938117116a21942328831116604b445e88c3114e134c34f8735079229dc313847f0e0612a42304465822e01440128027015202ac2324a778d3e29dc0fe8ab38c5a169a4f2c6a91182119c45d4465956622a2141c69f03d22ad2096c3a30a5210944f2814a822f045c0438083004e00a4003800300020a0c43a812d0ba217942f5888108ca21fa555c60b0cc5295e30f85a693b70b443138668825b0a0c43e8a5710d221e4415887310ea0504053804f004204b41ab886703de0b4412789db155504b60108283105621cc52b8869142e04b455c83910746219c44181ef148106fe2b68577030a06fa561c1ef05a20952560c6b7081a0d3255cc283004a02a40968021105621cc52b8869142e02ac0118ab910cd2afe25584a90df12af6354888108ce21ea55dc21d04a12ae60f784250f7e1d3c3bc814b0a52220c55bc69f156b0f241904a5794ae04b2559c39f13450a0e096828314af0e7c05580a9004e00944d1c31313461e823f8c6cf0df11f9e31f871e8f932794212459d89a611f426080a50592094c12a82b30b390a0e08b80870106009c01480070006000414185d114ae23b42f285eb11f223dc232c6a90af6166c3f387590fe216f407b84650ede1fec3e44a578506174452b88470bca277c42d4a5781e6029c027802114ae2abe4a2895f12c60d940918121034e0384052801f135a084c164824a94af17b414149a38e9e1efc2124319891612fc260846108ed0a0e02780210506210c025804d106e211c5128a7a850703cc053804f00420a0c18c88ec883b0f6420e431986ca257c4a281230242038400f89ad04a2084c55789628507045c07980a7004e00a4027802106320a0c4d18a3786be23943558a37156a23d4559823f14ad2ad611c8a569567163447888eb049e2aae53d84d308fe118424884ab0cd2198c39782b30b86192a51bc35f11ca1aac0a088f711ea2aac11f8a36955707cc4ed8a509527119c35c850493b7188c269866308fe11f415985c308ae27d403f828c9347048c4d188f711e223ac53d846311ea069c05282c104a6086410d88e513b623e24d1c8f103e6095416080a5034e23d2141c12706ca07bc12a8a9b15260a0c4d1431986320d9446343198042013c0148027014e03cc08b8319118e2a4e2c68a93024604840708a9b135a007c128821315562abe0d380a49557163400f8a7b042a085c231890d1322276e35585d30af62a844ed85bc863304b409380f3014e013c0108319118d167626986630b4611fa18cc41b028216744d186a103ee0c6450b832501c2048c51282a50d4207dc50b8a77003e0cbc2d585a703a2115c32d861f0c2611f41e984c1014a126c0c186df071d268e4bb898f024604840d389a3014a0a941284a618d961ba2141ca170d4229dc19082830b4d291e27b86730dd1284e2e18726934723dc4aa89a28b3b094c02582550242038454d89ac825b291c43a85ed148e21bc096835b10d600840278029004a009c05380f314c22a8c3d287530fda1e8c3a8881915560b3443a8a130b3a21fa509ca4710de2aac43a8a7110f904b6523886f15560b34010804f0052009401380a701e6049c08b8a6110f220ac439825304aa072c0f9887f14fe0294557886b043a0fe40968391073221b45098ab1869a1a1c1c44aaf8d560b94551879f0eb21eac19a83d7153211040d4887c95331cec43e412d905602a40418027004a00a40118003000222041158aa106561fac3f680f50ea21d4c3b5877b0f4a1d040a583110ee61434173812c94ff29fc10d886b15322202556c4e510f52aae523886694c321bc43c882b10e621d40a0886906c2285c52585e510ce0b3453081ef07760c84548867d055627d405283f90699292e1b08a4a953f1ce42214a4b90ce0b340f78254948f03cc0538027004a00a4027802114962a7c4988a5b06be28ec4808aa30f4a1d4c3f68a470bca17ac49e8aa1127529e60f182c114d3084c1274a478042013c0148025004e029c079812714962a7c498811714b60d7c48086ab14760b94551879f0eb21eac19a83d7108224d449c8a47014a069c0c98551126d291e010804f004600a40128027014e02a40798a4b153e24c452d8a3b02820b04523823915560aac49d8a91072229e4294893f0d3a18b414685af095a01fa523ca4b05822a7c4988029004a00840278027014e03cc52d8a3b06be240455187a70eaa1f6c49c87a30ea21dec3558a4709a629a252dc5ed14b5297610a82fd069d296e5548841126a29740f9893b14b6029416082531557086c10c893d15322402554c841126a24bc47481ef1272048c09081a701c2029400f82c1154b084c1254a5d908224d41288255054a297254fc0f3009e2a7c5524aa78d561b02552c367145a258a551c2e5061d2a862bd85d30b3526a6166836714c207bc1dd8a1715220c7c0e889a8953f292c07980a7004e0094014804f151e28c62f68a30953b007c54dc44b089a11ea54cc2e5150315ec2e9830f13a2166a518c2cd06ce094c025825503e628c45404a978d562a5617283349527122c4a484bf0982118423c4a3186ce094c5168a7f0436264448682e5061e1e944008a310af6174c3f6859a951f17b45474a9185120a2c259807e951f0d9c51682cd04aa07bc47a4a8d87e60292545c2191507)) (q (ReplayFast.packedGroup 6 0x1d643da83768b3f0924010804f0052009401380a7015202ac079815b01ea23d40d78ac50a6e0d7c21288e50f7a0bb41ec87590f6a0ddc36688f311fa153c395857082b7056c1af89a307220e841c9859f107a217441d86d515461e843a787bf009a210c55384230ba20f8c23e847b10c2128c42985370e561bf434e84608b3f0e841c8815b06be167c5268a7d121229ae2e88aa6949b29ac0528a37149a2ad448988c90daa09741c68133003e17b453c4a6b825e067c08e80df14d6244c48188c90daa2ad400f8a7784c20e32535caa3154e1e842e8874f15361efc55a842307ae0f8c3b883888f931f2400f4a4d95462a9c3d085d10e9e2a6c3df8ab508460f5c1f18771070e0e241338133003d167e1c983a107222b5c494892302b60d7c47f8aa30f4a1d4c3f687a10e9e1efc48f8919035e14dc08e80df003e24842cf80a50aa215c4395842307c624aa2cfc1e304b6084c1608a79051629442e8860b0b3e2492521c1af02391f5609a849a8ee31b5436d89a082b72b144d1885307420e440918121033e037c0ad8771146e1f5418cca7d0bd60c623eacab5024604840a687d511c21b544f24a378bda2a6a3b8c3930722246448f8ad7003e02940f1825b0a230b04144424981ea03cc05580a9014e009c0128023009e008451b82490a211d363b884890e9a1f42288c89106ce2b72124c021009e008c0148025004e029c05480ab01e603d451b851106be0d9c51d89010d560b9455186eb06121e7c3d187a5122e0e441d287590ea21d4c49f87ab103a1dec3f686d50292290c124811c948723344978841156a0b9449a8af507120e341eb82ad066a02941048a4d127617ac0f98a4284931b5451d836706be2404551879f0eb22074466892f10822ad4355893515f60294160825d070e2a441eb824903e629ac49d45118042013c0118025004e029c05480ab01e603d451b851111d22a3c46345118042013c0118025004e029c05480ab01e603d451b8511108228b442946eb85ce0e6418445118042013c0118025004e029c05480ab01e603d451b851107220e641d28a770dd624d451689728dd71bac0914a8d87e22a32375caf10dd62332578c12115ee28c60908ab515e62bc436a893f034a029412e83f107091446010804f004600a40128027014e02a405580f301ea28dc0a3877b0ea21e8c551831105c60b9c53b8123024228c42888af7803603c2518c5ed14f9144628886871462296e4648ad1119928c65188a5a8a232bdc4648511014a06944664af795e60ea452d4a77922e28b44914a3794ee0d7c51b8893105a2264445888d15461e843a787bf13460e441d083931146223c44486d5156a2be40528af7070e0e2413089f695f705fc4f24af984ba0e1c57bc3d7084528de53b8adb146e231a57acab50192007c0f18261070e2a440c48aee946f20dc1af88e50d56295451b4a7794ee222c44c882d1126268c1c883a10726228c44788890daa2bce55a812302422794578c17f01922a96052801f0582078c55249e587120e340c189e494ef2b6c41b811711d60e544738ab5024229dc0914aef8582029253bc39511ce0e8c47d86d5072223c407888f50192069c53b4adb873e04a60a38129062526a64d488d295b30ee437e4ab18cfa1bf2531c0df003e0c04133838702aa0e3a3ecc40506991f560918121033e056c06f80a5003e099c16087c983c60a223bac759103a1c2a288c21908020d22184c147061204a64e0877a822f1f240a340f581e6014402781170252221c4328775115203d407388af144e06b408d412995622b6c094836101ea21ba094cab10042013c01480f3024e2b6c43a811710c6009c28887d90ea61fb40948373878e219a094c8731056285c09480e314c504a64158873142e26b400f83210d4221fc5368aa104a2085c44040f5822e02ac0548083000600042888ad90faa03d43a7876b0f7e1d0421284230ee60dcc0944aed86460c8407189ac95632b6c079804f06ca2ac4575c0e702412ac6010811715b60d94449882d142e14443ea874f0f7e045c09380f3015602a40278add084a2b64211839106e622341eb8ab1111d2ba6264857695cf1b44572c6d309352b6e56d877510d12b8e1e08866957320ac43989a308460e441d0839307ae220c43686d515712b6e08b80f3009e2b6c3ba88e9111628ec56fc1ad02452b764488a2d11391dd656f81170106009c012800300022a8c18780f505ce1db409487450ee92b6e56e835f15b6239456cc117015602a404185110faa1d3c3df8ad895c314dc0d78a3495b3000c000842307b22b6256fc7a70eaa1f6c288c117010600940148003000203dc3b587410ee604ac288850d09ed2b7656e8adb11d92b7656e85d10bca2b6c4ef88f895bb03cc02781230242045c0538021153629f456d88371116037c0cf801f014a29e44634adb822e02ac0548083004e0094001800113460e4c56cc1290ee61d043b580f695af0e4c4654ad587fa0ffc0524ad384a6072c12a4ad187de0d32567c21901492b361d0888295970b241294ac987422382563c2d103e60952562c1af02452ae61c48ab586060c0400f4a77871a0e244f2c2ad014911960f38250822f01440798117116a119445e8a550d4a1a9c4f288c5117629d62a7850688cb045c0288465115e22d4459804f004222f44538a7114e9) (ReplayFast.packedGroup 6 0x8aa18cc87910562b4c1298a7f014a068443d843907f2064411584670a11051e4fb80a4819b056c43c882b10e603d407980ab0152029c01380250046013c010831910d2285c0a38391019a220c1d1839710c6219c43681ef06e604cc097801f014a0984109851103aa1a04193437383de285c1b983270642038c00f826115e10dce50b867f0d060e34130801f01c60342066c15b10ea03342e885e513be2202076c9b910cd03360ad8021009e008c0128027014e02a405580f5063221a40a38391019a219c439882b142e1df434f81ef064e038c076801e847f16142d340ed83de29bc11f81d10c4e0a2a066c69f072220ac4398a1710f2218c1ca886710da21f40f786d5064e03b40668af507120e3412e8265014a27240c887010a3e18c424d414782b621d42f6815b0042013c0118025004e029c05480ab01ea1de40a38863063221a41b987e894231f3424449a583de219a3f4c15b0042013c0118029004a009c05380a9015603cc07a88750ef2051c431831910d210943df874f10f61fa44d289a910ce20ac4398a1703de0c9c071801f0b0a27c24d4c87310fe29ec55084671101269634186a110fe10943df874f10f61fa45498aa111011df61e5869f15d91de63bc874f0f7e02a405584248b3f0ebc1c4431990f220ac4398adb10c6268c1c883a10726220c4368867156a1b542cf812f063202942e8825d154e21ac3a6c401070d167e439882b156a21e41c68389157209743df80a50e9e100c3d08aa310d50c660978133014a29e400f427f8eaa1df2124c27f02d5056e07980a7009e00840ad836504920c64073811b083b06b457b43198632251442389a912610c6618c8365060e28b455488cc86330c1c49c8a8f134909260ad80f3014e013c0108249108e2aba124c15b06ca03cc0278aeb009e03cc0ad8365014e008418c8249072210744168395074620d441e885d03de0bd4520441d87220d9420e8893142e0cbc33f869f11460e5c4448af3111d10761c883650242038409183950746107424a891912b20bd436a8afb0276279220ec365142e0cbc33f869f12522bcc4704249809e056c07a80a9004e0094014802300420924421804b009a20b4512814710ae29ec3bd85e50ea2216c3f58aa08493008402780f302b60c6407a80ab0152029c012802304910c664a4831884930d9409080e10246045c44989ad003e092405281a7113909261b2821304960b04444415b81ea03cc05580a9014e009c0128023009e00840ad8945108e23b4124893106ce107444a81ad0236037c00f88d3059a078c569824b0ba208545538904883b1bac48d893106ce211c4af8945024606940528a8b120a0b941848391074a28c4469424995b62254124835f120a2a8c3d0874f0f7e107448d879f0eb21eac17286ab108e257c4a289a307220e844b488d30daa28442cf811c883b0e4c20e42498492246c4d18945108e2ad44af8391074225a446986d50b3e046c06f801f04c2078c288838c8b3f2ad40cf89e5014a0b0412e859e84930e4c4d1415b81e6013c124815b0e9a28ec56f88e88e9b03cc027874d10820d9c56f47c9880e1024052474d81e6029c02780210e9a1f241b389390042013c01280a70f920d9c013835f12022a8c49b879f0eb21eac17286ab126a28dc0d7811d01be007c57f89171422233257fc935014e013c1cd88cd127e14dc55385d114f202942a88a3f89a615ba3e4ca37024606b449a8a3f11991d3602780a701e628dc013802500421f241af83670626240449a879f0d560b943a687590f562334508811d15ef06bc49c4a11876a2ad406f801f03c609842888385071a0f5c3478335041207523e4c04f01e62b1409181ad12711d3607a80f3010e020c0138025009e001c001800114222b143e4835f06ce0c4c48089170f3e1e8c17286cb0eb21d443da881906f61b9c37485f70a4e148c3a64a1194220d9c49c4a1181e6029c0278021024628fc0d688cc8e9b1d3407b47c981ea03cc0138025009e2b141af83670626240448b893f0f3e0b9429b87590f6a284457b87c9079a233257ec72b15f3153c35a872095ef189c4664a118d861b3c1bb83eb12811f2639a86fe88470bf4508415b849200840278029004a009c05380a9015603cc0ad842311e9167e099814f0f91108e010804f0052009401380a7015202ac079824902b623ac41b842311ce2ad42cf839111e206bc562811d01be007c46381e304c21444578c38d0d1e1b7436f81d5093608fc03d82888a2304bc0a985110149298e55a8a6307122b7609780a488470924010804f0052009401380a7015202ac079815b084623d2552c62d0b4e1a3c2c189a70e0128fe0918121033e037c55244238042013c0148025004e029c05480ab01e609240ad88c7106e23ac0d78ac5023a0d7c06f88e5003e1aac17683d903c6108c3de87590f560cd43608209147d167e1248021009e00a40128027014e02a405580f302b6167c47a4a9187721b540918121029a27922cfc021009e00a40128027014e02a405580f30492056c47588370b3e239c55a88f1035e2b1408e835f01be239400f86ab0d8223cc2e888c7076a29e413080a5025e15441c68687149b1a44281459f849200840278029004a009c05380a9015603cc0ad80f50b3e23ec3658a4d158a23d2526c35f084a23943de82ed07b2))) (q (q (ReplayFast.packedGroup 6 0x140a0a3c14706f51d3631d87478c2a197a0a3c89d0ba2226444981471136119c35c84d308ea11f43a28747093618e42c385c48e8f115c44f85d910c6019c44347458a921c3627184fe8d7f03fc05245a187c6107a2b4ca090f69051e450889b113a134c2e9889f0bae221c35f85d11132224c416886300ce11fc22b845b028e1a0c34a84e309ca126c00f861303ce169a0a3c5d1113a134c033847f08b6115c23e8893113220b43a2870d0cfa1a7435085a11146222c0a385450a9e15442a484fd114a15a42a086c50aee048c08e873b06be034c448888d07420f8c172870b061a167640e881f0f3d051e269882d0a0603cc0818101111a0b942ce85750ade1cbc39d81470a42229444883a107c61ba419b89d31025167603381b9022216723a2c6890b0a160c00f849b01fa1524281470d8ba21c322b4c569037219a43a0c2c901491cb62da87088e1b1c3431188888e1f0094186470d8b4e07cc44447038c26160c2d246ff8c7e08742e345fb8d1e1c7a1bdc37b1139144636787e686f70dec36044df85be0b2c052449d89ae02921bdc309114a1a9435486ab1142226c446854f10c6040c283846711290c2635386c085c702e415480a482a70b9c1c9830a829311b42f28468828f1cd439788a30d8a2292096c6c50dcd04a64068818822f001c37e86150c4a2b9207ac46715261a542e540cd831614742ae40a98e1e19ac38640858d9a0dd2041c66f0cea1c2a028c59b13a20c2a014c6430592199a013c80d0fad00963d187a70ea21d5440c87db148d008e35783eb066d00860dd8a9e800f1bfc33f8702800302ac0548051004a008c02780f301ea03344328001000e230c0138a270052008444340298746045a013c8bd14522b140968886800f0144066800110ca03cc02780070043039c08e81af1179001e0008051019a2194079804f000e106c1b18a28800f008c0128051015203d40668001015622bc4438117072a22b44538391117a1b54002c69f00071cd418b400180a2033443288b5106222e445980f501e602ac05480a7010e020c01380250052008c0278021000e000c00088a9028e230c09482e3110e0c2445781ad06ba22ac3558aa30f3e1e9c3ac8755103a1f6c08e80df01ee22ec00f876b0eda1d043a287cd0fba05242a3800507220e6c45388ad156a2a3413083870d221b0c36e86df0db62a4c24d88c51182127424486350e0d001601280cd00a222a40a388c3009e03cc0118027015203d4432812905c6221c0558309115e06b41ae88ab15460004001808301ee1dac3a08793117622f408e87a30ea220643cf875910061ed417280a7010a229c1e08831004222cc06f801f0d5622e4002837b115a2ad4546826114c60e14361812f02a6029416186e70c160a3a1bdc6cb06f60ddc12c83eb0bf6231433d86b50a9e137428143098742268a171cadb074a22bc184835d05ca22aa094c129110e2b1445e4147819a01444548865106222e445980f501e602ac05480a7010a020c01380250052008c0278021000a000c00082e3028e221c26f81ad078a14441ae88ad11560b9c3558aa30f3e1e943ac87530f561fb407b88bb0ede1d1c3c588a70e5a0f5c218833504222a8445f869d0c5a1bec38186d1134d1cb641888b9117a14dc39c89b10ae20b0c375c5510149137e4548831117222cc45783690846268c1c988ad114e1b541c8831982b6029409784030711051e41888b911662b6c37588af115a2ad454686d5075a0e1c1c48147114d0b8e094888705c62b7c45742e3906222e445989a3072622b455a8a9082b709743a6412995b628a2076c25d15b90336027815b10ea033443785ed149603b40ad80cd10de21a40948ae310c504a6076815b0046009401380a9019a21bc07a86eb10da0ea443340ed82b621d402780cd0bda21bc525815b10ea17b40ad88690042013c0118029004a009c05380a901e603d443a80cd10de03b4441812906b621ac55187a50ea61fb40ad8021009e00a401380cd10de21d443e887b135229c4433414989be148c27b412990d20c64094886905c61fac3a8877b0a520522171ca4b0bd629b443f4129874a04a2076c15b00420334437882b10e60b8c50b83610d3e0efc07642e382b6008c01280270152033443780f510d20b8c1d683c510da1bac43142e382b600840278029004a009c05380cd10d221bc43c882b10e621d4171877910c6144443682e70e5a17942f58881150221fa396c873105621e43bc88630a221cb44364511956a1442396c77910c621e443982e710ce0c3c3d287530fda21ec396877d13511de643c882b10e60e644368867156a2a3436a83870712051e12e8261028d0b8e0ad8021004600a40128027014e02a4066886910de21e4415887310ea03d409488630ef217ac43f8a6d0fda1d4c3d2831105c60b9c288886c8ef3056c0118025004e02a407a88690252218c3f482e30ef11fa60ad80210046009401380a7015203d4066886f10d204a44318879105621cc288886d05ce1de618887a50ea61fb40ad8021009e00a4013887910e621d443d872d0ef2219c3bec1f315491de6014887b10ea009c027802113511cb634e89a88633218c18c88668a232a3436a8387071204cc097801f04ce02921b9c72d14390c664158873059a0954569825303e6007c43f8a7f155a21ec18c86bd0d72) (ReplayFast.packedGroup 6 0x215c4c38b3d16212d0626984c3113206d42ba4b3f8c76185c3324b3d8aca06f44f98ad50c861c8a584c36708852b3e56a80a5058610fa526c6b50a9e293439049b985aa188c2f38669161a29c426b853f10a6265456a8b090782068421f470f919a1c3c4578901154e176449d85d7127a17444208935125e1b8c56789b90a2a144c49b86b91677119c27f4acf8e1e22bc4808aa70bb224ec2eb893d0b02233431185d1108212a42528acf0b4a07ac33e8b3b0c8208943ed89369677198c2e382c5044926e62c086230a76126c26986390cc60b144dc8019044a171c33e86870b4e09cc30449b98c4626e43ac845b0b4e007c33f82630c111c3e480870f154d2ce636e849a95eb01e40ac8ab507191eae07e85028e1f240435586008c8f07cc2c085a88c0317444668841126a24bc49c893710de019c323893d0ba6297c49d84d303e6188c52886690cc61cbc57a82b30c9618044a087ab0e1d16ce38587090a8a16cc33d84dd126e2cde0818502959f12a425785a88fcf0d341a580ff159d1bae35286a70d56292c4c1895b10c222144c689150bc22cc459584670206191c1ae87e70a0e018c11186ea966b08641a54b0b9322175c585836711792bfe3628afe9667199c33484af0bfa126a585c53f1616214c45e85ed05b62a7a598c1ad037614fa597c03701e12cb60c680a496571ae42338b270a762ca628a851309fd2c4e10e87db10fd292e3538a4a9483019c09146478d72119c3a28b2708fa290424d856109aa191c5898506964f12a42528474942b1ae423385810b8a141c3198a14964b0fe41fb80a496231ccc35a854f0aea129426a89b516212c8e025804d0b992c86348871c94eb1ad453a4b1f916628344434b1d8896113423a4a01940222d258dc72f108224d4498893709a61ad42a787210aea1c7415a87e8947b0b6451e4b19881610340524b1789aa15d258ac10302452c4e08080a496232b543904b0f8aea130c2a78553109e0292392c061017d1c8e39286870e45270e24889c2961b131425f86668b5f16bc34085a89617123424a853a9613029432186610cca179c25284da8a87179c2d2453f8a86123c29f477980be1de2583c4a50cd12c1657f830c9607160456e4b01907a029257fc7a302521ba257ac93507220e6c46689170c460a2c12e82650c951c3e31986c5108224d449b886f00ce0954127847f06be0acc2298901014a1fa4172810114320474069870e8f5717ac2d386830cfa134c4208935012e019416e8af50cd2198c12a824f0e5e18cc10489410d8a1a9c49b886f0fd20d7c48082e514321ba4409881f0f56207419c870715ef03cc2a2850294331484279856f061a15143d18a190e0d2bd616e8391074a2244466807303e6188c1494af38c0a09b2578c69d03f2169a576c1e304c20a22575c67d0d02086c32085c695d30b74032825295cf0d141294ae58d8a1c2a571c073035605ba39ec80f0e7a002a56fc06704a51d6e405875a95bb1acc31f85c495b71acc2c4869a958b1a1c33e86250df12a2e1ad8a8a9573141428384e30ab92abe1d089408fa31f442444aad85ea0ebc1934aa985ce0e4c1864a85869e0d341588a8494c30e6c5304aa58d0e0d2a54fc067035a04945698a9181ca037c00f4a8180ce11ea2bfc57d0afe271a520c4670e8a17142c3849a94631a8454049e9873627a24e4c6dd0dbe126a4d6c2d3058602923c8c4a30cd11d4e2bd85b88e9f0f5c22046f1819204fa09ec18b027d01f603e813c865f1d4c3c8407d8d9e1a4403e8a410d8101f6367807d118a25ac4ad898315ce1a3c33f85d10bb2266c3158a30827b1b3c4c6407d8d9e256c4c18ae70e9e25ac43086d50da61b4434986910d0e19fc4ca8885131a27242648067065e0d941e586ef0de20f2457481a70fd206e409e89ad064a0384074810d003e01f42828213096a11c412849ad8d2619fc1978691135a0c7407e80d0951f08741a54a8183ee0d841904a7f83fa0c9a537c5db0b4d29b6082834e94c71aac48a47cf8f9e122250ec1030a09061e0678186934f040c1a6474f943a1b3c4ad86d113061d3c4d38ae7132a221426481af0e6a15da525c6a9133d291e347867f0bd6169a51dc10306be0d3250ec6cf12d51e8603d816e8e9f1b3c47e88a50daa1b3c495839901b60b9c4c6830d0f421d3c3df895b13062b9c36886930d221a1c51d8a47132a22144b589c9143a2ba43608941032a10841eb83d9122a040c1a68a9306be267c2eb88c4948f1b3c348898d1483221450b896a94771b3c51bc735132928c622b85a489670f140d68007096605ba514c10f049528764e481bb15d1285e35486ab133e2454504c1031525280e10a834a87d301ec149420b84160fa419a49f7855607441384187830e04fa4e8c69d0d1e160c4e486f89373188c3ac85a89353116c2d547ed876e099414847eb83f209442d385ab095600c422f47e9834e280a3f3c103069e047c091802d08451f76081834e8fb7160435c84670bba172a3ebc6b1041a0cd2194c09705a61064220431f863e1a1419447cd8d761af44c4478b8b3219c437342338baa08341194117822e1bec2548ae68efb032428c813a8ef706dc16c836708810e9e1d382f506411de60fc82508ed7061405c80a48eb307fc0f5801e86e70efc1b94755877e1bf20a3c14711291d462a8837b8202)) (q (ReplayFast.packedGroup 6 0xf4636d89b507a212bc5a3410f8e5e2be449b4033830e04a42d48159108224bc37184930a7e21bc1af80330fd206e410c87e706a2108c08781f1049500ce0c381290b520564420892f0dc6124c4e1830706be14ec3f382fb05fa108c1e881f100b6092c10c834304e2046c01982888a7714ec0c345a98d7a24da29dc35f00c2064e0918103126d05662d48129112214840ac891705ce1b2c582415987ae04a444883a50dc614fc0c38521080a250436286a70dd2204c40f881d0e1218cc0ac8193115d056635386c10bb20564311893a83271a9c3608601126104a60c3853b02520b540c9483d820614022d9c91f1601064e0c9873b1361064e1eb83c1036a14840c982e70d960e6c53088131036207c3e387b50f520ddc4f4812701a6059403985b310f220ac59245b386ba049408f8047020625bc592419387de21b41f7891f107a2c943718307145a246a094c1870a7624d44978a0d0b66158448b839b0d960b9c09488410a6a148452f82d7058a22bc53080a51026206c40f87c7103a1ea418581df10de24ec07f81930c0f1a9c36085d10bae24c449b8a15127916ce09485a9854e0b5c1eb8841126a061c2908b19014a25042018191031a1b14353891714c20b9c409881f126224dc4378803103a1af428086c10b6616a22b1c0670249064e4a086b70e5e064a2b0c2fb076a058a12fc2fb02c71b74132838682532d4429d8935125e28340c385210c2e04a41c883b502c6245c1738a6110361f1c3d4830b03ae0a34302860702b2250435b872f0e3d056635386c10ba224c42698662825324d44978a0d0c2e21042908af502b2245c09487a2832726d431d871e82b324d44978a0d0c2e210457a891707360b9c18581d710de0a4c14581af00e6056412f8605014a03fc0c985630ac219925a8c53b030e0f5c49a892f141a2104290861709da25045a886c507220ed40b186e9122e204c40d82e7103e1f1c3da87a906ea0c2c12b81d705192d464208935125e148457a891705ce1b2c1cd8a611026206c40f87c70f6a1ea41ba830b04ae075c14544ed8e5e13b458c4b4d90ca077c43f453b9272214c16a818712720f04371853b167f261443e8963020610741ae84390246018c5924b0b84c2007a2d4c46712790ca631185ae830f0ca40c388d28b230eac5aa8b4c89db136459f4187830e0ca443a4187865224143718b5316622d5c19485210d560b944af89451616246c365839b14c2141c409881b0a6a14bc1e08a0d103e1f1c40187a90d8227a418585d101a613b40eb867b0af216444b2861b0b52117c03c803102ca061c08e4b0b92c20b943718b310a422c2c44a8b050d861b145a8896a96170ea44a2884712be2d6416182d3151a2c2a5acc95f128a2834423861715eb283413286dd051e0ed457a4b578652258a5aac6db07ea0eac165873109be04bc1c283890d1a0c04579871e8ebb1d740484b53865224c23aec75d101e1dfa387c62303e616ba194c3290e1d2d4639983f515f12c161d280db16092d2608085510a012d0626184bf0ae9141e530881b0f8e1ea40a380db13d11406280868b0a0d24662908a61123224ac1d28b2b8d8a1ba2587c6b908ce141a249c48b09261502516cb3109aa018c05f8b0f00e601c42898575086228b409280c701e12c2e0528763825e0e14130827515220592375c7fb0ec517ee393864901490ca619486eb10f90e2e31f85fb15b90e161c586930709298e3538a628dd70ca446d83290dd6011c0318b490dc62cc429f82d5078210fc3988b408dd70ca446d832910a61b8c4c28b2b0dc62cc416a853f078226e45a4843f0e621bac5854b498dc614ec56a8b418dd626145a08b2b8bc22caa5a0c6e316172c2c3604b3385ca1f5a094c12914c103b6076828e96231464538816500f22ad2538c5170a320e2229dc48b092614ea4fcc6ab121526e626b89f88b7701cc0b243298dc61cec26985bb13722d045388b3305aa1cec29086e3060e0dac1948b49036a2d44588888510d61b141728b0496a30e441d2839b087620b4546888e96930b5439d8441088615d40c883c10752144c20c8541056a2d0e3148664865302540de83290752110a599c2d509a61cec3718b310dd615d42898a55163b2c745994b0f817e12c4039854094e31b8c39d8b4105aa134c2f686690c2e29c40238067161e036c4398a0d10c52c3e269873b0cd2182c3338521163a2ccc28b85190a2615d44f982b5055e2c3c376881b10d61f1c17287a906192c3e1c883a507360e2c48c4a718dc61cec26982d5168217b43338a71161e003400981f11666093c28982b313e615d2587c4d30bda19a42578b0e9623036c431446188961182587cb1d08c211fa4dcc5bb09a61cec37188e311a220d446b86a711b2219c59885750a26154426f8a55166516ee39d85bb11a220d446b8b3d162223622ddc70509a61cec37182d513722d045a486ab16962c3c2dd8b43167a174c2ba854f13112d3e1d48b4d87ea10fa48cc919141a223a5a5c5e10c7e199a5a4c73b0dc62d04481883b167a2c444854b47896207325a0c48b09262d045a2c1410a8116ee2698b43167a16ec2ba854f12992c3e049809d10562cc458745bb85aa134c59f8a0d05ca2cf458885751136144c1d280db1666126c18685ed0bc218a43cf88bb1312199440f820d0af618cc2dd4b4392aa) (ReplayFast.packedGroup 6 0x5844f481270f3e05a440f80df0f6a05ec1ba8257051516a6311898f0a7f1764360448987820d9c221873b06ce25444b185ed153d061e06e83d70782025c04a807315c610640b580d301be049c09f851d02c21ccc2b84161921a248c17286cb073627a41bb879f0253207c3da40dd87822a340398ae3025205ac06f89b701ba05ec39d816082f724344a888bd154e1d642ec898e81bb0d9c3928657088500ce06e803302f6061c448886f0a5216a449a88410326141c48b8939126e0bec3f48103054a0d4a0c3c18710dd064e05c8a86830f03740bd80b90066210449a8489033e245c05282fb076a0c6420082a50d0e0d2c088835282f700cc0bd8891032621ba0bdc53f122e061c019893910de0e6c0bd46078e5e28d229fc9351082037400483b5125e061c29f816b0a7704bc3cd450f8b0a07520c3c9390a1e03740198009030e0a9c0048415032215c432e856e830f210449a81871631143e06e8033108224d4201879a81bb037443744ed80e604a40b7816b006e04cc07740dd8c0e245c06e8489883a122206ec607122e0374244c8910a52141a06ec607122e24e41cd803301ba05ee0bd848914c2206c49b87c702061ea44f480d3023e0d7c457853b12821cbc526448987361b2c1738933125a148c29384f309d227a43cf87a3103e203440188190cf61b0437385f50b1e071624487cb101e1fdc308417b8d4a1a9c3548941126e24f4081854f14b2140434c869114260d4a06ec607122e0e6c36582e70066210449a8933125a20fc00483d709da2984409881b103e1f1c3da881d0f520ddc1ba89e90616049c0e280d301ba035c00581670e9601cc3dd8b190fc625043538ae50a1e05ec2a34187812e025420a877312621c540c344ed87ae181c48b89390d9600cc4208935125e00242768b1912821a9c279893113d228fc3cf875f8a8a1dd2276c097012a136420a84ed0e5e27842a5871b1686126a303c75f00660bec4208935083a22441d285290b5224e449b81b90fd2040c2008a8506a60d7c15988af0a76250436d86068ebf00cc4208935125e00243af889103270e942948009126224e449b8a3f0a9e250429d88af06be019c0c9475f876a03b42008403014a01cc3af816b0c52185c3ea403390de2404019889105ca14a458286c30d8a24e458d8940806700cc43742498a9e134c2b64033920200cc12487928ec7207c4fe4249883a092229fc3b500f609d403c853e849324d44208249125e0ed43b1879b85ae0b14052424984921e4e48b841d12721aac0048931126e28fc2a2854f12820fac5728827103a1f1c40f87a9102627a42798a608ee715dc26a8930849310744208935125e0024076c24901d903e6130838681db0ed407c875f01da01ec03c82790a7d03b61da80ed02d51d7e1da807315c60a3c06f80e5161514fe55a8385070e04d459c4249876a18a430b849b026a09241c240f9876a0a4c03980f888231b741c340f9876a0a4c14583e900f209741308265156a029400f849b025e037c07c84e701a10f5603189b8806700cc153800908220f542078183032224e439785708827098c0ea4411854e210449a892f08220b5c0524411876a060c0c4816b00f609d403c8ab513920e320b0c4d90aed00ce019893902c21cbc1eac413013e10420b0c41d1272240401986ab108224d449780090d821744498893707aa28fc0b08191115e105c2eb85d9056224f43ed893a87ab1c543e4818789aa15ba0b0c06709a628fc4dc847d032213f40528a4314f22a42094c3b502d60df41444033801200ca087c79b0ff61e02019c939083a15dc269893080131b8c0c38033119a002429f88670e7614840c38033119a002408786e3060e2cc41ae843d07aa236417d88cd06ba0cac35e810314b5043e1f7850711950026004873b11b500264338521028200243718b3106ba110421e8161106a235c3718b3106ba137c07f811e8013235c41a88d510660f5c1fd83ef164a238c46580a70d8a1a9c173839b14c2204c40f87b5103a02141bb870915ca17e414f817b0a1e02443af88110ee61e4c095800904b100ce0c38129021e00ca249c6bd020e0d32087c2d5021d108e28b85130e41056625784b1051d043e08785210926108c362810f02b21b8c29083a905f629c42a084af09620a4c0eb8863074a036c37489ed0625108e08785210846124e283886c8847043c0ac86e3092614fc1d482fb14e2150425784b1051e09741e889f3087e1ccc44243d18092012c43086b706a505661f783fb07ae1b8c24989c30a7e148448c8813103e20740ac86a715ca151421181bd0e760f42211c3f907ee0fbc28385b287a313642ba410f8dc614fc598835d021e1cec22041598a0e24aa087c3070dc62cc41ae8159092614fc29083ef164a28b40874159802a0124006804701e2046a087c507123500ce43780330a42061c0948891074a056437184930a7e0f44457853b1282108c08746078a9e1c9a087c841125e0b14397810f0fd202944da8553094a15d2211c2d700650f460198187025216a40ac8841125e1b8c249853f05820b3c1af87e90fce108c02d8192806721bc01988af0a42061c0948891074a14ec4a0812902b224bc3718493138614fc183872f021e26d41e884a5095e180632186648a771b1435386e9102624dc40f8103103a181c36085d91275)))) (q (q (q (ReplayFast.packedGroup 6 0x4c00e801b0fed255e1e18956945b0fe426f454388ae150a512c4570bba169250bc3cb0df9255e221843d07f226b249ac93512ad284655483df14212856527841e928b004c4a24a13899e19a2508ca4f084128363b387a487cf0f941f3874892b318ac30c88f191e225624fec909003a004c00d880c93eb0ac411349f183fa2ada4e8c2810f212726358820d0baa15ec2de49b9878626d631380069363235c3128951802625424adc01b1001256600e801b002620224abc01d0036004c4054955941e1c22388c5010a0a1c4434a85c48f2b1404281804d09c6139400e844e801717e4005879504b1254600d801d0fe9253623385c512931a5427f4947803a006c4074945803a006c401492d925a2222497c5ab0b4e12ac22f492d872a232a48fc6af0669246635986450b89240e4c785d9117923ae1da807305110466127811904991cfe4c781db129e25c4428873e91a3082419c80f304870474121811e91670ed44fd468787de0ea41ae889308720b0c4d680ff0d0d224e166836708711a1e17d8349069a1a1c35d838704c2089a208c261082200720b1c30302c6006a39ec2e50e7a0c34439c9bb0f59210e36f851e9083140428186b9086120fe2b785510f3520d61818301092920b603184d7017d0ba617482eb0e85207e3538a4b04421fea307c6df0c1e0e2240ec12f08060e123e7c3a905860b4c54680a5025e0e123c2c30107191cf617283368b93172434485cc8c1f04e424a41e18e7a1d0c3c287cf0c1e078240bc28f0512185c311801d002608122c8c3b50b2103b639880ec86330ed418c40a18136028200fc853003d204642e8810901f20ac407480d90762032405c8411015202641b8808900f213c403480590b62012401c82d1005200642b88008ff721843fd47f790621fda3fac8350fe91fb642387ec829313040a4449b9096126a3ddc8490f751136026844c8abf012c2af446d898211b2234c4c108d110c626084308fc3212c3f0449b9086126a00ec01d0935004e009849a8037006c24d401f92a2007a408c959003d203e439801e901b240c00f480b925e007a404c8eb003d201e4a6801e900b255c00f48039126007a400c955003d1fee4ad801e8fef22cc00f47f591a2007a3f6c945003d1f864a4801e8f77251c00f4495892a007a226c44d003d113e227801e891b123400f444b8896007a228c451003d1e3e3dd878e8eef1eec3bb40918fc20242005c7e100151e0e3f087828f13202c3c4476d90161db23f2c81114211d9640687648ec3205c3b040af8fca02ba3b3c8010fe919ee404867a8ecb201c33d4761900a19ea057c767015d02463b280908e931d84048400b8e92002a3f5c5dd1429164624a8b1081db03b42c847e786be1f9a3f1cb0d16391f5600987ea86330bec18c47cb8e762cf22bfc4490afd045e22581168f8f1a9c50b40a181422bea3dcca9b14f51ed622889d081eb1ae407a44b38a7212ca3d4c6a9137903b616a80ec8f4717b4574479391722c7a323c5df0c8d061e0dd81868efb18743f6474d8e521d320a4c44d0291056e17d815a80470bb401146378bd22b1a2a3c067144908460228210898f12f431b40538976151a020c04100a512de25b84c681ef010c07b47758d4227c23b5c5e315d50b8e26282e28c97130c3b5428385ee0a0a22fc44b08bd01ae023806a80d3011c03444db897e136a085c0490215042602481088abf0aac4fa4229809608a2113c04b044d089602582248457012c115455d898615722adc4c30abd141e261855a88db11342364469889a11a2235c4c50c9510c6226846a82af0abc57940dd82ae1df2066c4c3019900ce019800901ba10c4283477389aa02923afc3fb0e621102283c1470a52141c48d818712451d6639986eb8a9e15c2218c03307521bac21883ef153210fa3a5c6b908ce1712375c033075210c41ae83ef087110c606e8033001210c43758905030e2432378c46715011bae362865d85ca16740a346578dd602422cec529160910c6019800901da25ac4ca81878e7628d2076c731169d037606e8879086200cc004818701da0f0439d843f07f22c9403989e102d605bc28e86f081db10c407680328863037443c80dd10d61d2c06e803307820c1c218836b0ebd10c60c3874b01ba00cc1e0800908621d6215bc21b056d10c61e0830708622b541ff83fd00e605ac0b780c9027e03bc24c801103e21972218c3d705ca1aac1e08773086215c4442886d0a8a1b1432b870b0b3a27a23b9c3c10ebf1cec22141878e96037401983c100120c1c0c387598e7610fa3a5c0dd10f91976138828889db015c1254187878213b4546416184ae182c14540dd8012037425f84c30ade25ca06ec033078203741ae84430e7600cc06e80ed87822cfa06ec0330782037421f873b00660f0406e843f0e62002401983c101ba10fc21c836701da061c486899512460b9436283eb0cae05822d4c263051512262ec8aa6830f1cc453185a9117903b606e800912a203b206ec0330782002406e818715aa122453183d70e7628d432e82e70d96195c36589e90f3e15c43af896a8cbb1cec51a891a891300240198489030e2b5406e83d7078224344ca892305ca1b141cd865713d205843d1860b101a206437346578736034c27981690c232984093881b06ee05ee3e387b882c3248c1cd890d05ca) (ReplayFast.packedGroup 6 0x190c38f4bdf878e0c7a5eec4c509861c725edc5fd08d5122e24584bf09822f3423a4bd980ce09525ebc06504a92f5634e861f022e1bec34785ac97a7161c31c85ce97a30bf4110834e979f047c0168122979b00c42304bcb85fa1132544c00f00320812067c4990c0a0e34067813a94db0e941cf893e928b0bfc53648998b0207e40f3844d0b95167e17a859e8e0f22644a2434995120d22339c6730e0d285e34f8a168b9b1ae42f284670b992e8636a86df12fd2e5615682b103a92bd636c86b515e92c8626084c3098a1ad45908508841f1a840f6820e94cb0be41b18a64860b007400d801309360c1453c460d8d8e1834373435186ce0b641638b25014a03fc1a846bf8d662f2a292c525172900861b383c3059a0082288c6bb0d7d12763678ba10d66144426f83fd09392f2e32483fd0e3d29d653a87a9124d29d648d8bcb115a1764491892110da119c55386c111fe1a9c0818a7512552f2e436891b00ce1794491892108ce28e255dc35f15752f261af80ff02452f1e092818102412f161af821d04a60494090818105b92f0e3c487489783087435d835f06952efe35286ab0d4e248447f892b043a0d7c081854f177b0d3c34c8a5897771ca4359851093b71cd44ed4bb981aa0c325dbc5db176b16045d9c69d0b492ce62ed8b38834306c40d04bb18c72161c3a54baf85a20fa2258c7db124106860d080a4810305a40b284b101012eb62c087db167a1d2a323c62303e6191c1498bab806a12b422f4ba98d3a2dd224ecb4b174212725d3c1ad16112c0e2ed8b02974b040c53a4ba38a9e1cbc38e4ba18c7e1acc38e81910e3d2e7e3548b9d8bae1b02098c1310a3d2e6e172830a97330b443304b9787220c8254ac2f705f228ca388c4670e210e2e31f838b15ba17342c482b10449283e3848a0f067508be17287c514161d5c117841e92ab1abc2e585c5041218cc4aa8a94972b1b24374422f866a08bc1854b93805a00dc12845ff83e201e414982890bfe09c25c8c103143a140434c871506992e3e34a868914392e3609683e313cd2e2e17e86bb04420d4a5c4c7010d1e169a5c3c47302392e162548460970714042828ab90d3206442494ab783de2ada5bdcb7b0b492e06079850096ff161c34d4b7d8cd2197c154846a96f700ec22f49ef85ca27ba5bcc2d908852dde3b1879e96eb187c37d81170d1e16925b9c5810b952dc6079854510812dbe03e8a9e94af17a452b4b6d87420e5c4734b6b8d0613fa5b4cb67102203e618080f896cf0c0c09983888e831abc06d8b6685bb0b743a04b67873e0f8c39e4b6585ca0f8c19b4b6383de0bd41d7832095a30bec5684b5f830204225aec4d308fd1d4634c868d0ea12d6e3b387b08ee715c42bb85530ee52d6633a87088d7f0d74592834b069a088c35f4b5385e60d641a74b4785fa0bfc2254b4385ae13445a149d593aa1bb259fc2d50776110a59ec2b304491f460fe83288eef16143ba412b86ea0ddc2fb812b0eee1f42591c8db07822272540c2010fe9286645080eb167d278608284e5152520fe1e380e3064d17ee43685fb15022d74434887510fa134c41f873b0aed20fe43a85d10bae22042ec887f10fa134c1cd82e710f220ac365886f13c2219c3118b23110a0f7c43d8a3f107e15143318ae50c66208450c88150dd12c8e5ad8b3c93c3174435389e115372d7c4ca49e18d4a17445a98b51168e2a6c3118b590b0218fc56e8b230cbe130426989e112c12d8634185a496bf1a943538a4b14c621844c1896b131a160426987db08ce08842e2847d0e8a11d431c80310896115c00d4a9b8ba21a945a38b5115362d6637589889537160431f8b5915ba2c8c55e86210c2613044f089611536152c00d801308992d5e3538b56968f1aac4fc8911168e24125aec5fb0bae17642e8887f110216043ba886696b71cbc43e4b598d66160431f85c70cbe198426c82a505c12d5e4ca8a3512d52d564b1846713092d4e3978b51930a258c4c88b4788ce2c0a59fc8a101c6201259ec63f0cbd2ce62c0877493f70b4c4fd4b1f8a8a2b92522c63d0cc90f761ee8b1f08411fe652287f9098d2cc6365839d140d2c7e0b8837684170bb41054b1d8c761b5c38e43e585aa00ca15dc2bb07ca107a55ec6bb0b1208842e345fb90f220ac360887d10f61a9435386ab0d5221d4442886b11022af42a784ff0ade140434884d5020e2c642fd4b1b872e0e6c4744b1187d61c22586c98f0e5e266a585c3bd07762222582c89d01c603ac00f4b018b0217742d34afb92ea254c42a8a1e95032a044324af589c61a6a3aac69f0ea92bce0fe88a695032a044414a2d86aa110c516843c95d716142d649e18a9e278458c872295d301e401e4ac78d42266255ac07b096925fe4bf801d0026006c4084a8195022ad42ec85d7158e21fc43a88810d1e19fc4a3862514492ad61848ab4928f1b4c36888790026251a55acab511092b1e2ec8a9f10fd2ad643e86eb10f52a7e34e861f0df1256e30f895a9363189c4d8495b92ee189400e801312b52a663138a989537134c2b94a998c3e2372548c6ab11c92a1e0ef8aa2928f21e436886d3128d2a0639a887c94f7038c075880e946f1ca451b4a79889e114434d4a5b8e6a25c21edc2bb07b6107a0bac17502ee1c2a224c4bd09761c1a223c44708921d8a526c8b9149928461c98a10949b)) (q (ReplayFast.packedGroup 6 0xb3401944c58ba20c22261c6a114fd0ba6174831289830bb419a44bf80f203940b7448b83a20892051ca1b15c9026643c88d712e6131425f86550cbe1cec331884b0982028c04c84c30916257c4b78a7d08ea0174576850101fa112c170875b0b0a2da45b585a696d31d6c60a4b218bae2a9a53bc0fb069d278e17983590645269e35e89a68fc314dc1dc80068eb707fc0f587e0808301043ad874893071a840fe8aac92f725242e748d792e6295435388d70e5e260a4bbc20d066524260f88c2a8f0b0bb461b46558f0a195452a88d78982130c26286a50d4e1aa4355898312f624244b7872313c62c8434783450b9d1e163c288d712ee08b426080a30986131453b89830f5225ec56e8b690d661a3c34a85890e4e08941a2850912dd29de3c288d715de25da46bc62311ad22e60ef8234903b0e8409647859172235c53b862312ee20743c24a7791ae22e41688a77172a131425f8a550ccd2e5646b86230caa122a53bc6a90d5629da576c06714f929de4bd821d1211247e17283e3123d278e35b8bdc903b178c5b447b38b42278c096448b8916257a3c2c7a912f5162e29c8531003914ee10487b286ff300c60580a481030a1400b8011014a04bc040433b91ee17644544285876a005c130828506760dfc40e853a86ff0cec1da801704c20a141bf87cf0b150dfe19d83b5002e0984142878514ee064c1bf81e315da0a440978c4886ff005c3c283b5050a0984620833b06fe29dc0c982b907ae22bc455879b0c5204bc148816503d2034c45483a1083e293e52789ca94ef09842c5478586760ed400b8261050a0e14097853b8f36162a1bfc261076a005c3c2837f0a760e123c2c33b076a0984142858b8c520a3a1bfc33b076a0984142837f0c520a421bfc01703260ae41eb822d067631041da801114ee09841428c3b03d22e541bf816b0a6a162a114c2a504510cee1da8017002229dc1308285003a1e14097833b0f360a3a19dc017002229dc30b801c86670cec33783328f171e944e089cf10321e2a625c8210e113126257816a95ef274c50d8b6515ee1c2a620c017002229dc6208c3d183931061da8017002229dc130828518760a4414781e31892230c3cd881d188131261308285076a0a440f486d51729311e1988aa0988b2a9c4874c4394c61b02620c9990912244a577c5d9061110461d08900850b005c0088a77076a01ec142841095db005c57682cf15dd30fe29f8996987707ac3178290972b0c0413083b5070e0e340c48285002e004453b879b187e205a317c61b0c5d162e4c788bd11ea243449c83a118750a161308017002229dc1da830100f601cc00e8a8d0f92162c3c286dd03120c6420b8b95056a0a143044c3f84c2005c0088a77076a0c040f18aed11d601ec00e858b0f0a2e540c480a4987b18c430e801c902f0a3c31488168c5f18bc00e4c3b883e293c4f74c398df612bc37e4c3787d6247a174c0d905d130d61e6862d0da61c0253bc3b5026a1b7c41a8a76959f0f040b58073159d30ce1f8838498631a4c5f14c2f826a05aa616c615000d30ae03c82929853110c21e82df15a9309e2e886608f0b1b743c24c258c26169a611c6df184304d41c44b2d808e110c21e82a7016e2cb23d5c4e50f552f9e4cd83e3121d1d0e601834b03aa0ab420a46e194f2125c24a86e083bb039c5f341d983ba07643a14c1f86ba0d323aec75d033516f62ea85bc96cb1abc5b245bd8af61ac41068a87141a16f260ec6290c2e25fa5e2c2650c2e18e43044843826a210a5b0c69516c1191e16886468273005409c45c9809601342e44b69898213142e44b418bc62f123b9cb410ee5033e36e80ce87171acc1c547118d661c422ffc0110bfd1276394849c950b0ed45b44411860210423eacbfb15091de63bc87d49133177c44c4baf8c522eba5c4c69d17112eb62ee8bac8b53186c2d441398dbe04e2276c2cf09d9122e2458a7c97df17ac5f74be38e622f8a5fbc6b717ed2e8e35a8ba2943b1af450e4a6f8b0229ba52bc69d14ad20fe17c883e944b160451245438c42150a4fdc3c113f5207e40f8a628143025405049458d7a25125d8c5e117612ede30f8bb694f7039c53d49b98e6e26e248cc5871231254646b895097431b745d04a9585ea2a520a4c04d029111b6026846c8863013421845a983d616a260dc2ad056a182260cc3b502de05a403c81330ff509ee4c1801304f5305e0e8822696eb0efc5ba4be584ba0e1a307c0e903ea0c922aec265071912d630e86fa84f7260c00e801b0ff501c6038800f007600bc13b827304f60e2405f84b502a204ea28dc1910a36157209cc1390606006400784990c1e2f941c64c158d1219f42d34c13843a1aec5b944ed83e213b23bcc5eb0ef130462f585a496e7177c5b94c0f8c321bea234c04d08d1303659284930149302e17d821908020d2a604c3c50a72001a603c69909fd30161da813302d9300e1a7818d069530064418869074221ba5edc66917b6199a5f4c49117d12ffe44d83c111b101be03781648a0f1c7c38e81910a0d2ff60f281f5089d2fee024804b069d2fe617c80e306492fde10c840b06952fd6126802f04a5015e167805717e707c412a4a0385fa280a5f8c21d069d2fbe02f8bed83f209525f5c1e503ea1fea196c2f706592fa624c853c97cf0ec41914be5855a09b25f1c3fd17c3) (ReplayFast.packedGroup 6 0x24122acc6d70db20072266c467175a13343a2862e899b153c23385dd0e8a13fc48c8b6108ae27f2249c04f08e6153c0818a590d2230ea05ec411020602f2239c04f0d5219bc4c583a108e6261c2ec81df06161e2c397860b186e2582239c66b0cde167444d81af009e124c0eb88d912c227e423984cd0a5e14d462744cd835e181a239c5dd0c8a246430d8abd0b5e116c239844d01f6037c52144938cd619bc1d089f9009e1a9418589c110321ba429084cd12c216042ee8492899b18fc02744938b92171c111872f0ee50c6611a8051009e1aac35286cf0e560c642a7871d0c8a1924249804902061fa4375852d0a6627f2249c54f0e56296428084e3009a1fa4375853300261e5218cc2350dc6013c6158960817b1dc41d080bc846b261402886ab121a013c4b18b55171e2b72083c10308ce28244f085dd0fb62c3c48c84e30096088c1108559089e02942668012817b2c6c5368a7f10ba1014542831901ca01540d5811c80d71ca458140598c3e02f2028c87b10fa19b4028887f0bb208b45a680590fde166c229887508ce257a02cc6ab10d621bc027866f14160c2c0a98c5f10da10145dd405190fa1aac435887b00a221d408381050092119c2ee87db18a6088c110847d014a0164407405190f6013c43e854f161e21d2027c04f0d4e22144c68a63020621843528c890fd2088c4b587c708ce1a5434c85cf056a0d4a027ca630d4e2214028835d131a040c4308123009e231464380611631013e353888514c601441ae898d0206047c0698123009e21843378c89092601ac4cd85d903be0c3c3d2832f046a08244b58a8318cd01ae53186a7110a2634028810306ba2f3c6448493045a048c4308c8100d602dc353888514c60d7420d886111c613c401989a089270d741fc8751092513c639c895680a31a9c4c6888514c61a942788051118913c6081886106be08742f18b93191501463538a9b133619ac33785d903be2d5c53e89a100a20c2c4e0881909e21ba25abc6a7191222144c68a6302061cd4353898d14c625ac5ab85e113c22ec407a85330a5a004c40f4c8d87aa0c6254dc6a70bb62a6a5b9c35f043a2e4c5b94c8b928a0d3c17e87fa96e72dcc5e5834e99131a9c4ca4c8786be08741a44c858d222962560c0ff15810d4610e8350955f01cc5574c838ab20292640c5810bba1f6c3a580630566029263fc6db16cd31f60db81a501492b460818ad098f7018c0924b998bc62e6226dc6d90aaa1c7205ec5810bb62edc3a5865f0cc22afc05e84da95d303945744ab38d3a07cc5594c798036203a63bc11f024a040403080a498eb06ac05248438026006c00e88008b2316444214c73876e1bea38cc6930d220d3438c850298e308741af8bfb014a1a5c324814897bb040c2a785010862140c3488bdd18df134c0dc8574962f1fa458b43d585ae06ac1ea4c6d8cbe02f43304b039606187c5db846908de30a2635c2210b952fee5fd8aff0fcd119610a846480a319b4337805098d32fec57f834b069a088c07f80a498cb018c6324c6780c60292632c1ab02492e4e02d835f043a0d241a78bf51726064c08d4c6380b62f3c0908193006e092a630c2b90cc5317e566886e98b71b3c395871c8293173c0a485c69293179423389490b952c6e1838c5b16360e8448b4c5b98b624fa448c891073e0e4c4474c5d802a00344024771860e1a3c33f86910d9e1b6c3b8893f1636245a62dc393125128ce1c98a329123245c1cc889098b31aa44c44bf58d2e08742e58bf51795315e20282fb06a5315610c80a497970bfc5e54c538fb61354628c2230149313e009801b003a201a626c01b0026007400f4c498bb22592620c013040530f600d801d0026201261dc63f17451f6617d87d8986f26242698c2898571cbc35486a5131627e44c486cf0bc218fc2698abd0e8e1c74614854b0c4a006c0098806985318fc2f0865e95bb178456e4c0d803a1fb23b8c3a107261044494877105f61a6a605c049009a14125eecaff0e421c7c2ac864301492f56024804b069127364e68968978b0f5c210458b8c7e171a04cc0990b150dfe04c837e81030264040428581320a12596c099165928f604c8a3c96eb02645ba4ba9813230f2317c0990c5d205e04c8816959f02645674b95813230a21a8c09906a12e0e04c8bd4860b02641824b6b813230325b4c09917052d0604c8b40834302640d0449d81321272592c0991751144604c851085bb026416e4a2d813228b24abc09912ad004e04c80128037026400d41638132058a4d6c09913591e5604c87948f9f02643e7401d81320072343c0990d0d2c6604c8b24832702640c94aff81322c623e4c0990f912b5604c8ad48f9702643e540ed813203b23f3c0990fcd1e6e04c879a8fab02643ea4ab981322ae226fc09909bd045e04c81168f6b02643da47e981321fa24f9c09913e5279604c89e48633026418c4a8d81322a32052c099014926ce04c89b295db26741d0893c88231044489418d832206342814aaf82ca05bc28c813e82b301ec1448159006e05ba53fcac91199133602c8459099a11fa536ca6d11460e844484a7d955e268251dcaff061525ce2c386dd178925be29784e3108501a605a806892bf1784269847491af2a6431188e091270bec1a7487987b2107a425c6bd05f628ea3adc1ad1125142608485088cab))) (q (q (ReplayFast.packedGroup 6 0x7725ffc6d50772037c181813316ce0e34132825d17fe05940b4807b0a62006a5c0c615136119de18181330aba006a2dfc20d0bae16fc33b84631701314e106878496b30a5c14d8b590669293e1cf80db149e1082041ca1b13a6020a540c1ed1501020e2338b0f01e6020a543c1fb100117560f6820110090cc62ea8b330af61eb44dd8331150e13d42cd497b8d3a2cf2041c6b906660cdc104867501061c242a2863312f5146e5878a93019a1a6428d478b80ba1e2a59ec4670d7217742c08b3d14292ba607382f509262ba41934c078d1a301a249c0df092501161d180449857036c4e5404593ce2caa021c043008a0cca574c1ed15d108be1d0822e89270c0c07e849297ff060c20b4b3d8b9617140e58b3c94ff18b453f4b8b91c20e5c4654b53840207b43fb4ae98402203255cc3e307be23fa249c4e509250dfe1bf89948f17116c0ff8ae886ff314c1798ab906be2e2c023805b00c22ffc35d8c2b043a1f9c5a98c0306fe03ec05284730f152ffe6358ab906be2e2c0338c549717314c5c58c2b13092e2e6358b8a97970d7c639847b0f720d7c2a3846508b6012c2254b8b95720d7c6298c73130a0d7c0818bcb171629745ff4c7583ee17a419280e9125d31ce07080fb0241314e55c885318e623d449c8ab9130a31d4629889c98eb0e7c429835f130a258c06d810300ce048c0ca8a111246212c1eb819308421efc4dd83130d82075c2e8825498a71af462941498c66052244cc21d0d76177c44c8aba98e7261410e86bb06be040c5c58945190e2974631844c98e3037c4004c5386be2f2c06f8c5298d71af44c24c6785ba094a62dc5ed186d3166033835f0bd6119423e847b08b62a745a380fb024602ec3ea4c5588622e2c4c24c5386be040c5e58b8b14ba039422648938092012c04d809d17aa224c20a4c4b81f6037c0904c3b8026117a61bc4d708f92e2e0818b6895730bac4c886bb10a6258c4c289e108ce28240818ab90a0206440c28b8b089e017408e803914aa11ea615c35905e61aec08180b516d21c6460bc0e117ff03a422641d98f8a282c0ec4bb9900a0a1446f4a4b910e0f1c453451b8a360e221f3c12f14950bae5cf88bc83b30e7c1f381d905d62ee21f3c2bb05d210841f3842497971af40818b69016a04845e5843092930e544a44bd1973a22ea5e5c05d179502d635e81030242047c05a87d4977f2e7c4574bbd973e22a23f7c2fb0fdd2eee34c8bcb14392db65d089e496af078c12582c1162f0b3c0524b0383ca07d400f4ad781ca037c00f4ac983ca07d4403419f81d20c9208dc05b01ca2a6c08d819f01492a6e03081ab02352a160cf8c7493eb2f5462a83488c6b27d45a9457d8afa18d43b08c4a950714c46264a7f8daa31ca52cc2ab182d0af620f8421057a1d72525c19f02c9290e34e89f38c3e1c023f7c9f30fdd28ce0238c668b77005409985bb0149285630f85e70b4d27ce1a981d1070d252644888e68fdf0d4c1c382ab044d1e2e22882b502911dce07080e910151dc60fd801e8eb30f2446d475194ea24923a4c0e510110f9e15e83e685d3065c0cc874883b307641744743801a201a174c2e9061519ae254866a8e331aec5e8470d9592231a375c8a90742230a352cad7118d19be51988088cdb2db458d88fa8cd72edc30f845f007629ba324c6d50df5186e06f80e51021181e06f80e5100d172635d822308020d4a266c39f062511ce1ab821d05e616240f2874287a31624635404f809e1aa40a9c99114961a944408c590d562444081854f0a0201343978bdc80a3153c08185030d221404026872b18b62be415a8b1715fd013e35584cd08e6013c3528051043a054c2a783d102060d7c5de43d18d4a014410e847302a6013c2a7894910e9054e0288473009e1a9443d835f02a60fec3998c870ef62f5407f8c7082a7014449b887b07a20f5c239804f080a2efc0a9896080a311cc028804f10ca22ec081854f161e22d2239c6ab08e61332249c13301a111ce239821d130a1a9443e810306be124c64343d187a221ea2e3c77b09e3320c39044cd8d4a013c4fc8051115621ac482846700ce1794378891908fa128c4fe85550e19124e4a2834f05fa0d7c10e804f003e003457f84ed11b511ce02888bc82a70e4c10e835f00ce179455d825303ae0ae450a815287a3014445d821d06be013c3528c8717aa280c07d80ff100e31c427688d886332acc433405187a211cc028804f0632106c35589f910d6244c0dd80090eb10f462398051009e0c6439986a70d4a0fec1e8835d0926040c38c8af88927014402783fb0d4e0c64239873307a20d740dd843d0cd619bc4c5859d17fd0f4639983fb083608b443d88830a9e2be439186930db619241e889f3001217ea239c051009e0c6439986ab0d4a11cc4fc886b0a9e06ec62d85750ae21914252852d13f911ce0288319009e1b3c39983fb15f221ec1ae81bb17aa13c446c43198d56243443e8051009e1a941fd89850206307c34c8a0912c5016634e8058846b0f0c529407580ea05ba05ec013003a31e2028c04f0d56014411a80bd126e24042a78103161e24c205ec23500a2013c35586a70cd619bc352831908e6153c05e84cd0926244c48781df0616270431f872f1876206426d86d70dd227f429084cf0ad9133635286ab009e014418c823508e608b424988c9099a) (ReplayFast.packedGroup 6 0x5bc03c87f68fbb1af43ee4cc7848e19a2662c62d0f6a2aca61dc3c9187518661c886d50c3130ee31681fd1986294c3da85ad0da21b4c61d49cd8dc6273446986d10da6330c606c01b00263032661c5330c62001a660c52d017932fe299894698ab14dc1e68006943314b438346198df61bf461c86190a5a254241fc5370cd5015602a80be897712ec62a4743913623640fe89ff0eee20fc3a144c391421dd41e387770d2e28642614aad85ea228455688de82ef05dc3ae42bb9026206c50d87c505762b9265ec3751977071c10849b3870a09744d9816a98ab31544834cb9850a05bc0b480790266202262ec133196a05a2610c6df16cd2e865d08c2112fd13be4e584ef0dd12ab61428c5d14322ab40fd8805026632d46028169196f01ec03989e50dbe19da65ac52f0a6a19de33b86dd003532ce45082851432260a15dc2bb084205dc15e460791e625b44a5884d1962226c142860699631b140ec881b140d08de10c82370cce19a430a846a995f17b416e8bd7043209325ebc5ed05ba2f5c0524bf983ee2fe25a0c067168132b60338c750242040c2364cab8c820292654c1af01ce04924a6c6b912992fe639a8bf8994f17b4033825104aa0a94652c2dd0fd204040914ca380c20492650c12304321fa264fc7e90245327634e87350bd2187c3da85a48e93037c3a44c9b88361c1460b8988992b019c2f58bca982f0bcc35e8103016a28ac52e8c1694570bcc35e8103016a28744498a5d01d203842274a058b1a28ac5024c9381d2113a645c46d18eb17b451c4c2f886220f44b048039006161463a4bff913e23742bec1ef0af9281e1d18a0697f3187c3da8a56934b0b744d2824c8e5b29ac382841b10f61af444988750bda2fe435e82f31806251416e872d04992fe62f686bd0dc60bcc38282150432219c5618b6300be019437080a50aa204125efc5230dd12e26064838e96a707dc5a94b03869a040c45d8a03100d2a3e35d8a8e95b300b401c8b5c955721b41d7886694d71c1420d857e847f07b411f409982be14c404c8ba904c60a423bec8a317f20c7c196877d1145293e1d781fd0641283e14b829b141d290e26186970ee927fe14289830eea03ac071845092ab188c334410589ca0414281478b8c662aaa3bec0eb10211db61428a7a8eb30abc0e64741910e229c14280e301d61fda396c1e503ea203a33dc98310cd19ae36a8ad8808b14a402245f3953e19ac5db45b78daa0a144298c4d0cee1df403c84968b2b14c4617457f807a21f22bec0e717bd14ee2ca86c08a1703a4100831e86ff038407487fa807b00f44ca40c18d8a14ea01ec03d12720dfc48680c10be5078634b832482930f8c4e98a1b123e1c24104814881af1b1417283a107c615f4285879f10262e6c4e5881d165600ac06b85230a4e07842bf81c30cf61d5c48f450b85ca0f8c4e98a1b0ec6247c2db87088183264c1f18963130a019c3a088f506ca0304285889d0a5201145958195103604943e280e101d21684553801f05721744569450b8d8a0f8c0738125024206540798421154e1ef428589d314362644396833281830d944c983a30182039c44e474192c61b141f183a105d2286c57285450106264429dc0cd154d0ba63cf88131396059e2798b2a819b0f8c4e98a1b0e5a247a060c3911916236a01ec93906fe17cc01e88f50d3e24341f183650182248c1768a6b019a22741ca853b0eb20d941968c96819b0d9434f80e70796299c581831e81830d9434f8c92807b24e41bf890d07c60b944b1803d12461b341c98a6b154e2614060889d01b61d0418680f30f3e274c50d891f0e1208242da82e8818324e41bf890d0be600f4491839312c6019c5358985154e1b341f180c1131e174c4c88b550d721bc45d887b912aa116401a80390af21a5462689ff09fe14c43de80cd084206540b340c1860e236c1e681f30bd61a7430f8a151712291c60a85830a6214e4182403d92c60dfc48682e5127217cc060898f007a227406d8741073e0c3407989850f3e274c48f8aa7041217442e982e981ea264201ec37f0be6236c1dc806717fe0a1456b801f03e201e43be803d08b2313409a853102d90306033890d05ca0c1c49c83e310a225c42f5878b130a290c44e80db0e82293c18680f3032a065c3cf89c1023a274c3e0891f083e082415c8297049e0ba40fc876d01e2030407b4a438d3a1b541dc8493148614c429c8c4d0c32160c64a85a703ce007a3c5c939073e227446d8bff050a1e2c00f4c9985f20384192453b83ea016c12a8251057214ea64bca67003d2bc6578845e992b160c30c8af099270ecc17a832d14ce183c00f4c6581ce31945e380a499230b942ce4c8f8572199a645c1ef063d2bde249828510111d4e2e9875293ff0b944ff8af6990f0d940fb8320967b12f425d80a88ee31dc418f46718ce21c222f9c93906fe243459e8c8712e2253c45e8993045e23d445e8b2113222ce446d450b87c61ef450d8ae50a8a020c4b1422f8d8a0f8c11783a118aa206c41386e9025a142c36087090a4e17cc644c5d903892cf664389850d3a0dfc48688bd1642264459e8962990f240c3604c73870e31cc1c64af787c62bda5b8c9d314360cdc5b88ae499070cec3604c8188b616ba270c4e101ed31e61e689b498e7062409d4c6b8202140262ac3e3045e209c57241dd85ea)) (q (ReplayFast.packedGroup 6 0x544d9c13313652d0636286a701b6281c294859d1036206433c8a0b004e0c4c27b85970d811d961f1876510d529ee43187eb050a01ec55a8a7b180a116440747658d4e1b042e9876506ae1cb2581cb0312c91d2633688fb07461d22581c3e3120a0f7c43a891b156f0f5c3538ab70d811d26463888b035e0a143a48cb4956f0bec2e985d912ce2f0445a46bb99b622b2263c3df07ae2c0c43d898b13120d6426386bb156d2c0e436892115cf0bcc1ac89a68e5b220439688648f2b15243ca4ad991be0a1433b880495a723241428677101906fe2698c57037d26d61e489b48e871d0c4794ac98c5219a255ac4cf0c522ad255ec5ed13b52a562c18c24950f17b416e8ad29457069c5e449ef8e6a2a7a200c35f0806100416e87e9014a01845738122934b16042ed8a6f0b4a0f4440ec03b089516861d0804f0f7e1eb441085a108422a5c056829715291ece0338c7506be2aec653846c8ceb0d7c033884b151e322a277c5e700ba116c5ae44dd85ca1b1402784dd16e21e7c40984ee85431b141d0804f07c60b945cd859d0f3e27044e98a1b0f822a5c3858709054205da048c2e507c61b141d0804f103a1ecc5c68813103202b44e98a1b152e2d9433a8297012121ce29788038a6a004a3ffc62718a91ff64f7887316651fae17d83b50ac2308c05e467b872e19ec43647df8792000a3e8c2f3028e039c0d7811f016a03ec07f88bb12c22b24657478d8d8a0bcc35387050836281c40987cd1436224c36085d10dc21e3405a88bb168225823c6c2f30e0a03840748b0307ae1c243198abd089a201c51587f68dc3326c46041dd8eca0774370899c8edf03a410083248dc321741798cdd13161dbc4b441dd8eca1a9c53587050fa21e340ee86a105e6106c0a387cd01ce06bc65480b5023e2584449832500ba03ec0f686e08f1b1d9457788570f19131e3e886a714d62bbc44f80e7035e0ec418f84c711b91f4636282f30d4e1c1420d8a0710261f3450d88930d8217442ec878d0d421f7c59c81fd0fa21ddc4b3832508b6038440247df85e6237c46c8103016a1c643f580e10f1f03a43f6478d85e6265c4c3896502061dbe05a8a0913c21c64649476585e61c1420d88810d76224c3b288650bc6087460189a48ecb2bbc43f8b3910cd1cb635d86a714d621ec43a86c10bc2134c4f08467176217641e88475101e1d1405e845d10fd13860e48b9f083613842d882f30e0a1cb43508765182e07dc307846d064a325407380e110051d9635082f30d4e29ac44380e7035e0c945a980fb023d1cb65cf841b0d4e29ac2d887050eca305c236872d0612174c4b247658d4e26f445f472d995a17b456c8bca89c31d940a085b105e61a9c535870508361384350872d0d821af405a85d1112603840748b530dc20c843bb83d28ecb16c43538a6b0e0a106c179872d02061af460b89a7112622d420084031466327a396c8bb12c2019c64544e18d4e1c1420d86c10ba622fc60b8986898f0a1462e8a8683bb1a8452781dd1111072644184c7039221fa263cb9f10ca1a9c350872c83931a9c4de40918cae02443b7878d09c208440e4876481a3034434587d4890f0bb44e9812914361e140428709054217e465e84c70f1e1ffa029c6c50746011450381970332204c40d8a1b0f8a1c2438585a10536195c04887df0ffa131c243805299bb262c081888281df04cc1be80ef006e23aa66dc357151d2fc61ab86bb17e13366009801d14f1332e5198476956f0bec4d3834b199622ea258c927124a12c448d4a958cea1d724a4c69d0d3e23da33ac17302ea19d419b4395872a252443688ad11960d940f783c9156e0c7c0748a94997b0bb43668cbd0f092d8e06d839f13950cb617a869f06ca183c5b18a67065a1fd2559c5df1565335e59e8859124e1b340bb870a99ab03944024cd391e623e447686b182062c3a0bbc421083e02b40bb4071891e01c22dfc6b10b7d08de11e82369797019c5e546198d3a18625c9c6bb17252dce35d8b7297f71adc5fd46f18bca1bc25bac73716e9293e17a8a4e9293106c4a44ad18d7a2b4261ac69d18690526027814880e3025403840838d5e020a668c3b519a508de10e82368b8f1ad42e347438d421d0a066c04f01992f7635b8bdc99730e8c668461994fe18624e6c735139932d61da8cb8982f0d6460b45bb876a16ea239c6bb08e5318e0068c62972700345c94b738bbe2dca60cc28518312da635e8b6897231af45c845fb845a17ea39ec04f0e7931761da8c5c81330f3404c4bff86ca2ffa08dc00d02352d5e00b8b5697f70d7c5fd43518d760d42634c6bb18d1014635b805097eb1a345fa4b758d3a2dd25cac7311729321e1da8cb4949f1a8452745958772165262dc6a1190d315e0328c5a942b1a7450a49498282252233bc3b50ced183e1b2860e95a30d745684c358a6230d253fc69d14fd1d260738748820b1af4082423f8d4208fa336c41b0cd9172617d85c889b71ad426d4c1d8d6e315a3ecc6b70fb10f4635d83d091af163446b448b8c4e3072155c2ab09152ace2c08ab299a72d9c07c84bf101933062998cc099a3106c1cb866d1716223c2bec3650af9333e1b28bff0d4207745b1888895d32234472890b07621a845744ccd80ce32a2555caab10d12c4e17d87cd16260d7c425834b199708744c44b13910221ec58988749993) (ReplayFast.packedGroup 6 0x25cc3a081af050a1e4c62e8cc882eb0e8465c810f1116231c3a488f90a5e14d44b988f0821f019c2f68365199a2b0c444408b8d4e022c07bc8c30d82174c0cc408b8d4e1b1436081470ba606bc04587bd0f7e286c24389bb102a2b9459585450a4213cc51f89cb02e9022e35386c10ba61b1420f8421015a043c41388210eae2054595812d09d2163c3b082ef05e2081c0458a0f033603dc3b4877e840f02b415f87990f3a1e243c18211033605cc199417591da234c1e381be821f02b438481750536043a021c3090ba6010c4618199933a25a403385c91315010e0b3881313a6286c0218b3d040d065e59e80430d4e107c2108199032e2d643cb44738676017c57780830d4e1e8445586c10ba6244435d8904846f1a8c47641bf912a23b448d88d312ce06bc073828518ba25cc3f6807910e605ba0b3c6c5140d020e3d0886b15de020c39a86750f42020c43286a70836050439a86c10ba621ec44081bf10e9020e43b88290836220c10380830b420b9462f89bb102a059c1864083905221dc103886310ca21a435386c10ba2174c43d888110ea1ae45d8846709a6315c3a2895f18ea02f40238535095611cc11b87bd14362c7c04144738722219c0f78bae846f108420f8195057215bc33185511955081e35386c10ba6014a02fc41b0e0a1a9c3d0847300be08dc3b588bf06be215c36085d1130e259435e8103182e0f4465384d314ba32b44ed8037040d1dae353876a8f1b14dc63c88dc8ed7215c3608b9f0ba231244cb83d1130d08de02f84730d4e1e84382841b046d1d9639a88950ffe234a266c0db09991c2e30a8a188153134c39a841f08420ae40ca8a350aea14b42a280a90c662e0433246a38d3e275c4e642378d8217442e985d90f9a08dc41888c1116a22ec1e8ca090d060f4211bc7350ba20d7c385889309a6019c3d98a2b046e319a33ac8630ffe219a270c5ed0ccd11ce35387a100be11cc33a8857113e06bc3b283070d461b042e8898712ca040c1e88997173e138445f43d18d7a2ec450489e108ce1a6434884e312be0f4453c845900251d9633a885708e6017c3d088f706b207743e8467588e6017c3d0841b0d4e1c1436081470ba2174c2ec87cd0cea17441af88930e16134c03387b3145611f45ae8c4b150e00ec226470b86be174c2e889af12ce2584081894514ba2e4c3f646759062230445388b511760f54081846701ea2d24628410f857e043c0cd447380be1a9c19d87a1028211cc4cc86c50746011450381951026206c4c3896514361f1435e810309a61c24385841f0d8218cc2a282b90ba228fc281866309c612bc2a04473883619d42398a751636036c5a08a1112d206545778cdd118613861af8a4088e71a9c23988fb11ce1b143b28b3088e71c1420d82f306b20774270878d133a230c5f88cdb08e603fc07d841510221dac307467585f61f841cf8b4112d2217457788c30cea17b420047e18d4e1d4447d86c5140e1d964098a1b0e161b042a285d319a51d4617d835903ba13843c6885d118626742f1840119b5017e35387a110fe1b042e885d30bb221ec440886510ea278423384d308fa257c1e8804700be112a370c015001a203a19dc3e30f421c1419d886b17ce1a9c48286c10ba6176448888ab0d77242c03385c988ce31d219dc3df0ea21e841eb833b0d4e0bec2e4896509a619d445f86c1173e17444cb8411130d17263d0833b0b922ada358c73515c1172617d86a707ae134c33a86c10ba2174c2ec88c1117610462e486b086771a9c19d83df07ae1e8420d887f10da0bec39a841110ea1b042e985d910f6220443281bf88ce2ec466081be88231cd41dc87e11846189405e853718590cee3b287a108220f8c353870506762f9c48986bb11ca0e845a0888d0a5e14d4485890513fa1b045d885d312211aee1f189050d4e2d9219dc6a70eca1e841ef83d7067624944c389650d82212c08184d30ba222fc5cf89970b922c3a19dc3df067629d2263c3df07ae0bcc1ac81dd09c21aec370433b8d4e1d943d0841107ae0bec4068675098e2f0435382fb0cea1b042e985d9067623043758b4111762ec43c944c7898e1d92406cab70ecb1e8420883e307be0f5c20d887f10da21ac441876510d230045a088630a6a1fac43347a18d4e29aa208c3e307be0f5c581841110fe21544a989751332243c49282fb0cea22fc0ee88f71962227c0d788dd050a15841da8c23108601ec55a816f08b231c22e4c1030aa2119c2e48a3308f907761ac84e103b9104658183e307ae106c53d8b71101a0e4433687490e1a0e842088a6d04be0bec0d782851742186c3d0480d96e22c0c53d83e307ae24a44728ab9122623245a0888d035e0a141da8cd10dba1b7c4fe807b156a05bc22c80df101924a635383df07ae2b7c49482fb0cea2f0629f88c295bf0f7c5e088cb061217442e985d9124e22b410e835f05a22b7a5e0c3d70e0a0bec33a8bc116820c242e985d9118220c4453888712e606bc1da8c23191a28fc526869100f628240b5812f0ab52f063538c82971b0bec33a4b71960629ec1f186a7098e2d9646486c10ba21764455836516a7019c56144c787ae0d6457384e1098d29ee1f183df07ae106c436886b11062d4c60083a314f6219a5a9c88307c621ac1ef886d07ae1d9443488671682218c3f58285076a01ec55a8459101e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c048808b119222ac4728b39173e2442048c043004e0244029c3df1572131c473402787c6000c2f386c5008a010c3d080530a52059c2ce80db1036206433c805f1416009c27b84cd08a611140eb8329114e20cc6584053860e0f8c1ef83d700861e8400184ef0bce011402980f7157224845dd81030d7a0d4c02583d1173e249a07bc3e309de179c060814701ae1ae43ed846700961d144af83d108ae2b4a06bc147173e124c5dc40cd850a2012060c8d91136181c0d7828518ba201a029c8ab00a622b2045c751011622a2048c3e30086000c57483d700861e8400185e7008a014c0ee808b906e23cc041c3d1173e23e202fc849116e241c4b683d1173e25e2029c2fb09de179c4188887117606bc08186bd07a2124c1a987f70b0a072c02986210c261e54526405385f61af4081835314b2169c2d7867f0d061fbc1c78a1d02aa2e1a022c04300061e84022805311ae23844b482d10bd21a9c269806701160014528866318ea244c47d82090c66170c231891f133a1ec43d78767104619c42e04053808a000c2f4822d00861e84029896111a6188c0f98c1500be246c04188ed0d420d943ba8a0503c1020e3538845045a25744a1884712c21b14173859d028e06bc041890509ba0ba406b848681070d7c0818a5d023e2f3c06f87ec80bf010c001805f11da0d94527405f8f42010c00185e9108e017c48286a7108a08b44ae89430d8a137464880d7028e259c1da864680bf10044254053808a1a9c00185e9008616343d084d300ce022c63a804d0106014c04880c100be0d9400281f7194e236202fc5e9118e239c0f982d105da093c02f82090eae0cd2060c6c5045a1a9c17486c113a6033448f8487041212c2048c6c50d4e20e447f88c905a2001402f88e50f8a05ec173841f08420f74042859d015a0a543ae40538f42010c001808b008a020c2f4806716ba115c63a84ef045a1c1420d809100a6119c06080f702ce204c0cb881a81ef010c001858d199e051c57b88c681831b143538c9105d21b040a38a1b019a2b9456c854512dd02460338c75009a17a45ae8457011613bc464890b0c4607cc16880c108ce093c158855f0456105c1468285012a01fa045c35f0bd213bc0338c751456119402682dd153a094c07d8ca081071b143538449120e25744108a1b102a0ba40b3810f11dd014e362822d00861a9c00187a108da21342d8858100a6051c04188f305420244174814903ae182c60a4045800617a402183d707be0f8c04588ff11960d7c31181f317aa18dc022832900b62d1a045c7a100860f8c1eb80030e0a022c41d88c9120a030616881f30c4617a42698067148e198c63a8a510566170c3f4822b08d611b42af801906020a1424c89c3071e28fc2a8813a81170f5c4258b8d12c101161af8bd50bd207cc31b8c1500c21f9a021c0030f42010c1c880450d3a187c39a8007197e1bea022c41b1106300433d83a3072e218c433876d10d9010e00187a100861a740458865008a02a6369852d13dd022e02180030f421cd430f87b50bd20c62021c0030f4221ec43a804310ca2e7c44086b908ce2ec43a2895f08ae02f2021c00310ce188c3d086a710ee21c4441804310ea134c43d86c10ba21b142c681f305a20ca402f866308ae1f1431984210e1206544108815025a2cac29085230a4e15bc0e285490be202f202fc6c51036209c096878b0e11010e021886300061e841eb83df07c621b4435886710560ed414287eb0a6a2ad403d845d13661232022cb9f10f6220443a85811762150c05e404391061b1435380030f42059c409881b10ea286c3e284d30bce219c31180430e12107c3198c608087220c43a85e702ce206401385290d8a16341eb83df07c621b4435804310ca07cc5898329008a114c43480db14e61672022c3570391010e1168b9f0e5900161b285ed16a5000e3d0805f000a243c001889f008622fc04580451331022e43f808b07422ffc47b408b913e21fc353898712ca019c63a8467132e020c47b80c105d1020e1b28ccc80870014001889f0f42010c022c7350f19010e00286a712ea017c48789531642265c3d0887f0006227c0d7833b133208bc47b80e711ba0f1c0218397124a0a144b98c5d100201e40b7852f0a6a210a021c6a710fe21544ba889f035e2374362895305761ba437386c10a42148c2938c49147e05bc0e289870a9201ec2f888428007001402f890f10fe0cec3d088dd008a22fc0218999000623dc1cf80f6808b25d44a98855008a266400188f7073e076441386a718561b044e08c490f8202a2001c7350d3e0f244da8003198614b43688842808b1a9c59080528087215c36280451922065447b898712ca0d940338ca7024607d40f280fd1001001600280430676017c04187a1028e1ac43b2400580860cec02f8aef01061e840458391073e0e5436a8005065a231c47684d31579001645380051151022e02184730676017c57780830d4e1e8436085d10ba605d40458c2b046e134c03389db08fa237c23388d882eb230445a81751175065e4e98a1b0f8a065a0ccc8f908ce23ca0bac4d30e6a1ae45d8846716921d1423e8a4d14661894320865e81ef036c4e5808b8f3e27044e98a1b0f82065a021c4730676017c57780830d4e1e8402180f701160e441cb83a10612174c0df81751152229c46088ad110e) (ReplayFast.packedGroup 6 0x22844c884d3030e30f436b86130c06267c32f803f0e7624f20c3c52f0db2267c01f893d030e06d42fd45458dbe1b7461e453b888a265a293c6130c42004a291c62f15d5054e4cb85d902a61b0228ec7f10c5a237a27bc5e7148513be03385e504a113a637684dd809e14ea268c04f09c613fc3a28555007913362f58c80827b147409e44ad806a12b423044c7809e0b9c36687628987178c5fa8a8e87d7139407e850481531cc405441c3888610ec0db8a8c80170a7c01583eb00461e1404287090186070c005410d947a1d3a063c10d018e2d7a25fc04f11e5084e3668b1083171f24109872103160e2205bc0b7012e135c5ed40c981920e2225dc67f0d0a0fc45f244b1875a192224dc7371705121e13287cf051d11e61da81a104ba30ca239c35f10f9119635b834b0f462bfa224c04f0d9e15fa1f6c269070d0a7e1f68375053e1c22223c8e9088b013c29f44118d66162a200c1f311990f8e02786c087bf1b7463943d1842a2d5a1e5c5e912a90ece35b85e30dfd05d63678174827f1b6436b801b027d0e565c588cc871f1b5c5bf433b83ee17a412a43338bce30da196c1b918fa00f218ec2f306aa0d2a18cc6210cd10c5e10e8a8f0d2e172a178c30317110bbe04b82cf0bfd0ba653089ed13d10b760f3824c840f03ac07187fa839b073403980a48263155c098416d8a9e081a058c16d016205a215fc407070e0abc39342a183de0a845fe42bb85ba0b44150c015001a005c3fa429b8e520c5a124c99d0d3e23e211bc9970d4223e2117c949158e23ea109c0a50f922f82103c6830cfa140a0f0c6830cfa2cea0eecb6f0a7a187c55f84a5198e16ba0ecc61512b5060e0c1840e8393019423c41bf8aae1c820cdc72f0491066639784d30a9e15d2045c133190e022a0cbc9e70dcd05de5cf8a4c82eb0f2c38041558c760554626416792460f6448641558c4a14e43f841498936006c66c413b914614d44c9412d89a20b5c564410f92da043a08bc201064d043e4a5884d143d03de3648bde81af1124362897c81831cd436a86fb0dfa30e441f870a8153187c37d40a384260752048c6dd0ab9022e17a801501c6301465b8c5c811305b40b4807b00e62db2041c0830112230c1cb88ac81131a841c881f706ca32e43be408387220bd462d888701ce260c453404587221bac38685e90c4607cc168829317560ca201fc03f0006009c3d08735008a234c34e8c3a80bf284c0294045808a00fc00180270c3e1e8439a805f11da1a9c06d891b07be1b34554879f1382286c3e08709083e1b0431982b9184d017e3d08003004e1cd401f8a7f11a5014e5bd85a6807f00fc11680270086000c3d0870508361a7430f87350152134c2f384ef0f6a2c94334865f142a169414082a905c2024c04a81b900c631bc51a847d0ab61bcc27c84fd09f60474091869b063a2d1c1b4403f80a601140a0802700061e8420d803f116a1cd430f869d17f232742f48cc5079e045a01fc6d513de14cc45a861f0e6a1ed401f4053808a009c02180030f42050434e841b0c3e1cd426985e70f6a197c3348b250b4e169431982a90502114c02983cf17f20c5418e883105c21fa463d405383ae0ae426987350daa0ecc37c852100a622a4479883700ce091c65240538d4e036c26689a30f3e1e9c0ca8a1b13d615d427b85450ce5011602280270eca1e82022c0270086000c3d0861f0e6a134c35885e70f6a2c943348a150502222201fcc9d0bd22bc2013c0030f42011401388c3173e26744b4898b0d72119c5d8874512be115c4bf4027808a1a9c0018027007e22d4469895d108a250c65886c111da2ce4500403f804e1b1402286a70086000c2c687a1007e017c469895d108a250c15d812d16561b0429085230a4e13cc27485d11402014c0e28581123617d4041877511d9020e1738b7713d1017e01380430f420f5c1ef83e311a622544b0891b120a15841da828509260bec0298a7110061fb2029c8d3112a25841da8285035e124c25f87ec807f009c02288b4804f1b1402286a700061e8426985e7004e00fc0b388131036286c3e28ae50e12107c2a286330572198c31188a711b22e7c4a688de807f1e843538043004e000c2f384d30d8a011401f805f0116020c19586c1028e2e7c029808901222b9438485450c66253426188de81230cac41388210f8a1d5c40a841f025a08c43058785047e2eb4493408991f2066404487da80a7236402988f28107000c2f380430f42024404188c9111a2394029c3c700a5020e0ee88370105024648581dd11e5022e0018043008a179c01f805f0f4213bc269874301220cac06b87db08ce02265d68b4908fa087c519405f910e22a44538a4b00a7039c521403f8f421a9c0218027000613bc2f3804500a6028c02f80c101162cac409881b0576286c3e2803f011220e44268b9f07a2335a045c7a10086000c2f3858d028e2e7c0d7808b124223fc258892700960f42060c7a10086009c022800309de014c051830701220302051c6c50d4e0cac17282e90976111c11740918f42010c00184ef0bce134c022814701ae10445d682851191014e35388b7105e221c45381af1176014c45682e701162cac409881b0252286c3e2808515ca107c14a817681171a9c29084f3147e2aa42a280a30f3d014e24982850fed009e00185e7008a010c3d083e3004e)) (q (ReplayFast.packedGroup 6 0x43651c884681b30e8401f40cd907602be35e884e80bf0074138402782a62644057893d01b21ce444081bb10b6009c488895711bd009e0a9814301a6009c4c880af127a036439c80cd110206ec47c885b07c6259c4c4805f1182019c09180f30202043439e405f8ba22644057893d01b21ce444081bb10b617644cb805f09a6067a0a9c02701b202bc49e888102a623e20a1c02701b202bc49e888111f2050c0a9c36711820f8c2e885d90462265a0a1c02711f202bc49e80d913221ce444081bb024a047c59683ad124e0b9c07981430a6e228406d85330a5a30f4066830d07c61e7c2e889d312ce26240818911004614744cf4143815e24f416e80d9933a02bc01388f91322220449e81bb10b6036401988de81b3237c05782d51279033606c80cd133903664c880af127a009c47c804f0e720364460814304221a7461f4143932202bc49e873901b223041c88881004e23e442d8537046e22844cb839911be249c0ad8489122103361c880af004e23e400483a50736237c45080cd124d036644080af127a0d9c1c88991037607d422140cd93222204057893d037603340a1816e815f009c47c855d133a02bc460818708362bb401f857f133d02be274858b124e15744ce80d9132e02bc48888df03e622044c8885b02a6076a274c58b124e15744ce80af1222009c47c841b15da220427885a083b70d7c515825104aa0a9458b4153804e14ec47c40d98b1a237c2ae899d0b16249c365802711f20b9c20d8aed007e16744cf88a1015e24440a98991110206bc1af84f1189628ac09283d119a90356306852513962e6c06c80d509d2076c29589c68b17106c01388f90aba2bb401f899f0db6162c2ae802711f2106c5768991007e1cbc4cf45a1807e267a2c5c55d004e23e420d8aed1102264442d803f133e259c4c4854f0b422be22aec02711f2162c2ae88a1073e17022aec8df076e22044c881af0a6e03340b7816900f601e42ae45c18b1600fc4cf89910e561b54440885b12ce262457e854f0b4331bc3e4458b924e162c4cf802711f20e4c367857f9102264442d857f0fd226243218ba28b17009c47c8437872600fa11bc9910d3a08da118c9910e721a74118843700bf1a7430f87b51492017a0adc3c30daa1a1c0ad8c7c8a8b07fc2d6436f86de0dac1f782fb070d12d61e184b482870a1442d814289e3018427882ff17f5148e35e8b3689e31adc1af885b00b601844028aff14050f4e033836704a905360a6847884230e4437e800707a60842066c0df01ca033225bc2e707360c2a24dc367038511c635a8ad509e10ec61e28ba685bb26e446f424986b60b6c398875f0d6e1dec63e8c3117f505b602d8bec829f085416e414380e601e403d8a8d100a15145b3408b834211e412e814f051d01561e1849a804f26440b68027133a1b54183824908e1009e0b682f5028624f442d8991004e22841d88881035e237c5568cb3050a022c33e867f000620144cf80790e5e062c26c82d700a9009e0a1893d074626443718143127a009c4cf872f02da1b6c440885b0afe26240dc87c915f10a7639487f082db0c1c0a1893d02da244449380af049226744c8829d000601f4238c7df11bd0a764938991060e050c49e816d122202bc124899d08e2267c39584b7053a08da28ec4d30e9912de4c88143127a05b44888927015e2674238899f0e560c1c124851c88e3050c49e83070492267401f839104631cd411843d38c62237a11bc5330a5a08446078c3c833f15d42a884de8287050c1b188808287067c0a1419b83321f2c0cd42318c3e1bec003853304231b4c3688c3c828705b44888881028608444c886ab0376110c0fa853f1181084639d899082870c1c4cb823714ca050a0fac2cd11bd050e2ea820f02850796221843d07f228f20b6c98902da22020cfc3bb11bd05b60b6885b05e60d544d38b19036e040c091806312cd05b64c884b71102067c4c4810302d9067e44084b71322067c4c481030a9e14040288430833f22041ac84b70d6e0bcc0cf80e7064a07940fa8210833f08c40cf83af11bd067e118819f07a508c6440835905e6299c19082310baa054e0a988c0833f22041ac84b70d6e2644179885b0b1623040fa81530baa067c402858513122bd45ee8b910a4618bc2188471047d162e4408359096e0bcc5fd860f03de02540308c9907a2201225bc99f127a000c25b888106b2267c49e86a114ce15a61c8803e896f267c49e82f31102000c01f83590d4217545cb429d8792237a0fac35905e6006407d863506990796073814503ca07d440242318c1e079440242118ad2237a0a2c35f01f60bfc54d8bfa82870c7c0748804815f1aac4bc8859072e1b2c360817b103626444408a070b162282000c6cb072e1aac360817b10361b9c37484a107b20bb419b83350b1e1ef43e1812906ee0dd40bc80c50a1a0a740e385f70256271c3f28a1f028605143c387d30002084411884b7015d163e1ec82ed0d560cd419b839710f2108414b8231015a05cc3cb417b87b20bb435587c50eae05ec43c8421066a0dd41ee8297015a08c45e18cba8b170e5c0d7857f807e267c4c4819912cd15a60fd81e9100915861bb85690dcd09663fc82588abb04d456c4557876a11e40b5453b809e29520c3c22d07c62804347853b0cfe150c2a2892707360b9c2e886c30b3a) (ReplayFast.packedGroup 6 0x20b426b8063095a11dc231803a84670b9436786b517c611c416f8055088611041c883d706161e7c4e98b33093a258a020c35d0ebd00ee4e485bd0fe613d4623402380aa08b443e841b10a225c44ca803b131e240c4b1898500820f1420e80f5121a0cbc187843f07ae0cc42c0852b0872248c011823311b6034c4dc84b3150510e60ed86d50a3618c40898c36865f21f420d841d08860c3e16a88da81eb0d7421e844305be19ba020c22d10fa00ec481898500aa263c4b1899510a225c444e80db04661e7c3d289cf061e248c011890d06ba040c5b4852b154215ec27584c680471e7c4e987850046010410480f303b603d2187c87d00aa013c116803b1206261444e80db04661e944e7879f13a6263c4b1885112e21b541d68ad1121a0b9402081db0a56146c187823701e6182c19c8599041215e40a1430f875a001c25886850cfa1a0c1878b270a7901063d289cf065e1e7c4e98aa108aa0102187c51314e213fc1eb83310a5508ce551830f121a0b9c5688922807708b4183869d0c3e10cc59283c3046615fc2af803b040626140e5843112c508ce02a869d0c3e12c4491823305ce0c2c2198b25078a1e7c4e9899512c6261421c86f917d21704265853d0a26150c629890c8a870d7408186bd16d211bc5b0850288731a7434786d30da2150c62644338bce258a02ac1d703be263c02a88da86231a7460741459326051439b893885df0d9c21986bb058303fc1a44145809e264c5358a36823705141af831105fa007c17789090582046c1f2c0ff01490c461af814517ee2fec3848095155d0a661e188da84cf0e64188423387220e6446d889d0c5a294c6048c350da23132106c43d054a0604055c0b90149010610682e5009e0ce4599817d046622e414c80ab0081028e180826701450b6616c872480330064130828518e5028631880a5014210e2006c00d07c9079600681e4829b00340a6449b801a126a238c00d08e10926006824881170034045419b801a066a2abc00d0aad0cb6006832c890f0034243418b801a062a23cc00d08f11c260068a8488cb00342324701801a20720e1c00d038519560068654839b00340e64089801a022237fc00d17ad183e006860e8de300344ff46eb801a3192370c00d18b10d4600683508b2300342c846c9801a31f235fc00d18ed171e00685c68bb700342ed46bb801a28f235cc00d159d1ace0068b948d4700345b541a1801a068224ec00d09391a360068b468a2300342884687801a28b233dc00d106919e600689ac889700342254451801a114224ac00d092919d60068a9c892f003424b444f801a113a339c00d0f9d1236006848c8ce300344204033801a00ca337c00d1631064e00681928c97003457f4649801a1f22323c00d15a903b600680ec8c8b00343f34641801a1e6a171c00d05c5137e00684de8c7f00343254639801a1fa231ac00d13c918c60068a8c814b0034052462f8a521bb230cc00d0d321a34221843d031a28f21c1cbbb02060d745e74151801a153c57e8c6f15a901c600683b5094a12bc03c812f02a226b40ac8293136e09741c1838100e202922d8c6930182202c1df832106c6203a060c5b11012106c40786a70e0a00f4001803f0d3a0e441cf80c10cdd16c6006841b101e1a9c382803d08a2112c24a869f000600fc2c681d907221cd42d680070c3207f429b892c839317b426b81c889df190c1fe8722816f16c405b402789de009a261c4c3004d0ece1d98026871f0e3c01344118822009a18bc317004d07860f080268c1f2694013460d97e2009a303cc13004d180e55980268bff16c461745f38be6009a2fac899004d146e28d80268be325ec01345ef8e32009a1a8c351004d17966348026820f041c013405980b2009a2f1cb99004d178661480268bbf2b74013406b80d6009a2eec6f1004d176e5b98026845316c411445d5961e009a2e7c973004d173650480268b97173401345c997a6009a2e2c6bf004d170e59c80268b8316c45be45b38c8e009a2d0c74b004d0e2e1c580268b172ed401345898e22009a2c3cbad004d16065d880268aff29bc013455f976e009a2aecabb004d127624e80268a231444013452b96aa009a28eca25004d13c6580802689d3246401342b7856e009a236c5b1140111ae5a5802688cf2b6c01340f581ea009a218c7db004d10565498026843f087c01342238446009a10dc21b004d0fbe2e18026842f085c01342218442009a1b9c467004d0d4e3208026869f191401342fb8c72009a16ec589004d087610e802684e31acc01342378d72009a118c5e3004d08ae2ef8026844f179401342118b6217ba0fac5dd004d076e2f08026833f16c42af41878b62089a0adc5b10455054e2e780268287172c013410d8b8a009a066c63f004d02be2c38026813b1604013409b8b6211b2049c5b108d501362d88430809726ac01340498bb6009a023c69f1389005e34f8372802b184c32f400d801a1aac36085d1009a011c0868852801b20ec057800d1076012c0248015069e1a64605884e802b005c1ae86e0801b024c1b8883b013a026c0258017001a012400a880b019a1c1420a835305e619bc01f40cd802e003400a87fb10760134429882b174a213a049c83b013a026c04985b3019a005c37080490096307443082fb06a60fbc353803d0d4e013402386c10ba2))) (q (q (ReplayFast.packedGroup 6 0x23d40f782f506c20e9c33f84bb0142025437f8962816302c400f893911b60ea4166887d09361b2421a825d01aa0d4c15b40d5803e24e41b3804f11b61b042e9898f12c6019c31b400b801621f2058c02311b6007c32a89388017236c00f8939078205041668023083a15f43ad88f507ae03bc49186cb07360b9c00580d315ae27a40f1879f138204a440c837502c20512005c2e700460e6c36583d711b60f044a78851016201cc323866f132a2434005852102d2049c0c4856106ee029430587b7055a270414581d7096d002e173839b0d96013c53082e91476204c4e981291436002a058c2e707361b2c0b781650a42184202cc0b10c6a05a200fc87d11b6007c47a802b800a258a00fc8db05a2059c43e841b0046013c01e802b03e617a4194862308a6258c22d83b106be243406a889d050a016400f40d58742030e06d8b630a52009202cc3b51166192463f402b809e106c43e803d131e0ee41af890d005608e45538155130900ae43e898f07720d7c4868023009e106c01e83a111b60b440b38971129e214401583d70c920f8c02c896304120f5454b889d0f5a26ec40a80d4805721f402788db05a200ac36080598ba2093c0338962805721f44c783b906be2434172802302ce013c20d803d0db60e84104824500b209c406681b10e4e258c015830d0f3e274c19c80f30b122612015c98f12c621444a7802310fa0ee41af890d00b2086c1d088db12e2034c01587ad1376205406a889d0e120f54121818f014900ae0698023009e21f44c7820900b2086c17283a1152e0ce40be83e1018607045cd802b0e7e029c052818511a107061048a9707c2013c172833902fa008c1d0887d083608b44b8885113821f0446881950e12061421281c1014e1e5a1dcc3b9009e106c43e803d02ce236c0f181f1003e0eac4868aa70ba6258c13881dd13090eae07d87d882cf21f41e680230dc60eac49186cb1972236c4b8894f10a20ee4360836506be23d4486817b0ba6258c4c782d100ce294410481670f5a26ec40a89e909e61ba20bdc6cb02f6000440d87ad0dd226ec27989e8879b013c35486ab11ea261448682f3020618321dcc87d11b60b441d8896282cf248c486816709810ec62f68bd8875b27dc14643ab8046248c43e841b11b625c442881d703c607bc0f881f3003e23d44c7804f007a12dc3cf89c113a61f04360832f0ba62434138821d08e60cc617f8a76865f163c360430f84420752178c5eb13510b7e0db8ca285371acc21d81b70c8d0a6645e8aa7173e0a0e2e88b51120509b65f180a483f7012404e8410836309c4066871e81df227431881b107e60fc41d5828500e603bc13681650b760df428c801f11d607c40fd881684db227414280230c6206c420d8b05006623d2135c09d0d3503be44e863100e60a140d883ab02de155c5828ad701dd09a6339867904ea04bc2ab41c3874a18ba0a2c39b137d02a605481a509bd008e43e8993004623d40e18939077e1a7c1b18a6511b60a0c0a2877084930c244ca41dd86e60faa0e1c02311ea264c46d83c90d3e1e844ca807d0535045e0748116837f0d64179876e8317033438e41558ba603342e58962828b264c01188f50d3e03a464b41218c8e06fc052411b8da202bc17d860880df1b24091406b85ce0e6418540598ba60f8a011c993028a008c02c88bd00de062c49c887d0892048437d80070cfa1a744c2806b073e0e4c44e89230236236a090c04f127229ac4ca84490722070c090869d130a01ae027893914d62654134898f0af6174c43e826b061a1e7c4ec896300ce17b403586330c7616e423184d10f7211ec22c8c4c82431124027893914d626541c881c304d221f418387f1130a258c13585ed061a01ac3cf863313b204844c785d30af616e423184d1164e055429e4121932a17b4035863b10fa019c3f88121142a13342d7858508a22afc3d58513189904864ca806b0c8618ec3f8887d03f207cc0f3801f049209b43d580fd079e1c6c28982f103ba0482135c2e505ce243449184051095070e35a898482370edc14285310a72124c08d85b680df016445e804f004624e4535899510fa264c0a2844901a6036c44e81c311b60f3437d80070d021a1433e85310a7201bc626411b83e2007a037c63b163a01bc38f86090322046c156840e84d30334118806a84931fc429c8531189a160c37d83b90bd2295c0aa866103ce1824164826a846717442e9827100d5070e4c9818b8c4e236a037c18b0c7606ac38f85070c12124c1be826900de007a02cc02313260514224804f127229ac4ca80590d8101ae38f871d0cc231b40c88649054e192c2074059845a175c48180cd00b201aa01dc6310711008e0a2899310fa008c45e803b121a0d9c16d8299015303d421d83f70d91015626180610cdd0106337844080770d9c16d83b1113a010401d899518561e7c4e980a9075a248c3c2820900a902a616d8367088610ec36482b100ab258c03385ed04a501061c883990386248a01dc2db0762227406d83670d9e00ec48689850d6a2f8c36485c708e21acc1eb806107221cf4079812280770fec124402390fa05144c98023130a1b3c38286b517c61b2423882df00822434119803b131e1a745b7861f01520f142138be9084631342198b0680771b3c35a8be30d9211c416f8041121a01542c68963093a) (ReplayFast.packedGroup 6 0x35443b40e984e606f400540d5821e00a447783570d7a0bcc08180b514ba03a2063cb9f021d0176063805d0646241a02ec50101e6043c01488ef0d520e3c00b810901ae260435a84ff0d221394150872100ba22dc1eb89750bb203545ad89768213043c01488ef0d5212142418481011e023404384bd104e20943ab87670b7e0be445b81f715f5031e6038501021e00a447786a9071e005c4be848509061204047808d010e12f41918907021213fc33e86b513021b1406b8827104220943ab88150ece16fc17c88b715f617ac60a860b0dce1b941c88521064e031c19441098646301c280810f005223bc1c780170d06138c272810900160ca40cc854110ee039c192836507ed04260c081090222031c192410f88660e3c24284830902023c0468087021e25741b981db049210e423e8bcd095212ac18682eb0cbe19a411c82e288b306cc186443983b612142418481011e02340438439021d11561ff81e10e4511261b9847488730dcc124847480bb080402e443392ba21dc219896c886b07dc64c443383ea0dcc218809d0b420acc219841584721052219c3730baa040420ac0a5146630da1fbcb9f116d0e3e0c481611266257400b897d130200fc00183a1072e0e8c2f388ef11aa24743788896864720f443b40e981d21eea17cc5d301a9048617c82f70f7503562bd80d480bb07b43dd4021865202ec1864017802e24cc4b68021005223bc34f8a5b0242017436886150df60e4401f898103b31ad40d98b1c8243296c010802911de26d446a405d833610ca00bc021002e1ab402e86c08227066c00340178286008401488ef077e25b434f898100fa005c0d984350bfa288a02ec021005223bc24284830902023c04680870ba2174c5ba8afa80a30924334402192ba12142418481011e023404383f712660174477802110ee043c11b837303ba134402880030b1a1a742f881d90c1d014602e88ef07ee21dc2428087011e02342408483021e08dc1b984d11302044c57d81f5020e13a4028411380ba0484477405d890a120c240808f011a021c089805d0ba22a9c18489071302043c1b98877036620f2089c23712d9017602e83f7126612142418481011e0234043800310ee027450a855f021e07b40ee870080bb017443b898101c203a43dd896d05ba112202ec877130212142418481011e0234043845502260be417b87bb00ba043c1b984ff09d211ec2aa845900a1044e4c0845510ee1b3c34f848509061204047808d010e0e3c34d84670646043c1b9841503ba13fc08984510aaa11f423d84a300250c8e34f84390645115624284830902023c04680870d2a043c224c3730bbd10e61e488d4886b1bf461c8433856e0142211c1b30e390fde39b83f71372235220ec0a509be10461a98666881f06ec17543f783b6066c12482b7027e0142006c41b00190a7e366829e85bf106c32a40a186ce028202ac36700a902a61ae80a885b30d9c16f41b7836e0b62109c6af042507961ad81e487c31cc4277432d812e0cb21e6c5e90e1d002e2ba800a877315bc00543398ae6002a194c57100150c362b6800a85d715dc00541b98372002a0dec1bd0015068e0d1800a834f069c00541a98352002a174c54900150b96297800a856f14b400541bb8376002a14dc56b00150a6626c800a8507159c005427389aa002a124c4d3001509162b2800a8473154400541e18aa6002a0e0c54d001506d62a5800a8367153c00541af899e002a0d6c5350015066e299800a8333132400541898e5e002a0bec1af001505ee0d9800a82cf14dc00541618e76002a0aac72b00150546399800a828b06d400541438e72002a09fc2fb0e8d049e39a800a8243013c010853f116d041e34e862b0a39008601480210c062352028c01d0036004c3dd4021801621dc01089330006014207bc23706e6050a028c95d13021b3c395887712da05444ae887700ce260439586cf005209c4113830706e617742a78afd00a2134427487b908b231bc0f086490609008601088d48053013c01489bd12e903be005895d033625b2014c0ed116e002c43b895d0bd2019c2698b5d08fa026c014898101de24cc16d8a490b460f4a077c03f07420e7c4be86b1112d00a6269872f005218e40cc40ed8bae0f8a06ac4b9097a16e2058c39710f1008e13986728017236c058889d10fa03bc01189390f42265406a88f5001624341ac82f30bca0f544b1400b80160a6206ac00b05060f8a01ec3a102f60f8a011c0ef10fa02c444e88db0046106c16a8b23035a035447a804f007a002413880cd0e6203b421f83ff0c8e1ae45718b4301be04fc09e871c81ab236c591800b0b860354481824881df002c175403d90fa02c444e88db0046265401e87a1035a0032058c0b111ea002c45e88db01ee26545cf80ef061103de05888f510fa258c4c2800b117a236c5cf85c303b603341b989030b422a9c5c7890c81df170c48140d585aa0d8c398829a816321f401183a50162243461589c11032036c294800b117a25c44a78c91004a0f8c37680f70d8e127c64440b181b6008c0278529001622f417489851246258c56886c1173e00f4083890281431b2410c8a291515015602a804a80570b341dd89dc803f1b64090400b80162274011801f12461b2c05088db005621f2050c8f505ce167200fc01f1272236c1d482cd0162)) (q (ReplayFast.packedGroup 6 0x92423f4031962a040c19687d4804f0d9403385d10062266c2e9821b039a009c10b837f178e049419680a4804f00c44cd85d30ba2019c1b2802704a62fac15d80e1178d086e10d8aca839b0d943548a63043a263417987dc80630af401882a503ee1a840b687fb0b0a24bc150898c82db07dc35083650022016c0b681bf04a20b240ad403183ee1a841b2822b013a0a940e682f9006224ba17cc09d042e0bc43fd42bd8bd625aa152c6a106ca10d2150c06706ca0cec15d8101034e048a14ac0e501be1fea089c5db01f617d2055c295022500c6350809d045607dc2d5803100720d940b681cd024a2f1c15280aa852f1694251865e851f06d40474263835208e4005425785e62b02111c5ed05b61f8a10fc329094a002a101c6a103fa13c2082c3d905da1b2c3de87bf025220541ba82030dd22a9c2fb84a10ba60412101c39d0a4908063ac828e83eb17444ef823083db08dc1b98b2883d3190433241d3835206f405241d1807a2a7a0e6c09d03ee1a8411585470ef224ba0e2c24908f9065e14c800a80a317b4028418b8d6a06cc390406580ca093a0c0c6690e26198a02cc6df026a01620bac2b703360302098c181010d04ae442813102ea04ac2e885d712d626340c0c10308620dcc2808223082905d64cd85d9025704c4442896b131a1af408186c1009e1f1c47e869902560d640dc87d482e3040c1ae81bb02460e0c031866f134d04c65cf896b110a298c11686c10bb2266c4c6808783b609242c0823706e61124218858708fa115c10f801d14662ca40d380868257298c17983590fba040c05a8bcf01c2207a077c24903b60dcc06a844905d611f45938bcc81ab05840de81a90839031e172814681530bcc3e6869a802b0bec00a408f84e2062a01ec0c700fa1b5404780a9007a07b40f588cd0d4a00fa054c6d10da601f404780c101aa1a3c34e845d098a169201ec03d011e035434e86d10da601f406080a90a3a24c2054c08f007a031c0548401115d02a603e85d7061100f603e808f007a1b5406380a9173e03ba054c12b015222a2095c1f715e503be03e8569009202e60938b24807b01f436886d30182035406386d5060e03bc01e822d0406049c024855f13a22c9201ec3070171005e00b803c8243005c1974001802e0002089c0170f2d044600b812a820b005c0e240f5802e195a077c07d060e031c36a8b9f017310dc45680a9807e07cc352408f80fa023c3568b9d0209023e06a808f015203d2047c0d5018e1b4c368868f0d3a006c00e87010b4a07d404740a98da21b4c06380ef020a08b41e180b9015104260e581868173042437786f3017221d2087c1af05d504265cf810681d70c2c18982e701d504160848105021e0f0c453410f8212041437780d50d1e17a416d87911765042606a80c70da61b44347869d003600740098a4d0e0230443f6410581aa03d60a1811281df0efc06381fd03da080434e87f514ca219a06bc1bd0cdd031e06b80c70da61b44478869d0d1e25642d6845711d9031e36986d10d1e1a74077801b003a004c22580c70b5903be347869d0c5614ec2d340eb81b6223a071c46d0d81035e34e807d01ae18ac34784c50b4d035e03e86d30da21a7400d801d002616c2060c9350036007400980c081ab1b4c368862b018f18b44a840b9835e103a054c01d1881026605480f4811f1b4c3688c0c811b01cc318408783820ee2041c0e700ba21ba02fc5e90eed0176073886701c603ac021880f110a07a402e88830d9e02640aa8a1680bb017430580e701d6038c407828510da0bdc0f48043110a20a41e38141010e219404186b7173e0b74110841303aa095c12d808d07ae0d2c18d887b15ea18a402f408d802e0e5c36586e710361f141ed88130252065c1bc81710579021e00b86cb072e010c44288290dce204c40d89d302521f14043886b0d560f6417680b1066a065c1ee80ad052e1d72043c2f706ae1adc10a8a031806192c1e8806510e9017602e82d101ce03ac071880f008622140468883078e021c041408d83d21a7c04c8174810f039c02188850d6e219402e82b901d6038c407828510da0bdc0f483c7072e021c20f842507ae06542fd815f0522074413181d306960c6c43d8af5035a02f2043c28510da1b2c1cb87bf102a1ba45cf852105ba08842fd81d50172068c12d80a481072194435836d041e122443f405d81ce03ac071880f050a07a40218885078e0a2c14983e904b6098c0af805f0ab2073409884e310f500ae35a8029836613fa00bc96d021e1aa400b802b047206cc4c080d71042209440a8767005224cc06380828053043c01488ef090a021c04784810906023435482f915f61a8400b897d018e22dc1b081f70d760e9c4ae8bef123a04845988a31077a225a015c95d090a120c240808f011a021c02e8afb018e00aa02ec7a9021d00ae015893301062604087802911de21dc45b836500ce035402e838f002e1a840fb85eb0a8e0954152815b0dd60bdc2c28af50b56115c23785410619020e43b810f005223bc00b897d007e000c1d180828057043c01488ef0d520e3c00b897d090a120c240808f011a021c07480ef116e0d8401586470c62260448e80d71042209440a876716620be444b8afb028a0ef430c8a3081df043c2eb830901de2602015c38f021e00a4477802b11a9035608280c7116e) (ReplayFast.packedGroup 6 0x604470803d024e075c471821711b10606466818111a6219c1d0803f11c6062446c81030366321410b41e38d3a05540b387f08397072c2228180839f062423541cb914e00c443340f784420b740ed80f68393089c0fc41c58312062a0c0c181118d06c60c481b083030bcc4338359119a236401888d302e3269c3ee804b00ad053e43388d902e2234a092c69d04d503ee20d80fb007e000c1c88395125a00f40b389f2823f17ac12a411582c2074c22041138bda00da084c1550df9034616883b0817706d415b833880df0d6417980b480af0d1415880a5146601ba025c0ff013e0d64179804b01f6034405d805681f71a8400140d18806012c1ac82f301a2015c00180e703fa24b401f40d1809615a44f140bb86920d3408487cc80970d6412b804b15ce2632025c35904ae0bcc02587dd1319012e1ac825700960d1c0c880ff0a062632025c04b06b2095c07f809505e61a2c60187d5017623145e7844f173e088205dc0ff05e60d6434580950faa300c341804b179e113c0e580578ad20c82025c35901fe0bcc070811f012a05fc068403780ce0712018c35f00961af40818a5d006e00c450e83eb089d00c601b804b06be044c3ee821d01f61af408187d5017602d408a80570326297422687ab0d52277c01885d10e2a1c6c333403780ae03ec0c9835f0096044c05a8115006e09542e887dd13be0872089c0570096040c1af834118c62eea07dc0570096040c1af8123179e019c0308bbb0fba086410e80a50322013441e407780c201be0dc812280af012c35e810306be269c34c8bbb0a062f3c11c81b913e9012e02582fd042a072446c404b80ae044c0a786b706be236402582ff01f60eac1988bfb069a0b3c03b84ab094601bc11e818080ef003c230406f892212ac03b83ac8097015c38088d9029e04941af82d100960ec4037405783ea015a0e4c14f06be1adc198812517f6300c27683d1100d015e0e4805700de053c5fd806106be073a02bc35f05fe0bf44038057039211a40a786b706be192c0378316839f08740f182528393053c1af81cf17f611940e4809b0439073e033814f0d2e0ecc04d847a8227073c0a786b700ce044c04d86e083c70b3c46c41cf88d201bc303405780ae23620a7c02f126e26340a788f3039e261c01f893707420e4c46c898b1242049c53f41cf805e24dc4c6858d0005053e0a7889b0afa23620a7c02f126e26340a788f300060bcc01789370ad2316a0a7c02f126e26341cf803e824b016c030880705fa2fea037c04513bd015602d8bf2808b0d7c2e885d312ca011431b88d2808b01140f988d2808b018402d80410fda0bfc5fd896b054a00bc498822d007e0e440228127170501061af82fd042a079c287814f05460aec16880ff18060d2433e8403152a09ba017c06f008200bc0e78250805f0104037805501f600bc03387ec80df0494081806e824b010409281e311b10496020835f0376049401b806f01f6201a0d2c3f9058101be1af806e82b3156c1dc406f951601ba050c2e704cd0156020835f04760184337834880830d7c050815902460694050805506be0184120804082b3069410c805502b1069602a80a103ca0d7c16386bb08520b020acc0ff068a1dec05240a182b2028202ac24b0432096c3648215034a01541af825102462f2407d8103014a026c4b08807007209cc23b425186be019c030825112c1096e364835f05b20f9408f424b834a0d7c17787dd0496016c030866f0c8a0d2434480fb01fe029440381d504b623620d2c35f05e2069412580a10686048a0d2c2f10d7606945e442f185fe019c17e805b0fd901561a88054858f0d7c12580a100c20102150c1b9034e029213cc07d007a000a0ebc003007e075c2c6839115321bea0c1c6b503161c740108183065109d633e871d0e42060e3258649056a060a10bc1b3040e192c0c54207837209cc00541f985ba085c07b41d78d3a000a0d0c24905d5057e124865e82b30b1c36440c9819603220a6ca2710de0d84432408d83f20bc2045c16103761102038c1af08bd008e1cd83a511c624ac01188a48077188c2f1402d82562312011c3a9050a008c24884990cee1fec03c8617090d008e1d4802304d201c40a6802d04f61b7c09a855700e601e433d803a805b0a1403d816b026604bc3fd803702b200b4149825d094e02fc05240718046051460c4023875201c423c8023095e09ec28a8513011616440468164811701c423c841b02be081a011c07108f20ea420d802313f618c40eb838504ea081a011c41b034201c41d4838504f2008a038c13500e209ea011c3a90046022c20d820680e30a1409980710ff5075e14283e905260a2c03c82650ff6308413d41c3849205f417540c38dc6070c06189408387238c15081c303ae077c46282cd07c617444b583d31109030e4d080c30543137415040c39342070c4b581df118a075c4d083a507c617b42e98597110a019c2ae80c312290af61f7866285430e9402780db0a520c4c01285930d81070e1d281c301b60c4a0e1c9c11032070a0d0c285128218c403983f103420fcc33c83a9040e0df409981350ff6056413d4207850a25041d481650aae081c47e82bd04f614e415042bd8b2a0a8600489a084a31af43378b350d4508ae15b827a804f009c44241cd82c22cfa013c96b004e0734360421b8bda)))) (q (q (q (ReplayFast.packedGroup 6 0x806100805c84d309a402e405f80be017200cc01900b90b962e7805c801b003402e42e18b86017216fc5e300b90b762d9805c85b30f2c02e42d7879a0172044c08900b90246048805c85ab31e402e4005800a0172169c67700b90a16142805c85a3122c02e42cf97520172166c5a900b903e607c805c858f167c02e42c5967e01720b1c16300b900ce019805c85872d3c02e42c195c6017215fcac300b90ac616b805c85530b1402e42a785860172143c28700b909f613e805c80f301e402e426184c20172148c29100b90a36146805c80f701ec02e428b85160172149c29300b90a8e30b805c83ff07fc02e427784ee017214fc2cf00b90a5e168805c85130b4c02e4281876a017213cc3c700b909be35a842284d70ebc02e4235846a01720f7c1ef00b901ce039805c84cf0b7c02e4235807a08d212ec25d00b90996144805c83e307c402e4263920200c445740238dc6008c53e40b78c3e02dc498414f829e017212fc64100b9096e12485e70cd109660dd8363039b073402e42578776017212ac50b1021094e1e0805c84a313dc02e424b84ca0172120c08f0d8108ee021886e8413187402e40a1815a2214021886f014208720f1c24903b60352050c0ad110a010c4378127033608244a386150142011c43440a1847a082409380a1027e076c43a40a18476059c431824110f6036c183823d041218540cd8947015a2214021886f024e19f4341869d0dee21fc5a6826309be199431986050c7a074c21f844306d60cfc1b7850510da118c0508a0d03c509061048615015a2214021886f024e0b6c0288874847b092443a423b8412066c4a380ad110a010c4378127046712d402e40ad82aa21d4124887b08b2042410440ab85da0f641cb86cb0002108443c80ad04660dd41ee80aa84671aac3db87af0241082615b8208843b26e402e42178c52017210ac621052d08260cd80bc811f1aa443d86a7110a0334047820910e9084e5a1805c811f1aa4353888510f61a3c0c481b3011d08260ed85a08407049c54f41fd936a01720fdcb9d10c907ce1db805c83d70f2402e41e98c4601720f2c0a507aa01720f1c6a90ea50766124812883af189c02e41c783d201720cec5eb03e60f4a07ac0f50f0206720e1c1fd00b9064e17281388317144c00541178d3a045a0c1c249081d05ee101805c82f307ac02e4157803a004c00d844c829f00f4529413b83e6017209cc139033604ea09cc97f02ce1c1a096c24903120c32094c2a10015048e12f805c822f00f42f941118a8a017207dc2d500b9032e3208816818b04b402e40b9854e1c7a05bc5e70d3a00f409380b904921be4334865f02ce0adc0cd82a9126a0a8454a863b027e160c0058281016e0b8405280370472026a05bc5e7012a02dc2ad833309f613f427c8123023a1a6c18a80cb165d02c612481db089102161e1805c81070b3402e4071849201c2040c6d1062101d636e830107d9017602e88cd10ce06ec46c88d3029e23240b0824904c60bac00584df05d21f8c11181db1642229a02ec07511c6017401f407580ea021446586db038a236203ac8d3018a0214465864902f609cc03a82e5035a254408488d880eb0bac38a83b880bb017404288cb10ce234c00188d911c606cc03a86490312081a03ac0851196106c058805d0006238c36d88d90d6a0e4438682f503660afc43380c502fa020c6118727070e18140ab8951010206b403a40c591b202c44708889074602144658867007e234c47186db031206cc062405d90ce2364469805d0bce0924088895108ae11fc224806701f5044605888e111a6179c46c80851196184c08488e3007e0e441d1870d11120bd4350823f0926045c3fa41098312076207dc1e50429017607d80b111c20214465841b07220e8c386813911120bd43508a8100ba0c9a07dc08511961b7c433803f11a6238c46c8189036a03160c582070c9102c6469814f119202c400188e30e5223741248aa70ba2174c3a680cd0bc2236426d89b08163021446582170daa049c0eb88e3056e066c4a881d911b102160a788c9016220cc467800111c202141c8837101f502160628833119e053c46480b1000223841ec82ed0d561ef44e983350412286c094841b010a238c3678729011e04240da8b80810b0bb4109829f010a17e40e382588213053c46486cf0e5207ec06688dd04662a9a082c193001503160a788c907b20bb405887bd13a61f5c4538833119e000447086ab066a082450d837108361b042e885d30b6a2a6446e88d30426238c3948b2510ce151c0f183ce80031aac1ec82ed0f7a274c19b87bf102a04a4365839700020ddc37386e902f20314082850d09420442058c14f11920f640588371171610840ca803f11c60424469411f86ca019c08f41098312092446c81b3001502c605882b906e2042415b819b02ce2544496803f11c605544698b810c76092433241098212238c09381d1000504260aa86cf02122e040da841b03062362084c1550d9e0dc420d80070df21a7c1e788670386234a058c14f119202c4470837110f20e4407dc6a5125a1a7c1b8827901f6238c0b38108842f049c0e84215829e2a9c464420d8492002a0f2c5d7114d049601e81248303058421e81e50875053e0a7818083f3083421d41e58352137a0e5c73107c2074c19c418190ce072c46e88cd11a6) (ReplayFast.packedGroup 6 0x25a4116832b0ba231242eb8029002a1b1464882e111d900a60b0838b0052033423484550212137c17c8c0c80ff06ec006405388b60442015c2e9065100a636c828e800f001c185802a800f049c01582b703a200a400a800303ae24c412480bb00a6049c01582b703a2001c06781db0cd1014e029812700560adc12f81c10651014e093802b056e1b4c12f817f030a0c3428f865b0d061be2015c02b0052005403f80c1035e05d40298095024e000c087830d126206140ed82f080ff00a400a802b00a6025403f80b880a702540158029002a049c0e8869d0c3e0274024819b02ea01fc0294095805200540158127012a1a7430f803d0df60e4401f80b70141025604a80bb824e07f204ac0dd0c2a049c368802b0176033c37d8685000e059c1898095049602441ef81371512097c14540958052005404085d3012a000c44888e8819f00a400a80810ba6049c1c88313019d037605d8249005200540158127018205d431280070b820e442e885ed019f07cc04ac029002a02042bd8003122e23a445781df019e03ac3cf87a5139e025205dc02b0175033e093816705a902ee01480150173000c498409785421afa040c0031275018e2e985d7117d00ae015808500c501fe093807e80c7025c09386150da200a404080070df61a04342867d0176033c07d80b9087e306c06e80a10132018c20c819103b211a45cf861502360aac2e440dd81f602ec05086150da2049c37d8681000e02e421f8c1b0d0a020404b80290132018c20c86830cfa08e41bd40cf81f6185436880bb024e1bec341867d0d0a1a040038081012e00a405c843f183622ec050809900c6063420c4063817210fc31883f30532199433482fb0c0a033c108838d00c6037408e40bb824e0b6c05680a08173074c14d8a44815b06ec5844097824e059c1e28c2c812b131c275859a80ff09240ed813e805700ac093821d033607f4478402b805608b40eb8127060e087411a808501f6059c0cd801d0026006c1028461089a0a4c050807f0166025c04a8ccb181900ae015819b043900ae526812705b6075c0288c0c8053075c01481050d9e00ac14c812d0c8e07140b8402b805202b40dd8105024e02ec05c819b003a004c00d844f089a00ac0b840b9824e00a405c80ad0d9e2a7c0e5818303c2137c05286650cd2033438d877b042104b601482990c8e1b3c093829d025a19f40f0826c81730b2c30040298d9e049c0eb8029033606bc562810f01720a840564029820a073c01481b3189d02e632180b90cc900a6082817d00521ad40b84029820a073c009801d003600a20bec1d70d9e049c0be41cf83ae1b3c09381b5056e05f6194802104ea0a7209cc01d0026006c05e8a4d089a044a096c6cf0e421c8c33e86510fe1041631d81270d9e09bc4b08127049204b430a8665020a07840e34105820a1c8a096c1270d9e09bc0b8812d0492049c367826f036a04e46274171856e066c6274139824e18940cd8665021e2b1405c863e8053113c2268029100d036634282f506020c0c0b8880903ca005409c817d01b2202a0bec303060205c40f280150d0a04e417a880902fa072620d81ce8273123424b84950282204409c81c901810796180830302e2113440381b3180d073e00482690065064e0a081928393050c33541a791d2002449f4171850201e4072817d02de059428c838105ea0f9c095c0fd019504865cf88c281fb0aec0f8826481470a0412e80ca80eb013c548403783d6230c11988bb10ca20bc458826b115a22d40b880ab1155007e0a886b50366002c19483e1053206bc00f402d8492073a013c28f002900960be81468047094c0a34015910a00b401b899b0bd2069c4b5898d028e019c10d817d08b6005408e810101fa0aec3fd824703c9005601388fd04062684011801502c225040958037133625ac02780670436115c22981a7028e05f4124898d0656217c06982951396079c2c2879f138200944e987c10a4204841dc892b04720ba405182bb014a105c13d80bf02ba01d20d3c01502c2250410189a1004e23f4095802301b62d8c294896b004a019c229821a806f25ac01388fd009e17b401b86c10ba60dcc4c640c38392116c2ee4015804e23f410189a1002a05f40d382a1028e0aec061899b045625aa123c1e714d108ae2f480670492086c02886670b460acc127401592d6019c2f680370492086c00582eb0952144c3f1827b057608e40c7809b023a00541764203946e080c4cd812b0656310c2e885d312d6019c124821b027e08ac18682eb030a0a8415d8410845712a411541c9846e0722101c03d0d3a049c101861f0bd20adc0cd827b0b060bbc381805303ce1c044c6825b01fa0b2412382a1148104ae442812b118a00c448a4319828a051a035ca7503be01aa18bc41b06ce289c45442c389be10fa113c5c5044d007e00f854080bb020c02e422787ea1b6c0a881d30e420c5c16141c9844e019c0e481dd0ce90c5e0f084de862b06bc0e34313852e01420b8c2f306b200c40b8431182c2060a185c2b704390b1615a82a083fb075c34f81fd03d61bec03e86d102ea02841b181bb0589009e013802c85f306bc18c42f184be075c33442ef8bd22a52176c039170908ce12b88ae833b1b44119405d833a0172065c0cb00b9015602a805c81a3034402e42e793e2017201dc03b00b9)) (q (ReplayFast.packedGroup 6 0xa094c5d10492047c0018081126a24dc2e98580823f184c2938157003a006c225847480c30194003817700c2058432c81a7047624c449b81ed0612174c2eb8081023e22ba030c06102a601940bb8513000e24fc09481bb041901860a981290a26092400581bb03b2027c0638065000e0c240c78937034e07b403085d702d622ba094c153018e14542898065012a1b144b086710206241464888ed025224c40c7c3a3007d054e43a80650086001c11d8883001221a4030808f03aa07a40c74065800e03bc0e481cf02de07842898517018e07640a980651105054e07781cf03920784289800700c209240a981a683c3073c329864d0392092407787e2839f03bc25781cf002a1a440a1813f0399073e0e480ef039e145c0f0802682a7054c00541e18d52026c43d811317a1073e25782a3189d054e0e9818502a507360ab80eb026e13fa0e4c4af02b603bc43a8961002a19342fe86530ca207320adc143027e303200ac0eb026e00520a9c161048a073c0e9408f811e04a612c887481ab004c0ab801d003611440a9408f82c2018412481db01f6199a030c061011e106c06a8b9f0299035632886530bfa193c32684af01aa056a047c061000e023c1b28129127e0484066817783d2000a094c061011e0d942fe84af039204a406381768253023c32781c900c219442578007168a144c28b851903c2079c0b7812883cf0c2401f85d7144d072632886530bfa193c32684af06a607220f0c6510c9e0e741d18917058e0b14005408f8bfa12bc00380bd0a26145c063823b110621bc032c6510ca617f4327864d095e182c29083a30dda206c3e2887b02b604dc0ca8bc50361018603080b1011e07a403286510ca617f4327864d095e000c0e6c16f03930a840adc00b0a261f8c606408f83d2018403285fd095e24d428985150391019643f886f0006023c4de80cc80c307a432985fd0c9a0c1c257800700c2078411681ef039a0acc0db80bd0a3221ac4378883000620a443880cd0156056c43a886d15560bdc03241e180c207a40f081b710de000c43281e5973e03320f0c353031e05ba030c1e90ca6193403082b306a605bc0e6818f80c60c22030c6530c9a0a84030818f039b07bc126418f83d2194432985fd0c9e1934257800b0a2627f452687e30d56062e62486c080c30a8432885fd0c9e12bc030822503160072030c2a10ca2193c32684af000e0afc03080a5039a07840c7824283c31944327800a839b039c0c58b44836f074c0e640dd81ba077414c8287036d077e18c8b0b088507760c48185014907562f6824902c228820e8c0670ac60bb410d41cf82de06920e5c143027e210a054c6a1013a02a20e4c523126d02c612b80b0838b04c40ba81b0838305143478143027e055c08641a384c2068c00c415f800e24fa0a3c073028d04d60ed815e80d3013c18384451276012403486c0803303cc1308019026a0e32048c133012102be0578193002a054c0758468837f01cc05f41a38d1e0752032c12d071a0e24156819f031a029415d806480430ca401081a3014906d610980a482d70aec27041418546071a034c9310bae01a2078c14101e1051e0b5814682d305a40a341a38346051a0b3c167028d06b60d6814680e701cc0a3407980f2051a072c0e5028d05760ae814681bf037c0a340e781ce051a09ac135028d04be0978146826704cc0a340938e0a024a0d9c7050ab5005638e801483631c8400a41ab8e3e00520d2c7230029066e0f0801482a3054400a4193869e00520c8c40700290636204801483130ffc00a418587fa00520c1c40b002905fe206801482fb0fd400a417587f600520b7c643002905b631d8014819b033400a41658e2e00520acc71b002905562028014828b09c400a41438db2005209fc6d7002904de35a801482631adc00a412d8db6005206bc0d705d502ee21580ba80af0cf402b40878052021a095c5e902d900661808018808b011423640418bd2010208fc1f7023d046e14b82d8820b0adc082411186ba0692087c23703b9036635081be814709e40a340898dfa1bec104817080f706d400a4059800e0e7c0a383a10722106c58d8285159a186c06c810f00b201ec05181930111028e1428133025e2044052807904ba03f203dc2850c3601cc03082c103560a7c0b280bf026a12944bf4059821e2b3420d8b1b073e051c1d08391060e064c06c82850c360164160808912fe04bc03d80a30149043e20d8b1b073e051c56680d907420a141c8830709221264125809105a604bc4088079025504261aa82f3063a07e41a6410582861b4c3aa40f7833e0a32079c281028d034e07980d30e7903be0c4801481d706cc00a40dd85b60584056402d8d262a9200bc017005a24945cf80dd002a1b1432e8145039103760a886db04e2089a016c017124a013c04080150d821b6c2eb8c49036200b41588648802f08b442a895301ba24ec00b8063154d037620d887f145e003206bc15502b101fe03f8080819f05bc0a340c182c203ba05dc66f08520a6433440b9820617ba058c35502c21a1c06b818080d308b40038249034e02e449b8373026202c423e845708b601a449a82e9077102e62c08936816f01ec0a34095800e25a2014c7cd06e603dc0ee85cd089e1a0c27185270c1d007e0a080070052005443a89610376007a014c309000e) (ReplayFast.packedGroup 6 0x74c0c281a5036a01ec15182170179015e07d8151087e062403081dc80a3095c0a881bb06c601e200fc1bb02a2062402b81dc802f001420d80171152219400483111169005e00b80050002007c028406582a206ec0e9816f034a018e075887a80a3054422281e5034a03ac479401f800200140a883d70312077426f81bd00a20e943fe801e80af0a6403280eb0251007e00f887b018221d2028c1e50532084c0a081fd00f623c200fc41b0012007c139840e802f00140a8841b0632008c0288057029a005c0ef405782a2008c18c805702a20c640c481dd09be077c1b181e500c30a64109814103fa01ec05e4051800a008c18c8151083601445cf806080a3008c18c815108360144030c8a910ca002402b8023063205440be81dd030a0082028c02306320544028805781f610fa028c14500460c64195815102fa06240ee818509be01cc221836b0042031c0d680cb03ca0a64155814101a9008603980cf028e037c09e8020800b001c002402781de01ba002c06300ae000401380eb000a047c14b80ef00a221d2002c00100ae018c013800501de03ac03080b500ca05bc06680a5009a07da002c02701de00c4075822d052e01440328005120a21144a180ab123501960dc819680a309240458050804f03bc43d8031004e262a030c297049201940284027804e0e8c29480e50ba603f44b04027804a03942e98061011e0a8c10b81a102b6009c60640a383de0d9405181f280ff03cc01281f9039e0aec052807304e61c92037c249019a01fc0b5400581d604dc0968015000a06c2031c15f01de015c49882490626023c151821700de24d2030c0cd05bd015e02b886500ae039c02b88af00c203bc03188ab117622d407580c480c714a41d186ab116a03f403186c081cb27e43604057821603bc02b80071316039405ac0b501d604dc00a86910286140c16881cd02020c52072c1210199019603282d100df01ec186405781ca000402b8061074614a40378b9f01fb092406681db026a199c305808f057227540ca81a080df258409b80eb0f561224482835900de040c2ff85ef0f1d039600085d9088a1b0435480e500e903160ec816f01f902d609f816d0029015e4378057126d01fe04f80c480af000422380eb00fe240417983590fba02d4573883d0ee605fc11080570099048e51b807d01d6005419482c503610186091806110c9048e030810b8216000208fc0a11105042e2ec824081fb060c0d240e7800e230a057c145027e02ba030c02501ce03f4077824900160bac0cd807b035a018409c816d038d03f645a80e7804a03bc073824905d6002c030819b04be071c0b78a33037e0292073c0fd0002039c2ec8aa7120a01bc4b040fd8002111447640f9825a0062072c4bf01d6334a03fc4890001001615a818d0149000643f800511ee001c4cc807f0001013e0e88310805b0d6c016808303cd00b60ba815106b600bc09881a903a60864545834b005a0bfc0e280eb02150006000804f006221fa000c90f161a0002045c08f0619000600288f710fe001c4cc80011922261c36180eb002a25940b781d881030d74045404f917e001447b8b0d10fe013c04086c104060326154825f018b066c0ec4081800a23dc027818a80f3110c00bc43d0312137a000c209083600040408b0c8003082443f8025083602040aa8017124a0004487813100f203140e58217035e0ce40cd8165038d0316104887f083602040aa8017124a000448780c9045a04c401281ab036205b40b780cd033601ec052825f108601cc062882d042103260c8887e80f306b40e582050361005e01280071332001447b80f3025a03e406480fd018e06b403c8843117e048c00b890e81930324072880081fb03cc0b480cf0266047a03cc0f3018e06b44218163049620041c28079025e03f20aac41b010221fc0128155124a0004487817f03060294039825f105a25920c8c031117d000620d8081000e2664195800082ab106c040800511ee21fc0128007133206340c88155014a243c0398017117e0a7c14c8724841324ec18c893b000e2664002800d11ed00661808018840b03ac4c3402b856e06ec015412982520baa002c0051276096443f41fd8672023c33241b5887e0a0c332411f80f22002025c1bd16f1001620d887f010206d4002804b130e2b9c0c180a501de0a8414c811e836b21fc0da88bf000b00144b241b5883602040fe8001124a0bd413581cf173e03bc09680cd028a0b9401381ab108606340da420381de08b42e88c4900c6092406686668003243c4a98855072e02ac62283d900022e7c2e88c49083e03bc12480cd191d07e6096818d03f1073e0968191039d07f64cc8003146e07f20fcc0f3025e0e220fbc19b18d507ce073831e83e303ac0d841ed86060c04404410d821a005423441eb8a221a644b485cd1315079e0ba81510881078603c80e5019d0426098817504ae04220e7c25d070d0726461896913162664061888283671a0c272808d089d05de099816882a7000c01f858d0722016411788fb14ce083c12a412980c2002c33285130366056205dc0bb0881047e075800a80c3018404782d080d301a4457408f80ca0c242e88061095e001c5a281290836058418c815304921f8c08f82230016137c03182390012023c4794153895e01841518c0c825304a44988c0d0c26))) (q (q (ReplayFast.packedGroup 6 0x1ec1ac801f012e32643f680b912c100c60ed807b06b20bcc00f8077012e020c64c8321009a09f4187844a8053000c011802910ea076c00f809700c6020c10b80bd028621ec27180a2805302c411d40238046000c0068031007600a4040804391f6063c474402980060034018803b010223a401f806d004a0e4402482e500fa078401480511012037c0bb403b801a000c0dd835d0092058401080fb01760262014c02911e50036011823b008621d2002c047013e00aa001c007000a008c01d800d000601744b481db00ba0164013893e80bb01fc0ed8059004e01a2001c05d045a000a02ec03b00b20034362805d1922240202ec03b001a017403fc6c51922241202ec03b001a1b1402e8c9110d500ee011800d11f623b40ed818f004e23a2006c00d0047008c024803a80470334077802102690036011800d11da0164498400d804601fc4b483190019014603b805080ff23b4011c023008601fc040c05900d101fe434808111e501f606381ad11e1010e0ed802782c2092407d80210cd1008e0118026807700ec33f8077019a03bc04481c08077051403b80cd01de0432013c0cd01de00ea011c0270046010c498806d8cda00fa021c0f300d9008e013802300d9009e02180a900fa009c4358883045a21bc4388829015621b203ec23100ee029403380f900fe1a14181807d0ce9029607c887b028a01dc0758373014e13fa021c0a90086016411d80a5126d016602c803e808708c44748043013a0084033824902260a5c15e824e81530c6405680a8815f092403540ad845a099c00140a980ba21a2028c08d003219fc0284017802e00aa000c127022e0002053c1b30001029606180008007000c0e440a381520002029c053000102861238000813f07fc000409d8276000202ec05d0001025e0e18000812b0b9c0004091829e0002047c25b000102360bc800080830104000408b824a000201ec03d0001022610a8000810f04ac000403b80760002014c029000102161528000810705ec0004081810e000203ec08d0001017e02f800080f703640004079820e000203bc09d000101d62c5800080e713c4000404980920002037c50f000101b616e800080d7046c000406584a20002031ca950001018616b800080af08fc0004051925e0002027c2cd000101362d580008097179c000404788b60002015c5af000100860f48000803f1a84000401b8d3a000200bc4570001004e2f58000800b0b8400040038b1a00060008017000a00840098003003e23a4457801b14be00cc012823a8043007c002800302bd007e00f801b0632008c00980fb02c20034221831710d1007e00d8023000e03ec0b088c3015a047a009c0050006004c00d88af014608ea009c01b04b2004c432401b800200145778047003e008412b801b000a000c432814d0055011e00d8874805706040db82b503a9008600080170036008443a801f00022194434826707c6174c0f14021823e006e00f82590002005c00f802103760034454801b11d9008600f8095000e006c461401f80420014001801f005623a40af802d8d8a3244131402b915e05340f780d11261008611d8004803f000400bc5d9002d006e1b381bb009d005e1848004802b0abc049401382c20d8416d81de80170c0c048400987c623a2002c009000a02140058009000a004c03e8151087a015c0d281ab048a2ac2009c00b000a05440ee81bd0512110a005c009000a002c1b380a080170024002800b06ba0282005c009000a054403e800b003e004c0428015002e06c433e819d02e1005e0a8819b048a0b0a00ac75506d5004e00580050376002403e800502a2021421f84df033606c433e81370111002e004807d000a05440c4842700160dac082869f008e1d5461c8151033a0b3c0ab81710026006c09b80eb089e1422005c00506c6002403e8151084e10b4217818503ba06240be841b0002005c010820712c200ac09b80150246087c00580b3005a1a0c37a84ff040201341f780ae805b0674182402187ae03ac03d890b14ea01d405388bb109a23cc035839901b61e7c3d3873d13a609fc4b0820b146609cc05f80d700da14840a5817301e9005e0b380208013001400b802d0096014400280170012054404184410376220a025c051000a005c0a881dd0096095c0028017001201440a881dd00960e440c283d7122623ec4c58883012e034c03b4051800a005c00483671105007e09b81f08013018400b800502a20b6c00481150882027c0b781a50506054416d8665034a03ac03d8141042e313a004c017000a0d9c00481d300a221d2004c00506ce0d840a8841b10d2002400f406180c200140ee81bd02a2065a030c01702b201ec00281890d7607740a882990cca084c0a080dd0179015e21e843b03520b8a028c16f03a9007e11e82ea802f005c0028151003e047c48981bb026205d41ae84410512137c15381eb01fe04440c382fd183d007e00b8005003e21ac0ba8065000a054408488690836018c030401f800a014400f805700de239202bc1bb02a2106c02b806080df03ec040406180120ca202bc1bb02a2066c07584df08820d74485401f8312137c00f4017800a054400b811f0376015c4b4898b026e03ac00581b10332050c09f897e80af07740a88969131603ac0744017800a005c12b805110ca05440f280fb00ae) (ReplayFast.packedGroup 4 0x4004800d002323a407688ae801b007c0fa829700c20d7c02080550895002600380010d52003400a8011173a000400480ef011a008407388ab105e22c405588ad04c20c040378229011e22d2004c01701de0084457800903ca0924025865e8023005c00f8001011a00441b480210052054c02c806d031e07b413080f3034608a41454029802e2efc0004015800200343548015000a038a004c017000211b400440058042012c002401580021fdc0768808801b000400f8017004207d404e829700c200a4225807100d6198c077802b002a019c00681130142007404d82a1009e04741c884fd007e069c1dc401580022eac22f828d09220052015c001003e123c24c845f0126019c0504029803e000404e805b006a03dc127401f80021aa40fd801f10ea03bc057401f8476005e01480010d52005c00f80e28053005c43a401f805e007a013c9df0001008e23689de803f000400b836703ea0b6c04e8061004209345d580f6803703b400040178096009a009c0970042012c02b802b000a112a006c09d0026085c00b4003977a0006001801f00020bcc00683590129000601d8003001a007c00081d7007a006c3e6807703b601e4039805300ea0234346844b0116043c273814911e624dc02c8a370326024413b8608803f000c01180290062)) (q (ReplayFast.packedGroup 3 0x4cc005802501be01f40b44005802e23a400a8017127e005c4748003001e005c00f822d00c20a5c038806b01de00cc016802480070014008800300b200a2001c005001a000a002c00100220014004801900b200740114019800a00240014011802e23a40088015803622ba008c00d002a000400b8010802b0014004c1f5003e0004010809d052e018408c8039033e03c4145815d051900160038009004200540028019005300ac00ec01f01de0084064808e8033005c046805900da00fc021826100320e4436f86dd052202dc00e4005801200a4002802b803e000402289de80530004004800d0d522e743fb4015802e) (ReplayFast.packedGroup 2 0x1004e000c0028009006e004c00380648003000c005805f00c2112c00f80870001002e042801e801311b4000400781c2007a002c5d70001000e003800100060014004801d001e03bc011806100e201aa004c017003e0164036804301e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479895 : (runProg 6 (evenMask 217) (s2479895,get4 s2479895 0) p2479895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h42 h44 h58 h60 h64 h106 h120 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u36 := (R u60 (R u44 (R u42 Z2237 42) 44) 60)
  have u12 := (R u60 (R u44 (R u42 Z2239 42) 44) 60)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,Z910,Z1590,(R u101 Z2738 101)⟩,⟨⟨(R Z296 u69 69),(R Z3955 u12 12),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1113,(R u37 Z1873 37),(R u121 Z2932 121)⟩,⟨⟨Z526,Z4035,Z526,Z526⟩,(R u121 Z1279 121),(R Z2218 u108 108),Z3209⟩,⟨⟨(R u71 Z736 71),Z4130,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1490,(R u121 Z2516 121),Z3472⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,Z958,(R (R Z1629 u28 28) u64 64),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z331 71),Z3975,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),(R u37 Z1913 37),(R u121 Z2981 121)⟩,⟨⟨(R Z596 u108 108),(R Z4057 u43 43),(R Z596 u108 108),(R Z596 u108 108)⟩,Z1336,Z2329,Z3260⟩,⟨⟨Z787,Z4167,Z787,Z787⟩,Z1513,Z2584,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1002,Z1657,(R u120 Z2839 120)⟩,⟨⟨Z387,Z3994,Z387,Z387⟩,Z1209,(R u101 (R u71 Z1997 71) 101),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z652,Z4078,Z652,Z652⟩,Z1378,(R Z2380 u106 106),Z3320⟩,⟨Z808,Z1540,Z2620,Z3616⟩⟩,⟨⟨⟨Z184,Z3938,Z184,Z184⟩,Z1054,(R Z1763 u106 106),(R u120 Z2907 120)⟩,⟨⟨Z469,(R Z4015 u22 22),Z469,Z469⟩,Z1229,(R u57 (R u42 Z2074 42) 57),Z3155⟩,⟨⟨Z697,(R (R Z4106 u36 36) u43 43),Z697,Z697⟩,Z1431,Z2463,Z3385⟩,⟨(R Z887 u22 22),Z1558,(R u120 Z2679 120),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,Z1595,Z2748⟩,⟨⟨(R u7 Z312 7),(R Z3961 u22 22),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1123,(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121)⟩,⟨⟨Z540,Z4040,Z540,Z540⟩,(R Z1309 u28 28),Z2222,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z745 71),(R Z4142 u43 43),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1496,(R u121 Z2529 121),Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3895 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,Z1634,(R u120 Z2795 120)⟩,⟨⟨(R u7 Z339 7),Z3981,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),(R u101 Z1936 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z620 u5 5),Z4063,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1340,(R u42 Z2348 42),(R u120 Z3292 120)⟩,⟨Z794,Z1528,Z2590,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3919,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1011,(R u37 (R u1 Z1678 1) 37),Z2850⟩,⟨⟨(R u65 Z418 65),(R Z4000 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u120 Z1215 120),Z2048,(R u57 Z3111 57)⟩,⟨⟨Z674,Z4084,Z674,Z674⟩,Z1388,Z2409,Z3325⟩,⟨(R u1 Z827 1),Z1544,Z2643,Z3647⟩⟩,⟨⟨⟨Z188,(R Z3942 u12 12),Z188,Z188⟩,Z1067,Z1813,(R u120 Z2911 120)⟩,⟨⟨Z480,Z4019,Z480,Z480⟩,(R u57 Z1244 57),(R u44 (R u42 Z2118 42) 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z701,(R Z4112 u36 36),Z701,Z701⟩,(R Z1442 u124 124),Z2471,Z3422⟩,⟨Z895,Z1564,(R u120 Z2686 120),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,Z1601,(R (R Z2776 u22 22) u56 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3965,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1127,(R u101 Z1892 101),(R u121 Z2940 121)⟩,⟨⟨Z578,Z4045,Z578,Z578⟩,(R Z1313 u58 58),(R u37 Z2294 37),Z3245⟩,⟨⟨(R u71 Z751 71),(R Z4148 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1500,Z2545,Z3512⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3900,(R u65 Z65 65),(R u65 Z65 65)⟩,Z977,Z1639,Z2799⟩,⟨⟨(R u71 Z362 71),Z3985,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),(R u101 Z1940 101),(R u57 Z3014 57)⟩,⟨⟨Z629,(R Z4067 u36 36),Z629,Z629⟩,Z1361,Z2365,(R u120 Z3299 120)⟩,⟨Z798,Z1532,Z2594,Z3577⟩⟩,⟨⟨⟨Z153,(R Z3925 u48 48),Z153,Z153⟩,Z1020,(R u101 (R u65 Z1704 65) 101),(R u120 Z2888 120)⟩,⟨⟨Z436,(R Z4004 u22 22),Z436,Z436⟩,(R u120 Z1221 120),(R u120 Z2053 120),(R u121 Z3136 121)⟩,⟨⟨Z682,(R Z4090 u48 48),Z682,Z682⟩,Z1392,Z2415,Z3333⟩,⟨(R u65 Z849 65),Z1549,Z2647,Z3670⟩⟩,⟨⟨⟨Z285,(R Z3946 u12 12),Z285,Z285⟩,(R Z1075 u69 69),Z1847,(R u57 Z2923 57)⟩,⟨⟨(R Z491 u106 106),Z4024,(R Z491 u106 106),(R Z491 u106 106)⟩,(R u57 Z1251 57),(R u44 (R u42 Z2128 42) 44),Z3193⟩,⟨⟨(R u7 Z707 7),(R Z4118 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1447,(R Z2484 u108 108),Z3430⟩,⟨Z902,Z1581,Z2700,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,Z1605,Z2784⟩,⟨⟨(R u71 Z322 71),Z3970,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),(R u101 Z1901 101),(R u121 Z2944 121)⟩,⟨⟨Z586,Z4052,Z586,Z586⟩,Z1328,(R u101 Z2311 101),Z3253⟩,⟨⟨Z772,Z4156,Z772,Z772⟩,Z1506,(R Z2563 u58 58),Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3905,(R u65 Z70 65),(R u65 Z70 65)⟩,Z998,Z1653,(R u120 Z2833 120)⟩,⟨⟨(R u71 Z368 71),Z3989,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1182,(R u37 (R u7 Z1971 7) 37),(R u121 Z3039 121)⟩,⟨⟨Z644,(R Z4072 u48 48),Z644,Z644⟩,(R Z1365 u28 28),Z2375,Z3306⟩,⟨Z802,Z1536,Z2615,Z3596⟩⟩,⟨⟨⟨Z180,Z3929,Z180,Z180⟩,(R (R Z1046 u5 5) u22 22),Z1751,(R u120 Z2900 120)⟩,⟨⟨Z457,(R (R Z4009 u22 22) u43 43),Z457,Z457⟩,Z1225,(R u120 Z2057 120),(R u121 Z3143 121)⟩,⟨⟨Z687,Z4100,Z687,Z687⟩,Z1423,Z2427,Z3341⟩,⟨Z866,Z1554,(R u60 Z2662 60),Z3712⟩⟩,⟨⟨⟨Z290,(R Z3950 u12 12),Z290,Z290⟩,Z1108,Z1867,(R u57 Z2928 57)⟩,⟨⟨Z520,Z4029,Z520,Z520⟩,(R u121 Z1271 121),Z2207,Z3205⟩,⟨⟨(R u7 Z716 7),Z4122,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1471,Z2488,Z3452⟩,⟨Z906,Z1585,(R u37 Z2716 37),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,Z911,Z1591,(R u101 Z2740 101)⟩,⟨⟨(R u7 Z304 7),(R Z3958 u12 12),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1117,(R u37 Z1879 37),(R u121 Z2933 121)⟩,⟨⟨Z529,Z4037,Z529,Z529⟩,(R u121 Z1280 121),(R Z2219 u108 108),Z3210⟩,⟨⟨(R u71 Z739 71),Z4131,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1493,(R u121 Z2519 121),Z3473⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,Z961,(R (R Z1631 u28 28) u64 64),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z332 71),Z3978,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1158 71),(R u101 Z1932 101),(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R Z597 u108 108),(R Z4058 u48 48),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1337,(R u42 Z2335 42),Z3261⟩,⟨Z788,Z1516,Z2586,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3914,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1004,Z1658,(R u120 Z2841 120)⟩,⟨⟨(R u1 Z389 1),Z3997,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1210,(R u101 (R u71 Z1999 71) 101),Z3105⟩,⟨⟨Z656,(R Z4079 u36 36),Z656,Z656⟩,Z1381,(R Z2381 u106 106),Z3321⟩,⟨(R u1 Z814 1),Z1541,Z2639,Z3618⟩⟩,⟨⟨⟨Z185,(R Z3939 u12 12),Z185,Z185⟩,Z1056,Z1765,(R u120 Z2908 120)⟩,⟨⟨Z472,(R Z4016 u22 22),Z472,Z472⟩,Z1235,(R u121 Z2102 121),Z3158⟩,⟨⟨Z698,(R (R Z4107 u36 36) u48 48),Z698,Z698⟩,Z1432,Z2464,Z3386⟩,⟨Z891,Z1560,(R u120 Z2680 120),Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z922,Z1597,Z2753⟩,⟨⟨(R u7 Z314 7),Z3962,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1124,(R u101 Z1889 101),(R u121 Z2937 121)⟩,⟨⟨Z541,(R Z4042 u43 43),Z541,Z541⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),(R Z3234 u64 64)⟩,⟨⟨(R u71 Z746 71),(R Z4145 u43 43),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1497,(R u121 Z2532 121),Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3896 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,Z1636,Z2796⟩,⟨⟨(R u7 Z340 7),Z3982,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),(R u101 Z1937 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z621 u5 5),Z4064,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1341,Z2349,Z3293⟩,⟨Z795,Z1529,Z2591,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3920,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1017,(R u101 (R u65 Z1692 65) 101),Z2858⟩,⟨⟨(R u65 Z421 65),(R Z4001 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u120 Z1217 120),(R u120 Z2049 120),(R u57 Z3112 57)⟩,⟨⟨Z678,(R Z4087 u43 43),Z678,Z678⟩,Z1389,Z2411,Z3327⟩,⟨(R u65 Z840 65),Z1545,Z2644,Z3661⟩⟩,⟨⟨⟨Z190,(R Z3943 u12 12),Z190,Z190⟩,(R Z1070 u69 69),Z1814,(R u57 Z2919 57)⟩,⟨⟨Z483,Z4021,Z483,Z483⟩,(R u57 Z1245 57),(R u44 (R u42 Z2119 42) 44),(R Z3183 u58 58)⟩,⟨⟨Z702,(R Z4113 u36 36),Z702,Z702⟩,(R Z1444 u124 124),Z2476,Z3424⟩,⟨Z897,Z1566,Z2689,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,Z1602,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z319 71),Z3967,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1128,(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨⟨Z580,Z4048,Z580,Z580⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2304 101),Z3246⟩,⟨⟨Z754,(R Z4151 u48 48),Z754,Z754⟩,Z1501,Z2553,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3901 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z992 u28 28),Z1641,Z2806⟩,⟨⟨(R u71 Z364 71),Z3986,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1174 71),(R u101 Z1941 101),(R u121 Z3036 121)⟩,⟨⟨Z631,Z4068,Z631,Z631⟩,(R Z1362 u28 28),Z2369,Z3300⟩,⟨Z799,Z1533,Z2595,Z3579⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z3926 u48 48),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1021,Z1712,(R u120 Z2889 120)⟩,⟨⟨Z440,(R (R Z4005 u22 22) u36 36),Z440,Z440⟩,Z1222,(R u120 Z2054 120),(R u121 Z3137 121)⟩,⟨⟨Z683,Z4091,Z683,Z683⟩,Z1393,Z2418,Z3335⟩,⟨(R u65 Z856 65),Z1550,(R u60 Z2649 60),Z3690⟩⟩,⟨⟨⟨Z287,(R Z3947 u12 12),Z287,Z287⟩,Z1103,Z1848,(R u57 Z2924 57)⟩,⟨⟨Z493,(R Z4026 u43 43),Z493,Z493⟩,(R u121 Z1265 121),(R u44 (R u42 Z2130 42) 44),Z3194⟩,⟨⟨(R u7 Z710 7),(R Z4119 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1450,Z2485,Z3443⟩,⟨Z903,Z1582,(R u37 Z2703 37),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,Z1606,Z2786⟩,⟨⟨(R u71 Z327 71),(R Z3972 u43 43),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),(R u101 (R Z1904 u69 69) 101),(R u121 Z2945 121)⟩,⟨⟨Z593,(R Z4053 u36 36),Z593,Z593⟩,Z1330,(R u101 Z2313 101),Z3257⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4157,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,Z1507,(R Z2565 u58 58),Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3906,(R u65 Z71 65),(R u65 Z71 65)⟩,Z999,Z1654,(R u120 Z2834 120)⟩,⟨⟨(R u71 Z369 71),(R Z3991 u43 43),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1187,(R u37 (R u7 Z1973 7) 37),(R u121 Z3040 121)⟩,⟨⟨(R Z647 u69 69),Z4073,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1366 u28 28),(R Z2376 u106 106),(R u120 Z3310 120)⟩,⟨Z803,Z1537,Z2616,Z3613⟩⟩,⟨⟨⟨Z181,Z3930,Z181,Z181⟩,Z1050,Z1754,(R u120 Z2901 120)⟩,⟨⟨(R u42 Z459 42),(R (R Z4010 u22 22) u48 48),(R u42 Z459 42),(R u42 Z459 42)⟩,(R u120 Z1226 120),Z2059,(R u121 Z3144 121)⟩,⟨⟨Z689,Z4102,Z689,Z689⟩,Z1425,Z2430,Z3353⟩,⟨Z873,Z1555,(R u120 Z2674 120),Z3713⟩⟩,⟨⟨⟨Z293,(R (R Z3952 u12 12) u43 43),Z293,Z293⟩,Z1109,(R Z1868 u108 108),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z522,Z4032,Z522,Z522⟩,(R u121 Z1274 121),Z2213,Z3206⟩,⟨⟨(R u7 Z720 7),Z4123,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1472,(R u57 Z2490 57),Z3454⟩,⟨Z907,Z1586,(R u37 Z2719 37),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,Z914,Z1592,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z305 7),(R Z3959 u12 12),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1121,(R u37 Z1880 37),(R u121 Z2934 121)⟩,⟨⟨Z535,(R Z4038 u36 36),Z535,Z535⟩,Z1282,(R Z2220 u108 108),Z3211⟩,⟨⟨(R u71 Z740 71),(R (R Z4140 u43 43) u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1494,(R u121 Z2523 121),Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,Z964,(R (R Z1632 u28 28) u64 64),(R u120 Z2793 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3979,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),(R u101 Z1933 101),Z2999⟩,⟨⟨(R Z598 u108 108),Z4059,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1338,Z2339,Z3262⟩,⟨Z790,Z1519,Z2588,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3915 u36 36),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1005,(R u37 (R u1 Z1666 1) 37),Z2843⟩,⟨⟨(R u1 Z398 1),Z3998,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1212 120),(R u101 (R u71 Z2000 71) 101),(R u57 Z3106 57)⟩,⟨⟨Z661,(R Z4080 u36 36),Z661,Z661⟩,Z1384,Z2382,Z3322⟩,⟨(R u1 Z817 1),Z1542,Z2641,Z3619⟩⟩,⟨⟨⟨Z186,(R Z3940 u12 12),Z186,Z186⟩,Z1058,(R (R Z1787 u36 36) u43 43),(R u120 Z2909 120)⟩,⟨⟨Z477,Z4017,Z477,Z477⟩,(R u57 Z1239 57),(R u121 Z2106 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z699,(R Z4108 u36 36),Z699,Z699⟩,Z1434,Z2465,Z3388⟩,⟨Z892,Z1562,Z2683,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,Z1598,Z2758⟩,⟨⟨(R u7 Z315 7),Z3963,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1125,(R u101 Z1890 101),(R u121 Z2938 121)⟩,⟨⟨Z573,(R Z4043 u48 48),Z573,Z573⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2285 37),(R Z3235 u64 64)⟩,⟨⟨(R u71 Z748 71),(R Z4146 u43 43),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1498,Z2541,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3898,(R u65 Z63 65),(R u65 Z63 65)⟩,Z970,Z1637,Z2797⟩,⟨⟨(R u7 Z342 7),Z3983,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1169 71),(R u101 Z1938 101),(R u57 Z3010 57)⟩,⟨⟨(R Z625 u5 5),Z4065,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1355,Z2358,Z3294⟩,⟨Z796,Z1530,Z2592,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3923 u43 43),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1018,(R u101 (R u65 Z1698 65) 101),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z422 65),(R Z4002 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1219,Z2050,(R u57 Z3118 57)⟩,⟨⟨Z679,(R Z4088 u43 43),Z679,Z679⟩,Z1390,Z2412,Z3328⟩,⟨(R u65 Z843 65),Z1546,Z2645,Z3663⟩⟩,⟨⟨⟨Z247,(R Z3944 u12 12),Z247,Z247⟩,(R Z1072 u69 69),Z1817,(R u57 Z2920 57)⟩,⟨⟨(R Z488 u106 106),(R Z4022 u36 36),(R Z488 u106 106),(R Z488 u106 106)⟩,(R u57 Z1248 57),(R u44 (R u42 Z2121 42) 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z703,(R Z4116 u43 43),Z703,Z703⟩,(R Z1445 u124 124),(R Z2482 u108 108),Z3425⟩,⟨Z899,Z1568,(R u120 Z2692 120),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,Z1603,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z320 71),(R Z3968 u36 36),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),(R u101 Z1898 101),(R u121 Z2942 121)⟩,⟨⟨Z583,Z4049,Z583,Z583⟩,Z1325,(R u101 Z2307 101),Z3247⟩,⟨⟨Z758,(R Z4152 u48 48),Z758,Z758⟩,Z1503,Z2554,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3902 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z994 u28 28),Z1642,Z2817⟩,⟨⟨(R u71 Z365 71),(R Z3987 u36 36),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1175 71),Z1957,(R u121 Z3037 121)⟩,⟨⟨Z635,Z4069,Z635,Z635⟩,(R Z1363 u28 28),Z2370,(R u120 Z3304 120)⟩,⟨Z800,Z1534,Z2601,Z3589⟩⟩,⟨⟨⟨Z178,Z3927,Z178,Z178⟩,Z1022,(R u42 Z1732 42),(R u120 Z2896 120)⟩,⟨⟨Z446,(R Z4006 u22 22),Z446,Z446⟩,(R u120 Z1223 120),Z2055,(R u121 Z3138 121)⟩,⟨⟨Z684,Z4092,Z684,Z684⟩,Z1421,Z2420,Z3337⟩,⟨Z859,Z1551,Z2651,Z3708⟩⟩,⟨⟨⟨Z288,(R (R Z3948 u12 12) u36 36),Z288,Z288⟩,Z1105,(R Z1865 u108 108),(R u57 Z2925 57)⟩,⟨⟨(R Z514 u12 12),(R Z4027 u48 48),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u121 Z1268 121),(R u44 (R u42 Z2132 42) 44),Z3201⟩,⟨⟨(R u7 Z713 7),Z4120,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1469,(R Z2486 u108 108),Z3445⟩,⟨Z904,Z1583,(R u37 Z2706 37),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,(R Z1627 u28 28),Z2788⟩,⟨⟨(R u71 Z328 71),(R Z3973 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1141 7),Z1905,(R u121 Z2977 121)⟩,⟨⟨(R Z594 u108 108),Z4054,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1331,(R u101 Z2317 101),Z3258⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4160,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,Z1510,(R Z2566 u58 58),Z3550⟩⟩,⟨⟨⟨Z87,Z3908,Z87,Z87⟩,Z1000,Z1655,(R u120 Z2836 120)⟩,⟨⟨(R u71 Z370 71),(R Z3992 u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1199,(R u37 (R u7 Z1974 7) 37),(R u121 Z3041 121)⟩,⟨⟨(R Z649 u69 69),Z4074,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1372,(R Z2377 u106 106),Z3317⟩,⟨Z804,Z1538,Z2618,Z3614⟩⟩,⟨⟨⟨Z182,Z3936,Z182,Z182⟩,Z1051,Z1757,(R u120 Z2905 120)⟩,⟨⟨(R u42 Z460 42),(R Z4011 u22 22),(R u42 Z460 42),(R u42 Z460 42)⟩,(R u120 Z1227 120),Z2064,(R u121 Z3149 121)⟩,⟨⟨Z695,(R Z4103 u36 36),Z695,Z695⟩,Z1426,Z2432,Z3382⟩,⟨Z878,Z1556,Z2676,Z3753⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z3953 u12 12) u48 48),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1111,(R Z1869 u108 108),(R u121 Z2930 121)⟩,⟨⟨Z523,Z4033,Z523,Z523⟩,(R u121 Z1276 121),Z2214,Z3207⟩,⟨⟨(R u7 Z722 7),Z4128,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1487,(R u57 Z2499 57),Z3456⟩,⟨Z908,Z1588,(R u101 Z2729 101),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,Z915,Z1594,(R u101 Z2746 101)⟩,⟨⟨(R u7 Z306 7),Z3960,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1122,(R u37 Z1885 37),(R u121 Z2935 121)⟩,⟨⟨Z538,Z4039,Z538,Z538⟩,Z1288,(R Z2221 u108 108),(R Z3232 u64 64)⟩,⟨⟨(R u71 Z742 71),(R Z4141 u43 43),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1495,(R u121 Z2525 121),Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,Z966,Z1633,(R u120 Z2794 120)⟩,⟨⟨Z334,(R Z3980 u22 22),Z334,Z334⟩,(R u71 Z1163 71),(R u101 Z1934 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,Z1339,(R u42 Z2346 42),Z3263⟩,⟨Z791,Z1527,Z2589,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3916 u36 36),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1007,(R u37 (R u1 Z1677 1) 37),Z2845⟩,⟨⟨(R u65 Z415 65),(R Z3999 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1213,(R (R (R Z2032 u36 36) u48 48) u56 56),(R u57 Z3110 57)⟩,⟨⟨Z673,Z4083,Z673,Z673⟩,Z1385,(R (R Z2404 u43 43) u48 48),Z3324⟩,⟨(R u1 Z823 1),Z1543,Z2642,Z3620⟩⟩,⟨⟨⟨Z187,(R (R Z3941 u12 12) u22 22),Z187,Z187⟩,Z1060,Z1799,(R u120 Z2910 120)⟩,⟨⟨Z478,Z4018,Z478,Z478⟩,(R u57 Z1242 57),(R u121 Z2109 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z700,(R Z4109 u36 36),Z700,Z700⟩,Z1437,Z2470,Z3397⟩,⟨Z894,Z1563,(R u120 Z2685 120),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z938,Z1600,Z2770⟩,⟨⟨(R u7 Z316 7),Z3964,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1126,(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨⟨Z577,Z4044,Z577,Z577⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2291 37),(R Z3236 u64 64)⟩,⟨⟨(R u71 Z749 71),(R Z4147 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1499,Z2542,Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3899,(R u65 Z64 65),(R u65 Z64 65)⟩,Z971,Z1638,Z2798⟩,⟨⟨Z360,Z3984,Z360,Z360⟩,(R u71 Z1171 71),(R u101 Z1939 101),(R u57 Z3012 57)⟩,⟨⟨Z628,Z4066,Z628,Z628⟩,Z1358,Z2359,(R u120 Z3298 120)⟩,⟨Z797,Z1531,Z2593,Z3575⟩⟩,⟨⟨⟨Z141,(R Z3924 u43 43),Z141,Z141⟩,Z1019,(R u101 (R u65 Z1703 65) 101),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z424 65),(R Z4003 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1220,(R u120 Z2051 120),(R u121 Z3132 121)⟩,⟨⟨Z680,(R Z4089 u48 48),Z680,Z680⟩,Z1391,Z2414,Z3331⟩,⟨(R u65 Z845 65),Z1547,Z2646,Z3665⟩⟩,⟨⟨⟨Z284,(R Z3945 u12 12),Z284,Z284⟩,(R Z1073 u69 69),Z1845,(R u57 Z2922 57)⟩,⟨⟨(R Z490 u106 106),Z4023,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u57 Z1250 57),(R u42 Z2124 42),Z3188⟩,⟨⟨Z704,(R Z4117 u43 43),Z704,Z704⟩,(R Z1446 u124 124),(R Z2483 u108 108),Z3427⟩,⟨Z901,Z1580,(R Z2697 u124 124),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,Z1604,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z321 71),Z3969,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),(R u101 Z1899 101),(R u121 Z2943 121)⟩,⟨⟨Z584,Z4050,Z584,Z584⟩,Z1326,(R u101 Z2310 101),Z3251⟩,⟨⟨Z761,Z4153,Z761,Z761⟩,Z1504,Z2557,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3904,(R u65 Z69 65),(R u65 Z69 65)⟩,Z997,Z1643,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z366 71),Z3988,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1177,(R u37 (R u7 Z1962 7) 37),(R u121 Z3038 121)⟩,⟨⟨Z637,(R Z4071 u43 43),Z637,Z637⟩,(R Z1364 u28 28),Z2371,(R u120 Z3305 120)⟩,⟨Z801,Z1535,Z2607,Z3593⟩⟩,⟨⟨⟨Z179,Z3928,Z179,Z179⟩,Z1023,Z1750,(R u120 Z2899 120)⟩,⟨⟨(R u42 Z450 42),(R Z4007 u22 22),(R u42 Z450 42),(R u42 Z450 42)⟩,(R u120 Z1224 120),(R u120 Z2056 120),(R u121 Z3142 121)⟩,⟨⟨Z685,Z4094,Z685,Z685⟩,Z1422,Z2424,Z3339⟩,⟨Z864,Z1553,(R u60 Z2656 60),Z3710⟩⟩,⟨⟨⟨Z289,(R Z3949 u12 12),Z289,Z289⟩,Z1107,(R Z1866 u108 108),(R u57 Z2927 57)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4028,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R u121 Z1270 121),(R (R u42 Z2142 42) u58 58),Z3203⟩,⟨⟨(R u7 Z714 7),Z4121,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1470,(R Z2487 u108 108),Z3449⟩,⟨Z905,Z1584,(R u37 Z2710 37),Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z956,(R (R Z1628 u28 28) u64 64),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z330 71),Z3974,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1145 7),(R u37 Z1911 37),(R u121 Z2979 121)⟩,⟨⟨(R Z595 u108 108),Z4055,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1335,Z2325,Z3259⟩,⟨⟨Z785,Z4161,Z785,Z785⟩,Z1512,(R Z2567 u58 58),Z3563⟩⟩,⟨⟨⟨Z88,Z3909,Z88,Z88⟩,Z1001,Z1656,(R u120 Z2837 120)⟩,⟨⟨Z386,Z3993,Z386,Z386⟩,(R (R Z1205 u22 22) u56 56),(R u101 (R u71 Z1988 71) 101),(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R Z651 u69 69),Z4077,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1373,(R Z2378 u106 106),Z3319⟩,⟨Z805,Z1539,Z2619,Z3615⟩⟩,⟨⟨⟨Z183,Z3937,Z183,Z183⟩,Z1053,(R Z1760 u106 106),(R u120 Z2906 120)⟩,⟨⟨Z467,(R Z4012 u22 22),Z467,Z467⟩,(R u120 Z1228 120),(R u57 (R u42 Z2070 42) 57),(R u121 Z3150 121)⟩,⟨⟨Z696,(R Z4104 u36 36),Z696,Z696⟩,Z1428,Z2434,Z3384⟩,⟨Z879,Z1557,Z2677,Z3754⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3954 u12 12),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1112,(R Z1870 u108 108),(R u121 Z2931 121)⟩,⟨⟨Z525,Z4034,Z525,Z525⟩,(R u121 Z1277 121),(R Z2217 u108 108),Z3208⟩,⟨⟨(R u71 Z733 71),Z4129,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1489,(R u57 Z2503 57),Z3469⟩,⟨Z909,Z1589,(R u101 Z2736 101),Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479895 ok2479895)
