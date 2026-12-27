import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2472821 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 102266661453876) (lf 141839281831940) (lf 141839281831940)) (lf 127005875298467) (lf 1153027620231119024) (lf 13577312604388730732592)) (node (lf 5436219409) (lf 11879702699) (lf 135254830104726) (lf 14020088513050138345532)) (node (lf 102815008792731) (lf 12550824099) (lf 13134550210374361710628) (lf 3326245)) (node (lf 2617548835) (lf 68723570860061) (lf 68727060930661) (lf 3359079))) (node (node (node (lf 11074084997) (lf 105565599039546) (lf 11074084997) (lf 11074084997)) (lf 6789194545579406164104) (lf 14027382981) (lf 811059)) (node (lf 1812127763) (lf 35737416605737) (lf 9224371956933029675162) (lf 141304358887647)) (node (lf 85837127663781805736230924) (lf 11437512784544503578646) (lf 131407143526567) (lf 3391797)) (node (lf 29140078338083) (lf 35738356211759) (lf 139104127639725) (lf 3391859))) (node (node (node (lf 11342520453) (lf 126459138850916) (lf 11342520453) (lf 11342520453)) (lf 1053937981860438178) (lf 15705260236) (lf 974903)) (node (lf 10537312389) (lf 132504104607919) (lf 8523604059) (lf 141304291786944)) (node (lf 6375612447) (lf 12416639145) (lf 7047258153) (lf 3375425)) (node (lf 99517413499043) (lf 106115691405471) (lf 1957999) (lf 3539325))) (node (node (lf 112711552966797) (lf 130304007577741) (lf 14832738445) (lf 8523833451)) (node (lf 12416458903) (lf 1466419) (lf 6778806307) (lf 3244303)) (node (lf 1318945) (lf 102816351084699) (lf 7449960491) (lf 3244363)) (node (lf 1368103) (lf 9371810785588751548574) (lf 140203907735727) (lf 100066832859176)))) (node (node (node (node (lf 10872832132) (lf 126455917625396) (lf 10872832132) (lf 10872832132)) (lf 1035927981128999074) (lf 1153027619828400288) (lf 141303419363505)) (node (lf 10805715081) (lf 11745452199) (lf 1794139) (lf 140754468946156)) (node (lf 120409073901723) (lf 1387141674136125476) (lf 1062977070778040516) (lf 3375401)) (node (lf 87650737709102135901454371) (lf 35738221912093) (lf 68727060930605) (lf 3178861))) (node (node (node (lf 13221601413) (lf 138550948364346) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123400) (lf 15637979273) (lf 2023635)) (node (lf 14161191059) (lf 62126769446957) (lf 8389369933) (lf 140203773386943)) (node (lf 88521223348365) (lf 105015642841255) (lf 9076843046387410583718) (lf 3359031)) (node (lf 29139809902597) (lf 69823350956063) (lf 139104396091597) (lf 3424633))) (node (node (node (lf 1384585) (lf 131956831289446) (lf 1384585) (lf 1384585)) (lf 26941055131685) (lf 6241755205) (lf 17114783975)) (node (lf 810733704834072708) (lf 106114751766673) (lf 139652943790238) (lf 3227907)) (node (lf 4228112407) (lf 12953526441) (lf 128108608659625) (lf 3506497)) (node (lf 95119098552453) (lf 140200686117047) (lf 62129856897071) (lf 3441023))) (node (node (lf 918828892453707908) (lf 8707655931444491223180) (lf 7583965201) (lf 16980599019)) (node (lf 828750302433935496) (lf 3557187603) (lf 15504023779) (lf 3178773)) (node (lf 4362346525) (lf 1126004372998078618) (lf 15906726059) (lf 3244381)) (node (lf 56628540153895) (lf 1581121) (lf 140203773452463) (lf 125355600674856)))) (node (node (node (node (lf 4630585349) (lf 102266795671606) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 15369609413) (lf 9445818464107209818288)) (node (lf 14027071633) (lf 16040452263) (lf 6376087579) (lf 2089087)) (node (lf 1286173) (lf 101167217918116) (lf 1062977070777794724) (lf 3522857)) (node (lf 11476983971) (lf 68723570810925) (lf 68726792233005) (lf 3309935))) (node (node (node (lf 7231862348606289805445) (lf 131954281152576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438613270563) (lf 127556637982856) (lf 2056371)) (node (lf 7748434236364146507923) (lf 62126769446929) (lf 12839492372788972978204) (lf 9445881521099197104318)) (node (lf 990879889489084564) (lf 9076626847213796245654) (lf 62129454243941) (lf 3522871)) (node (lf 55528894341157) (lf 69823216705583) (lf 139104127590573) (lf 3539321))) (node (node (node (lf 9887797121270329483268) (lf 139654083887216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 90673421184014633310388236) (lf 14027432133) (lf 16577781943)) (node (lf 1237139) (lf 132504104607913) (lf 761937) (lf 3449251)) (node (lf 12819112095) (lf 94905178124558541550665770) (lf 16175145189) (lf 3195205)) (node (lf 125905424130181) (lf 105015911309471) (lf 13503521126143666995246) (lf 98966515908636))) (node (node (lf 1433759) (lf 3288719403) (lf 1794259) (lf 17114816731)) (node (lf 101165808402568) (lf 3959840803) (lf 15504007331) (lf 3195163)) (node (lf 106113677910173) (lf 35738222026797) (lf 9224444023324234498218) (lf 3514795)) (node (lf 10847144912193109418018) (lf 1441187619047702560) (lf 1144046262788341934) (lf 139649252048936)))) (node (node (node (node (lf 4630683653) (lf 126456051843126) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929608) (lf 125358017388676) (lf 974947)) (node (lf 1543675923) (lf 35737416622125) (lf 14832853147) (lf 14093884496544902398014)) (node (lf 33537319477269) (lf 101167217803412) (lf 108203214782563847118798918) (lf 3522861)) (node (lf 8338730055520019054755) (lf 35738356244535) (lf 139104396091627) (lf 3441009))) (node (node (node (lf 9731907717) (lf 1884262) (lf 9731907717) (lf 9731907717)) (lf 102815948431523) (lf 181426532859980) (lf 1126035161941164210)) (node (lf 1243008891726479364) (lf 106114751783085) (lf 121510666272924) (lf 141304359002305)) (node (lf 1302559) (lf 101717107974313) (lf 62129454243881) (lf 3522875)) (node (lf 88255274414894044026257412) (lf 96114251527134608856825886) (lf 8855504637150434525356) (lf 3391869))) (node (node (lf 112710479126669) (lf 95119232770189) (lf 14832738501) (lf 8523849851)) (node (lf 100615985488019) (lf 8855234388183685070992) (lf 1585318752055590944) (lf 3326217)) (node (lf 14966579355) (lf 105015911276715) (lf 1925227) (lf 3211591)) (node (lf 125906229436549) (lf 140200551833775) (lf 140203907735787) (lf 131951865233436))) (node (node (lf 3288473609) (lf 7449468971) (lf 14967005335) (lf 2072701)) (node (lf 32437539397651) (lf 12148170899) (lf 55531981545509) (lf 3522845)) (node (lf 106113677893777) (lf 33539064504349) (lf 62129722712109) (lf 3391845)) (node (lf 100617059377319) (lf 141300197744801) (lf 62129722695761) (lf 1409068))))) (node (node (node (node (node (lf 1204357) (lf 105565196386356) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 1153027620231119008) (lf 132507192107217)) (node (lf 10805715085) (lf 11879702695) (lf 135254024700054) (lf 1711436585126035516)) (node (lf 102814874558611) (lf 12550824083) (lf 13134568224772871192612) (lf 3227943)) (node (lf 2885984291) (lf 35738221977645) (lf 62129722662989) (lf 3424615))) (node (node (node (lf 13221568645) (lf 1523770) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123428) (lf 13356277897) (lf 13651140118577370775602)) (node (lf 5570224147) (lf 26941055115281) (lf 1810525) (lf 141304358756543)) (node (lf 121506840682651) (lf 11437512780695877238806) (lf 9076870068535266394310) (lf 3424565)) (node (lf 55528894275619) (lf 35738356211743) (lf 139104396091621) (lf 3252619))) (node (node (node (lf 11342585993) (lf 131956697071716) (lf 11342585993) (lf 11342585993)) (lf 1053944578930204834) (lf 1679437) (lf 8523800679)) (node (lf 12147990677) (lf 106114751766697) (lf 8523603999) (lf 141304157569216)) (node (lf 2080595991) (lf 106115288703145) (lf 7584161833) (lf 3408193)) (node (lf 125905692565667) (lf 140200686117051) (lf 62129856929895) (lf 3359103))) (node (node (lf 774704907479523460) (lf 130303739076749) (lf 8707854109071898083468) (lf 8523833435)) (node (lf 12416376969) (lf 3691421747) (lf 7181492323) (lf 3260687)) (node (lf 35736342749213) (lf 138001260044443) (lf 16040960235) (lf 3293515)) (node (lf 30239321546787) (lf 9371810785588751483038) (lf 140203773485287) (lf 102265856147496)))) (node (node (node (node (lf 1089541) (lf 131953475846196) (lf 1089541) (lf 1089541)) (lf 1035927981531660455) (lf 1613893) (lf 9445818464107210014928)) (node (lf 11879456905) (lf 12819226795) (lf 6376104027) (lf 140754468946140)) (node (lf 120409073868947) (lf 1387141674136125460) (lf 1062977070778040484) (lf 3408169)) (node (lf 11208532131) (lf 68723839311917) (lf 62129722466349) (lf 3309933))) (node (node (node (lf 11074183301) (lf 1572928) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034107016) (lf 127557309087940) (lf 2023603)) (node (lf 10403111059) (lf 35737416572945) (lf 6241755165) (lf 9445881521099734106334)) (node (lf 121506840682637) (lf 7010591510958326464662) (lf 9076870068535266164902) (lf 3408183)) (node (lf 55528894308389) (lf 34638576148527) (lf 139104396091565) (lf 3449251))) (node (node (node (lf 1155085) (lf 138553901154406) (lf 1155085) (lf 1155085)) (lf 59926672416811) (lf 7315497029) (lf 2089207)) (node (lf 1237015) (lf 132504104607917) (lf 778333) (lf 3252619)) (node (lf 6375596055) (lf 864792845495992488) (lf 16175145191) (lf 3522881)) (node (lf 125905692598437) (lf 140200686117039) (lf 69826572574767) (lf 3539327))) (node (node (lf 148437157003280) (lf 1062946280693907596) (lf 16174948557) (lf 16980599003)) (node (lf 87970997764232) (lf 3959873587) (lf 15772459235) (lf 3211543)) (node (lf 4362346513) (lf 1126004372998013082) (lf 16846282987) (lf 3318163)) (node (lf 56628540137507) (lf 35738356260913) (lf 1144046262788374758) (lf 126455112319016)))) (node (node (node (node (lf 1409392645) (lf 105565330604086) (lf 1409392645) (lf 1409392645)) (lf 57727649128487) (lf 13758931077) (lf 9445818464106941382832)) (node (lf 14027202705) (lf 16040583343) (lf 14967087323) (lf 69826438225983)) (node (lf 18143888236565) (lf 101167217918100) (lf 1892455) (lf 3162411)) (node (lf 12013854883) (lf 68723570810909) (lf 110016382146554406048989228) (lf 3342703))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 127557309087880) (lf 1859795)) (node (lf 1220629) (lf 91880723694654925561987088) (lf 139103053766813) (lf 9445881518900173848766)) (node (lf 990879889489084556) (lf 9076653869361651826838) (lf 7047274597) (lf 3359035)) (node (lf 55528357404677) (lf 69823216705567) (lf 130307497500845) (lf 3187075))) (node (node (node (lf 86321394720901) (lf 139654889193596) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238059478307602444) (lf 14832771277) (lf 2023607)) (node (lf 12282224791) (lf 132503030800529) (lf 761889) (lf 3482023)) (node (lf 14966595743) (lf 94905178124558541550665754) (lf 132506789388457) (lf 3227973)) (node (lf 99517413499013) (lf 140200551866551) (lf 13503584177088541573166) (lf 102265050841116))) (node (node (lf 11678236816) (lf 3288719399) (lf 1728659) (lf 17114816699)) (node (lf 101165808386184) (lf 12282405043) (lf 15772442787) (lf 3244315)) (node (lf 12953329823) (lf 35738222026781) (lf 1941613) (lf 3309923)) (node (lf 96218610196643) (lf 1441187619047604256) (lf 1974385) (lf 98967589650476)))) (node (node (node (node (lf 4630814725) (lf 131953610063926) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331913224) (lf 1630279) (lf 974899)) (node (lf 1812111379) (lf 35737416622121) (lf 14967070875) (lf 14093884496544365527102)) (node (lf 51131384569877) (lf 1499191) (lf 108203214782563847118798886) (lf 3178801)) (node (lf 1351717) (lf 35738356244527) (lf 132507057873069) (lf 3457393))) (node (node (node (lf 92918464454789) (lf 1966192) (lf 92918464454789) (lf 92918464454789)) (lf 129205167038635) (lf 1794253) (lf 2023543)) (node (lf 10537312403) (lf 132503030849709) (lf 138553297944732) (lf 141304358904001)) (node (lf 2214846491) (lf 12416639157) (lf 7047274537) (lf 3277119)) (node (lf 95119098552483) (lf 96114251522628260181950494) (lf 9298240007368015970476) (lf 3416479))) (node (node (lf 112711552868493) (lf 130303739125925) (lf 15906480325) (lf 8389615723)) (node (lf 12282159251) (lf 8855301943827497320592) (lf 1859683) (lf 3326221)) (node (lf 12819095703) (lf 105015911276699) (lf 7449976939) (lf 3227975)) (node (lf 6641602578041397330052) (lf 140200551833759) (lf 132507192090799) (lf 138548935098396))) (node (node (lf 5435957257) (lf 4228243495) (lf 14966907031) (lf 1711436586065690716)) (node (lf 50031738724379) (lf 12550856883) (lf 59930430971941) (lf 3178785)) (node (lf 12953329809) (lf 68723570860085) (lf 68726792478821) (lf 3424613)) (node (lf 127005338443943) (lf 141300197695665) (lf 13577312605488510992464) (lf 131952938975276))))) (node (node (node (node (node (lf 1335429) (lf 1474612) (lf 1335429) (lf 1335429)) (lf 819750800968704162) (lf 1153027620231053472) (lf 141303419363561)) (node (lf 11879456909) (lf 12819243183) (lf 135254830006422) (lf 141304224653533)) (node (lf 120409073885339) (lf 1482805) (lf 13134568226422339960868) (lf 3309863)) (node (lf 6644080675) (lf 35738221977629) (lf 62129722662957) (lf 3457383))) (node (node (node (lf 10000375941) (lf 125356808634426) (lf 10000375941) (lf 10000375941)) (lf 8560081976655523119240) (lf 15637995657) (lf 2056439)) (node (lf 10134659219) (lf 62125695672361) (lf 8389369947) (lf 140204310388959)) (node (lf 121506572230805) (lf 11437512784544503480342) (lf 9076870068535266394278) (lf 3473717)) (node (lf 29140078370853) (lf 69823350956087) (lf 132507057823949) (lf 3375481))) (node (node (node (lf 1187977) (lf 138553766936676) (lf 1187977) (lf 1187977)) (lf 1053944579064422562) (lf 5436448837) (lf 8523800631)) (node (lf 12147925125) (lf 97318390276241) (lf 17114587355) (lf 3162371)) (node (lf 4228112411) (lf 12953526453) (lf 132506789404901) (lf 3440961)) (node (lf 125906229436579) (lf 106115691372719) (lf 69826572574827) (lf 3383707))) (node (node (lf 918820095555379332) (lf 792728653582860428) (lf 1712209) (lf 8523833403)) (node (lf 10805747849) (lf 3959857203) (lf 6913024035) (lf 3293455)) (node (lf 4362346527) (lf 855786745484361882) (lf 15906726115) (lf 3342667)) (node (lf 56627600613411) (lf 9371810785588483047582) (lf 131407411994799) (lf 105564391079976)))) (node (node (node (node (lf 1409359877) (lf 138550545711156) (lf 1409359877) (lf 1409359877)) (lf 1035927981531652258) (lf 178125984538628) (lf 9445818464107210014896)) (node (lf 14026940553) (lf 16040452267) (lf 6241869907) (lf 139105000063196)) (node (lf 981871590655615122) (lf 1387137825643986964) (lf 1044961022799544484) (lf 3424553)) (node (lf 11476967587) (lf 68723839311901) (lf 68726792429645) (lf 3211631))) (node (node (node (lf 13221666949) (lf 125357211287616) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 114362498449544) (lf 2056419)) (node (lf 12013723795) (lf 62126769446953) (lf 8389369885) (lf 9445881521099734106302)) (node (lf 720662262378037388) (lf 9076653869361651925158) (lf 9076870067985174806694) (lf 3424567)) (node (lf 55528088969221) (lf 34638576148511) (lf 132507057627309) (lf 3473785))) (node (node (node (lf 24740957921293) (lf 139653412798566) (lf 24740957921293) (lf 24740957921293)) (lf 26941055082509) (lf 7315628109) (lf 17114783927)) (node (lf 152834129715218) (lf 132503030833297) (lf 778273) (lf 3293443)) (node (lf 10805829787) (lf 1531963) (lf 132506789404841) (lf 3547567)) (node (lf 99517145063557) (lf 140200686117023) (lf 69826438324327) (lf 92369446043676))) (node (node (lf 1302673) (lf 1062944631225090188) (lf 16174948497) (lf 16980598971)) (node (lf 101165808402580) (lf 3691405347) (lf 15369789603) (lf 3277079)) (node (lf 10625612834976808796176) (lf 1126002723126591642) (lf 16040943787) (lf 3440993)) (node (lf 56628540203047) (lf 35738356162593) (lf 1080995317913796782) (lf 131952670539816)))) (node (node (node (node (lf 2483134469) (lf 1490998) (lf 2483134469) (lf 2483134469)) (lf 10920940892388331929636) (lf 15369543813) (lf 9445818463007429755056)) (node (lf 7674638256168252833928) (lf 8781505959783715651750) (lf 14832853203) (lf 14093884496544902529118)) (node (lf 51129505521691) (lf 828761849185206420) (lf 61029942616103) (lf 3195179)) (node (lf 15235080355) (lf 68723570745373) (lf 110016824868412175078228012) (lf 3375473))) (node (node (node (lf 22541129293829) (lf 139650862661696) (lf 22541129293829) (lf 22541129293829)) (lf 10994736881380318609451) (lf 127557309071496) (lf 1859763)) (node (lf 29139004465171) (lf 91882494582086001678942224) (lf 139103053652125) (lf 9408965512754617893054)) (node (lf 990878240020267148) (lf 9076653868811560468630) (lf 57731273498665) (lf 3391803)) (node (lf 55528894275589) (lf 69823216672815) (lf 139104127393965) (lf 3219847))) (node (node (lf 95117487743109) (lf 97318390292645) (lf 15906513101) (lf 25233899624)) (node (lf 1302679) (lf 132504104607889) (lf 6241787937) (lf 3547567)) (node (lf 10671579287) (lf 94905178115550791936065562) (lf 15638241449) (lf 3293509)) (node (lf 125906229502117) (lf 140200551866543) (lf 13503584176538450182190) (lf 105563585773596))) (node (node (lf 1187857) (lf 4228259887) (lf 14698569875) (lf 16846250171)) (node (lf 1269787) (lf 12550840499) (lf 1053968771944571042) (lf 3326235)) (node (lf 10805813393) (lf 68723839311931) (lf 62129722712165) (lf 3342691)) (node (lf 100616656707747) (lf 1441187618913386528) (lf 62129856946225) (lf 102266124582956)))) (node (node (node (node (lf 9463472261) (lf 138550679928886) (lf 9463472261) (lf 9463472261)) (lf 97318121808009) (lf 2670663) (lf 1007715)) (node (lf 3422724115) (lf 62125695688745) (lf 14698569883) (lf 14093884494345342271550)) (node (lf 85837127663781805736280084) (lf 11437260579116744491030) (lf 108203214755541699262988326) (lf 3326257)) (node (lf 29139809902627) (lf 35738356244511) (lf 139104127639781) (lf 3482023))) (node (node (node (lf 11342520453) (lf 2064508) (lf 11342520453) (lf 11342520453)) (lf 129205167055019) (lf 1925325) (lf 1040503)) (node (lf 12147925139) (lf 106114751783081) (lf 138553297830044) (lf 141304224686273)) (node (lf 2214846487) (lf 106115288719529) (lf 7584161893) (lf 3326271)) (node (lf 99517145063587) (lf 106115691405495) (lf 9298226494919463764140) (lf 3441021))) (node (node (lf 95118293049477) (lf 97318390243469) (lf 13758931085) (lf 8389615707)) (node (lf 12282224791) (lf 8855301943827497287824) (lf 6913040483) (lf 3162383)) (node (lf 14966579351) (lf 105015911211163) (lf 7315742763) (lf 3342663)) (node (lf 8412490009117514285188) (lf 7084410014100092207262) (lf 140203907735783) (lf 94569274638376))) (node (node (lf 3288604689) (lf 7449468967) (lf 135254830104774) (lf 1711436586065690684)) (node (lf 10404368998033204142098) (lf 12282388643) (lf 13134568226422340206660) (lf 3359011)) (node (lf 864779649745649808) (lf 33539064438813) (lf 59930565189677) (lf 3457381)) (node (lf 127005875314855) (lf 141300197695649) (lf 13577312605488510992432) (lf 138550008840236))))) (node (node (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (lf 1035923583082487970) (lf 9445602264933327044768) (lf 141303419363537)) (node (lf 14026940557) (lf 16040468655) (lf 1108007568218308758) (lf 1153060609606910172)) (node (lf 102815008776339) (lf 33538661720085) (lf 125909316706469) (lf 3326247)) (node (lf 2886000675) (lf 68723839311925) (lf 68727060930637) (lf 3539303))) (node (node (node (lf 11074117765) (lf 131953878499386) (lf 11074117765) (lf 11074117765)) (lf 8560118005452542083208) (lf 15638077637) (lf 2023651)) (node (lf 10403094675) (lf 35737416605713) (lf 68725718605853) (lf 140204310257855)) (node (lf 121506572230797) (lf 105015777091751) (lf 8781695141208057757862) (lf 3522869)) (node (lf 55528357437477) (lf 69823350956079) (lf 132507057823917) (lf 3408249))) (node (node (node (lf 11342585993) (lf 139653278580836) (lf 11342585993) (lf 11342585993)) (lf 1417261) (lf 7315529805) (lf 7986798647)) (node (lf 99516339626117) (lf 132503030833321) (lf 17114587295) (lf 3195139)) (node (lf 6375596059) (lf 12416622761) (lf 15638257893) (lf 3473729)) (node (lf 99517413531813) (lf 106115691372703) (lf 69826572574823) (lf 3408255))) (node (node (lf 918828891648401540) (lf 1062946280693907620) (lf 7583965261) (lf 17114833147)) (node (lf 12416360585) (lf 3557187619) (lf 13060772241828668530722) (lf 3326223)) (node (lf 35736342732817) (lf 1126004372998078634) (lf 16846266603) (lf 3457357)) (node (lf 30239724216359) (lf 9371806279240076607646) (lf 140203773485231) (lf 1376296)))) (node (node (node (node (lf 2483101701) (lf 139650057355316) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 178127595151364) (lf 8892402629997261095088)) (node (lf 11879587985) (lf 12819226791) (lf 6241869851) (lf 140754468831452)) (node (lf 981886983952621714) (lf 1387141674136010772) (lf 1062975421309026468) (lf 3457321)) (node (lf 15235063971) (lf 33538661785629) (lf 68726792429613) (lf 3285391))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 1044949476048404616) (lf 2056403)) (node (lf 14161240211) (lf 62125695639569) (lf 68725718491165) (lf 9445881521099733975230)) (node (lf 8117288054694580748428) (lf 9076653869361651925142) (lf 1908841) (lf 3473719)) (node (lf 29140078338053) (lf 69823216705591) (lf 139104127590605) (lf 3506553))) (node (node (node (lf 42334217805837) (lf 138554572243056) (lf 42334217805837) (lf 42334217805837)) (lf 59926672416805) (lf 100344827939109294114897932) (lf 2023655)) (node (lf 12282159251) (lf 106114751733905) (lf 6376005665) (lf 3350935)) (node (lf 10805829783) (lf 94902964506261946789871642) (lf 15638257833) (lf 3178821)) (node (lf 125906229469349) (lf 105015911309487) (lf 69826438291503) (lf 94568469331996))) (node (node (lf 1433745) (lf 1062946280693858444) (lf 131955422757008) (lf 17114816747)) (node (lf 101165137297544) (lf 3691405331) (lf 15772475619) (lf 3326231)) (node (lf 10805829789) (lf 35738222026805) (lf 15772442795) (lf 3490145)) (node (lf 10847144907794660253730) (lf 1441187619047702576) (lf 1144046262788374702) (lf 138549740404776)))) (node (node (node (node (lf 2483200005) (lf 125356540198966) (lf 2483200005) (lf 2483200005)) (lf 10920940888539839889416) (lf 125907840311429) (lf 1007735)) (node (lf 1204243) (lf 1450033) (lf 16846135515) (lf 14093884496544902529086)) (node (lf 51129237069845) (lf 99517749035156) (lf 61029808365607) (lf 3309867)) (node (lf 15235113123) (lf 1564735) (lf 132507057873125) (lf 3408241))) (node (node (node (lf 145136608681988) (lf 1867876) (lf 145136608681988) (lf 145136608681988)) (lf 102816082665643) (lf 876635) (lf 1728691)) (node (lf 29139004465157) (lf 97318524526761) (lf 138553297944780) (lf 141304359002353)) (node (lf 990879889489035404) (lf 106115288719541) (lf 7584161895) (lf 3440955)) (node (lf 88255274378863047984037892) (lf 69823216672799) (lf 9298240007368016167084) (lf 3375485))) (node (node (lf 95118293082253) (lf 97318390292621) (lf 14027432077) (lf 2056315)) (node (lf 1499287) (lf 8855301943827497320616) (lf 663585) (lf 3227913)) (node (lf 12819095707) (lf 94905178124557991190806554) (lf 16175145129) (lf 3342661)) (node (lf 125905692565637) (lf 140200551866527) (lf 132507192090855) (lf 1277980))) (node (node (lf 2214731785) (lf 7449485359) (lf 14967005383) (lf 16846119099)) (node (lf 32437673631771) (lf 12148170915) (lf 1876069) (lf 3391773)) (node (lf 12953329821) (lf 33539064504365) (lf 68727060930667) (lf 3375461)) (node (lf 127004935774371) (lf 141300197744817) (lf 62129856913457) (lf 105564659515436)))) (node (node (node (node (lf 10000343173) (lf 139650191573046) (lf 10000343173) (lf 10000343173)) (lf 128105521160357) (lf 1892551) (lf 1007667)) (node (lf 5570207763) (lf 62126769446959) (lf 16846119067) (lf 141304358953183)) (node (lf 85837127663781805736280076) (lf 11437512784544503578662) (lf 108203214782563847118569510) (lf 3375413)) (node (lf 55528088969251) (lf 69823350956091) (lf 130307900350637) (lf 3359091))) (node (node (node (lf 1122437) (lf 2080894) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 1925339) (lf 974951)) (node (lf 99516339626131) (lf 132503030849705) (lf 1826911) (lf 141304291885296)) (node (lf 4228128799) (lf 12953526455) (lf 62129454227497) (lf 3350935)) (node (lf 125905424130211) (lf 106115691405487) (lf 9298240007367613317292) (lf 3473789))) (node (node (lf 112710479093893) (lf 130304007577765) (lf 15906611405) (lf 8389615675)) (node (lf 12416376981) (lf 8855301943827363070096) (lf 7181475939) (lf 3211535)) (node (lf 14966841503) (lf 138001528610971) (lf 7449960547) (lf 3195211)) (node (lf 8412526040113556504708) (lf 9371810785588751548590) (lf 132507192058031) (lf 98967321215016))) (node (node (lf 5436088337) (lf 7449600047) (lf 122059885166742) (lf 1711436586065559612)) (node (lf 87421711769747) (lf 12282388627) (lf 13134568226422340206628) (lf 3178789)) (node (lf 1335331) (lf 68723570860077) (lf 68726792478765) (lf 3539301)) (node (lf 100617059360931) (lf 869299194036617376) (lf 13577312605488242360368) (lf 100067638165556))))))
set_option maxRecDepth 524288 in
private def p2472821 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154428444bb897a10ec25d498580822612503c0cb0901258e27489f88e471c8c4b1867e940b15b41204a0383a2142a500c1bb047209924ffc239033127f632c869893f71ecc36280008ea71e8c3a947ab809208a23d4c7a90f561e6236bc7a30dad27e632485dd0a4527de32484f10c71219e19e886693eb120c24289f388e213224f8c2c3080127be32f89ed895a19fa4f5c34306311d963b2843893d3221c1f849e785ea0c5a4f2c1ab0a7e086a385c4dd0a6a265438584fe93c70b941b7830a93c30b8c19148ed86620cbc14788ec92030dec48049df86ea21ba4eec61f0c421a044edc77d09fd2766024843093af00cc4eb4895835623da387c37b11291be637c870e93af078410c49d582f223c247dc2c9057201ca431c86300d51df647d877c93a7160433e46df8dbe01aa4e8c4dd0a31273e333883e939b056408749cb8e8a1cb44cd4907920e1c3a369c6d30e1d27262358614938f07f4196470d8f561c324e2c1d5062d270e2a2850a9383036c19847618ec210e2385c8e70e1526fe3178625137b035c2414155815605524ddc0d7065d26e60bb8136936f18fc42649b581ae0d0419749b38a92142a4d8c5570c2926be06b8904935b07d419649ab86e20fba4d4c06104dd0eae0f383ab063d269e1448191048905560aa810e934b105428649a186ee26824d1c23b04d9268617288a6933f035c198499d89d2193c20f85470a51266e32381e9063d266627f89978c3a19f24cac53503d208524c9c155021924d649a86891323116449b498f90ca0c224c6c3910611262e05384990219262617a8310877701ac1dd873b8dc61e3c39d498790d219f24c2c1d1044d260e0a986e9811e01ca05cc00101721b143d986e8930311c423e497f81a601ca4bec3a507dd25ee39487b692f30afc03949778a2a1a5a4bac5dd03fa1492485c667121510b6012802901d611ec216497385aa0b04039497188da01ca4b7c63d0ca925b6047828700e525ae172836f061125a626e84fe92cf0da424d86b492cb196433e49638f561ef24b0c5630bde0a4c1468366926b1a3c34585990b5224d24afc07900ee0fca2afc55b0abe13f234ec1590936132234dc69d0c2e1a6a4aec66506a1256e30d861f0d3121ee43d830892b319141d7832092af187c33f4955929201cc08083d106d1252611b894892a70af41ff8951851e08a24a7c5c70bf5231635c88c4890f107c243494d89da142a4a5c75f087125261e78366928f0f541eb8072928b08e41b64943872e0e941b4866d0ce6214a4a0c2fb02020f4447f48f1877e23c249fc14d127b0da41b6892782a2249a49dc2b700e524e61e9832e926f19a449ac66b088123d648488f492670e0c1b787f492630f2c1e680728f2b08a40c5822a8f031e543c0492f877a0cba496c1f900e524ae11c82668ffb0e0c1c387fc92530c0c1808008924f0a2c0394925837e089a48fc641123d248e4328654924313a4284491f8caa219447b491d83820c5a48dc1d5123316c4285491783820c4237bc7bb0ded24562d1850a92270b1c2d586149223071c163822a8d0f116c22c8686921f07f4113490d8cce1a1a485c5dd0d5924263be8655120f1b4c3d64905883e193c24149038cb2163c33e474b8e960fd2480c65f0cfd23fe19788fd8c4a0da247dc79d0f7d23e60fa82fd066123de171830c91eb1374299850091e70f2432686ac91e30f04039486783f2219c1e283338c560cca477c28511db05440394867878a0caa37cc6d30e491b5636a86f88ef3219c3bc48eb857a01ca474c79711cf1eec3bc41df845608a40c581de91cb06f418848e387860da2470c2f70621237e2d5868891bb10cc21884510831227629e865511020fca3a5c74b113a1952378c6eb0f6a1bc246dc2f911b302f418947fb8ff60b0c16388308ff71fdc16887fa91af16c434448d58396155411248d38e421d0a38ac7b50e2923462998654919f14dc32a477b8f561dea466c345068e1f92384c7290e11232e0ac810c8f2b1f143ca48c9875e1a622e4c5c90b86231e03584390dbe1ed43af48c58cce1a223b8c88f07e91dbe3b8876e91871ee43cb48af91821e523e1c8af0f851e0e3d587828e631b5439848c18f8a1f0a45fc66d0c7122f63d587a8917713a42a48524917322243d248b7897e1a5245ac7c90e5b1eac39648b38ae61a22458c1e90a3522be3e28740915b169c166826f010e1852393c6d50e4d1e7e3cf862291570b440b984069153191c28d862106451b9e02b826e8d9f01ac36786e6914f069418448a580ae0252451c391114306c4184489f8322083244ec6d50f61226e2d381d50a1522660d58308912f1b443de489585ca0c2a449c03301290636137826b031a0912448c3f1111f1d0c3dcc7bb0f71223639487a491170d0c20048898f8a1e02443c7410e531f1439448858006001c0ee488387e222063d487ab0e8921fe000806b0d8e1ed436f46cb80021b2636586c890fb13fc43dc72510f31e743be487785c60c2a43ac6d50e9521ce00084390d921e8c3b04871868e0c52368c6d10e4521be32f867c90db19f4435c65510d31ee4433c7bb0f4d21963d387218f761c82431c6dd0f661c6a430c35d04d5217e2a681fd045121760c6800890b707a428d8621063d21660f685c90a35215e42b88410a6e210a42bc53d0a66212242ac2a907dd) (ReplayFast.packedGroup 6 0x1d7a1d5c2eb07550a6e14d83a707dd2c5e32884f104021492574c31106320be417b8ae8962b07541884b1385d60d5a588c19d0d8d2c3e175899a961b0ebc34b4357875e0d5a585c59308721e2a584c2970bf917162e28696960f161c33d419f89c2067a582c4e90a8e142a581c88107dd2c062388638890f193c2434aff866e2b4e2048ad308052bf6276850e95f701740184af98436060410c4af783e2086257ac5c10ae12bce1cf82ad06de0fba54cca9915e316bc2204a999532210a577c6410ffd2bb61db83b50dbd067e0cf84fe95d70bcc19b831095d3031c0044aa18c022a8423486de95cf0dcc572c16907e1003e10a800f04312b8e1cf89aa95c30bcc19b8312954b193c2a38aa495bf0a5c10a4add85360e6c1f74ac58b621a3228bc51704310506332814b158904fe09f81410d312b6e33284c315892a8630085fd08ce2a8256cc6650762172c34b4ad783a60c62559c36f1565160e2c1876095ab0e7c55347c38f860fc2569c3c712e52b463a183ee959f1c0c0f84acd8b8e190c34a4acb8aea137c27f4ac98bfe133c34d4ac78b8a15d42fe4ac587661a6225ec41109792b0e20885470a112b0602d818c957f13fc10a84db03c21492457c8af0bf92af64698308957717f41cb8ab98b821ab255bc40908060f1c47d4ab393c60e7c5594ab591a60fba559c8d307e11b96372872495630e9c1d486cc955f137429a84fe955b16bc2ce84409557069c27f48e991d217f2554c28f040d2a9e3328a9e954b107c274899d0a460a442f782050ac6062c2854aa38cca0e7c1f787c3153d2a862e28750953f190c2e38696953b16ac3474a9b8982130c463404d854601341294a998b52110254bc64503ce172c18f8a95916a1a5a549c2f9017e0c4a548c467118d0006000871704652a3e05086f181fa1bc40664a8d8c6611f24d5c2a113552a2e460869695131a2c34786690cd62a1e2da8440845f08bc43f4a85854a1802541c06d05b12a06322831e94ff19242f18522823b12b40b4811c94fb015c1324a7b853e15dc4634a798bc613bc2b846fb81961bea53ac3bd067e29dc1ff82b911f6034c53a4a7785860d241ff4a7585f60cac19786250ca20d9c11c820694e708e4379844094e30c0c51f844094df1c843954a6d8cee1282535c35d07ee09aa534c04508da025252fc2e705d21b2a519c6770eea0da24a5c10107a20d9247ec2fb07a6238e33983668f8b00ec04a47bb8ce6238a3dac2b905921e823d9c62b11f91e8e3f485810fd91e86478807302020d923cec30106d91e6e17183208f0b0b8c18f45278a4e189c2954775821600223b9c23b08811dae01480648ecf09ac3b1c59b08811cfe35d8a328e7b1cfc39e471d8e7e1c72383c73f0e0d1c0639f87008deb1cfc37a46ef8e7e1bba36dc73f0db51b6639f86d888731dac21c406b8ed601aa000c76b00011d563b587548e071e8c381475b8f461d6a3a8c7b512951b1e3da86c68e9b1ed43a846dd8f661b72389c7b30e251c463a687108e331d3438c46238f76188a39ac7bb0e69113e3ce844e8dfb1e743cd46e58f3a1e120c4c7c50311188e3d0862289cf1dcc27346e18eea139a227c767089d10e63b1843883131bf40c4406b8dca01aa36ec6dd00d51b36370806a80031b340004a3394be28ca496c341125910b600e842c92ab0bec4aa49678cee259a47fc2fb11fd299e31f88ce91a318fc46848598c8e2162455c3491155297e1658a5e9417192450549a38b42268a52ec53312d1252617d8948923b0bdc48e495985d62562502c3d314b9245e17b8916913f0a2444f498b851a2812092c125131529962e38a6389ba146a530c64f083e148a4ecc41f13b10dae1b5806a94bf1aec5124a5d8c9a19cc35a46c78d8e000252dc03b044129662a085431085295e25f86b48e731d3439c4a55911a0c7a399c7c50e6523be04788ee94a70cb4070833494a313b40cc4a4f8c4213fa362c001036e1b143d986fe949b1884186479f8f8a1e7a15dc2cd057601ca452c23906cd1bce33a83668d93011445243e181fa000436486f287bf0f8403883de8ebf10e42e8875f0f6a1e32525c8c10f49037632980dd065d292631886ae892f125c24986ae948f117c230826a8ad715ac35781f90c620cb2522c19b04c9290e2a1896e94830bec51fc67504760d9a51ec45308be184251dc1ab108528e60458030946f169c2884a358cea158c2b48a350d5928ce5198a248327064c31c4a358c560d9a519c67307860b0435d897302020d941b4862b060228143564a318d76177430646fb816603aa0b6c06b02da1b743d986fa945f169c0e5851087cf01bc03683e6890b178c356447f88fe18a4242478f8cb219fa39dc64f083e1212019c03301d51b8e1dc873b00d50dae3c786e286cb0dac3188364945b066c1124a2b85c6266a514c49709320da2452c46d1149289e02b812c944b0f0c2024a238a9617743094a218692102250fc9950df20c3250ec0d1090124b6197832d01a624b2391c6590e45286e24a849308f926de31e89b694331164229842a916f170445b48eb880610240ad88ea942f0f1c1e28072942b06c40d287e894270b8c4534a11859e23aa2b5c64d0d621abc318856b065a07f42f64a0f87b20f6c03946b381ae03c2358c6b30c4a1ac2506c61909fd282e0fd85e90a4928262a18654897b)) (q (ReplayFast.packedGroup 6 0x29ca4f7c38113dd288e1bf8a229863190432a4a4987b629225d3c547174d04761c6811c946719dc5194a5b858a296a617c55500812fd635d8bf49817193460549bd8ca626f24e1c4e9138502fe17c80be958713a456144bd8b4a12f249fc06d127d270632989c0975b152c5d64a878b422a1a53cc66f14f12f5635e8a9c94ff13bc53f476b8cea2f5222ec45d0ed530b629c82ad042930ae10a8c298df20c22613c0c5039a0c52612c23b06d9308e00680b8984316843444b1186160c2405b8b1093d327a43c24be98cbe0e645f44bf9912e1a0a001c055000600bc010825504b60da404a8463024604324f9c15f13e528ce0858303000e000c21f8a3317f20db2313c6270a15296e0e48a5a96eb15cc5ba4b4789822d1a4c2c5551309307e60b8b5d142d2a9e2ce86888f071e0c3e48aa6983b0bec0fc83cf0659306e25a868e983306c42c28bec982f100420182bd17513056081813482b70cc40ad832c982719cc1e986ac9823102420083cb1751303e0118220981b014c0964c0b83f20f641964b2d8b022cb45f84c0984460084114403b858a00ec603c1c9045526b617e89ac8f031e042fe4c0583421b2a45bc41f14c222dc23e4c038c860e9c2e78696808301040e8822a972f19642c08b9691cb0bdc4724c01887e12e2599c58116652ffe3368bd897fb20ac15487f88efb16043be8bf097f70ffc14a8ba897f30a2c1204bf7877a10025fac3cb17e717843564bf18b022fb25f7c64515da1b7c261869897db137429884fe94cb190c5324beb809208aa1f6c16b07da0d440c1827110fd2fa61758375133625ec33f4be785fa0804198401f81da007c0784be5804610625f1c2230116089a5f0c393070a20ca5efc65913d9270617f89c097bb07445edc1bf00112f6617a83688d031c843dc83090c3e1a025ebc38706670ab41f7432b86660caa374c14d0dd114ae327854f083e14aa5eac67708812f4e145828f03312f462d888c4960319c43258b00979f071447048d985f20d1446c4bc78cb615ec33e4b8f8b8e146a5c1c649178d129e2538b8e96830e4c1878309016a02dc30f82e712ae1b2c33e84a7095e2e0a526c651168127ee20580b3149a14023a7c9fb0e9e10325e6c86912c92f2e4ab830897931de427f4bc78bd20f2c356490f8682243a5e2c1e104492f0e1a080d301e12f06079814f01dd1c0e38186cc977f297c5db4bbd84ee09cc28d490b8d6e19244854bbb8c3218842a081ab131e19525dcc1a3036a297c3638bb7816a0c2a5dac3090c4214025d9c1a30d952ec60d58504964315145904baf896a16a4346424584de09942cd8244975305e45d44bad8bae13bc5304bab85a20d0c1114ba389662e8a5d4c17100e5019e098812d08c2019a5d3c4e9133a28dc5304a2387220e5440087d30686073c574497194462e744b84ba582ee28825d1c4b508812e861e4864d08061004524896c92c715144b14b9f970e19f25cec5dd0c921aac0af86ac973718fc29d865494f70b8c184471b87420e8c36786dd0e3629ec25284a916fe1d9415a8b998cb615fc33e4a7b8dba1c6c33f86830cb6197453d88c70b220ad25cbc5310b991df63be8964972b0ac453dc58714f52d6e0f381e310fd22be45786968b9b2a7c2e388ae842307a41d286450cb20b8c1c3878516b6084439587c10f961c8433e867f0d2e27f45af88a7089a17342458b0a84230b8c43a87270e6208441f74a958c8a14a429181e10b822a543c24b9391822a7a5c8c4a5171f197433f4211863e08441844b8d87de0fd45a983a1171705ac4634b89855605ac1fa4b878c3a13f25c2ca4f061125a62c081ab12d129260a7815314912dc60bc8171142e2dc25c1c57b0ec12e0629f81ab04292df62bb8b7c96ff0a7c53d88c716fb196c33e4b7b803e00ac11349d18a62190c2e389d094cb14c45324b798c66189c4de4b7792ca0e944484b75881613f2524ca49065d2dce1c583ee96e323ec2004b6f953e187428c4b6d818a00224fac47f090627d431b815f01b92dae0e38310904b19845b54583900206ac41245758aea160a34dc5c7153e1a6c3308a9a96d7198c4634b6981860c4a5b3c0cb08fd2d96277863896c7198c34a4a9188d22a42557c1ab155d2d862c285fc96bf0b8c44c4a8995121fd25aec179059e10225adc2ad074a272c4be49358b461a2449a862d0a112d6622c851096af266c44383f296ab22d454f41bd839a06f400449158aa624525a9c3a316a305941f84b4f81e203bc0ba80c8969b11ac23148a5860222925a5c30302060da24bcc2d312f12d2617183a5064124be17d892e968f10743ad8760968b248c1854b438c3e1a5a5a0c33f142e2cfe196832f040625fa58fc57d163d2cf6179833b06612cee17e8b3985fe002259bc1a7054a161438542ed85da0bbc36347718ee21a0a59ac5e70d592cce4b288c3918617f2598c1e904312cbe37e8600964b2c942c78b2d90f21efc33e4b2b8b0206ac33e889706112ca644b8900964f0b2c2044b258b1e2aaa51bc29104091bd60ea8a3681fb0d441a9855d01fa1bd43b240db81b611cc48240bf817e0c5a2e4c6010bfa11a423385c896470bac1d7899b116a2a9a210c4210c152c86274889a963f137c5554b1d88061024164893082770e7409d83f08f1b1c543c685d0963709f413b8214827704ec1a94b1984ee) (q (ReplayFast.packedGroup 6 0x7044024961800a251411c830109e20804581876704d6194447e841f0a5a258431789ae9923158c647c41f0a5931c6171853f016604dc2518265033609ac2b981110cf6323c3de872b0ef631bc42580190c320c8404c80b8959f05dc002823916061ed413281c1128a111c33c8acf026e29d405989ff033632146388c7f8fce150441b4c71900a247c40a4acf948e12da506c53f04720e1c4ea8397114a195c33e8b2b0f7a18843bd884a8f2f23f429f85810cea29042b883970b8232442fe86590f2e22bc4738a0c959308e4581826b000a25142208a7314f231c2543c5810cae0d9c1cb89d5105527ee29f88e9155d224e22f813290a7188430c831e8f170a1c2f74463932a1c245154447800a25142238463150e1d8c4274463888e00144a2823916063214136826b038206ec23187ef109e0aec080894b06ca31fc47780b30259118e3368c7d1075111e002894504722c0c6428837088e0c0411c867306ce251c58183d718d223f40028945107a2a1c136826b0336070414b88ef01261f9c29e84630f621652231c53d08c6239c3d3859598622052231c7110e4e201429e8463088229e440a89951071156610a84ff03c2136c0cc44cf84d609942b9819b0c02086c2328892888f00144a28239160632140bf89fb088e280413582650ae62a1c0cd884510a61fbc29e863d12de0ab43d287b10f4e1eb446088750e22239c37e821b042a212c5f686010bfa1874267807b0b960e945678ab0888f32542f98005128a08e45818c85048e0c0414b8c93031e097c64b854315922114423866d0c7a25bc1b387a50f5a0e5c46086fd088e110425a86c10d1d111e2ac85710b821a5c2fe85ff0cc6111c21c878b0b292b264fd8c970a8600144a2823916060a5c64981c104be06ec0c7819b192a17cc180883f100a20f44b7866d0f4a1ec43d387ad06ce230443a872711ce1bf41cb88ef050a0fcc16e809308c62b2264bcc9303761f9a649c005128a08e45818c9304d927ee64a882a88c712d423189fb026d3256002894504722c0c3da826b19272a1c41e44cf8d320ab41f984cf0c01324642389d51069323e39087b9112a19ec57ac0b3094604da564c44115ea2b2263fc80d108a20740d58541123d31e61c38812960700144a2806118f229ca4ffc1f713fd263e61882e3131d1e8e3f482970f6a0aec3f287ed0f460e1c29e8bcd0fe219cc47e83670fc20e5c5818c30979b2f344b74b33852e1ed415d87e50fda0e1c2e38b3298d3280451dc2c51275212e13582650ae6066c27f45c3872e212c403880d100620245cb863f17361374407889d0f4a1ec41e9872911121c443ff899b10b621640f482ef0b860c9409e8c68909706ac4258844936f1fb451d880a909720b44208387173622041994681872e212c1e985390d021fa43f687eb0fc22fb43bc8c308d0326dc3408c8b10611a0629c8681094604dc0598c8f18fe202c48f881a991f202448f881898ff2e6c3d887a710ea239c5eb8bed100d26de63f87ee909714e43be89b716ee213c422884b12122fb25bbc9b716ee210c4248c8d8caa1de452e4b778f8e2104404882f13ab2f5c62d87448f8f1f1c41a8c83101d21464ea885102ea251a428c77d0a7205440b0839702ea01cc1e78c7f10a208443e38809105e20641c38b7690a321444298835101e320c42647c78cb22a7c2e687c7055a239c5f8882c8efb1f7c3f487ef0fda1fc43f5877d0fc9322e4b4882e842321444058211106125a6401882d10262dfc4b44c7f9066213c1568c7e9913210440488951031084642482111035321e3f487ed0fe22e5c3f54c85838631d41364c8397ae1d043a188c111ce25a442389dd8cb22a7a340c5390d0232044ee87ef055a213a4eec3870d061f04393830905c6277440b4c8190160ab43ef468198fe1a0440387ff0fbe1c2c4044681870e0fbc340874298ff1fbc40e88450e16212a63ec30104720d9c1b6815718f200144a28c7b85761d9a63ac59f18e931e611c8005128a0c040308057088223c44a384f30f3a19d40ab895507ca2f4c14982630ae131de2d084408ecf09ac2d6876698eb16cc220477d870e1df2639c807102e2104108882c98e30a14638453998e631d44208539108531d629a853f109131ce3f487ed0a621faa5bfc2e316fe266a638c7b507c931be2c0850498db1a2422f868a98d7185c33e4c698dbe01ac3638791001e0ab42e94c67875e2a02632c7210f72255c1854c6385ea0c4a630c38507ea0fc4187830905562ac462fc0b714bd31762d8866b0d19251608286771252251262dc5430ef622f427f86191411238e1e188e291d3171c4744c598ce62fd262bc61308aa183262ac87914b9314e36887bd120531460828132989f071418b4c4d80ba09ba625c06b0f213126204840305aa24c2623c5510a151e7633a879c988b08dc1324c438cee310608283688de715a43794c3f82f2014c09b4c3d8b32110250ec473143930ee42383a5102d30e62c68c3789521a0a61ac1a9033a1b2a619c5a50b2e110260fc33f065d27fe18084f1037627fa5bfc7310efd2d263228b488ec716b43b14a6d8476166c2eb85709493041453645bf8c6614222dbc64d14910b7e2db843d0b7d0b5e16b806f05bd1c6e1588b7e87d70fac38d48b78c9e22da42dc64710b50cf619e8c1e92d314e44b44a738602) (ReplayFast.packedGroup 6 0xa5c10884cf0f8d082e29c867916ee1df2073c3bd01cd063e0d6843d088e00144a2823916063214180818f0f6a238c500826b04ca291c2b985ad033607042f580e7072e23c40bc81370166082c40d8819102d082e3f3820b100e210c42082e3061a1a0438f420b8416202c404880f0b8e2fb4323865915161dda105c8950e3e1ca4515883881cf08e458187b504ca062c0d6826b08aa291c5fd82950f422ea404a80e7026d063e0d68447000a251411c8b03190a082c1af818f11de118c0dd8c6904da0404449446384161f9a0c7c239140209ac13287e50b5a063c2ac87ec86bf082c0d684470cf200144a282391606321445283650ce6040463487e50fc21fc41d2821104d609942d6819b03821df2108c2970576321a105c44704720c0410784f308c6082c1af88a506ca18b4339810103320aec0e0821088c713cc0d68447000a251411c8b03190a0c0413582650b5a066c0e08831150e202a1afc4f3041e06b4002894504722c0c642829711de0d7c136857308be16b409b88431092206c06189b70e150d7e4778297072e13cc2238005128a08e45818c85033607042318c7d06be04cc09684a30166170c401882d105e204c1718a1e8b8720141c38c6515a113ce27981c10186279a105c283041513ce002894504722c0c64284f3088a0c0422387c70b8606ac40245c398e6201c40b88470ce60d9c1cb8bd7110e28aa279c005128a08e45818c85088e13cc13585730b860ab43d18a0d070e205c42081e905c630a461645c3841e17cc29c882d105e204c6458bed09ba07a432383970eee229444486730a36171c41a44f3800a251411c8b03190a111c14b87a309e6229433985c3105a20bc41a85f18b0227ea2e1c447160600144a28239190a0a5c3d185f306022a1a193c20f0be614e464183270b022102279c2970f460e5c4778c8b070e2f5c3a187210f720c241878af512ad06b62238005128a08e45818c85088229cc279879d0cea0e5c0808c69035a09b413585710336070414b87b505760a142e085c30efe14e42f888fd08c6207c64544639092206c42184631015207e3d1838717ae1d0c3a387210dfa0c242fe82e30b02205a3d1c80710121ffc2c0870a8eff06b411c8005128a11043ce81010f162b222e1c239000a2514220879d02022c0c0d6826b05761ed413681c118d213cc5398447190a1f943f685590f2e1f7a0d6cb03047200144a284410f3a04046348a73072e111c6428301035a170c3bf87e90fca1ed44718acf04ca1fc43f5819b0f451dfe58182390efe070413287b5035a20aa3bfcb03047200144a284410f3a0404634859b035a170c40f8c850f8e1dfa40fc005128a08e45818c850a7214fc567882c8f8f066c13287b5105a06ac401477f8b8606b42b98005128a29cc1cb844704722c0c642877f10061e5c41787c711fa25a23bfc5c3000a25142b98b03047229cc1cb8447190a0c040bf87b511c62b3c1de877f11e1206640c881f0f472fc432c8b930eed1dfe3bf8807102e21044238a2b0cb22d523bfc1790efe2fb441c477f8eee23043bf880913ba203a3bfc77f0e4e1ddc3408819109a322432c8c708d0323043948a2b13ba207a2e1c1ad000a2514220859b0ae62c0c11c879d020231a45398397190a210c41887ed0f6a2b3c1de82650a72212440d819b038213744058b7f09fd06b600289450882166c41d8005128a110458182390f3a040463481ad0fcd15663f487eb0ab2066c0e08bf10fbe1dfc1c38727165a187c1844559872e08e4180826503322f4c14b820b11fa321a267c4451906201c5cb880e888b21040d58808864f0fa43e3884113aa20220d6c1ad055a0fa400289450882166c2b98b0304721e740808c6909e629cc2238679190a0c9c222885111de2912193c23909e60c040e0819917a6082c1938310888b14e411c830102fe1a040cd82dd00ea170a0d6c005128a11042cd8a73072e13cc223823916063214180896114aa30ec0d68946864b111c4b085f3159e27fc2788005128a08e45818c850602070413682dd035a30ea18ec3250c360c720d6c581055a14fc0bf8641186222743d287b10f4e1eb40b087290e22239c37e84cf0c02097c0cc855903c206b43d1885305de13f4222874e98771e2c40a4a55959e27fc2788b0304720c0452a8ab505bb09940cc828305b92ad63cb8c9294ab00144a2823916061e5c3c58acf00de01b41f28a7308be2954649826494ab023c09b80c310092586002894504722c0c64288368f4729643208a5518611e5e3c58acf09e2111c002894504722c0c64283010f4625840cd81ab04da20b440b8573070e0b8c3cb8397187619cc4524961860208e40028945160632142238acf0f161e8c4b08a871569323e39286d110f21ef44cc4a87870e29644c7881b102e0e1c2c08c5b0f7a2a1c33e4ab5959e20aa4b0cacf088e2c0c11c8005128a31f43b38675052e0aec22081010b5a0d94136839711de066c09680b310560e1c55a830e8f4727fc3f3479784ca066414b81e107de1d043a187290f7231ac18f478b93fe111c002894504722c0c64283011296258464a87a3047200144a28b03190a20dc11c894b12c20aec41d8447000a251411c8b03190a0c042788201033219444b0825f192a252c15d8297033623f456787970f16323a64ac239060213c410081991927)))) (q (q (ReplayFast.packedGroup 6 0x186630c83308d9307f44c28b3a8c3716fc3f343ed81360fb22dfc641102a16fc62a863b0792035c60f86198c6e26ba016c02d0a19016625a8059026d16fe4158c5f0c8216fc40a8c55083e2de441b883d13ce27e441d45bf98be19042df881501ae315433386190c36107c39d8b79150e20dc0d583090e4a21e427f85730d12315431d86b70d4220ec29681e10d9116fe3208815070a190462a838306de199c4d7847115162bd43fc868d07a616d452240db935e036c2a3899d08e208045568009082a16fa633c0c1007231960ba80ea98bf190440a8c55083e26bc2a3899d14fe08042174c558c7a20fa5bbc34103fa2ddc59d8330890b0d040fe832a84a719bc242404f8b16013c1294c4d85aa18524edc9db0cf930ee33884c50d6930ae3398b4a9853075c2874c1782f605cc039492f81ae24ba604c671098a1aaa2adc55b0ba92bee0608afa9233072c48c4bfb81da03cc06a804300e52fc61d0829f07dd2fb60ba807297c3026c05c4bd7847629e2364c61b03560ab429f8c2a859b0b340ba86c88127182c049860c97a708042944bab80e6283c06e4ba1941e24b2492c1f512492e5e037817c9727030401c80f2967f283c59f4b7b808a2dea1f6c16507d92dfe022807296f705d407948c3918619f25bbc03d068207f4195833115a22dec47780e896bb00f400f80ef11de00ac1104b558ab62c62599c5e309de14b2596c38506de1f4a595c83d06f6208a581c82b070e20f257ac82b06de208a572c59d0a1d2b460fe8c0916752b3e35b868a95930f4c17d8334957b11cc31c442f883e151c274847108e600242208415158611542868021085d2ad6276863892730bec49c4a9b991e0c22546ca8d10712a562ee854b0c152a3641d841f12c52a2e40a87d70ff2208c25a84b30ee623f24fcc54b13f12a1e29789f914b12a065d088f294e71a2c2d082dc94db062c1024a55907a1fe433388d694a7185c4f6487d90fa0c22419cc791039043e09681370932043a3fbc06104ca291c01581368fb71ff441983910fed1f565f087db070e1f52522ca4108810236046809304511c8e391830887fb13bc33a8a6c87f30ff41fc832e943f11c45244a018c322802506c53f09fd28062c2853f155527ee55e83f493cf185c30d8387165527561cf89d493bb0bec19849d586de0fc24ddc2a9136f0dc44dac39907dd261e32982fb136921561c1885492fb05ac15883f489c3073427049698e6621d43dc835307de04ec33f848f0e35258629e8c30836f188c27281b690ff060443f495f8b0e30da4a5c0c7128b017409a49098b0e12bc34148e98d7e1012449c6bf0805221e4328a0890f7162433e485182ee0ffa426cc5f061d212606187f0908f1e9432a44e1818a0c620c4c4e10311210643a897c906b069418747f185e61fc2417c6531375207e1cc8ae690330e1457246d7806e1b5c366481383aa279a407ca8d0a5920261cb83ee8fe30cec18947c782d61b3a3d4c1e906391e8e0e48c4c8f3b071c4f5478b85d6319a2f5c63f0bd51dfe0d582168efb02641914777854e231a3b3c2e3074a2a02385c4e915291ba62a981cf17551a06393896a8be3315439245eb8a6632322e6c7a71735170e1758c670ab3223432a44f38c7e21b2222c8bd0ca90d7e0d5887b155d0c964c38b9a85bb12cc220421186862392105c5370c7e242460c41ad96ba23c460b418f81ce1e5c11c8b03035a0c04105867306ce0f5c10882dd10160704132826d11de117c0c742dd81ce1e5c40283010472039c4ff8acf041619cc1b387e7072e0c94415420b81ce1e5c56789ff09e206b4002894504722c0c642830105ba082c193c8070a821f7a16ec2dd0be6039c11c8b0314aa2ad413642dd81ce1e5c3c58acf13fe13c4002894504722c0c6428447035a110c180820b0ffe201c3ef880b1006203c2d682110ece0e9432c8645186209b408082970f4a1ec43d3819b06ca230443a87110f7223bc4fe8697043604cc58d895f094619ec2bd8a9a84170704132826d08be16b416e808f031f030c09b40e7800a251411c8b03190a06b40c788fd129631a41088539064e0a5c07381c104da15cc1af883b04161eb437e85fd107e171c41c435f8fe21fac3f685c712de1ea42fe420b973625bc42640e7888e08e40c788fd160606b44a58211087a17ac073832704160e5c45286570c4a0d940028945190a31a4180844506be117c136818b01ae0cd2222c239000a25145818c85088e063c47e894b18d206b41088539064e13cc14b820b072e229432b8445136d13ce3f887e90fd62ccc3ef4445833609b42b987c7088a2e6c3d387ad0f721bf433e85fd070e171c407435f8a7219e43be883b052e0d7c2798387072e156409b80b3061e1b443de867d0b0220da279c4f3100d1566374828314a513ce404880f0b02133e4748bec88c720dc2c0883a86bf20b44178835106217c4401432784722c0c0d6818f1296084421e88fd0bd6039c63484470cf200144a28c8504ca066c0e0877d105608e413281c1033609ac2b9883b106e28344024211857616b4135420b960608e40c7894b18d223f40d6843d088e00144a28c850a7217ac073820b0382099413682970ae620ec41f86590b9a20e2105c67904221df4105857304d60a5c193882d105e20d45cb8830864f20ec2c08327100d08460cd89b704ca) (q (ReplayFast.packedGroup 6 0x1e5c17683a5100a20f441c86590c9e107c2a3870a901f1f9c48d801505da20e445f879798fe1e5c32a42ed85da2e6a18ec64f063a0c840f0861f12b61a5c25f85c1101d109639d89050d3a18dc2124945818225123cbc3a50f4a1ca43d8872710ea0bb440280df106e20e45a4878519060f8c44a81e30ff2026405c879700160022019c03f0065246e00a8814917f107c327854709d22a942918c4687c702ec1f148918336265243ec54709d2246a3d4c38d0f511f1e0b287c68f5322443c746ed8c3a2f221f1c30301a20f8a31dc2a116e518660828c848a4714a4291818b146d140617a85cf062e136c0cd85008b9f0bd445f45078b622de2176c53b074a0bb21b5c1d9038a0022176c7b10e221e9446088890e5207a44cd87a910b60bbc4ad85cf0986033437586ed05da0dac155800e87c711cc31d40e785ce0ba405c4015802a20fa019c41503ae2bea00ac0330092194c0198341002a024407341999112230428d861d1599039e1a080d701ce23e45b64091817a033c0774015905600cc30c8091002903262c0886c802b00cc1a0865301ae039c0cc887d0166106c02480f102c20f8c0f08839100a1f5c41e8507095a2acc41b8823002a0322487c54917ba243a048c033012218660fe86510c31260e2b98b788123194c04848b98aae0a6a048c033068226fc06b804901e20f8c0f080910332106c283c83909ba14cc32a88b90a390f8e4ee83e30655024601989bf0682039c41b83410092035c07880c901220f8a064c3410092035c078832f065618dc59d81f90902260c61740918aaa0d0402480d701e20bec336898711da23bc0488c2f045610d40648507015218e24dfc03310fb0d04024887d0682035c07388f913cd21f606780bb01dd1f5630f861d10f91bde2758570853711b421941ff855a2a8a0ccc0d713e9036e1168198806720ac3f389bf0066036c19d80bd018a20e406b8be70011036e4df803301b607fc06f89ec83ff27b40ff87d7100a1e9c3dc87b110ea20f44fc8b0312ca1e3c0c7829b18d2113425287d481b700cc37b80db107126fe4df87e687db1ec439383ec937f26fc01989ed81ae20e432a85430a5e194c63f883b120a107c5d6861b085d036e06d8654937f1fc437b43ed93c60fb44b546f78dee037e06f88048fab2e2c3fc40db81b631fa0ffc7a70f7207fc4f6880c83ff1ec4393887503fd1bde0198839083e26fc06b82fb135e1cec34e842593e60da2211c101191507fe1c286f6832b31c41748bb6806700cc41540e781ae022455880ee806707fc07380330ca6035c4fa88230cca0e7c3ea82f3109202f40628b3d065e324c004819503160f8c0788ca5084a108c468850d106d07fe289803303fd297e1c1883483ff0bec32980d7155227741978007000a07fc0c583d100e62dfc1888b4e81cf00cc073880505e60222073ca5f01cd2ac601f8b3a94bf00cc17d80898ca6035c07780ed011223b2019c0331055112e225874e8fab039c4024033867600cc40240e781ce1f9a0c8c1ab12d500ce3f3803301cf2e6c06fc7b10e4e21d43d2873315ea317a019c33b100a1f9c289853b17361ec443a87270e2200cc05980df01ce06443ea829b18d20c2c18782e705d206a43638b890dbd0646289853b17361ec4393871101ce21d4329862f0fae05a41f883970321039e08889f901ce1fe41c18a5e8067035c0194a5f85420694453821b061e0b9c19ac2e9184500ce19a80330faa2e6c3d888750e4e1f5c37bc16907e20fd41558c61156206a45df8c7080670cd429d8b9b0f6221d438880330cda144c32987f9129206441cb83d116fe03ac0b083f10c5f0e143eb43358a762e6c3d888750e2200cc28987f901ce0bec3298c65066a18bc0904033854206945cb821b02c200ca1e7c2ab0d990646336812185f6064200ac38502d20e5c1e883cf07e201cc3a0874300ea230437b872102420c2c18780150c3e256c52f8c0309861b32317c2070c5e19dc03884c9090132963d287b1118221d434c8ca3899a0fc2632c3d1079e01cc5bf8c6499431dac49e4b97870631f2522ca4513a90f8e0a88b9707c5327e1b9836f0fa1327601e8c97056e072464dc1f9044132660e68008992f00f40608c9501d205bc03943ed802e0dbc172839f0cca1e943d8873310ea0d4c4ea83ed07dd3256021817501d12fb60b78bec99270c4c05e80c500121f5c48b83890ff1323e2d38c8d857609ba554c2fb13ba2aa41974b8b97322e2c63e4c8b82de04b2144c68d0d16168c360419183220a22644c103144e01ca623c5a3188d064619a819106cd321e1c287ce990b12cc098410f821e055c0964c8387060a841f74289866a0d9c144820693db19641c689ec98fb0a841fa4c7987e205a43eb4c7382c6059c3664c71986a2132634c3a916a12136426830898bf1f9c41182e50cca0e7c4ea896b13c60d4c1f781a907d92f9e3288be68ffb1ff4406838b0fe531563ef83870fdd24ce499880106e21fca5e9c4b500be04da5bcc66d0d112a2e18881d303821fc4543c0bd00112916469896a93f302ec4f3c0c1001126160d28984882f105c018498592d6234c5714981974604c230dc4f117a516fe31f88390c82186c2df463b820602c230dc61b03fa18ec30cc0d7068218622dfc63b18aa16fc3f0841f0092153c4ec8a7f0866114422084c51301) (ReplayFast.packedGroup 6 0xaa43f648d391a62e5a628c56906d92d562d28510891725943c7844d09162d52624c4a50aff16442bf8764988b030c4094c3b8cda1a32537c66d15891e4e1558b8a8c3713a42a289c30a12186c017c02f001117465af8a6f14550c5622680fc84fb03140ec831483df0bac394873311821e2c4ae869704fa15840f785d10adf1c1c3c944f58672271a0cbc56f032e13d25e2c1bd063107be175866503de1e2a46ec8c10e52172c0f388dc95ef2a1c3ff45498a922f12375c33b15ed0c1e18386ea8eef0a643bb444f870a113a617c4ef1921000e21d8002937f191c4df4b6b868e2daa5b4c2a516d12e862c08c5a916b191445a4b778ca22dda4adc64712b527663268ba0925f153c4ec480f8ca624ba22ac45308aa1a3a3bbc38b0eed14c61c5880e879f0e141e7400380da000a267c531099d2da629a8b68899716fc26545c38c8a170a4f4c5bf13d12a5e1da8a968333190c0cc44478c86111a45ac3af116920961c8882496ef15245bb431186760c424adc53512b52cfe3288b3e984f1aec62440b185fe02c2611c33b11b522e602388b881230cec0484acf8cce2b3a529c38d14a524be19f892e981312cc62e479b8b7e1e6a3c2c5bf0f09300e2df8a0897f3192c61d4bdb8c963022564c64d159124e6326893884a719241294b338c922cca30dc6510c352f261a28ae8978b13a448c4bbf808608825dcc54304312ede1588b8b82ce0fd257cc65106592bde5c5831083ff0dd40ff499f8ca6267a4f3c5ab16f1113e43a872707de0fc4158829f089d1a1e01c809488332be457b41ef86a2061e0c381ee825f017409740ff93ce19d422040d98d0e1062058c0d901fe02c25c5c8db16912dbe1548b6096d713c4613800896d3069c2c284ce96cf32643e64b4f89ba14d455549c78ca2271a5a4c1bd0fba074c0e0800886230bcc188494d838a253244dc9c50c6a226a51ec1d7191d11865238461147a0636146818c940712d45014b4385e60ce41894a898d1619b45444ae585e60ce45b54a1f8966287a516c27b0a35280e2d7868c93e719b4345477797321dda4bbc1ab034a2c2a48dc66d13e5218e2598c50856b218c15a487f89d6142a426c4b50b6a1a32331c66309821a62412c8a30b1e2fe2407cb5317321ddc5c646eb802e1e6c04c86ea8f8706ac2a0898e8f5303140ec83188eaf1504618472d83d230b2378c049082600c2375c3ef07e21e1403e827310fd0f3e43a872707ea06541e74015802a20fa265c3a50e5223044bb8766889f058c0be44478b8e22244608b6e884b0be405e8314881f13ac57243ed98a6228a176c533131d05f636f86cd1772213200ac2ed002a05f440a882b074a20f43d487d707da0e1c1c58805049b09343fc43ed8cb20e941f6867f0996134c3e189fc87db1edc3e088c110ea328c4fe424f838e0c62126c347038e2ba20bec2ed09c20bb4024882b1236201412683a5022205a41c2881913d21d043a1874503c21ca439088bd169229ec43b8c31019602640cd8017030202cc29780eb0d8e0894375808f019a04e40be424d900a0bb4024882b12360e943eb824d10462bd437883ed0e3e1d04618896b13aa26d4297819b099a0a5c5e288b4849b2014415891b074a0bb41f1842501961e6c395872f0e521cb439087410f92111c3fc8383101e29ec5a983f107de06bc0d8824f049a133426984d705321a6436788250eae103c2274447809219e4223800913f2072402e80311346104c2208915820a12cc4a2442587c619b4402804910560e94212883916861fe45168c3111a2299c297883710760a242d18baf09661104275891514062f6a516c383074a1ec451688750aae215441d4b438cf2111c5a180090e8a277445e88d1106d2d0e223800913f200f40e4805d18ce03ac0b0816f07e601cc14b8c448de30dbc33282e3074a1ca439988c116920d4c56d86990142124437844e1868e239446d84e100112cf61a381cf062128b61d287a50f621ca443a87270ece0fbc53d81e1052e28b257dc6fd0bfd189e0e5862695af0adc6224a87868e0bd44728313184e2a1a566c383114d2ace5cd888d1455298e1b38a6306d92ac60b4838d07e11ea60b484ad0f512aa62a08654954b105428841998b8e0662531c1570219281e0628ad6916b19943c588b50d3127d617a8b6893e71a2c6368689096630f24f3c3030206309422049dd8cda2b1425984b500ba075c4d1844085db0bb441549bf83d214ec28f88a908362d9a4adc1e914c524ae0f4878a85db0bb43f348dd96860c7a18ec1c112550bb618e891b074a0444176883d071a31e44478bde85db0c7448d83a5002a23741768c7f0caa1ec443a8ae712b6208a46ec8bf05d90c763eb831d0fcd203e0b582a707e51c2e46e802f08610c7600a870b0186246c1d282ed13ba20f418e8c7f0caa1e9446089bf13f90c7641e864f074a279c25f880f074a282441d8b21063a1fe43a0863a901f1e943d8872910ea203c31d89ed938a1fe24f3c3a513fa1f2c43a863b154a2c843fc49dd802a0bb41d288bf18fe19543d287291182256c411866512b21a6406584bf0e75256e32a87a5074a256c4dfc4bf063b2304394831c92b719b432a87a511821ca44ad832101961092176c2ed1071203e1708637140e0c8201bc00f006d0c7620f873b01960c723cbc1d3062d1c2e3f3880f1236))) (q (ReplayFast.packedGroup 6 0x20e20fdc1fb107107de0fb88388403080441c441f883e20e22efc5df107117a62f488388bc7178c41c45d78bae20e22f2c5e5107113c6278883883fb07f441c46498c9220e2327c64f107115362a688388a9f153c41c46518ca220e22a3c5471071152e2a58838913f144c44f42078a26081a2f6c5130bd90836289820c8a5b14b441c45278a4e20e2292c525107114a6294883890af144c42b45dd8bba20e2290c521107113be277883889d313a441c42098a26082242fc85f107115162a2883899c30f0c3398bbe8def165c37b47bb85ea1eea2f8c2e3114206c42f8413d827a0fc266fc12306c9172665985c899bb1ae43454cdb8d761aba66cc2e31689335e31e801499ab197c4364cd3814e2732668c53709e52d162df8b44931b300c432898c999f0d2407c8403059e23c22b7c56f0ba9314e0d88c52999b19cc35686af199a262c1b3836506061e5a666c00706021e5c1b44ccb8f621e9c39388e7198d094632f825090cf012406b86b310ce305a4ebc33f07fe0a5c47d80d301d2275c1954cc98cda29d44a48c16800319940004cc7914206c42c28a4e89cf16042734cc588d20abc300477189a2135c3b84cc382ee0d24660c04901e5139e34187bd117a324221cc5bf05ca24041bd865f05aa12a42528b7d0f3e10e40c284e6997f06944c74cbd80920d241154cbb8fea1d82164c40908060b2447842d585ca0dec184428185aa05e45d488f105010b56201840905aa23c265cc2c1182e100a65bc34901f10d561728354996b031418b4b358f4e1ee43d88875071a2cd2659c65d094a19ea542c589150923761da88dc9193008404a487b8cca2322128c37f10f5012e025825083df190432f83af173e15040f787b712052efe32586ac85030b04200424184aa0a041204b9f8b1e21b239cc38b0b1e2e7a381c169070a0fd218fc34105fa07d45df89d884270d0406782ff192a27620c3c213022b197c1ba839905d619043d287b10f4e1ca43998875030e1ee4190835302760fc4436867f0142123c08a83148427197c1ba83990c8219540c387c10cfe03f43948741042503f632f83750c8219540c387c10cfa19fc226839905d60c8413987410e660d4c0a180a1091e223c07e42738732197c1ba867f0427134c1f8418787320bac32088750e621ce44da83f1063e0d4409d827300fa084c38181868f1b078c3c682328297052c19044d58caa1eb437e87a70f72162434184d50c01312633f8c490cf932c63dc88e7034e321a434c8690d05226e2a8889a995f19245b2498d8a8616fc1c881a50b12263430f886c994b01242a78226936713a44d94b8b8b7e11c423e84c500292a962aa8aa4939b126c4e64ad18a9a2b444e340d188e60344241495d8792316a117c4ad194903e6204840102f623c207bc66506a6257407b80f9045d09e60bd840883070b942df836f16890336191831f02920332000c279002e25741a986970ac2060c04d8000966b2fc4484871b0746328a38dcb7d094e2424463871b17152a6e3378b3493b707843c2470583e210343aa87048fab2a6c3ea862113b52c363328b0c995b069410a43ed87220fb23fdc19b03621fec1154cab8aa224d2654c151021d225e44b88a2994f0754574429d855e0a744634ca58b120e54341465b8cb615ec33d4af98ce60d9c14686ac8c2711b430945f5873e0dd4245c6590c7a1e943d887a7118221d43dc89fd0d2e0fbc4b285f509152a7617d8af88767193454e40db85d61ce4398831f06a2078406d414787660d4c0a386989947129c1f783f102c61c6a1bbc2e503620ddc18447b584761ed41354ca182d20e241fa4c6f8a7a31ba47ac53311e9314e2c789030f821ef4393877b18a60c2264cc23f06cd324e2c285ea992314f432a427987620d4413c8696991f1c843d38aa8991717d44ca443b887610fc2dc4a018a7e1dec45e8a010ca931961528c6492eb19342a68974990f163c4cc4b0f87322c3a376c6ed10d91fb615087ec81db033c0764b658cde2d92250c671094125a61ba865f0caa1e943d889690f4d092e32f865510da1e943d8873310ea0d4409d83ef04e2092c15a429b8aa20a6a625cc170029174e62585d2990b0e8414c8b7294e72134539868890ff167c43f4be38bb211025d9c1830d9524ee5f1893b0445223e1cc89ef111e2ac22ddc45f0b751fd60da8bb2849f0ce412747cf8fea2b943f147cd8f9a2b943e747f3990a321c3f94c8587120e0c3e84c83826a020c09848df8d6e237a240c471098a12025f9c073128e2fca046c5dd0a9a25e40468612936311b44d84c798c9a01cc50785e90d592a665568a990b32210a54ec3d306591fae35b8a9c8fbb14dc2a1853d0fd61fa443e87dc98e31e645b744978d5a1a2c24b8c6998da1a242b18440851b15b414685ec98cf31b461e868898cb14fc0d38214943f131450f4c618cce19cc4144bc58b121dc2465c1d504cd1e5e24d88ca818f031c3cb45ad8b5a2f122c8c0c705e3076418b42358b221a0a0c4c235031108c6178823112b9314633a8c50984b19d46124c5f826a04c403080571941305660a806101fd2f1602e81d319192d562088b5496cf033c0044911868e155c48847d3868e236c47287d301862f123e9c7d316ce262262ec63d0d220fa400a49118092244262dc2f3067620ba629c6210a052e5e2df88048fdb) (q (ReplayFast.packedGroup 6 0x90c53c4513900a037c25a84b30882167434486b71076150c15684eb0922208c4248243102a15c42898b0f0b82135c57d872e866319542a18a8c8487208c25188050c4a16bc21e845f08b212d441e8331194e2bf41214625900a208c251843f0966125441e865f06ea0cc433f8ca70f7a090c45e82f7173627da2d7c8050186110425b85690d12212435b8815107616bc17c82f70012076420a840e8b5f0bac1cc8591062e066c0e28709001211cc6574491900a0bd40618591062e07141f1800886630dd432f833b102a2fa433f811512f603f206fc331105619a433589cf066211042d7866d0c5a037c2488cad0c4a075441187f905420dc455184bd1075189619880df1009124640281cf0fcd037e4e786690cd6110422185af0cda195c18280df0922083c44080150a8a24d2248c63d0336208c172839f06de25ac38f86d10fce1ccc460874503960d441a986990d2e0fbc248856117fa2c6206fc9cf0cd219ac2208af10cda18b406f8b710fcd037e182820f01be2e6a2e6c7210b990cc64e78cad0c8624dc33683310a7619543d28729102a24ac4114331995a24dc10785af0c4a18c406b833f0662307c1e28c96995b19ac334844115e22b0a64bc18b040d24de49b87e715e218b45b8c55508221422579ca17183d2bc6335866915e12a0e0388a82930b18f440288230fce0b9457a896b073e278c4c280009103201441187e710762bcc4408a42945720144118815145620ea2d7c9370c5a16bc208850e950332b464b449f96e22ada24ec49d093e18e20e6c1cd018a27aa228c337150110c6219843108a21102125c3750495328e1c68ca281ef0df407b40638aa2018a5cfc659173d314e1c88c52828f19940a348dd8c8a2372046c06d0119217e1a4885e98b30f0c62c4cad867e32b2674c37319d11f4e10787d29a2b155c68a4d0187ae34020a7c151029d2c363228b0c90f7191443d4867867e219a625c06f189528be2a98a2e802b1af400a4ce180e201b43d0473f8e7e1aec5d485e119c12d6622f8b58802b1adc00a4d1d8b5e2b0a68dc6bd05a232da68cc64f083e14a2372cb5f0dca256a423c889108d345e1c788a09a2b0b443d54d1397fa20ea688c5a117ad00562df8014997732ec5854d0f8f4e1ee43d887271a1d2a562358a949a1f06ac5a04d0d8b0214fc0d587d483ff0dd41cf81ff0916290a685c375136934261a28a069a0319cc6844abf8ef62afa568c53b03d2170a47fc2cb068a1aec680485f95a2217a122c0830489222e161888a822f045c1a9414f829e053447f4d0982a624fc31586ae9907320c49e813095f30bec1e9864d15f11b9e3738947185504f617185bf0caa263c5a287a50f621ca443a813d064133ee067893897d7155c5f54ccd8ce218e257ec1c515f9316635d8c5919f63332683c65910d934162e0852c91c30d0c4704d038aaa2692680cc27169b10040bd893080c71694208846b0a222d3430a81d9010a018a67fc97312e12eee5f680e8964b2eec5924cfd8722163c0d885330fa90ece17d83b299f72ea439f4cf9847e002267bc3910b1e17c23d5c3490f5533d632485dd0d5933ce274863890df0dec4374cf1872e316a656ccad02e625ca65ac1d31969034620f80d099df0dcc4da42f1818a0bc2676c5a3138509f619d82f304f933ae2ee86aa981f26ec5008744846300bc60740f7846203da609c2e506f20c225dec64d1825061626e85bf0caa1e943d8888910ea1c9c674817d07362ef41f741818b8206040c2851a99d30e740b183f095770aa455d885481271ab4355860d0126057c4a38285141e0f72673c8f106d132b664b8401078a305a568cad10086285a64bc33f15a530b61528cac9497034c1954a2b8b8e16fc58689c79496233a4bfc341138d1cb61b3823700e50c1e4bf8c96827b04f418346f9834a0e0c50986f90e591c260f4899b0e1230b23bfc72706ed1b5e1c98bde80f307a417185bf064628ac0a489950efe09d403c86d694c70b2407c817311f5001e0038239031e298a16fc24705bd33960d885ea99c70a0c1024cd7851a192207bc37d01ed218659d80d7067e007a41ac38f10690d8e50f88268007114c22f805d0202048c47d87f704de218411b836306c2000c0394b578d22335a54ec2a50bf9144e175839916ad065e2898196851b144c1464839953a20e24d9c9b3107132be657883895f3144c57c4ca5994a20e2568cad1107125d64ba883896cb2d9441c408d811a20e263ccc791071186e30d883896d72dac41c44f589ea20e24e3c9c7107115262a48838921f243c41c41218a260482291c523107121f643e8838917f22fc41c4be797ce20e259fcb3f107122ee45d88388d931b2441c4bd797ae20e2242c485107110be217883884a7094c41c4a95952a20e2599cb33107124be497883896ef2ddc41c4c2f985e20e239dc73b107114e6289853887fb0ff441c4487890e20e24ffc9ff107122de45b8838935f26bc41c452b8a5620e25c1cb8310712c86590883892e325c441c4a6194c220e2490c92110712e9e5d38838975b2eb441c49c3938620e2485c90b10712e765ce883892c7258c41c4a4d949a20e2561cac310712c165828838946328c441c4b17962e20e255fcabf107129e653c883894ff29fc41c4a0b941620e24fbc9f7107126764ce8838920b241441c42038406) (ReplayFast.packedGroup 6 0x9540a981c1177a20543398bd90d4e0e5c17a836d047208dc415813f129a1f5c65a8009017a204c121413f821a029c12a8153027e0bd4339893d0cf205d425d4255869a091c41e825509262a2209fc0a7021a04fc41584bf02a619cc0e08bd9072e251c0af87d715620e340b484ad0e861d143a487b9117a1dbc529868309b215cc2328259107617e432a4259857618420afc0c3144d054e063882a827f20ac17a815f06d219cc063410d814e0bd43dd810d06d219dc2648153068a0b22086c15f11f60d1407c40a78936056426481c1014e04fc4a3810c84ab20f43368258814f056417a8673014e070409f89470e5907063548254832f160413140a78ce607040e9800902061f5c0e387e70336029c41b82f50d460d9c12d81971056231435d883d095a20ec231826397421ef433d86170c3a32443bc8a0c832f056417a86730d460d9c11b80730382074c004849b14e21a7c0578103038e029c131883d0b9e065c06842638fae01d4221883718fe308c40a83591861095633982f506d2126c1b3823b0882056411b807300b6029c45286a10d4a0964131882b021a074c12a800907be02bc05587d7071a0f92086c67305ea0da424d8367047611040ac823700e6016c4528311021a00244a680c307be116451c43118ce60bd41b4849b02b20d9c11d8441046e01cc02d8479107609640538263105620dc08187d708ee0c4440a44798ec6323223bcb3512c10f962e088370ce6066c0e387e718fe0f9440a8c310dda1e94231888912b633d21f2c67305ea048456485210c710f7e4a68c2b08be00240e9826e86b312b41c687b10f4e21d43dc8ab116a6129c32d83a1118d098e17a88fb11c6289411b8c16827f19cc5df8bbd102a126c339825900de0bd400380a7072e0f0c353882b027e1f5c121c8370ce6090c63f853d0a6621e44b8883a84b320f43448c6d18ed090e320821f8caa1ec443a8ab0827f0bd408188b6814f311440980a70f2d048e4e788d6817f16a461e406d8cb218f441587b70f821ef44608875117a1a5c1f883ef0caa04fc03e827703b617dc15a4067820a310c33b806700da24f443140599046030c030813702ee20ac1ba883d109a31744e7404b85ea01b4081804b0ff2063c45b404b80de01b45f680c3020a0c141a68111071620f43e9805900961102036c067017d012e40288490fce10fc2488837100a20f417a80c3062e066c036806f07d220541f28123009620ec59b8242817f02fc3fc8383100a021c061812c810f01bc5f6404b907a0444091804a80cf02fc3fc837110460e0c40282f5071620f43368067010624f2033c0bf0ff20dc4411838b107a19b41c1880505ea0db414583e90222096411f8c510ada030c3448c63062e12440cd8027106e019c0ee806d010a021c5a1821f07ca183c025c04b192620ea12cc0bf0ff20e2c41e8383100a030c4c040bf87d202fc12c8805160619b40c789f904c60c0c1ac8a73001201744a2812d0d0a23bc1354263984a2e8c62f4259817e030c62e883f128e015c0ba812c818f317441f40bf87d2208c57a8375100a20f406183e9123a02fc004894b00ba031c25984b5195204b4179844107ba23bc2d0828b04d502fe17c8a93017e27140e388370fce0cec0cd8823072e0fa440a83df0c820bac33388df109a20ec1568709113a0584096813104b2098c2598a790881048e35b891a809720f43eb804b0cda1a3432482f50ad21bcc47e83d509c2030c18b8a6d185d012e41e86b7107619b43eb864905ea0fa41828685096612d422084910bc629e45b28d11018620dc3fc8d13062e066c0258b4b17fe1ad442e812308f20084075404b8b0a08b41cb83d306ba20543208961113a1ec40b08719009604b2121c7e70c9219b424b891b0d121a2c6368a7318d20f5412185b90d5629b45b2847716651bb632086ed1861045617a82f31046205408a8c308e1b1c3455f4a9f8b1e17aa522c345080128ce17a834511b60bc4507cbcf001127de0bb89ef90d61f5a4e3c397075e208c6218b4b06ce25de67c84408e7f20f459583930e7e1f5a125c2eb0c8219541cc87a50f62045439488751336342c1f8807d049521ae43589ee925b193418f8341045600f40218009141e0bfc4964145802e06744bb855d06aa0d440a2809b07c125563398954808f011c112499785ea2f644528cb5020e002243cca3b07ae1ad40ac83688a0729ec39286d110f21ef44cb850292f70e4c2568722929b063c17a80c30752305445bc0c70011141e4e38a9e875319dc0828c8283b714ec1078c7f09d2150c41d84bd0a5e20ac31e83a9107a168c6238921082a141c3fc81db100a2534017884110460e7c57186650e82230434b887d8b822982420cc3b1466124425c41db8a0e13a4623820f060a076c0c5899c8a0f13a4623819b01be21f4402801514e6141c3eb882302d229121d4c20f18fe14ec41583a90f970e1c1c5880516421fe21d4c6590a76083c63f84e9097a14bc415863d12f6201459087f905422eb42208471116e26bc3e5884110290e9e32c87b10f4e122c43a87b9074e0ea45c486cf189125ee29d820f18fe13a425e8bad083e193c5c58440926f011450b882e910320fc63f896e8e5f0bcc32886388d3319246754625881a1d4c3b045af8cce3372289c1831009090e06f84b3096a1244220859d0a26))))) (q (q (q (ReplayFast.packedGroup 6 0xbac32f87410e861d1439987b9117a0d4409f867f119e30c42ae844d0a662c2a007c8150106009432080a710460bac02c8573025220ec15d85810aee161c27087e703d201b4504882b0f4a1ec43d387290e221ee44cd83ad001e04fc5e487d6827f0e04253400f848e0c1414e8765042a003c38081b902fe0962094c083004a01642b981290a7614cc3f38837058e26c444d8a2f04de030c22e41298be6029c411812903b620aa094c12905962912094c2cb010601642b98129068a2c9a041c025014e208c02c81d5038e20dc23187e718fe16040ed8ad1105623fc41f4025814e208c0c3882b0c8201640128463068a096a012c025014e208c1a289f7164d009602c85730a5e0aec41d8b2106ba009463f406d86ea0bac1cc89cb0665016605180a71046091c1ac883d0cbe0164041882b06ea19f43e087bd10ea22f409f883b057630c440a8cd100da0f7c41f87e7066607fc1cb8253088104fe09f89110fcd01b64158375073e01b209fc0a710460d6441e865f010620ac1ba867d0f7a22f43e088750f6e1ca402c8325021a03f441f8815043e11040f38252810704fc41d82cb031a05dc0518059027e20ec01287e705960d6441e80a71046197c3eb83810cfa1edc3de87330ef622f4041840107c22e6c5908c7e81070e5c09481d303aa31fc116808300c904a613782670106249a012c2cb038e0d0c3ce826f164e0094041812900c904fe053882306b220f432f813f0f4e1ee433e83810fae19ec251814102ee06361a2840882832f2412e818c827f028c15d8359107a029c41183e1027e23ec618881505e6050455b8b150fae16dc41b8381049d04fe1ac883d01460aec1f080a710461004204813f0702090e0bb87d6827f0e5c05182bb06b220f405388230cbe19f43db87bd0e661dec11680831262249c127813e845b09bc135819b03aa08b441b8a4f06a1063606189b880b3028c0c68359107a029c12287d70486205432082bb1046197c43686550f4e1ee433d84a300b1090e12287d706b220f405388230cbe050441583750cfa1f0443a8242848b028c0c682bb06b220f405388230cbe0e0433e87bd117a091441583e107ca20541798b1508222adc41b88fb0b6e093a208c43d08020f145608a1687cb190443643e1866e1652122c0a710460d6441e865f031a0e0433e87bd117a1f0443a80a3057630c412243df8ca20bcc0e3833903fa056c2a7893a8577150c29e85370fce20dc0e389b2831b20ec1ac883d0146029c41183df0a5e0aec0c6846b0c210636297843d014e208c1ac883d0cbe028c0c680610fae0e04279852f06b220f42ee8bcd107d0f7e41d843d06b220f405180a710460d7415d860d0c2a115c0c6c18d04d50aee41d865f05960aec415837510da076c31e8815107e0f6c62d435d86ba20dc20886f486bb13dc63f82c713910d66051868901be19a43358837088211541ac852f18fe14f4489883a86b3028c344868f0cd219ac22084b50fae029c1ab88228147028c41e85b50b4211043358a730fae16c441b85ab1076029c411853d06af095440a86410caa1ec443a881f10560c461a2891704b10956179833b1515028e0538823014607542d385b30b3e20ec2208255102a2bac4158ae50fce150c0ffc65f06ea19f43e0887503fe0ab41928333107e230c32883970ce22ae2164c34315d1095632080a30b4e20ec05388230cbe0b243f3854310da0dd412a42c983aa2cf4131c63505f20bdc681800884ab0e0412a882a84b72f3c12ccd090497236400440a3849620ac0518345163a305c1e582b90801028e41b80a31076092c41580a71046093c1c082558fae0d145e4817704be1022127c83f0a7a2f32125c0a710460dd432f80a30cfa1ef445e87c110ea20dc41d8961048b2054121cc5b03cf0e5c179833b0112030c55887d68147028c40a8763014e208c32f81e7107e19c4228882b06ea090c3eb821f0fce030c1274243814e208c1c08763014620540f3883f0cbe24443f3821f864a17745ed41e7906e029c41181e70702087c3f38b57058e071c57f888b11c2285c1e28244843f18f42a08d0683cf1f5c5ab8141866e127a051c763091217cc41b80a71046197c48887e70c82150410f883f11022b4468385c30f4a1e9c1c081e703c61ca446088e70f722564586867b0282028c254875e81471ccc17584df0ac2157c3cf84ff06ae006c05183e0843f029c41185f303b623fc41541db86ea092a091c64f083e286a053c0a7024620aa09fc8cb106d048e1a28a62814f031c05386730246192c35741238ce6048c0ed80a70d3218fc1cb8947078620ac09f87d7071a087c3f381c702d20fc43a288bd0caa14bc29988ad106d087e31f853b043d076e46f883c82bf220c32a413f87ae0aec4a383d5031e030c09f81d30012021e0438c88827f29f41ae8bed02bd048e05382f5048e20ec0e0839707ae0f544a383c307a620ac40a8123106e25843d88875027e1f5c02b804b01860fc41f78161052e0ab40af8c8906ba2d24132413f90760bd405381c107a620541e1882b024620dc320839702d222741568a870fcd048e17a80a7038220ec3398691024607546228813107a1f5c09f85430a6e1f9c32484e913fe340c31c80a90011070633986af06ce335c358413f87860f4c4158815166a30c2086c63d03b61952053c10d014e) (q (ReplayFast.packedGroup 6 0xb4c496410d97361ec443a8cf10c7503de2a8804a80c7055c03187d701ee20f402c883f0c96013432380831056012c00787f9021a14ec061814c821b17cc0ed865510461ec43d3867310ea1ee435783d70219055e03187d701ee20f4041882b00b220fc325804d0c8e012c00787f9098e030c0a68b9b0a761ec43d387b910ea04361c58c8516a6043425484a50a6105363f381cf04c621c2086c38b0be6076c32a88230f4e19cc5f987b900ea1a0c33f86cf0cba15fa07dc57f186d018e02580fb186603dc08884bb107a016441f864b010620ac007888f104619cc2a8806317c6024a07dc0f7022212ec02c883f0c960c6c041804b0ce22f6c23884c50bc21284357815707ba0bd458084ed05e21dd207bccab0095020e1a28059107e309c02580830fce154c37482d1039e010460b842503e60022041c04b195620f4026863f00b220fc29d80f7058225cc5d48d01010503de02c8b4d107d01665ab804d00b21f9c02580f7102a2b4407cca33104503de02580f703b207140048b57009a016419b80f9078a316a07ccc97138103de0258b57009a01643f3853b195620f43218a331792020e4f7882280b3012c5ab81cf0aa60b4465e404d8106012c02c81d9038a002417c804d09d219240dc8c3308ea333202cc04b01b61f9c02685f3001e1fe4676883d00b22a3441f40db89d2073c1a38d03194a10940fb800880b301644154083907e01345ab4059821a1f2c1d3404d809601644e18573068a10942a284e90a1a2a0440a8641195620f451988230cbe003c3fc80fb009a105441f8009075e259417b80db0f81016602581c5039e2a045d3404d809613a425e804d0b2e11043388b9d170633fa026c5dd12c615142108920809703e40258059001e1fe402680831056317441f85dd0c920e2c41b858f0a9603dc3f381a7054232c438687a70f7a31ac32a40f780b2020c007804b009a20ac62e883f0c9206e433c80f681f3012c02c800f009a020c4158c5d107e192433c8c7f037203de4978bad08b616f2041c04d0cf2016441b804b0be6003c3fc834501f6020c2a682d110be03e440a882303de20fc2ee8a3118ae16f42b28567141625c2041c00f0ff2012c026834501f620dc2c7805918fe03dc40a8641173e20fc3248c590106208a07dc39506fe1f5c140882281ef2a04025404d907a016441b804b0be6003c3fc804d0cae19b44e786690cd6208c31e8c5d088202fc4158443183613843eb87e718fe2a041be8655102a1e943d383af05d61ca439988c111ce0d4c34b83ab163e03ec3af404d907a016441b804b001e1fe40a6883f0c7a317441584e10d161f9c63f8a8111b21a240d38655102a15cc05f87a50f621e9c25984950e661c6447387d71556136c310864f107a173c31c882305ee0ebc1be8009009a002c07b414d907a01640258667159e1a643448493017d016627087e7029a016441f414d98ba20ac41b85330096003c3fc81a71502205461885eb0f4a15cc2c78729107a24ac5bc882280b3003c3fc8837034e1a4402c8141834e2a7a02cc83d139e22cc2f5404b906e20ec02c8823028220540de87e7009620fc5ab814d0782284465b414d86860bd42008403142224fc0a6867506ca26244728240809720ec40a81bd0fce0bd429e800f0ff21614025882b0f760f0c1a181c108020564508404b907619cc40a800f0ff20aa461887b10f5a21d437e804b0bfa17045df404b872e251c1f7838900961f5a0dec00f0ff205fe0a3814f966e0a940d3853d0b0a30c450087b10f4e1e6438888e70c0217f410d8b1b163e141423380110baa10343aa8790828f0a940d3853d0b0a25bc50087a50f621e9c3cc87c911ba1c44473860104362aac282846708d2004430e840d0e9a2fba0a0c059104620dc41d800f0ff205041de833717ee100c0a7808f12da284416c8bbd0fce0a0c41f8b691071050602c8823107620dc29e800f0ff216144158d1302821f9c50087990bfa17045de80c6828320ac02c8823018e0bd41e98af909e9043e5748a930379029e1bf80838cbe0f9202cc83b106e003c3fc8059105613843f38c0f140220543a28c5b072e26aa02cc83b069a20dc00787f90b0a0d1402c8691014e1f5c0bb80c317921024201819b052e0a14267808307ce0b64475821d01d1020e1a28177080610245e480c305e60cf40418a4c814f0d1441b800f0ff213843f38b69014e20541798aeb0fe200ac0ee8201133d029e152837d0c7a199429e858505d60ebc54b8a010e6e1e643e4814706a603ec550405990760d3441b853d001e1fe42c2883f014e1f5c1be80590cbe0f944ae881480b320fc00780591079029e1a2817701862f246088403079a24c45088083810a22140874059939e16bc4628c6d180216e2007c0a7104601642b9800f107a1a3c34486690cd6110425a87d7010620ec15d83568107003c41e80590ae61a244e7868f0cd219ac22080a708c20b2c5ab400f80b2003c1798083066e2c545408462810701642b98083031a01642b9882b0106003c3288463014e208c0a0817f037317742a58a95012619c43378440831b0754582417f907e17d44404141838e0ce40fe854d058e088a041c63f014e208c04187e70a7627bc424800e82530e745a8408395ca003a036c63f06ea233c3d887a710ea1ee4674871b0736328a012c3990c82) (ReplayFast.packedGroup 6 0xb9456689b515ba1e9c3dc87110f4a144c3a5808d176e01dc52a80b90832197c5be809f0e0e1b843cf408d906e003c40286cd186a027c21c8a5480b31924025883b001e20142df8059072e0e6440a81fd068225fc24289ad0c620bfc36480d3001220dc63c853d14b619543fc877f0f61016641d836f07d201643d888750e4e0fbc4b5829717fa066c046881503fa0d0418f8221008600f459c89d8811b0dbc09e81870a7a20f42a4883680b320ec1f485bf0caa14bc29e8837009213a402c8a0b102a061c41e89190ff221543a087430e521c843c2879b12d6278c0f080cb033602cc0758225011e0b6a02ccb77019e243a025c0c700b2012c40a40598bba1924007880506de0fa41cc813d030e14bc41e866701262f6c05f404b801e20142df804b0fce01643fc89a10e421e9c32a833118fd01662ee83e900b22f6c3b140598c9206e2025c97503fa0d0431a808d167d010602585f3001e2014411836f07d20b9402c8041041e14ec5cd8b450f4a1ec43d38733118221d439387b9130a2b744b58acd032220fc0ce883714aa197c480886f089a051421b848f0b260d543c487130465010602c804b10461f9c02088370a66003c4028823106e16fc32a87b10e4e0ddc3fc82c70aae3174089883e80831f5c04d8553001e20141b78049022a20fc1cf86650082205409e84cb0e3e1d044b583f1033608940f084cd116901061a08925008208a400489f903f2033c5dd41158092154c3eb8115073220544968341124a074400489f90425045602485530fae003c402836f022a25ac38f86d10e521d141f88161022e27e40df831f044a276c40a411781e603ac1a080cb0f36205208ac0490aa6003c402836f0336089449681e1102a1e144f4872b0e521c8439a87b90e82278c1f7811514aa134c4804115802e0b9412481a117c20d3a089c36f0b7e19543d8872712d6066c4968815021b0e6409e409b92f20afc14b800f100a0dbc5f68049178620541cc89b50e821d0c39487210f361bec4f140598096003c402882306de0b942df80590e821d0c3a287330e421ee445e896b13c619545cd819b016614bc29987e7106e012404d8979178224d41a0883d102a197c4808399022d026e024800f100a0dbc0b48beb044a0d040f08815073227a202cc04b001e2014411836f0b7e016436887210f7a1e9c32a8b9b0a5e14cc3f38837021a0a5c04d8169054e27541f887f9107e0e640e5892d1029043600787031009026e4118ce90be6003c402836f02d20fc41cd82b5126a20f4480813f095e1dda02cc05915cd01b61b7853303090166007880513c602d44b58017033633a41b782e5073e0e641cd883f102a01640b3879307ea1f9c14b834117d501660cd817d0dbe20dc58886c70fce06842a987f9058e24b2025c00f100a208c1b782e50b7e20ec29b88cf168a1e943d887ad0e66222446088750e4e1bf456a896b107e005c025883d0cce01b441b8059016a33a40868bb70135043600b83ef07e20a7c0898c7317660d3a04dc00f100a16fc1cb83990736205436f864d0d8e06043564059907a0164007880512d6066c3eb8a55096a12cc4d084410fce01fe275859d0aaa142a036c83b1046003c40285bf119e1e944608ad5107e012c41e87b10e4e25ac43a81b10ff201fc333800f100a208c1b78bb700d901fe0078805104616fc41d88cf0f621c9c4b581b10ff21e944608ad5107e012c41e86670a6e0dbc0c2806d94e61f5a02cc667001e201448685730b621fe44dd8abb0c9a2052025c00f100a208c172883b0a6e0dbc5a285bf119e1ec4393896b002e1e9c3dc88750f4a1ccc32f8251120221bc4e9813b089a25a41cd804b055a0ac45ca86dd091a1bfc0db404b904620ec29b800f100a0b942df88cf0f4e1ee44378901089a25a41cc881507360e5c03684a30f6221d41b787a50e66197c09d8b7d04a22d14393896b11822b5441f87ad0dfa1c443a581610fae1fe400b80b31076003c402882305ca16fc02587e7033a02e404f809b0c460d54119871700d601fc03b85170bfd012e3268341042615ac4d689cd025e0022007c04d107603e4415800f1a26016431f85370ff2012c41e80f78716055a025c04d107603e4415800f1a26016431f853700961fe406f8c6d0d12167422080f70fae0e240b4874a81f3024402540a789c21f9a048c34500c5016602584e9009a20ec00787f9021a1f9c1528543012220f42c4854700b21f5c11787bf0dfa21f42fe4059801e1fe4026883b021a1f9c048883d0b12150c1528059105604541c58bcd107e056406189f516f6208c59f80a710290166025800f0ff2013441d810d0fce024441e85890a86016440a80a701f10246048804b01be1a2c6368123088102460258091107a06f606f8aa68123013441d810d0fce150c00787f9054a012c2c481bd105628cc41180a70cbe0dfc40a88c305e6293413e85c10a8e011458b8091001106f6026883b001e1fe42c4810d0fce150c152838b179a20fc12983970c761d1c3b88b2e82b30d1419d882b102a0e2c320815789aa1d2a0a6ca93141d043606d804a81ef12cc3454063979e018a041c7b10f5a1c4437e82150bfa066c2b98b0480c7236c3d4800880b3030c570404d809632ac031881501ee0bcc041882b00b220fc026804b001e1fe441e810d0fce073c19c8c0b1756))) (q (ReplayFast.packedGroup 6 0x70e0e187f8862b2ca416a40fb87162e64624865d01f62e32183c0df11ad0bfe0e587f885f31e541064235990a14c4254823485df222416dc7a518610b2e2548b06859319cc4a386b483cb13940f28b8e853f30a43fc4281956e1fe20fbc2cb0ff1014602886db0ec906b61ea8366833314fc1ea86ad0b8217a43c0895a829b1f8457b8810821f13045b140f984fe28b2026c82b01f220ec35e8cab0ff2013463f82d11749013635e804d100a16fc32a86bd195620dc02688050f621c9c1bb81fd104503e641587f9021e03e41408805106e05340cc853d03ee25bc3d8872706ee208c1a481ac83ef0a0441b853d0ff2161407c88050b7e20fc4e7864917062ea464887b10f5a1c9c37e837710460f0c35681ed853e10120ccc7f9050220dc3f38199139e20fc29f82a50b0a28040a78799102a17f42e088f2833320dc3fc80f9100a14fc152858512de051c3d887a70f5a1c4447386fd18ca27940cf8bb10bfa0664300414d905603e44028281041620da087c82b0d7220fc31e810f106e161464887a711ce053452e8c19169e066c40282c90fcd053635c883f0c7a32443d686fd0f4e239c3d887110a7a16140a687e7054a069c0a38c65033e17f4300821b0a0a06662e5846700221c120a6c2ef0d7220fc31e8c910f4e239c29e858505b6102c497410f905605342aa810f0332330c0fb89f883331ae441f85c70a6e037c501863d0be6201453387a50f5a222446086fd10ce2054515819903da0b742238519072e136c5a581d300120c044e342dd8b8e10743ae875b05ba253c2fe808108ce1b3c1db869a85bb15e42c58b4716c61d820ccc8890e52171c0cc87850a36147c26084c3076a138c5488b470b1617ea0a6c82b0d7220fc3f3854305ba053440282f914861ec43938711134230b441181e9102a0bec1de882e829b2ba40ec814c85f3150c4028a430f621c4461681e113390b763f385430d7220fc19f8815117e07a459188230922299c4838c2c8503037c1408a03037a0b72177c805021f0d0c0874231800a08c216dc1b10a090aee33a8301193107be0f78cce856f07ec3d542b19922160429e87a710da239c5c341658c8205941d1889c853f1704584418991121ca442c81ed0742214a0bec72905c6055c3c281490dbe1b3438a86c70fea062201bc037177102863938875070a113c5db8bf1074605f2012c64107320bac3a0872906421d1445e87430f721ccc32f837501fa0d4c33e867f02860284012848f0629076e32f839905d619040ed886d0b0e25a214ec7dd0c02156c2ff42998c320304494421783d22e6c4468156802f178c35a400d801a005c10b428d85de1df2141c6410a7622c2140c0df0d15098e06f8cf284bb305c120cb7f0d6506564848393094e06545be876083fb005448d41f986122ed45c282e705d2027c225412187a60482072c54f03ed02c60f4815680870b1c5f5404180860d0412e899f03fa090432980d7011203940fc80b111f200240208a1c80870d0412e899f03fa090404480e503f223bc0b083970162010c015822b0a5e18fc0af40418ca6035c31f80cf12721a8c020425d83f2035c1a0832916ba2cea0fcc0d7090a0d0419581e1105e18dc0fc84dd0c7e14cc32a87a51112147420d89bc83f30d0441786351676074c41b4043808602c6433882a80870d0432980d711f2010c1a6837306e207e464f80b1126507e6107824d0f99010e06b8341041e09740218c5d107e24e43e740438682194c06b88f9008620044998b2d016302c464e80088087010c1c288048087194c1a080d7130e0f4460e8073008624e447c82630b7e07e2131c7d113f2325212ec3410ca6035c47c824707121f4c49987f3183a25044fc8c9500e5094e33983d305f60d9c1b4879704a5096e1a0830683f3312c07840b185fe0d044cf847303f202c212cc2b71935094e146864d0d6a281433789a6849f00f46034245878e292a120c34100921aca08ac5bf0caa1ec43938b41036a068c08a423387a6310a117c2a705321b32097cc73079d045608a812e821b0dbc08640878ce602ec5a5894707aa0f5c04341f789e207dc68c422d9a321cec0f0821f8196055a108c21102610876006821a84270d2444981ff869207fa108c10112e507fe16883fe83e70d1442841ef857a305a0f3c1e7119a26220f3c7e3104208441a189eb11b62db20e9c1d11a05073e35e8934838b168c34641c18f4a230439486590c7a0e943b386970916145409e41b9802a279a0dbc2ab166105662c78158830f0be455e41858606339c083807283030e4c5e5415983621f520abc5bf13c104fe29e8cc6825f0e4c2df865510da1e9c30f861d11ce1ee45a284fd0d0602d4224874e822f1ec43d387270f722d0208ac58d0af616041c985bf09f619543d387b9094e32ec17480b51689044e2c78682819f1acc06b8c4b11d902fe0cd8bea8163033c05d8c95016201ca04fc01b00320c3a04dc38d07160dd43eb87f9188a208a046c573011a20f4047c9cf0d11023641d800f100a20fc33c808d104619cc04780938e7e2c0a047c00f100a205441f86e50ba217041cb8bbe811b003c4028535035616fc49182d480b32c0c6864035855e00d410d404b9046010462e883f001e201402c87e70b7e012c41d85430caa1ec43938191106e25ac0ce81a9055a0dbc43a83ef073a) (q (ReplayFast.packedGroup 6 0x15bc0f8439d904606ac609438187d20d2446687de833b0bdc55a41138716044a090c449081a18943a9876909620e2c5cc41098c4a13f2055c3a905f619cc326839d07de0da409081090156264a085c53b0c7e21dc53d81e9033a0e02083c97d118d016e181836706d20884085810700e60f8424f805b04dd0cd60d28a5f159a0cd410d44fb97222e2446341cb8586072a27ac0e501a200221b5c03d01e502a627480df15d62b8439780a906d513ce2aa8b59154a12e44948a28839f154c0e744ed806e322c52e42b9867e0a0460b83c505721002275c38b1961138e1c58c7c828b2e44172865f12d6278c480814510dd137e1d183a105c60ad444b83ea85f30b8c40a40fb8f8e03ea145c105010e063c20d80088453075c004400d8a6a003205cc2f9045102762df85330caa1e9c3dc83870f621c9c67e88f5061e0c2404f82e7013a045405c428585160a140f9448f8cd2123a016c633015200b4004431186221fe2084c1090ff10cc619887f88397072c3fc443b98f61fe2127c24f0ff1091e123843a809b091c026425984b21fe2021c0430ff1118623087f889b725343fc435786ae1fe226ac2471081021e04387f889a7265c3fc425584aa1fe2051c0a30ff106e60dc87f8899f25543fc44cd848e2a0a265cd110ff112ee53187f8895732d43fc44a5940e1fe2250cd090ff1001e00387f8893f28ec3fc449b8dce1fe224bca3f0ff112464ff87f8891f30843fc448d99921fe2245cbd70ff10ff61fe87f88913275c3fc4485848e16ea001c0030ff111e63da87f888eb31d43fc445995ae1fe222bc87f0ff1115651787f888a31fac3fc444d8f461fe2225c5ad0ff1111e48887f8888b29bc3fc4443909a1fe221cc9150ff110de51e87f8806700cc3fc4421848e1ff220dc9450ff110664ee87f881ff03fc3fc4413848e1f6a166c2cd0ff110463fb87f8831f063c3fc440b90261fe21f8c84b0ff10fbe45287f885af091c16b403b80761fe21f3c9f10ff10f963b987f887c329c43fc43df94ee1fe21eec8fb0ff10f465ea87f8878329ac3fc43bd948e1fe21daca750ff10eb6123898a875329043fc43a793521fe21cfc9a30ff10e764a487f8873724743fc436391aa1fe20efc24703bd015e02b87f880ab01543fc426184c21fe212bc2570ff10ae615c87f880d3091c034423b84761fe212fc25f0ff10d4e2d087f8863b167c3fc430b848e16e202ec05d0ff108e611c87f885870b0c3fc41dd848e077216cc24705b109b613687f884d309a43fc426b84d61fe2030c0610ff1016e02d87f8860f16cc3fc426784ce1fe2137c26f0ff10bbe2cd87f885b716ac3fc42c78b621fe20e4c1c90ff106ee0dd87f883af075c3fc42c5858a1fe2155c2c70ff1071e0e387f8854712cc1d4428d8cda0d9a141c31d0ff109d614985ec835f18d45b541a1861206840d7830b0cbe2f841a94265860e1fe211bc78314c901c61a4807102e62fea110c2370ff107be0f78cb68433012411040798f4a1ca43d887110e4e07a403c889483e709943fc41b780821f9a0d4c041101e1f8a03ec4690bfe01f426c416d8b8e00da078c6610b89033629d86410caa03c40b681b70c8214ec3d282eb0e52266c1cb80370b8206a43eb81e90f4a0bac394899b072e1ec438881f3107a033440241a98cce06a20dbc7a50e522c3c415416d8f4a05b43948b0f105603c433387a505d61ca44cd8397006e17040d4c6b9177d05b6320853b10d620f2078c1e90f4a1ca43c5883e80ef05b403b807d0431029615280a4819b1e9439487b10e4e1c3c16a81a9033a0a32052c2a30ba5024e07880a501e500360f4895b03561e1c39387310e22003444a407b801e201203cc1ab001b003403c4037855622244ad8837006e20ac04882ab11120a0c30e8641118206dc4df84bf0d2a07a429d88a90c42147c20e875d0dde033404c8c310f5a1bf43d887110e4e01ec0a48805107e2d1447b81a50ff22f44049827510750aae29d82da80f706dc29d807a806f14ec0db803700f70bbc42d403783d214ec3208037108e147a01bc53b0c82195403d87b10e2200da0dbc53b0c82156203dc53b0c8211143b64037883a1d741d183a10d9e14ec0db807b05561f1c1cc8641108e07a429d828312b630c427187a50f5a1ca437e803706c6136425f89be86c710743ac83e909460e743a884ab095220dc41e80df038a0a241cd83630fb10e762518489094a20dc41e839b81be2a6434642758a7600dc13a82af0d9e1d7420e40378bfe1074234875d0db200da0f9cbc903e6066c56f40d9882603620cac7b903290e06006828d851a02e216ec2f7189d0ace26e85c70c8a1e943d6888911821bf44e88859021e107416e875d0eb61c742ba85fb0bfa11a4159437f8e5223043c5869703c234121bec2a516c109c6154853d0e9504ee50b8400804b0bac1cc83750cbe00941f889b500fa0dbc1a8813b04e20ad21b7c7330f6e09ca0edc37503b50426339836912ce04243ba85ed00e6015451e435d91a21e9c47387b10e4e14cc0d8838303f10516254814486b3152c53041d583aa1fe20ecc1d90a8e26921aaca0118e10d3e48b87f8867b2b143fc43398c7a141a144c0df05110cde2d387f88663154c31341cb8aaa072c65e41c1870e0702194c4ef0c9e158c20f852c864b0b8c4bd432198121fe20c6c18d0ff1) (ReplayFast.packedGroup 6 0x74037c3e908260b8441e88370362228c2c788250a061b443de8cb302410076001805305ea201431a801d107620f44c681d30fcd007617d800300a60bd401183e9100a2054209812b018218d400e8137092630cc20a86350a1e14240cd852f131d007600e8027005203cc28685530695014e011812b018218c414c8bd30882014c2cc86890d6e031a029c023018e0304095829917a61104318863502be05bc350806f00a604dc096868506c215c2029c12b00a605dc039406f818204ac0af829917a611040b786a10c6218d4037823d08de15c4342842d026d054e0a988f082ef03040ae8423003a03aa011c2f5100a000c02682fb018204ac41581b3060218c431582e10c6a20f40e08021004600e400e8137025a108c251869d00e620945fa8177106e121428741c1902a18ac31a80eb019611ec3f3898d042e20ec2a58529146e0d620d9c34906d505be3188a350d11057e4a3815386b63032001c2f500ba0304211812b025a0d8409a82fb000609c41a9847902a6057c039400380ba0304211812b025a0d8417d8153026e0bd40b78499096e000c415416f80e6017409a83e902bf0d2c5c9415380ba03040958137025a12641b0842308760d6c318862b02be09c4220841100060a1c0d9815282bf04ac060805d025a0d840b7835302bd05be3188635038215c20afc2fb05ea030402e8423025604dc096816f02ee008424c8361026a10ec1ad825f02bd06662df86450ffd057e474815e82ef10f40378361093218c431586350bce08242b88685096d05be02e80c1025604dc096849906c209b422f8441073e12da0afc34b01e504d624f81c903e504ae5f6812b056204d40958bed02ee057c0b7883b033220dc17d82f5100a104c0d881c505da20720e2c2f519fa20120ccc5df05dd05be0bb882b05ea05dc09a880502be104c0b082a905c227ec0d8883682bf18d40e9812a829b017c20b4135829a09c4026814d174618c434682710256058417a82e1026a280c5d7815e826b05345d18177088204d450f8288826b18c40a68ba30d1a09c40ba816f0269057e41d82a9007a0304185805f08b600c40cd8285100904d60638199061504ae0a6812b04e2057c0ba816f02c20b8409a80c70332071450a87ed050b0e0c4fd42718c6210e42218440838b0bd440241998c6218ac35b8bf2826b057c09582f5029a058406086310c6a280c20c8441096604140e281350fda009c014850d0a5e20142df83830e95057e0bb882a825705dc415816f02c20bd4170815f0256066402e84368333108440287e711a6229a095c15f05ea05345f68161107604ac138842103322012138c05d0442075c20d826d020a0c1c220412b82c2128c095883d04e208840eb828519bd09c621087ed178906ce36186ac83330b8414a415f82ea2fb40b082f505c2031c4a3815f0366088466f828b02ee2fb40ba80c702be251c17082f502c206cc0a6844100be088431886c303322efc0e0c28704d506ce21087ed07ea1d0c3908805142a0c220afc0c702de05d45f6816105ea0bec31585e10592057c09584930365057e06382fb05ea05840e0815f051507065f6816f029a058417a82fb0882017c0d9c1b302bf10840af41b3844210ea0a6cbed02ee058417a86310c6a10fc11e81b30ae205340e0827107fa30cc177882b08420bd417d83fd02bf17cc1938c7f02bd0c9e2df8aee82bf1d2c0af82a1054e1f843f787df09be1fa2177c62b0c6a07ec2a6852484e307040a68bed047a18c431a81b30ae218ac13881fb11760b7c158c05d08b10a563f683f50e861c8445387e684e30bd40bb81c117da08f43188635036615c40ba81610c561b0c0cc831d041220fc31e882b08421fb441d874b0a861f9a104c947153506662b982df00ba0bec17a82090d8619044158271064e320440381990e9509c64158271052a066632082f50c6218ac41d8c55055a066444e83a5107d0a564168387108909c63208271105a210c3f482ad14b21d2a138c6410f8620ec3f787e512c214f415886ed0f4e1d2c27c88e7052e0fc2104c7ff1036207441988171a1a1f820e0c14d17da08f43188635036615c40ba817702c20bd417d859d06a616640e082d70412251c14a81e1102a013441d88370c82258413887b107061c4463287de841316645f6823d02ee1b044f98cdf051e0ca20e0cbed036605340fd852a829b2fb411e86310c6a06cc2b8857302ea05dc0b0830105ea0bec315834d086620fc4a38a9b05de1adc2ce83530412083c41d814d0c8e138c27a8804829b07040a644f585520e0c42b874a89c7200c105882c85df2fb411e8175086620fc4a3862b03662a6c31886350ae205dc17a82ee88b3072422c420984120b5c14a42ef8ae610fc36182ef1866138c4228ce51019138e4028cfd106d10ce0bb8b568383339440b41b397da08f40bb85db052617942f38cdf107e1b044f982f505f62054402883b14ce20ac0e0883c82131ee42538b9911ce163c0898c870cfa12bc0d9861d02110366215843301b22f92067c2f312ba194c06744318092155c5d6864f083e2e2c21840cf926e033a258c2c308110cf606f833c83e30e0c0f84449882a24ba1f0c64f09e907c61c7804d0fad06561c987210329013e15281a5009d03ee2718c85054203ea0cfc585034e1ec43d3871111ce319458d8b1f033e)))) (q (q (ReplayFast.packedGroup 6 0x221c0c8401180621f9c005883b055a31fc41b80130022208c1b9816906ae2e5c3a54011855a31741a68011100a16fc0d583851412263c3a587b102ce058c388844f077609ec5c0401198ba20fc3338679055a095417a84ab102a05a40b2864112c222743d887a7072e250c38888e7051a0fbc2698221001201cc04b80bd015e01d418b819b132a085410d864916b60044280401387d2002c41d80310fce20dc62e883f107a118c02c8477071a201440a833b0026208c33983d319f60fbc25280088027277c3e0887519e20cca005c0310fce31fc41b8c5d107e002c3eb8043100a01ec35b883d00a221d40098ab1027a0e5c02d40518f621f0452986548027317441f8673095a0e340b488750daa1e4c558839717b203d408e811f002601443de88bd1862016e62d881480a3129c5e38c3900a1010e2df81ab070a00ee32a87b10f4e1c9c47381f8801700c43f38c7f106e317441f83e9022200ec02d83fd010e063c02180090b7e06ac00586550f621c9c0368b0317461142036c30f01ce0c2202dcc5d107e0fa441180170d6e20f40ed881500b620142df89230321016e061833b05e612940af8b3f001205d4076403b80621f9c41b8c5d107e2e6c3d887a710ea1ee401d807b0d6e20f4021882313be0dd42c6857b15ba04a427d404380f61adc40281c5059a251a01dcb9b0f4e239c3d887270be6317441f81ab03222abc04e8823107a1adc228808d17460f4c1d44031906e04d429984dd00b600ec41d82ab0082205461887a711ce010c1a38805021a208c036818f001227e401e81c900ba11345ba803080db04344118c310f4e1ee43eb8115037220f2021c83b00b601b40dd8042827b207c41140a18c9601cc26382c880db20ec00481c9008500ee41b813500b6083c62e883f014220541a0813d007601b4375880480db1f5c2f985330c7e317441f86550f6221d41c28bb700da208c12983b2827b19341a081bb05fa07d418f815b093d00ee1a0800913f200f40e4805d04b200c412d8bed058a00ec21387c48143016c26e853312c21ec43d388e7027a0d1c402810d0142208c3eb818f001227e401e81c900ba108c0188b75036504f64b087b10636016c299813d100a043405088230fae063c00489f9007a072402e8459084600c4106849f046104f6252834f0011016e299805b1076010440a816f0279016e299863f0382016c09ec805068e071a02dcc5d107e043402d88230336021c317898e80b7317441f8655021a1e9c41187b90ce6021c3eb8115070a20f409e82db072e016a09ac135106d071e0e3842482df25843d88c5d107e0434050816f104504d60e0854f009207cc41d89610f6221d409a8805068e071c126822b0fae0a5c6778a87104504d60f9883b12c21ec429e8c5d107e043405088230fae12444fc8087001201740e4845908461bc45f68135025a04141f241f387d2111c21888048287050c54741c5831e136c33982f5185628a41b48009096e0404225409b870e026c40241c1808220520d9c49f0899066615084eb0e862dca042c67304720fbc141826d010a251a0bbc23906d905be04387d682bf035c5f34137826e1f5a0a9c0e114d104ae1608401024f177c1478526819311b462640c7953230cc427409589661f5a044c651083e03444d784711866186a037c6290c6619941bf405f8722284a029c2030a49013629e80c88073105414f4029900a20540f88876803b0cfc0444017809620aa001c303060200240018017009a0072011c349057a0ffa00ec0170256030400e81531055007618080030c6218ac00e80530d6a0eb42e080c10256008c01c84a30052005c17d882b19b633841b2883b020a049c220845300be0fec1a4868700e617a453385370f4e1eb43dc86fd00de16243418a9d07220e02037c81d006e1fba02fc0170256007431580530c6220ac18080030d6a0eb41ff828717261e82029c12b002e0bd44158213100a20fc060812b003a008c01c800305c220f425183910e4606943f340398c6e292409b805f088100a600b812b018220ac0a9840306920074001812b01820bd417d86310c560b841a581530d5e101441f8805107a1f9c1c881a5131a1c8c41d84a30421008e014802305ea03040958003003a005c01c883f087e10f431882e10c6a12dc35f813106c215c42cb883d100a0fb441b402980460bec17a80c10256000c00e8017007220fc0cc843f087a18c431a882b02a6100c2028349096e04dc0988027005204041b089730ae215cc16f850d0a5e014c68383911009014e40e87ef109e05b42a34023802e20ac029830100060eb4060812b087e10f40a98ce1080610141a48973050e008c16c4053818204ac00b882b02a603040958003003a005c01c86bf05f604ac00b882b0b8220540ff85d7006e1f9a01cc3010c6218ac0af86b5075a179c415843f087a1e84011c4b7187d005e06382f50256008c14c80c117a611041f4801d00060c0417d86310c5618d40af816f002e1ad435b85c1075a158c2f383650d1a0404093807300720c9c41d82a90a6e19543d686fd16de17fc232809505ae014c0e9880680a70aa41c184d70e95008e1f4801d000604ac06082f505f618c43158111100a317441f815f0d5e1ad436186050c0e002c40a806f007e105421a401d85f60bd4011800300a620140058111102a) (q (ReplayFast.packedGroup 6 0xd1c03140058006003c62e883f00261adc41d80050e8a22f4533400598ba20fc001800f0d6e20ec17a800b0ce6006c0098005006607542058051058e111404287d7041a05a40088bd909a60492008c00b18ba20fc1cb894707e60a5c15687e70aaa011a002cc5d107e000c00786b710760bd4339800b055232843eb8a03000a110462180671011001617a8591060a167406184d505ba0022001cc5d107e19cc00d88150026002c4028005002220ec29b8a670f6221d4016803303e2280c37c8855131e1f9c1cb819b0006310c03f84408067063c20c8321140603fc004402d803620540098a670f4e1ee43d888750a6e1e940c483e9107a2c0c4af8b7d17222d4c0834011800a201400d88150016317441f81fd107a00b43f3801100660cdc155818f0936113400440338016201400281fd0022006c40a883d005a1f9c1f48b030026317441f800307c60104019800b100a006c40a802d0fce154c5aa403380b2192c2a98673102a00cc44f8225044600f40718009090208fc22040338aa600cc0f0822514a200f400440418e561ca43dc8741172208d2019c64b0f0a055c1cb80cb00d612045f14011800a20140058c5d107e00441f1838300962f743f340058036205440282e318ba20fc33980130c7e002c27b87d702d20e1401987e700821ec43e08a670caa20ec297864b00860164002819b03a206fc53d89fb00121b441538a1d0e8a1314263881907d620f406386b713622fca002c04918ba20fc32587d7070a05a400d88150026002c5aa8beb044a078444f89e9072e01ac2f085d900b608342208005090201a40a9406b97f21bdc220405b8c9617842ec80730882035424040598c9619cc15f897905a60f5c26380a10c121aba021c01b102a004c02087b1100a1f5c0b480330fce0124533883b00160bfc19b82ab06c6227c13340418026006c40a88050fae05a401987e7070a002c43a87270e0620645a9887714f60a5c1d080b5016e066c02180410a6e20ec15a833708aa01d4024845d06c6227c1344043980a08ba020c01b102a30c43d28889100a1f5c1c2872714f6066c43b80b7016a21d440c83970e06004c0b480330fce317441f86730c7e002c27b86c509ca07ac28d85c1008220f416384f3088901063d7876f0f4e1ee41cb87e702d2006c40a800b18ba20fc2568b3507d61a0c41d80810ae613641988a56806714ec5598c3107460e841e787b08037004c0058c5d107e0104021803307a602ac17d8673031e27e400d4033802601043f3853b0c7e002c1f48823002e00cc41e86c30136195443585f30f4a1ec43d387d70e661c9c3dc814510922012019c3e9002e208c021800b18ba20fc35b803315ea0dcc40287d705e6030c4f6403380821f9c41d82ad0016317441f86670086004c29d863f04aa201432a81830e961ec4059816102d21c9c3eb896b0642110c0cd844101ae00cc207842901d5010e02087e70016010c025833b00c5012e15080130a7618fc40286550e961ec40b487270e22229c17383348087002c62e883f06e2026c1c48383104620f463087d7100a0bec1e988fd046630ac501859112ed00ce33383210886115c220402d802614ec31f800b01361954559898f042e33643d287b107460e8404c87290e4e1c4461a812f0215006e1e9818f003630ac114401b87a6063c6208497099e30ac2208009060e053404583a68027006c0058c5d107e1924019880500960bd40168059102a0f4c009402d89d2192417a86390a8e07542058043005a12740bb40598c82317441f800b003600cc4028059107a016c3f38a8d0542150c07b405b801600cc06d8804809700cc402801b0016317441f804b107a016668e84e903b2151c324841f030e29fc004844108e20672025c04b1076208c019800b09d220140ec801b013601643db87bd0e5222f407e88150e5e11cc4ce82010011016632f867d04a215cc0c6404b8016317441f85f31519010e23a8ac309161102019c00b0a8e006c2748c5d107e19241f4899d083e298454681e114fe170401987e703a60394004842f0c720c0c05680170d42121a019c5bf055a28242a1808280632f9c004401b801613a462e883f07d2037c33786730ce2005c22084bd0d85004e19d827d065a0cbc1008b66802300cc043818f0011002e0058837002220ec00987e718fe069c00d8031107a0e2c2c7819902b21bb41cb805b100900c662e883f0d6e242c03d804b070632fc1e98814803720dc00580130fce069c008883b18ba20fc1ae8a9f006201ea009c011107620dc0058c5d107e006c29988d106ba1e9c03d801300631adc41e401b802220ec62e883f0c92177400d880501a206bc1ac401b87d20044218883a80271ee4473838b0b1e1ce44cc81131722042400d8120802320dc0058013100a004405340138a7a16fc1c18ccb0ca9004600588370b0a0aa429e8c5d140205fc1aa81a70e8a20542f5819f141216fc4028ca110921f5a005c83707d200c43f3800b107600443eb8013107a0164361807a80271f9c1568c5d107e199c0098087031e000c00489f9054601740288bed17a6110402184cb0da61eb45cd4051844206b2021c3e5088223f4265839f11222052009c7e7055a31744118013100a212440a8641019a25841cc81650f4a1eb444e87290dfa05ac1d5806b0f22135c14e40138b7e) (ReplayFast.packedGroup 6 0x1040108010804f028c2f9809a80430d1412180c30626318c18c82f703ba008401380e9026e03dc24c815480d30214041854b0192182c2358068801b1f9c008800d008203161a180f3018a0f82079c54f1982305c15e80f2827f0d0c0618243198101060208804826315040d38a01032e1e642688a84825306c42568825062a06a417c411180b604c2020c041106e028c29e802d1079028e006883b014618b404283588147004441d800d010a01fc08880a312e60402020c041001a004402c811f871e20dc047883a81cf1f9c4338814811f16fc64887b10f4e1c9c473813e80830044006805902a2273c04088370b7e01fc1218121011e039c0a7804081cf004400680d380b220ea047c83b0b0a16fc64887b10f5a1c9c37e83770fc602340f68130809f020c027406388021024073806a809f013c65c8400801b20dc006858501a6018a006c00d002220ec041800e80c705643f3404f814604a4035400d82b220dc0a088370022018c027800d023e023c405411f834e18fc299838f0075023e0418a80801b18fc41b853300220034047880d0b1e0e540ab40b1814601ac4b9811e811f020403d400d871e20540068836809f00440ac80631076020c54080111076020c3ef838f106e1f8467b85f10fde15cc047400d83620b8c5af800d0ba21c7c392835f0e521b4c2be80b1132a0524027406382b220dc03181418b0a082c3ef80d3834e17aa031c83b0022056412180830282018c045833f01a5050641b815b02ba1f7c0a0880c82bb205467b883c82b70044041807b0022273c041883705f207c43f388b306bd034e20389730582034a0acc4e102b1026e4e7809a82b320dc0ad81591075056e00880490692219c16880830aae0274200415984162012090c2430692020420181210205055e25680e082170264056409d92a202e204dcc6d0d12042c345401f81ae007c59d882f0136027412040a1812e02820a9c48f0881054641b853d107503d602b80f519a604da069c0d3002e081c17e8c1e809b0dec02640eb900a2cac5af40dd867e03aa052c0a5014e01ca04dc09b01b9045e1c985bf0caa05443d381170f72068c0da84a7178e21cc00282e916890546257858d01c1053602d80068203020c2a5810118ae01a20a2cc03032a1e9a09ec0f706d2017449440db81c6036c25b807304420ef2091c41f0246286425b405580ae04dc07b80e301a212dc1de80550279030612183ff07ba036c1b2823904ae03dc06080bb001104f611c80088277100c05183dc826b290c43288a6826715942b18a60800f0c040034131811a02aa097c7210f4e30c2096c06b080904ae121813701d203dc04a8154825325cc13c41278b8200dc042412580b6019c05540eb850203ac07383dd02750486167806a8217091c07d40a580b6029409040a780b6029c085412181b60da2032c26b04ce009c032411f88da184208ec08b00c602aa08acaa10dbe162c2bc875080d301fc03580690221044e061831880ab015422f8453119209ba020cc911402067c3cc80408223021404180aa821b16fc647839c821708841b3410988920f82079c2b7182d032e2df86550f621c9c3d2872910ce207447b80b305c60d2402480f301de090c0658c131a2e055c41481e109763454067400191821ccc1d7800081c321a432a40a180fe02aa035c0a3014201ca034c06b00d2110206ccb3b1499016620f864f00b219ac35e868b092a0364084810b020a1af42a5820519c604ac093840501c22412085c4f10325042606c81fb021222e4039410985a21af408481511441042635e88aa81b3016435e866b0d1232ac2a585270c060362083cc170809016635e8c670d7a152c334844108d616a402c841f0855041635e8a8082070d2412184088203152c30940f580ae03d207fc4bf0196121a07ec5411a1e25ba003c239000e038c1b640c78906057406340af815e09d405640fb822212e2032c11100c903de09687d681eb04cc3eb40ed82621f5a075c1710fad015e02b87d680bb01743eb40c181821f5a073c1790fad02ee05d87d68187030c3eb406180c21f5a072c4b50fad038e08287d681b704043eb40d182061f5a067c6910d7d031e34884c8817b1a442f740af8d5620fa056c6af107d02ae356883e814f0f5441f40a587ae20fa051c3cd107d02861e5883e813b0f6441f409b87b620fa04cc4c7107d025e2f4883e811b0f0c41f408b879220fa043c5e1107d02162ee883e81071aec41f40818d7220fa03fc649107d01ae338883e80d319bc41f40678c9620fa031c64d107d016e339883e80b31a244c8868e80a310f4230404f84ee0292025c5431539011e1c7804e80870cec06740418a7e0df201ec64303c900ce19f825c805b0e440ac40078602001a012c0910021006e2b980a2802f0cfc12240158c9e0342009c1d115490046001882a8017199431e8b1b07621a5a002c0b7016a21ca001c3e90026006c40a80031046005c06682eb073200144028af5021a14dc41d8015107a223c012800b0e821d0c39987210341002e32f839905d60dbc4db827306a21f041248680800b006c40a80130006208c06680a68007000c00783e9000a1b0c005883d05ea006c40a801318ba20fc00887b10f4e21d43dc802d0fce03ec19b81d50816021405e82f1001100b600182f5167a002a008cb9b0fce))) (q (ReplayFast.packedGroup 6 0x3c121833f012612340828867100a14e441d80e71046199432a83390f620e5c388801707fd006e007801b0043002c41b8533001a190c1f488150042201432a80790566010a005c837001600b402c8243067e024c43388050fce20ec2df8aa90f621c4400b83ff078a0f1c120402d8016003c00dc00d01ba090c19f80cf03ee0ffc0568a168017002c02c8151001a18f4007881504860084402801b0caa1f9c3d283df0e520e5c3c281e10075008600780c309420e6c125401b906e2054006800b0eae1ec439387a50c7a2254059864f0486003c006841f002a006c411866d000e01bc0048027005a01741a9823b0c6e03dc5bc83c106cd002e005800f001a1f9c02180950be6033a005c83d102a20dc00687570f621c443d288c10e661ca432c82430a8218f40078021100a01ec0618345019e044c2f981f700aa066c1ff8823072e002c586806512b1008641b800d0eae1e9c3dc87b10e4e19642a083050356247c07580b300aa20ec23182cb1966008202ac00f03ee0ff402a88f1014204dc076806101c61102050c00f00aa036c09e80f700c21daa032c663028601942b08b12813f078c41b8b5b0d9615d4662409381862b8200bc00f106e0a5c1ee8017170101be09b80ed00ba03440044065801e00343c58b0d0f1a2c4a031c2c3014100d6006883710e61b1c0788ac7055e2bb2010c8370a8200344b787a711ce1ec438887a511ba230439485810c7a31bc56584ff0ea2189431080350dbe2bb40a5802080a3015c50b40439076003c00887e70032039c02184471009010e0088349001e07dc0068003106e155c024824f0ff61e5400483250486024a00cc83b001e20f400880190fcd00b650d80c708f900660fb834905b60062013c0e5008100661e886bd1a36014404a83e7096205ec4938064801f00b401380190be6003433c800e805b20dc00c85f302a2009c01688048077153c68c852b09de0a4c05e4027804e00ec0218010801f033c0074043841e0d1402182f315d62b8401581dd0316267a021c06f102900ee03187e7004e00441a28003039a0f8401d819b0086079a047c4cd080d01be41b8019028e0032031c1b71029009e00c8027106d010e00680190b8e17cc0a8863d106e161433283af046e22bc0f08297043100ee00c8c93106d009e41e880503e2023a010c64515da27f200eca610266346414880bc803320ec00c801d0042009c0088395001a2f7c3de88bd001a18f463f8c3100862052013c011106e0e540068bdf0f7a1dec2c782d1106e155c65e819b14ba0312010c011003220f418280628037107c00d401d8032004409f80208037230439483af10f6256403780fe8033201400c801b106e003432c80270252004200dc03b0032007400d403b823e006200ec38f001a20dc0d8863d007619543d8872711420b8417186550f621c9c18780b3003a205201dc8370a5e14cc2a080590fde0124168834901e6077c0158bea803700340018019071e20dc0d8863d106200ec41b85330a82006a00cc0191009018e35e807a804f0e442a08b248033006400688370722240c0d887c10e4e314c04f806c80330064006863d106e2aa43d8872713420044013884f104e018c407881480c720dc006863d15521ec439381f11425009e0088027106e003431e8aa90f621c9c4d0807900222054031880f104d018e082880f1051005e0f080168033006441d801b004f016441e401b800610c43f240199076004400c82f9106e14cc00681b10c7a19543f387b10e4e22840f880ca8033090c433833f0fde1af4569400d801a006418880108033006c0068011106e009c05188050a8216fc0d586550f621e9c39387b9003212b40c04019835615042df86550f621c9c16a87a70f72239c00c80630106209c04680c080b7023402d808303ee049c08380ab0c56029a051c0a3100902b602b8a68814720dc00d80270a82004419f83270caa1e9c3dc88e70f621c9c0d580a3003316046378197159613fc65984a90c421d84186875300321032051c837004e1504008833f064e1954006881500f2026c41d40798a8201e2013c027003620dc008800d100a12b41c980871076026c2998116810f16fc273404d810e1832013c01b001a004441b802700c6020c41d8805009a090c3f38823011a0f7a026c65f0b7e0132013c01106921f9a00dc027003620f2031c063048604ea00dc00d002202044e7801b0d1102862a78cbc804f009c41e407d892602ba013c027100a20dc05185410022003404082b9064e273c0d5881505c602b403f805910763244086891f0f621ebc3d6808d016e02d439387110ede1bf40508309182e046c03e40ad906e06ac0088081021a260c2f540a3802200343f38349010212c41f3817b00d5009e013883c813702140fb8100812b0b0c0814027804e0044040800d106e090c15c8327013632443d88727100a205444a80b30022003405180e5012a02040a9407d815602b420285c1097e0a5c1ee807d170204e45ad40a381021a3c09b805704c204b204dc01101a60044040800d05720c9c41b8027013620ec64887b10f4e1c444738815002220dc01b80cd09da17042c1808d0249026e0088081001a0ae412182db03ee205420281270161010604a8440804f004409087e6801b20dc00680a30262010441e80110102009a020c00d041e) (q (ReplayFast.packedGroup 6 0x2c00087e68017000c05680af001e035c32983f90c6a00e459d40058486003a000c0010b8e14dc31f8a670f4a1ec43d6888911821c9c38c86fd021e00f441a8047009615e40024009803620ea003c003000e030c00485f3003a002c006803b10290036040809f002a007c04689f309321ecc006400b8006001c004801d018602040f78805071e00040248349001614dc40a882319b2299c05987a50f621ca43938c13033632f41138a1103c205cc00c400d800210fc03e4009800e003441d4007802e001c000800b0012008400b800314ce1ec43938805071e205401482e301660c24038819b142232f2004c017000e00041a480490016090c001895301720b3c14b8021002e171c29b863f013e299c3d287ad11821bf408785fd0bfe15cc234868d0d12004c1fb8031013e208c01382bb030a0022010c0170162001a00bc0210006205400d801700c1008600180ad0d7a20ea00fc04316f20052006c0670006020404f800d005a007a00dc0030d7a025200bc0c11075001e00087e702da2052001c83d0006001c00b801b067e003c32980d702f623b431a8b3b004200fc077802b006a00b402e8804803700041f487e717361e9c3dc801b00460e4c402402380022e6c3d387b90f4a2224394863f0a7621ac256867f12ae187440a800103d2266c191851d01f2052420e83b90e7a1d7200fc0c900d6042c00f401b8dae201200bc0010c7e001c25680b1072a005c027883b0a6e16240704017800202c41ca84ad0f1e1ef445e8349041e299c40280e710760c9416880be800f000c003400f867e194c06b86b3008a21845794007907a001c00b800f0002203c40288230b9a268200bc001001e2e6c3d88727102a017c402400f801e0c6c073400f800218fc121800f1076162429b87e7002e015466a8822802f000429b858914ce1e9c3d687b90dfa1f9c00583490092008c05c8297142204e400d400f84861f9c000802d069201240ff82d10139001e0008243016220143f3853b000e2e6c1da87b10f4e208c59587110f720b945a280c7016604dc0288488800f000405887e70a7620141f48007102a20ec5598217006e2e6c066816d04fe05243d68823029a1b8c37e8075198a02942b98635060600e40044007800202c412183e9001e07dc0168815002e20143f3853b1566085c0f480371736033413f81490b821ec43d788230c1e1c443b7805b08ca11ac03b86930ed6136400384a3001202ec037401f92e60134039401b8b92000200ac0010ffe1f7c06688008003000400d80150152004200dc011000200540178065067e201400d8053182e007a00dc01b071e203c02c831b01ce20ec41182e5026900c656c8adb022900be000801500b20c6c017880501ce07c441d85bf034a0a942a186550f621c9c388830f043a01b2017c065067e021c057848d00f601e401c80d9015600bc02b8045017604aa00dc0930ca2021c05780a70072006c59d80a2802b0094008801500022014044883d10ce017200ac001002a0cfc121801e802b20f44028001067e219c043808901ae00540628041007200c2029c651010e025c0294017804202dc00b4061900a1f9c0f8883b05c604d202ec7e7028a20ea020c7e7131a20ea011c3bf0045006e24a80fa8033087c07440018022009440a80190036030c02c88050002007401dc38f05c61f9c41d8543025e229a00ec081013e31b404f80a100821a2a00dc815107a00043f383270032201400d883b14121e94394898d028a021c032824300c629841168123029a025c04c80f500e5006e03f80850106026c088805f0722208c368865f0f7a19f42b980688033004400c8059018a00ea00cc0250032017401d8805107a15cc31e80870cb20e44436852f003a04cc00d84408077000405a401980ba018400c803b0881018604880b480bb10fc238808700ca298420f8061120a0a4406a80bd16fe017403940c78946240441140c5810e019400e40b58c9e021c032841f0a4601e2048c0b50121013e1a4804e8187020405640018212000201cc0390001022604480008183073c00040a98152000205bc1d7000102d617f80008163072c00040af858e0002056c265000102ae0e18000814f0cf400040a384c60002050c1bd0001027e06f8000804b0094000409599560002049cd1d000102464d98000810f13a4000407b9242000203ccb05000101962a3800080c72e9c0004061933a000202ec29b0001004e009800080ab288c0004043955a000201dc31d000100d62868000805b15440004021882a000200dc5a5000100661838000802f1444000400f866e0002006c5a30001002e2aa800080070244000c0030016003c41b801100022054073800d00360434246883c801b003c12a88048003003431e8837002e006c00085330caa01e415980188003005c00d883d05c60034008863d106e002c00780591076054464880010f4a1ec43d387af0f5a1ca4460872711ce1dbc37e80210356226446e8895159602dc05a81190236107c01684d908ce11a40be81e316b600d41db8662805b003425f84c1098611fc04f821e80431f9c008800f0092018c20f854f0e15006e005800d106e12b41c980fd010e010a00bc011001e0c444024001801a18f432a87b10e4e1e94171800b001e0de4609800119b1002e008800b0042006c18d800d0c86) (ReplayFast.packedGroup 1 0x220094001809f000e219c19f80090be6000404080c301160474002833f01ae00cc148832a800b05cc04740018012001c4338805000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472821 : (runProg 6 (evenMask 217) (s2472821,get4 s2472821 0) p2472821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h44 h48 h58 h60 h64 h94 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u76 := (R (R (R Z3951 u12 12) u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u100 := (R (R (R Z4105 u36 36) u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u107 := (R (R (R Z4132 u42 42) u43 43) u106 106)
  have good : Claims4 f s2472821 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4018,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z958,(R Z1654 u94 94),(R Z2885 u64 64)⟩,⟨(R u7 Z344 7),(R u71 Z1158 71),(R (R u107 Z2219 107) u108 108),(R Z3183 u58 58)⟩,⟨Z628,(R u121 Z1279 121),(R Z2565 u58 58),Z3496⟩,⟨(R u1 Z814 1),Z1510,Z2764,Z3784⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4050,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1017,(R u100 Z1845 100),(R u57 Z2927 57)⟩,⟨(R u1 Z398 1),Z1193,Z2325,Z3245⟩,⟨Z678,(R Z1364 u28 28),Z2633,Z3564⟩,⟨Z869,Z1558,Z2788,Z3835⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4153,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1072 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u76 Z477 76),Z1217,(R u48 Z2385 48),(R (R Z3315 u112 112) u124 124)⟩,⟨(R u7 Z714 7),(R u76 Z1428 76),(R u60 Z2662 60),Z3614⟩,⟨Z895,Z1582,Z2806,Z3879⟩⟩,⟨⟨Z293,Z1118,(R u101 Z1940 101),(R u57 Z3116 57)⟩,⟨(R u76 Z578 76),Z1235,(R u57 Z2497 57),Z3385⟩,⟨Z758,Z1490,(R u37 Z2716 37),Z3665⟩,⟨Z917,Z1602,Z2841,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4029,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z967 u67 67),(R Z1658 u94 94),Z2894⟩,⟨(R u71 Z365 71),(R u71 Z1167 71),Z2276,(R (R Z3206 u94 94) u122 122)⟩,⟨Z641,(R (R Z1310 u28 28) u58 58),(R Z2588 u122 122),Z3508⟩,⟨Z833,Z1514,Z2768,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1021,(R u100 Z1860 100),(R u121 Z2937 121)⟩,⟨(R u65 Z422 65),Z1197,(R u48 Z2343 48),Z3257⟩,⟨Z689,Z1378,Z2644,Z3572⟩,⟨Z878,Z1563,Z2793,Z3860⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4158,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1077,(R u37 Z1910 37),(R u121 Z3036 121)⟩,⟨(R Z491 u106 106),Z1222,(R (R Z2432 u103 103) u112 112),Z3321⟩,⟨(R u7 Z722 7),(R u76 Z1437 76),Z2677,Z3618⟩,⟨Z902,Z1586,Z2813,Z3883⟩⟩,⟨⟨(R Z298 u69 69),Z1125,(R u48 Z2031 48),(R u121 Z3136 121)⟩,⟨(R u76 Z593 76),(R u57 Z1245 57),(R u121 Z2516 121),Z3412⟩,⟨(R u48 Z774 48),(R Z1496 u94 94),(R u101 Z2736 101),Z3745⟩,⟨Z926,Z1606,Z2850,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,(R u100 Z1750 100),Z2909⟩,⟨(R u71 Z369 71),(R u71 Z1174 71),(R u37 Z2291 37),Z3211⟩,⟨Z652,(R (R Z1336 u94 94) u122 122),(R Z2593 u122 122),Z3515⟩,⟨(R u65 Z849 65),Z1518,Z2773,Z3824⟩⟩,⟨⟨⟨Z87,Z4075,Z87,Z87⟩,Z1028,(R (R u100 Z1868 100) u108 108),(R u121 Z2941 121)⟩,⟨Z436,Z1202,(R Z2354 u42 42),Z3261⟩,⟨(R Z701 u94 94),Z1391,Z2648,Z3579⟩,⟨Z882,Z1568,Z2797,Z3864⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4164,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1099,(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨(R u107 (R u76 Z523 76) 107),Z1226,(R u48 (R u44 Z2446 44) 48),Z3333⟩,⟨(R u71 Z739 71),Z1469,(R u100 Z2685 100),Z3633⟩,⟨Z906,Z1591,(R Z2829 u39 39),Z3962⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1132 7),(R u121 (R u107 Z2102 107) 121),(R u121 Z3143 121)⟩,⟨(R (R u76 Z597 76) u108 108),(R u57 Z1253 57),(R u121 Z2529 121),Z3443⟩,⟨Z787,Z1502,Z2748,Z3763⟩,⟨(R Z943 u3 3),(R (R Z1629 u28 28) u64 64),(R Z2857 u103 103),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4045,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z995 u28 28),(R (R Z1763 u97 97) u106 106),(R u57 Z2920 57)⟩,⟨(R u1 Z389 1),Z1184,(R u101 Z2311 101),(R Z3234 u64 64)⟩,⟨Z664,(R (R Z1340 u94 94) u122 122),Z2615,Z3534⟩,⟨Z859,Z1554,Z2781,Z3828⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4135 u42 42) u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1054,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z462 u12 12) u42 42),Z1210,(R (R Z2377 u106 106) u112 112),Z3294⟩,⟨Z705,Z1422,Z2654,Z3596⟩,⟨Z889,Z1577,Z2802,Z3874⟩⟩,⟨⟨Z288,Z1108,(R u101 Z1936 101),(R u57 Z3106 57)⟩,⟨Z531,Z1231,(R (R u48 Z2459 48) u64 64),Z3359⟩,⟨(R u71 Z746 71),Z1484,Z2700,Z3644⟩,⟨Z910,Z1597,Z2834,Z3976⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1145 7),(R u107 Z2209 107),Z3158⟩,⟨Z605,(R u121 Z1271 121),Z2551,Z3458⟩,⟨Z798,Z1506,Z2757,Z3776⟩,⟨Z948,Z1642,Z2871,(R (R Z4008 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4019,(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,(R Z1655 u94 94),Z2888⟩,⟨(R u71 Z362 71),(R u71 Z1161 71),(R (R u107 Z2220 107) u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨Z631,(R u121 Z1280 121),(R Z2566 u58 58),Z3501⟩,⟨(R u1 Z817 1),Z1511,Z2765,Z3787⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4056 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1018,(R u100 Z1848 100),(R (R u57 Z2929 57) u58 58)⟩,⟨(R u1 Z402 1),Z1194,Z2329,Z3247⟩,⟨Z682,(R Z1365 u28 28),Z2641,Z3566⟩,⟨Z873,Z1559,Z2790,Z3854⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4154,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1074 u69 69),Z1905,(R u57 Z3010 57)⟩,⟨(R u76 Z478 76),Z1219,(R u48 Z2392 48),(R (R Z3316 u112 112) u124 124)⟩,⟨(R u7 Z716 7),Z1431,(R u60 Z2665 60),Z3615⟩,⟨Z897,Z1583,Z2807,Z3880⟩⟩,⟨⟨(R Z294 u69 69),Z1121,Z1957,(R u57 Z3117 57)⟩,⟨(R u76 Z580 76),(R u57 Z1239 57),(R u57 Z2499 57),Z3386⟩,⟨Z761,Z1493,(R u101 Z2729 101),Z3668⟩,⟨Z919,Z1603,Z2843,Z3983⟩⟩⟩,⟨⟨⟨⟨Z35,Z4030,Z35,Z35⟩,(R Z968 u67 67),Z1712,Z2906⟩,⟨(R u71 Z366 71),(R u71 Z1169 71),(R u37 Z2278 37),(R (R Z3207 u94 94) u122 122)⟩,⟨Z644,(R (R Z1311 u28 28) u58 58),(R Z2589 u122 122),Z3509⟩,⟨(R u65 Z840 65),Z1515,Z2769,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4070 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1022,(R (R u100 Z1865 100) u108 108),(R u121 Z2938 121)⟩,⟨(R u65 Z424 65),Z1199,(R u48 Z2344 48),Z3258⟩,⟨Z693,Z1388,Z2645,Z3574⟩,⟨Z879,Z1564,Z2794,Z3861⟩⟩,⟨⟨⟨Z247,Z4160,Z247,Z247⟩,Z1080,(R u37 Z1911 37),(R u121 (R u107 Z3037 107) 121)⟩,⟨Z493,Z1223,(R u48 (R u44 Z2436 44) 48),Z3322⟩,⟨(R u7 Z723 7),(R Z1442 u124 124),(R u100 Z2679 100),Z3619⟩,⟨Z903,Z1588,Z2815,Z3886⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1126 u94 94),(R u100 Z2049 100),(R u121 Z3137 121)⟩,⟨(R (R u76 Z594 76) u108 108),(R u57 Z1248 57),(R u121 Z2519 121),Z3424⟩,⟨(R u48 Z778 48),(R Z1497 u94 94),(R u101 Z2740 101),Z3756⟩,⟨Z932,Z1608,(R Z2853 u103 103),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4035,(R u1 Z40 1),(R u1 Z40 1)⟩,Z977,(R u100 Z1751 100),Z2910⟩,⟨(R u71 Z370 71),(R u71 Z1175 71),(R u101 Z2304 101),Z3231⟩,⟨Z653,(R (R Z1337 u94 94) u122 122),Z2594,Z3517⟩,⟨(R u65 Z851 65),Z1519,Z2776,Z3825⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,(R Z1046 u5 5),(R (R u100 Z1869 100) u108 108),(R u121 Z2942 121)⟩,⟨Z440,Z1203,Z2365,Z3262⟩,⟨(R Z702 u94 94),Z1392,(R u60 Z2649 60),Z3589⟩,⟨Z883,Z1569,Z2798,Z3866⟩⟩,⟨⟨⟨Z284,Z4167,Z284,Z284⟩,Z1102,(R u101 Z1933 101),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u76 Z525 76),Z1227,(R u48 (R u44 Z2448 44) 48),Z3335⟩,⟨(R u71 Z740 71),Z1470,Z2686,Z3635⟩,⟨Z907,Z1592,(R Z2830 u39 39),Z3964⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1135 7),(R u121 (R u107 Z2106 107) 121),(R u121 Z3144 121)⟩,⟨(R (R u76 Z598 76) u108 108),(R u121 Z1265 121),(R u121 Z2532 121),Z3445⟩,⟨(R u76 Z790 76),Z1503,Z2753,Z3773⟩,⟨Z944,(R (R Z1631 u28 28) u64 64),Z2859,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4046,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z996 u28 28),Z1765,(R u57 Z2922 57)⟩,⟨(R u1 Z392 1),Z1187,(R u101 Z2317 101),(R Z3235 u64 64)⟩,⟨Z671,Z1341,Z2616,Z3545⟩,⟨Z864,Z1555,Z2783,Z3829⟩⟩,⟨⟨⟨Z179,(R (R Z4136 u42 42) u106 106),Z179,Z179⟩,Z1058,(R u101 Z1891 101),Z2999⟩,⟨(R u76 Z467 76),Z1212,(R (R Z2378 u106 106) u112 112),Z3299⟩,⟨(R u7 Z707 7),(R u76 Z1423 76),(R u60 Z2656 60),Z3610⟩,⟨Z891,Z1579,Z2803,Z3875⟩⟩,⟨⟨Z289,Z1109,(R u101 Z1937 101),(R u57 Z3110 57)⟩,⟨(R u107 Z535 107),Z1232,Z2488,Z3380⟩,⟨(R u71 Z748 71),Z1485,(R u37 Z2703 37),Z3645⟩,⟨Z911,Z1598,Z2836,Z3978⟩⟩,⟨⟨(R u7 Z341 7),(R u7 Z1146 7),(R u107 Z2214 107),(R (R Z3179 u58 58) u64 64)⟩,⟨Z609,(R u121 Z1274 121),Z2554,Z3469⟩,⟨(R u76 Z801 76),Z1507,Z2758,Z3778⟩,⟨Z950,Z1650,(R Z2880 u64 64),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4025 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z964 u67 67),(R Z1656 u94 94),Z2890⟩,⟨(R u71 Z363 71),(R u71 Z1163 71),(R (R u107 Z2221 107) u108 108),Z3198⟩,⟨Z635,Z1288,(R Z2567 u58 58),Z3505⟩,⟨(R u1 Z821 1),Z1512,Z2766,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4059,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1019,(R u100 Z1854 100),(R u121 Z2935 121)⟩,⟨(R u65 Z415 65),Z1195,(R u48 Z2332 48),Z3254⟩,⟨Z685,(R Z1366 u28 28),Z2642,Z3568⟩,⟨Z875,Z1560,Z2791,Z3858⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4156,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R Z1075 u69 69),(R u37 Z1906 37),(R u57 Z3012 57)⟩,⟨(R u76 Z480 76),Z1220,(R u107 Z2420 107),Z3317⟩,⟨(R u7 Z719 7),(R u76 Z1432 76),Z2674,Z3616⟩,⟨Z899,Z1584,Z2808,Z3881⟩⟩,⟨⟨(R Z295 u69 69),(R Z1123 u94 94),Z2011,(R u57 Z3118 57)⟩,⟨(R u76 Z583 76),(R u57 Z1242 57),(R u57 Z2503 57),Z3388⟩,⟨(R u48 Z768 48),(R Z1494 u94 94),(R u101 Z2732 101),Z3670⟩,⟨Z921,Z1604,Z2845,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4032,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z969 u67 67),(R (R (R Z1734 u33 33) u36 36) u42 42),Z2907⟩,⟨(R u71 Z367 71),(R u71 Z1171 71),(R u37 Z2281 37),(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z647 u69 69),(R (R Z1312 u28 28) u58 58),(R Z2591 u122 122),Z3510⟩,⟨(R u65 Z843 65),Z1516,Z2770,Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4073,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R (R u100 Z1866 100) u108 108),(R u121 Z2939 121)⟩,⟨(R u65 Z427 65),Z1200,(R u48 Z2345 48),Z3259⟩,⟨(R Z699 u94 94),Z1389,Z2646,Z3575⟩,⟨Z880,Z1565,Z2795,Z3862⟩⟩,⟨⟨⟨Z261,Z4161,Z261,Z261⟩,Z1088,(R u37 Z1913 37),(R u121 Z3038 121)⟩,⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z1224,(R u48 (R u44 Z2442 44) 48),Z3325⟩,⟨(R u71 Z733 71),Z1447,Z2680,Z3620⟩,⟨Z904,Z1589,Z2817,Z3960⟩⟩,⟨⟨(R u71 Z320 71),(R Z1127 u94 94),(R u100 Z2056 100),(R u121 Z3138 121)⟩,⟨(R (R u76 Z595 76) u108 108),(R u57 Z1250 57),(R u121 Z2523 121),Z3427⟩,⟨(R Z779 u12 12),(R Z1498 u94 94),(R u101 Z2742 101),Z3760⟩,⟨Z935,Z1614,(R Z2855 u103 103),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4041 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z992 u28 28),(R u100 Z1754 100),Z2911⟩,⟨Z386,Z1177,(R u101 Z2307 101),(R Z3232 u64 64)⟩,⟨Z656,(R Z1338 u122 122),Z2601,Z3519⟩,⟨(R u65 Z853 65),Z1520,Z2778,Z3826⟩⟩,⟨⟨⟨Z153,Z4078,Z153,Z153⟩,(R Z1047 u5 5),(R (R u100 Z1870 100) u108 108),(R u121 Z2943 121)⟩,⟨Z446,Z1205,Z2375,Z3263⟩,⟨(R Z703 u94 94),Z1393,Z2651,Z3591⟩,⟨Z884,Z1571,Z2799,Z3868⟩⟩,⟨⟨Z285,Z1103,(R u101 Z1934 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨(R u107 (R u76 Z526 76) 107),Z1228,(R u48 Z2450 48),Z3339⟩,⟨(R u71 Z742 71),Z1472,(R u100 Z2689 100),Z3639⟩,⟨Z908,Z1594,(R Z2832 u39 39),Z3965⟩⟩,⟨⟨Z334,(R u7 Z1137 7),(R u121 Z2109 121),(R u121 Z3149 121)⟩,⟨Z599,(R u121 Z1268 121),(R Z2537 u97 97),Z3449⟩,⟨(R u76 Z795 76),Z1504,Z2754,Z3774⟩,⟨Z945,(R (R Z1632 u28 28) u64 64),Z2863,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4048,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1008,(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),(R u57 Z2923 57)⟩,⟨(R u1 Z395 1),Z1189,(R u101 Z2320 101),(R Z3236 u64 64)⟩,⟨Z675,(R Z1362 u28 28),Z2618,Z3551⟩,⟨Z866,Z1556,Z2784,Z3830⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4138 u42 42) u106 106),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1064,(R u101 Z1892 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u76 Z469 76),Z1213,(R (R Z2381 u106 106) u112 112),Z3305⟩,⟨(R u7 Z710 7),Z1425,(R u60 Z2658 60),Z3612⟩,⟨Z892,Z1580,Z2804,Z3876⟩⟩,⟨⟨Z290,Z1114,(R u101 Z1938 101),(R u57 Z3111 57)⟩,⟨(R u107 Z538 107),Z1233,(R u57 Z2490 57),Z3382⟩,⟨(R u71 Z749 71),Z1487,(R u37 Z2710 37),Z3651⟩,⟨Z913,Z1600,Z2837,Z3980⟩⟩,⟨⟨(R u7 Z342 7),(R u7 Z1148 7),(R (R u107 Z2217 107) u108 108),(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z621 u5 5),(R u121 Z1276 121),(R Z2562 u58 58),Z3477⟩,⟨(R Z808 u112 112),Z1508,Z2760,Z3780⟩,⟨Z952,Z1651,(R Z2881 u64 64),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z966 u67 67),Z1657,Z2893⟩,⟨(R u71 Z364 71),(R u71 Z1165 71),(R u107 Z2222 107),(R Z3205 u122 122)⟩,⟨Z637,Z1305,Z2577,Z3506⟩,⟨(R u1 Z823 1),Z1513,Z2767,Z3792⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4061,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1020,(R u100 Z1856 100),(R u121 Z2936 121)⟩,⟨(R u65 Z418 65),Z1196,Z2339,Z3256⟩,⟨Z687,Z1372,Z2643,Z3570⟩,⟨Z877,Z1562,Z2792,Z3859⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4157,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1076,(R u37 Z1908 37),(R u57 Z3014 57)⟩,⟨Z483,Z1221,(R u107 Z2427 107),Z3319⟩,⟨(R u7 Z720 7),(R u76 Z1434 76),(R u100 Z2676 100),Z3617⟩,⟨Z901,Z1585,Z2811,Z3882⟩⟩,⟨⟨(R Z296 u69 69),(R Z1124 u94 94),(R u48 Z2025 48),(R u121 Z3132 121)⟩,⟨(R u76 Z586 76),(R u57 Z1244 57),(R Z2511 u33 33),Z3390⟩,⟨Z772,(R Z1495 u94 94),(R u101 Z2734 101),Z3675⟩,⟨Z922,Z1605,Z2847,(R (R Z3990 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4033,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R (R (R Z1736 u33 33) u36 36) u42 42),Z2908⟩,⟨(R u71 Z368 71),(R u71 Z1172 71),(R u37 Z2285 37),(R (R Z3210 u94 94) u122 122)⟩,⟨(R Z651 u69 69),(R (R Z1314 u28 28) u58 58),(R Z2592 u122 122),Z3512⟩,⟨(R u65 Z847 65),Z1517,Z2771,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,(R u100 Z1867 100),(R u121 Z2940 121)⟩,⟨(R u65 Z431 65),Z1201,Z2349,Z3260⟩,⟨Z700,Z1390,Z2647,Z3577⟩,⟨Z881,Z1566,Z2796,Z3863⟩⟩,⟨⟨⟨Z267,Z4163,Z267,Z267⟩,Z1089,Z1931,(R u121 (R u107 Z3039 107) 121)⟩,⟨(R u76 Z522 76),Z1225,(R u48 Z2444 48),Z3328⟩,⟨(R u71 Z736 71),Z1468,(R u100 Z2683 100),Z3632⟩,⟨Z905,Z1590,Z2824,Z3961⟩⟩,⟨⟨(R u71 Z321 71),(R Z1128 u94 94),(R (R Z2061 u103 103) u112 112),(R u121 Z3142 121)⟩,⟨(R (R u76 Z596 76) u108 108),(R u57 Z1251 57),(R u121 Z2525 121),Z3430⟩,⟨(R u76 Z785 76),Z1501,(R u101 Z2745 101),Z3762⟩,⟨(R Z940 u3 3),(R (R Z1628 u28 28) u64 64),(R Z2856 u103 103),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z994 u28 28),Z1757,(R u57 Z2919 57)⟩,⟨Z387,Z1182,(R u101 Z2310 101),(R Z3233 u64 64)⟩,⟨Z659,(R (R Z1339 u94 94) u122 122),Z2607,Z3524⟩,⟨(R u65 Z856 65),Z1553,Z2780,Z3827⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z4134 u42 42) u106 106),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,Z1051,(R u37 Z1885 37),(R u121 Z2944 121)⟩,⟨Z457,Z1209,(R (R Z2376 u106 106) u112 112),Z3292⟩,⟨(R Z704 u94 94),Z1421,(R u60 Z2652 60),Z3593⟩,⟨Z887,Z1572,Z2801,Z3873⟩⟩,⟨⟨Z287,Z1105,(R u101 Z1935 101),Z3105⟩,⟨(R u107 (R u76 Z529 76) 107),Z1230,(R u48 (R u44 Z2453 44) 48),Z3353⟩,⟨(R u71 Z745 71),Z1473,(R u100 Z2692 100),Z3641⟩,⟨Z909,Z1595,Z2833,(R (R Z3971 u42 42) u106 106)⟩⟩,⟨⟨(R u7 Z339 7),(R u7 Z1139 7),(R u107 Z2207 107),(R u121 Z3150 121)⟩,⟨Z602,(R u121 Z1270 121),Z2541,Z3452⟩,⟨(R u76 Z796 76),Z1505,Z2755,Z3775⟩,⟨Z947,Z1641,Z2866,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4049,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1011,(R u107 (R u100 Z1799 100) 107),(R u57 Z2925 57)⟩,⟨(R u1 Z396 1),Z1191,(R u101 Z2322 101),Z3243⟩,⟨Z676,(R Z1363 u28 28),Z2619,Z3563⟩,⟨Z868,Z1557,Z2786,Z3833⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4139 u42 42) u106 106),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1067,(R u101 Z1901 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z472,Z1215,Z2382,(R (R Z3311 u112 112) u124 124)⟩,⟨(R u7 Z713 7),(R u76 Z1426 76),Z2660,Z3613⟩,⟨Z894,Z1581,Z2805,Z3877⟩⟩,⟨⟨Z291,Z1115,(R u101 Z1939 101),(R u57 Z3112 57)⟩,⟨(R u76 Z575 76),Z1234,(R u57 Z2493 57),Z3384⟩,⟨(R u71 Z751 71),Z1489,(R u37 Z2712 37),Z3663⟩,⟨Z915,Z1601,Z2839,Z3981⟩⟩,⟨⟨(R u7 Z343 7),(R u7 Z1149 7),(R (R u107 Z2218 107) u108 108),(R (R Z3181 u58 58) u64 64)⟩,⟨Z626,(R u121 Z1277 121),(R Z2563 u58 58),Z3488⟩,⟨Z811,Z1509,Z2762,Z3783⟩,⟨Z954,(R Z1653 u94 94),(R Z2884 u64 64),Z4017⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472821 ok2472821)
