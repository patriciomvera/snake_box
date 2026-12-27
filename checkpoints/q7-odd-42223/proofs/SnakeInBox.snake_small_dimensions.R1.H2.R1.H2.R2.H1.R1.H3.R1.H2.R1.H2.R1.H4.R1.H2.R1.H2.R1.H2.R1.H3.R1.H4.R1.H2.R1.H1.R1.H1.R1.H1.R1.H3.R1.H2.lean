import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2480832 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203706269886) (lf 155653) (lf 155653)) (lf 53328528793625) (lf 279256166205571098) (lf 119311441764505)) (node (node (lf 253969) (lf 3227975) (lf 253969) (lf 253969)) (lf 88255274414894044026257412) (lf 106115691372703) (lf 123710025162911)) (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (lf 1400875) (lf 14362935495) (lf 128108608413863)) (node (lf 120407194837147) (lf 16040583343) (lf 14027399313) (lf 16040943791))) (node (node (node (lf 2508919334607006007301) (lf 3178761) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 106113677910173) (lf 35738222026781) (lf 6376087635)) (node (node (lf 5436219409) (lf 3342675) (lf 5436219409) (lf 5436219409)) (lf 125906229436549) (lf 35738356260897) (lf 436900846807679008)) (node (node (lf 30238247673875) (lf 125356405981236) (lf 30238247673875) (lf 30238247673875)) (lf 837765199746654370) (lf 114912455598217) (lf 57731139051561)) (node (lf 3394345040695296950284) (lf 11879702697) (lf 414377900465750036) (lf 17248919785))) (node (node (node (lf 22541666230281) (lf 3277079) (lf 22541666230281) (lf 22541666230281)) (lf 8265006124671624773776) (lf 103916399665309) (lf 51132995575837)) (node (node (lf 5570224147) (lf 3162479) (lf 5570224147) (lf 5570224147)) (lf 96218610196643) (lf 1153027620231151776) (lf 9445746397716005126304)) (node (node (lf 819742003801809042) (lf 116561118134336) (lf 819742003801809042) (lf 819742003801809042)) (lf 59927477723173) (lf 1925339) (lf 7449960547)) (node (lf 8117414157133615939732) (lf 1532087) (lf 4353827965996922093590) (lf 811091))) (node (node (node (lf 900803498022609028) (lf 3244331) (lf 900803498022609028) (lf 900803498022609028)) (lf 55528088969251) (lf 69823350956079) (lf 53332690034775)) (node (node (lf 29139004497941) (lf 117657945423896) (lf 29139004497941) (lf 29139004497941)) (lf 22542605918217) (lf 125908377215173) (lf 129757943210180)) (node (node (lf 119307817394313) (lf 125358687682646) (lf 119307817394313) (lf 119307817394313)) (lf 3288719399) (lf 15906480325) (lf 15906726061)) (node (lf 10805829787) (lf 1499191) (lf 6510288983) (lf 8255135803)))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 1204357) (lf 1204357)) (lf 53328528777241) (lf 549472143847800858) (lf 123709622493385)) (node (node (lf 1302673) (lf 3195211) (lf 1302673) (lf 1302673)) (lf 99517413499043) (lf 140200551866551) (lf 140202699612319)) (node (node (lf 99516071190661) (lf 98967589650476) (lf 99516071190661) (lf 99516071190661)) (lf 58827831877675) (lf 44535120453701) (lf 1071984270166769830)) (node (lf 120409073901723) (lf 35737416622125) (lf 6107603027) (lf 140203773485287))) (node (node (node (lf 13221568645) (lf 3178765) (lf 13221568645) (lf 13221568645)) (lf 123708011454623) (lf 35738221977645) (lf 4501428942933745877018)) (node (node (lf 10805715081) (lf 3277149) (lf 10805715081) (lf 10805715081)) (lf 1368103) (lf 35738289143856) (lf 123710025212065)) (node (node (lf 47832447000599) (lf 105565330604086) (lf 47832447000599) (lf 47832447000599)) (lf 26941055131685) (lf 8560262142083443769540) (lf 128108608659625)) (node (lf 88521223397525) (lf 11879686313) (lf 121510330671253) (lf 15638077617))) (node (node (node (lf 9740061028098951421956) (lf 3277083) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 2885984291) (lf 106115557073053) (lf 123709890977949)) (node (node (lf 1220755) (lf 3285391) (lf 1220755) (lf 1220755)) (lf 127005338443943) (lf 1613893) (lf 7181475939)) (node (node (lf 18143619768341) (lf 116561655005256) (lf 18143619768341) (lf 18143619768341)) (lf 3984766962290204688396) (lf 6241787981) (lf 4501501009324950700074)) (node (lf 1302559) (lf 1532051) (lf 122060287959238) (lf 974935))) (node (node (node (lf 42334217805837) (lf 3309873) (lf 42334217805837) (lf 42334217805837)) (lf 29140078370853) (lf 69823216705591) (lf 53332690001951)) (node (node (lf 46732801155093) (lf 94568469331996) (lf 46732801155093) (lf 46732801155093)) (lf 468396903785332744) (lf 117111747289221) (lf 129757741613220)) (node (node (lf 972861642219094152) (lf 139653010145376) (lf 972861642219094152) (lf 972861642219094152)) (lf 7449468971) (lf 15906480269) (lf 15906480301)) (node (lf 10671579287) (lf 64875347238934) (lf 53332287332425) (lf 69826438225983)))) (node (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (lf 35736342700049) (lf 12685107355) (lf 1008925627905638600)) (node (node (lf 1187857) (lf 3342667) (lf 1187857) (lf 1187857)) (lf 95119098552453) (lf 140200551833759) (lf 1144036915530088606)) (node (node (lf 117108525670533) (lf 116559775957036) (lf 117108525670533) (lf 117108525670533)) (lf 96218878664867) (lf 57729259986953) (lf 7047274597)) (node (lf 18143888236565) (lf 35737416605713) (lf 12470404365078758055954) (lf 16040960233))) (node (node (node (lf 11074183301) (lf 3244303) (lf 11074183301) (lf 11074183301)) (lf 106113677893777) (lf 11658630518499585720348) (lf 122060556427418)) (node (node (lf 14027071633) (lf 3244383) (lf 14027071633) (lf 14027071633)) (lf 56628003282983) (lf 35738154827808) (lf 141302345474265)) (node (node (lf 10256777031044749778962) (lf 125356540198966) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 59926403964965) (lf 8560262142083443769480) (lf 15638241481)) (node (lf 121508719730843) (lf 106114751733905) (lf 118761551593620) (lf 1153052362329948336))) (node (node (node (lf 92918464454789) (lf 3178789) (lf 92918464454789) (lf 92918464454789)) (lf 11208532131) (lf 1564735) (lf 123709890863261)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 127005875298467) (lf 46734143692805) (lf 7181459491)) (node (node (lf 396330512580509704) (lf 1638472) (lf 396330512580509704) (lf 396330512580509704)) (lf 6936768500368374268044) (lf 7315628109) (lf 130857723322538)) (node (lf 6375612447) (lf 4026966052) (lf 999917878962077846) (lf 8523800631))) (node (node (node (lf 95118293082253) (lf 3326269) (lf 95118293082253) (lf 95118293082253)) (lf 55528894308389) (lf 69823216672799) (lf 69825364418591)) (node (node (lf 46732801122309) (lf 117658213859356) (lf 46732801122309) (lf 46732801122309)) (lf 92919941079177) (lf 1026932878649892996) (lf 61029808365639)) (node (node (lf 32437673631771) (lf 1884262) (lf 32437673631771) (lf 32437673631771)) (lf 11879702695) (lf 53331750395921) (lf 69826438324327)) (node (lf 14966579351) (lf 12819292311) (lf 48933972287513) (lf 572024230268092478)))) (node (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (lf 87045020344130017658339344) (lf 855787295844155546) (lf 6376104027)) (node (node (lf 3288473609) (lf 3260753) (lf 3288473609) (lf 3288473609)) (lf 125905424130181) (lf 9371810785588483047582) (lf 53332689952801)) (node (node (lf 7822122132367603810436) (lf 102266661453876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 129204227498147) (lf 3837319124235667931144) (lf 7047274537)) (node (lf 51129505521685) (lf 97318524526761) (lf 51132995510293) (lf 17248936169))) (node (node (node (lf 1122313) (lf 3178773) (lf 1122313) (lf 1122313)) (lf 123705863905425) (lf 106115557187765) (lf 51133398294557)) (node (node (lf 1543675923) (lf 3178861) (lf 1543675923) (lf 1543675923)) (lf 56628540203047) (lf 141300197744801) (lf 141302345441441)) (node (node (lf 100615985504407) (lf 117660227125306) (lf 100615985504407) (lf 100615985504407)) (lf 59926672416805) (lf 876635) (lf 1049465172316979368)) (node (lf 121506572181645) (lf 1499317) (lf 47834326425623) (lf 974947))) (node (node (node (lf 92919001391241) (lf 3227943) (lf 92919001391241) (lf 92919001391241)) (lf 1368227) (lf 69823350956091) (lf 1008927827197264028)) (node (node (lf 29139004465171) (lf 100065759117336) (lf 29139004465171) (lf 29139004465171)) (lf 1035927981531660455) (lf 11953868503918762827780) (lf 486445941139456036)) (node (node (lf 119307817394327) (lf 125358553464916) (lf 119307817394327) (lf 119307817394327)) (lf 8707709974640019669132) (lf 14832771277) (lf 1639370194860933196)) (node (lf 4228112407) (lf 32988905898004) (lf 48934106603593) (lf 8523833451))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 112711552966797) (lf 112711552966797)) (lf 55528357404677) (lf 106115691405487) (lf 123710025195735)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 8560081976655523119240) (lf 179226167279687) (lf 4353900032388126785574)) (node (lf 10404369013426501156891) (lf 12819226795) (lf 14027432137) (lf 1648378493627318318)) (node (lf 18144022470681) (lf 1531963) (lf 6510288921) (lf 140754603065566))))) (node (node (node (node (node (lf 286725) (lf 17249067233) (lf 286725) (lf 286725)) (lf 53330676293663) (lf 549473243426676778) (lf 123709622509769)) (node (node (lf 385041) (lf 3260743) (lf 385041) (lf 385041)) (lf 95119098552483) (lf 140200686117047) (lf 140202833862815)) (node (node (lf 86321931657349) (lf 125355600674856) (lf 86321931657349) (lf 86321931657349)) (lf 32438747504683) (lf 15436677319) (lf 131407143297191)) (node (lf 102814874558611) (lf 8781505959783715651750) (lf 15101206673) (lf 17114718439))) (node (node (node (lf 9463472261) (lf 3211529) (lf 9463472261) (lf 9463472261)) (lf 123705863954589) (lf 33539064504365) (lf 8255168603)) (node (node (lf 2951695242168969035784) (lf 3178845) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 6641602578041397330052) (lf 35738356162593) (lf 436899747296051232)) (node (node (lf 47830433718291) (lf 126455917625396) (lf 47830433718291) (lf 47830433718291)) (lf 1053937981860438178) (lf 119310502109321) (lf 7047028777)) (node (lf 3394471143134332141588) (lf 12953460911) (lf 414379549934518292) (lf 15906709713))) (node (node (node (lf 40133852274697) (lf 3326231) (lf 40133852274697) (lf 40133852274697)) (lf 8265006124671624741008) (lf 103916399599773) (lf 12839366271999406604316)) (node (node (lf 5570256915) (lf 3211631) (lf 5570256915) (lf 5570256915)) (lf 100616656707747) (lf 9445602264933595480224) (lf 9445746397715736690848)) (node (node (lf 963857191877664914) (lf 117660629778496) (lf 963857191877664914) (lf 963857191877664914)) (lf 59926403915789) (lf 15705260236) (lf 8255299691)) (node (lf 8117414157133615939724) (lf 1499299) (lf 4353854988144777674774) (lf 67078128943186))) (node (node (node (lf 900812294115631236) (lf 3309867) (lf 900812294115631236) (lf 900812294115631236)) (lf 29140078338083) (lf 69823350956063) (lf 69825498701915)) (node (node (lf 46731190542357) (lf 123155503644696) (lf 46731190542357) (lf 46731190542357)) (lf 26940786663433) (lf 117111478853765) (lf 129757943210148)) (node (node (lf 720660063086346376) (lf 126458199326806) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228259887) (lf 13758931085) (lf 130307900350637)) (node (lf 10805829783) (lf 34638307581975) (lf 53332287348761) (lf 2089087)))) (node (node (node (node (lf 1335429) (lf 141304291655872) (lf 1335429) (lf 1335429)) (lf 35736342732817) (lf 549473243359428634) (lf 123709622493337)) (node (node (lf 1433745) (lf 3244363) (lf 1433745) (lf 1433745)) (lf 125905692565667) (lf 140200551866543) (lf 140202699579551)) (node (node (lf 117108257235077) (lf 102266124582956) (lf 117108257235077) (lf 117108257235077)) (lf 58827831861283) (lf 48933166964805) (lf 127558852591782)) (node (lf 981871590655615122) (lf 35737416622121) (lf 5704933395) (lf 140203773485231))) (node (node (node (lf 10000375941) (lf 3195149) (lf 10000375941) (lf 10000375941)) (lf 88521223381137) (lf 35738221977629) (lf 14967087323)) (node (node (lf 11879456905) (lf 3342685) (lf 11879456905) (lf 11879456905)) (lf 30239321546787) (lf 35738289143840) (lf 123710025179345)) (node (node (lf 47832446984211) (lf 109963377180726) (lf 47832446984211) (lf 47832446984211)) (lf 33538393350187) (lf 7969930299079227113608) (lf 15638257865)) (node (lf 88521223397517) (lf 106114751766673) (lf 120960776315076) (lf 1153052362330144976))) (node (node (node (lf 9740205143287027277828) (lf 3326235) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 6644080675) (lf 103915996946589) (lf 121510733455517)) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (lf 127005875314855) (lf 46734412161093) (lf 6778806307)) (node (node (lf 13745439023113) (lf 117661166649416) (lf 13745439023113) (lf 13745439023113)) (lf 3984766962290204639244) (lf 7315529805) (lf 16040960235)) (node (lf 2214846491) (lf 837769598329962642) (lf 999917878962077846) (lf 974903))) (node (node (node (lf 9887797112474236461060) (lf 3195197) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 24741763391493) (lf 69823216705583) (lf 69825498701855)) (node (node (lf 29139004465157) (lf 98966515908636) (lf 29139004465157) (lf 29139004465157)) (lf 468400752277372936) (lf 125907840311429) (lf 1062977070777794724)) (node (node (lf 972865490711134344) (lf 126459138850916) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228243495) (lf 8707854109071898083468) (lf 130307497500845)) (node (lf 12819095707) (lf 64874877337622) (lf 6510288981) (lf 572024230805094494)))) (node (node (node (node (lf 1409359877) (lf 3227907) (lf 1409359877) (lf 1409359877)) (lf 53328528744465) (lf 12819325083) (lf 1008925627905540248)) (node (node (lf 2214731789) (lf 3178833) (lf 2214731789) (lf 2214731789)) (lf 125905692598437) (lf 7084410014100092207262) (lf 1843297)) (node (node (lf 117110136348821) (lf 125355869110316) (lf 117110136348821) (lf 117110136348821)) (lf 102816082665643) (lf 44535120437257) (lf 57731273498697)) (node (lf 51131384569883) (lf 35737416572945) (lf 1744981) (lf 17248936173))) (node (node (node (lf 13221666949) (lf 3260687) (lf 13221666949) (lf 13221666949)) (lf 123705863938193) (lf 11658630518499585654812) (lf 1810525)) (node (node (lf 14027202705) (lf 3277151) (lf 14027202705) (lf 14027202705)) (lf 56628540153895) (lf 106115691421873) (lf 141302345474257)) (node (node (lf 10256777044239291965458) (lf 1490998) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 59927477723179) (lf 8560262142083443753096) (lf 15638241449)) (node (lf 88521223348365) (lf 12953460905) (lf 120960574849172) (lf 1153052362061512880))) (node (node (node (lf 92919001325701) (lf 3195173) (lf 92919001325701) (lf 92919001325701)) (lf 11476967587) (lf 35738356244535) (lf 121510330736797)) (node (node (lf 15944596496403) (lf 3219847) (lf 15944596496403) (lf 15944596496403)) (lf 127005875364007) (lf 55530236715013) (lf 1876069)) (node (node (lf 396334361072549896) (lf 139651399532616) (lf 396334361072549896) (lf 396334361072549896)) (lf 8707709976289488486564) (lf 6241755149) (lf 1941613)) (node (lf 2080595991) (lf 4026966036) (lf 122060220711062) (lf 7986798679))) (node (node (node (lf 112711552868493) (lf 3244351) (lf 112711552868493) (lf 112711552868493)) (lf 55528088969221) (lf 96114251527134608856825886) (lf 12913153249393756520478)) (node (node (lf 83417800140907063963435012) (lf 125354795368476) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 128104984289445) (lf 1026937276964839556) (lf 61029808136231)) (node (node (lf 32437539397651) (lf 2080894) (lf 32437539397651) (lf 32437539397651)) (lf 12819243183) (lf 53331750363153) (lf 61030076833839)) (node (lf 14966841503) (lf 12282290327) (lf 5973385241) (lf 572022031244836926)))) (node (node (node (node (lf 2483200005) (lf 3293443) (lf 2483200005) (lf 2483200005)) (lf 87046200935750735069642768) (lf 1548349) (lf 6241869907)) (node (node (lf 5435957257) (lf 3342673) (lf 5435957257) (lf 5435957257)) (lf 99517413499013) (lf 9371806279240076607646) (lf 436900847076180048)) (node (node (lf 7822230218758660702340) (lf 109963242962996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 129205167038635) (lf 3837319128084159971336) (lf 57731273269289)) (node (lf 51131384602653) (lf 106114751783085) (lf 414379549934633028) (lf 16040927409))) (node (node (node (lf 22541666164741) (lf 3195157) (lf 22541666164741) (lf 22541666164741)) (lf 123708011454617) (lf 106115557187757) (lf 53332555767885)) (node (node (lf 1812111379) (lf 3195245) (lf 1812111379) (lf 1812111379)) (lf 10846928735012546469922) (lf 141300197728417) (lf 9445746397716005191888)) (node (node (lf 118208171548823) (lf 123157785346106) (lf 118208171548823) (lf 118208171548823)) (lf 33538393350157) (lf 181426532859980) (lf 1925227)) (node (lf 121508719730837) (lf 1532085) (lf 52232641372183) (lf 974931))) (node (node (node (lf 110511187435657) (lf 3309863) (lf 110511187435657) (lf 110511187435657)) (lf 1351717) (lf 35738356211759) (lf 995415378645057692)) (node (node (lf 46731190509587) (lf 102264782405656) (lf 46731190509587) (lf 46731190509587)) (lf 1035927981531652258) (lf 11953940561512800755716) (lf 468429893160960036)) (node (node (lf 119307280507017) (lf 126458065109076) (lf 119307280507017) (lf 119307280507017)) (lf 8707709976289488437388) (lf 15906513101) (lf 13429720636300764741676)) (node (lf 6375596055) (lf 12685058213) (lf 5973401685) (lf 8523833435))) (node (node (node (lf 918820095555379332) (lf 3195205) (lf 918820095555379332) (lf 918820095555379332)) (lf 55528894275589) (lf 106115691405471) (lf 140202833862875)) (node (node (lf 117108257235091) (lf 109962437656616) (lf 117108257235091) (lf 117108257235091)) (lf 1044928033423917192) (lf 179227241021511) (lf 4353927054535982366758)) (node (lf 10404369013426501148690) (lf 16040452267) (lf 15101206733) (lf 1648386740300103726)) (node (lf 35736342749213) (lf 34638710399019) (lf 5973286937) (lf 140754603065534))))) (node (node (node (node (node (lf 286739) (lf 17249067201) (lf 286739) (lf 286739)) (lf 18143888220177) (lf 549473243426676762) (lf 123709622509721)) (node (node (lf 385055) (lf 3342663) (lf 385055) (lf 385055)) (lf 99517145063587) (lf 140200686117039) (lf 140202699612375)) (node (node (lf 99516339658901) (lf 126455112319016) (lf 99516339658901) (lf 99516339658901)) (lf 58827026571307) (lf 15436792007) (lf 130857454854342)) (node (lf 120407060603027) (lf 1450033) (lf 1008921229187940496) (lf 16040911023))) (node (node (node (lf 10000343173) (lf 3227913) (lf 10000343173) (lf 10000343173)) (lf 106113677910169) (lf 33539064504349) (lf 6376087579)) (node (node (lf 10805715085) (lf 3195229) (lf 10805715085) (lf 10805715085)) (lf 8412490009117514285188) (lf 35738221944865) (lf 123710025212121)) (node (node (lf 30238650343447) (lf 1474612) (lf 30238650343447) (lf 30238650343447)) (lf 1053944579064422562) (lf 128107668971721) (lf 15638257893)) (node (lf 3394471143134332141580) (lf 106114751766697) (lf 121510599237829) (lf 15906709681))) (node (node (node (lf 40134926016521) (lf 3195163) (lf 40134926016521) (lf 40134926016521)) (lf 1335331) (lf 106115557138605) (lf 12839352759550854397980)) (node (node (lf 369309464572100627) (lf 3244399) (lf 369309464572100627) (lf 369309464572100627)) (lf 127004935774371) (lf 1153027620231053472) (lf 9445746396616225063072)) (node (node (lf 963870386419851410) (lf 125357211287616) (lf 963870386419851410) (lf 963870386419851410)) (lf 2213825486369090469900) (lf 1679437) (lf 7449960491)) (node (lf 8117414155484147122316) (lf 1499283) (lf 122610110881991) (lf 1040503))) (node (node (node (lf 24740957921293) (lf 3178801) (lf 24740957921293) (lf 24740957921293)) (lf 55528357404707) (lf 34638576148527) (lf 53332690034719)) (node (node (lf 29138736029701) (lf 125354526933016) (lf 29138736029701) (lf 29138736029701)) (lf 26940786647049) (lf 125907571875973) (lf 1062977070777794724)) (node (node (lf 7969714099905612644488) (lf 1753174) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7449485359) (lf 15906611405) (lf 15906676941)) (node (lf 12819112095) (lf 34088551759894) (lf 5973401673) (lf 69827243663455)))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (lf 53328528777233) (lf 12819341499) (lf 119311307448473)) (node (node (lf 1433759) (lf 3260747) (lf 1433759) (lf 1433759)) (lf 125906229436579) (lf 140200551866527) (lf 1144037465621479582)) (node (node (lf 117110136316053) (lf 105564659515436) (lf 117110136316053) (lf 117110136316053)) (lf 10994736874783114616866) (lf 40136939708425) (lf 130857387475110)) (node (lf 981886983952621714) (lf 35737416605737) (lf 6107619411) (lf 140203773452463))) (node (node (node (lf 11074117765) (lf 3162383) (lf 11074117765) (lf 11074117765)) (lf 106113677893785) (lf 35738221912093) (lf 14832853147)) (node (node (lf 14026940553) (lf 3162463) (lf 14026940553) (lf 14026940553)) (lf 56627600613411) (lf 292768064666468384) (lf 123710025179297)) (node (node (lf 47832447049751) (lf 116560447045686) (lf 47832447049751) (lf 47832447049751)) (lf 59926672416811) (lf 8560226109437932765320) (lf 15638257833)) (node (lf 121506572230805) (lf 12953460909) (lf 990910679573102740) (lf 1153052362330144944))) (node (node (node (lf 9740205152083120300036) (lf 3178785) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 2886000675) (lf 864795044787617948) (lf 123709890928845)) (node (node (lf 1237139) (lf 3342703) (lf 1237139) (lf 1237139)) (lf 100617059360931) (lf 55530505183301) (lf 7181492323)) (node (node (lf 18143619751945) (lf 125357748158536) (lf 18143619751945) (lf 18143619751945)) (lf 97318390292621) (lf 6241755205) (lf 15906726059)) (node (lf 2214846487) (lf 1482805) (lf 122060287959190) (lf 8523800679))) (node (node (node (lf 86321394720901) (lf 3244349) (lf 86321394720901) (lf 86321394720901)) (lf 55528357437477) (lf 69823216705567) (lf 69825364451415)) (node (node (lf 46731190509573) (lf 102265050841116) (lf 46731190509573) (lf 46731190509573)) (lf 468400752277356552) (lf 125908377182341) (lf 1892455)) (node (node (lf 972865490711117960) (lf 1867876) (lf 972865490711117960) (lf 972865490711117960)) (lf 7449468967) (lf 1712209) (lf 1067481769849749676)) (node (lf 14966579355) (lf 531458844581478422) (lf 53332287332377) (lf 572024230805094462)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 53330676293657) (lf 105015911211163) (lf 1008925627771322520)) (node (node (lf 5435957261) (lf 3211601) (lf 5435957261) (lf 5435957261)) (lf 99517145063557) (lf 9371810785588751548590) (lf 53332690051153)) (node (node (lf 117110136283269) (lf 1409068) (lf 117110136283269) (lf 117110136283269)) (lf 129204361732267) (lf 3837319128084159971396) (lf 57731273498665)) (node (lf 18143888187405) (lf 11215841098488869093392) (lf 51132995625029) (lf 16040960209))) (node (node (node (lf 13221798021) (lf 3293455) (lf 13221798021) (lf 13221798021)) (lf 123708011454621) (lf 11658617006051033448476) (lf 53332555817045)) (node (node (lf 7674638256168252833928) (lf 3318163) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 30239724199971) (lf 106115691421857) (lf 123709890896033)) (node (node (lf 100615582834835) (lf 109963645616186) (lf 100615582834835) (lf 100615582834835)) (lf 33538393350181) (lf 745549) (lf 128108474212521)) (node (lf 121506840682637) (lf 11879653521) (lf 1761367) (lf 1153051262549885104))) (node (node (node (lf 110511187370117) (lf 3309861) (lf 110511187370117) (lf 110511187370117)) (lf 1351843) (lf 35738356244527) (lf 1008927827197329612)) (node (node (lf 29138736029715) (lf 92369177608216) (lf 29138736029715) (lf 29138736029715)) (lf 819750800968704162) (lf 55531042086981) (lf 55531981545509)) (node (node (lf 396334361072533512) (lf 117661971955796) (lf 396334361072533512) (lf 396334361072533512)) (lf 8707655931444491223180) (lf 3984911095072614285324) (lf 59930565189677)) (node (lf 4228112411) (lf 3557064724) (lf 1777753) (lf 7986798647))) (node (node (node (lf 95118293049477) (lf 3277119) (lf 95118293049477) (lf 95118293049477)) (lf 29140078338053) (lf 96114251522628260181950494) (lf 12913288357932669026334)) (node (node (lf 83418980732527781374738436) (lf 1277980) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 792726454291169416) (lf 1630279) (lf 4353927054535982596166)) (node (lf 50031738724379) (lf 16040468655) (lf 1513254010118275088) (lf 69826438324271)) (node (lf 8191210140627843104918) (lf 105015642742935) (lf 6510288969) (lf 4686022498755334094910)))) (node (node (node (node (lf 4630683653) (lf 3326211) (lf 4630683653) (lf 4630683653)) (lf 87046201075363972919820304) (lf 35738222026805) (lf 8255152219)) (node (node (lf 3288604689) (lf 3227987) (lf 3288604689) (lf 3288604689)) (lf 125906229502117) (lf 1581121) (lf 3579091739248066953248)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 102816082649251) (lf 3837319128084159954952) (lf 7047258185)) (node (lf 51131384569877) (lf 11879702701) (lf 414379549934632980) (lf 17248936145))) (node (node (node (lf 40133852209157) (lf 3211543) (lf 40133852209157) (lf 40133852209157)) (lf 123708011454609) (lf 106115557187741) (lf 53332555767837)) (node (node (lf 5570207763) (lf 3244397) (lf 5570207763) (lf 5570207763)) (lf 10847144907794660253730) (lf 869299194305052832) (lf 8302034753247350751392)) (node (node (lf 118209782161559) (lf 126456320278586) (lf 118209782161559) (lf 118209782161559)) (lf 59927477755949) (lf 1794253) (lf 7449976939)) (node (lf 6936696433977169445004) (lf 1482915) (lf 4353854988144777773126) (lf 1007715))) (node (node (node (lf 110512261177481) (lf 3162411) (lf 110512261177481) (lf 110512261177481)) (lf 24741763391523) (lf 35738356211743) (lf 1008927826794610844)) (node (node (lf 46732801122323) (lf 109961363914776) (lf 46732801122323) (lf 46732801122323)) (lf 1384489) (lf 117111747322053) (lf 486445941139210276)) (node (node (lf 88520954912905) (lf 1736788) (lf 88520954912905) (lf 88520954912905)) (lf 1433647) (lf 14027432077) (lf 1639370194860736556)) (node (lf 6375858207) (lf 103915996881045) (lf 48934106603545) (lf 8523833403))) (node (node (node (lf 918828891648401540) (lf 3227973) (lf 918828891648401540) (lf 918828891648401540)) (lf 88253503491431971867082756) (lf 140200686117051) (lf 123710025195679)) (node (node (lf 99516339626131) (lf 116559507521576) (lf 99516339626131) (lf 99516339626131)) (lf 1044931881915957384) (lf 179227241136199) (lf 4353927053985891008550)) (node (lf 87421711769747) (lf 12819226791) (lf 15101206729) (lf 16040943847)) (node (lf 53328528793629) (lf 67624059232299) (lf 123709622509781) (lf 140754602934462))))) (node (node (node (node (node (lf 141839281831940) (lf 141304358772929) (lf 141839281831940) (lf 141839281831940)) (lf 35736342732825) (lf 4501284810151336165402) (lf 119311441666201)) (node (node (lf 148437157003280) (lf 3162443) (lf 148437157003280) (lf 148437157003280)) (lf 125905424130211) (lf 140200686117023) (lf 122610245099679)) (node (node (lf 117108525703317) (lf 1376296) (lf 117108525703317) (lf 117108525703317)) (lf 32438613270563) (lf 1646665) (lf 130857454854310)) (node (lf 120409073885339) (lf 26941189365801) (lf 5839167571) (lf 17114718383))) (node (node (node (lf 11074084997) (lf 3326217) (lf 11074084997) (lf 11074084997)) (lf 123705863954585) (lf 33539064438813) (lf 6107586587)) (node (node (lf 14026940557) (lf 3244381) (lf 14026940557) (lf 14026940557)) (lf 8412526037914533249156) (lf 292768064666468384) (lf 123710025212113)) (node (node (lf 47830836387863) (lf 102266795671606) (lf 47830836387863) (lf 47830836387863)) (lf 1417261) (lf 119311039013001) (lf 128108608659657)) (node (lf 3394471143134332092428) (lf 97318390276241) (lf 119311307415701) (lf 15906513073))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 40134926082057) (lf 40134926082057)) (lf 2617548835) (lf 106115557138589) (lf 123709890978005)) (node (node (lf 10134659219) (lf 3260783) (lf 10134659219) (lf 10134659219)) (lf 100617059377319) (lf 1153027620096835744) (lf 6913040483)) (node (node (lf 1253401) (lf 1572928) (lf 1253401) (lf 1253401)) (lf 3984766962290204688420) (lf 5436448837) (lf 7181459499)) (node (lf 8117414157133615890572) (lf 1532067) (lf 122610110881943) (lf 974951))) (node (node (node (lf 24740957888517) (lf 3244337) (lf 24740957888517) (lf 24740957888517)) (lf 55528894275619) (lf 34638576148511) (lf 69825498701911)) (node (node (lf 46730922074117) (lf 1245208) (lf 46730922074117) (lf 46730922074117)) (lf 468400752277372964) (lf 125908377247941) (lf 127558718357668)) (node (node (lf 972865490711134356) (lf 1835104) (lf 972865490711134356) (lf 972865490711134356)) (lf 3154468903) (lf 14832738445) (lf 15906676909)) (node (lf 14966595743) (lf 64875347238950) (lf 5973401625) (lf 69827243663423)))) (node (node (node (node (lf 10872832132) (lf 3187075) (lf 10872832132) (lf 10872832132)) (lf 53330676293661) (lf 12685107371) (lf 123709622395033)) (node (node (lf 11678236816) (lf 3293515) (lf 11678236816) (lf 11678236816)) (lf 99517413531813) (lf 140200551833775) (lf 1144037465621446814)) (node (node (lf 99516339626117) (lf 109962706092076) (lf 99516339626117) (lf 99516339626117)) (lf 10994736881380318601250) (lf 44535120453641) (lf 1908841)) (node (lf 1286173) (lf 26941055115281) (lf 5839151123) (lf 1144045712696983726))) (node (node (node (lf 13221601413) (lf 3211535) (lf 13221601413) (lf 13221601413)) (lf 123705863938201) (lf 33538661785629) (lf 14967070875)) (node (node (lf 11879587985) (lf 3211615) (lf 11879587985) (lf 11879587985)) (lf 30239724216359) (lf 35738289045536) (lf 123709890961617)) (node (node (lf 10256632915856673923090) (lf 117659958689846) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 33538124898341) (lf 8560262138234951729288) (lf 128108608430249)) (node (lf 121506572230797) (lf 11879686289) (lf 120960776315028) (lf 1071986469257216176))) (node (node (node (lf 84122371432581) (lf 3277089) (lf 84122371432581) (lf 84122371432581)) (lf 441375855776923683) (lf 851282596235411612) (lf 123709890928797)) (node (node (lf 1269907) (lf 3252619) (lf 1269907) (lf 1269907)) (lf 127005338427555) (lf 55531042054213) (lf 6913024035)) (node (node (lf 396334361072549908) (lf 126457259802696) (lf 396334361072549908) (lf 396334361072549908)) (lf 130304812884139) (lf 7315497029) (lf 16040943787)) (node (lf 4228128799) (lf 33538661720085) (lf 118761685827734) (lf 8523800663))) (node (node (node (lf 95117487743109) (lf 3277117) (lf 95117487743109) (lf 95117487743109)) (lf 29139809902597) (lf 69823216672815) (lf 52232909938719)) (node (node (lf 46732801187861) (lf 116558702215196) (lf 46732801187861) (lf 46732801187861)) (lf 97318121824421) (lf 954875284611965060) (lf 61029942616135)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 7449600047) (lf 53331750395977) (lf 1957999)) (node (lf 12819095703) (lf 12819292327) (lf 5973385289) (lf 572024230804963390)))) (node (node (node (node (lf 4630585349) (lf 3260675) (lf 4630585349) (lf 4630585349)) (lf 53330676293649) (lf 12550758555) (lf 1794139)) (node (node (lf 2214731785) (lf 3244369) (lf 2214731785) (lf 2214731785)) (lf 125906229469349) (lf 9371810785588751548574) (lf 53332690051105)) (node (node (lf 6641530511650192507012) (lf 100067638165556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 102815948431523) (lf 3246987285079943315464) (lf 7047274569)) (node (lf 33537319477269) (lf 11215908654132681342992) (lf 46734814781461) (lf 16040960177))) (node (node (node (lf 7231862348606289805445) (lf 3326223) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106113677861009) (lf 11658630518499183001628) (lf 53332555816989)) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (lf 56628540137507) (lf 141300197744829) (lf 141302345474209)) (node (node (lf 118207768879251) (lf 116560715481146) (lf 118207768879251) (lf 118207768879251)) (lf 26941055082509) (lf 876621) (lf 15638012073)) (node (lf 121508719763613) (lf 12953460881) (lf 52232641470487) (lf 1007735))) (node (node (node (lf 110512261111941) (lf 3211559) (lf 110512261111941) (lf 110512261111941)) (lf 11476983971) (lf 35738356244511) (lf 1008927827197329564)) (node (node (lf 46730922074131) (lf 98966247473176) (lf 46730922074131) (lf 46730922074131)) (lf 1035923583082487970) (lf 55531042021381) (lf 486445941139456068)) (node (node (lf 88520954929289) (lf 123159530176596) (lf 88520954929289) (lf 88520954929289)) (lf 8707709976289488486540) (lf 14027432133) (lf 59930162339885)) (node (lf 6375596059) (lf 32988905898004) (lf 53332287348821) (lf 7986667575))) (node (node (node (lf 112710479093893) (lf 3350935) (lf 112710479093893) (lf 112710479093893)) (lf 55528894341157) (lf 106115691405495) (lf 12913288357382577635358)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 1044931881915957412) (lf 56630687899719) (lf 4353927054535982596134)) (node (lf 10404368998033204142098) (lf 11745452199) (lf 1513262256791060496) (lf 69826438291503)) (node (lf 1318945) (lf 104465886920854) (lf 53332287234073) (lf 140203773386943)))) (node (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (lf 88521357631641) (lf 35738222026797) (lf 6241869851)) (node (node (lf 5436088337) (lf 3277139) (lf 5436088337) (lf 5436088337)) (lf 125905692565637) (lf 35738356260913) (lf 436900847076180000)) (node (node (lf 17044108140563) (lf 117659824472116) (lf 17044108140563) (lf 17044108140563)) (lf 129205167055019) (lf 119311039013063) (lf 7047258153)) (node (lf 2213753419977885646860) (lf 106114751783081) (lf 396363501956268052) (lf 16040730801))) (node (node (node (lf 40134925950981) (lf 3227927) (lf 40134925950981) (lf 40134925950981)) (lf 8264866511433774596240) (lf 103916399665325) (lf 53332555702301)) (node (node (lf 1812127763) (lf 3309933) (lf 1812127763) (lf 1812127763)) (lf 10847144912193109418018) (lf 1153027620231151792) (lf 9445746397716005191840)) (node (node (lf 118209782210711) (lf 1523770) (lf 118209782210711) (lf 118209782210711)) (lf 33538124849165) (lf 1925325) (lf 7315742763)) (node (lf 8117288054694580748428) (lf 1482899) (lf 4353854988144777773078) (lf 1007699))) (node (node (node (lf 110512261243017) (lf 3195179) (lf 110512261243017) (lf 110512261243017)) (lf 29139809902627) (lf 69823350956087) (lf 1826911)) (node (node (lf 15944596496389) (lf 116558433779736) (lf 15944596496389) (lf 15944596496389)) (lf 26940786663461) (lf 125907840344261) (lf 130307497435301)) (node (node (lf 119307280490633) (lf 123159664394326) (lf 119307280490633) (lf 119307280490633)) (lf 3288719403) (lf 14832738501) (lf 15906726117)) (node (lf 3468267126628559306774) (lf 103366241058964) (lf 53332287348809) (lf 8255266875))) (node (node (node (lf 918828892453707908) (lf 3211591) (lf 918828892453707908) (lf 918828892453707908)) (lf 88255274378863047984037892) (lf 106115691372719) (lf 140202833862871)) (node (node (lf 117108525670547) (lf 117659019165736) (lf 117108525670547) (lf 117108525670547)) (lf 1044931881915941000) (lf 127008023060679) (lf 131407277777095)) (node (lf 102815008792731) (lf 16040452263) (lf 123709085524113) (lf 17114718443)) (node (lf 35736342749209) (lf 67624059232283) (lf 119311441764553) (lf 1153061708313116862))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x255a4bac4e10b55 0xfa24abc9550bc2 0xf9a4bbc12d08ba 0x133c2cd49798566) (w 0x1cb416582fc92f7 0x25fe14a800e92fb 0x88c0474981850a 0x234443249838466)) (q (w 0x26160438395105a 0x2076003881f1039 0x222a4c3c3850951 0x1c29d8813119e) (w 0x124a4c5c4d51313 0x204a4c6c0890116 0x20560038813902a 0x21c40888d3105d))) (q (q (w 0x9b436c498f800e 0x12aa4c9c6c71323 0x160c3604995841e 0x266610a84aa932f) (w 0xd6c1ab82530649 0x266e13883d084a7 0x26761da805905f9 0x1b8a4bcc7d512f1)) (q (w 0x167a4cfc767053a 0x95c16d49a18992 0x269613b83d09347 0x20da4d3c26907a1) (w 0x221440fc087103e 0x26a6038835a906f 0x1b8a4d5c7d507d5 0x1e6c3cb82e704b6)))) (q (q (q (w 0x1c644a749ad870a 0x26be11c808e929f 0x252a4d8c0fb0b5d 0x19242a149b38bce) (w 0x29c3da49b58ca2 0x26de3b383af06b6 0x12c24dcc2b30ded 0xef400749bb840e)) (q (w 0x1c1a4dfc3bf137b 0x83c34f49c18e52 0x150432c49c38c7a 0x20bc4698888938b) (w 0x1fba4e3c0870a76 0x7b40c549c988d2 0x272e1d987b28317 0x168a4e6c3b30f59))) (q (q (w 0x1c4436d49cf8bd6 0x15f429849d18d8e 0x217e469885e93a7 0xbe24e7c63d139d) (w 0x24324eac2930e6a 0xbd2486c3a90766 0x21124ebc3a5051e 0x276641e884591a6)) (q (w 0x176c4edc5870b3d 0x277e213893e93bb 0xbf24f0c39f011d 0x23a4f1c39f058e) (w 0xfda4f2c37303ca 0x23a4f3c2c708fe 0x1f2c1f349e988f6 0x27b624187fa93d7))))) (q (q (q (q (w 0xbe24f7c90d05fd 0x138437349f18582 0xe9414782fe93e7 0x27de27f85ce93eb) (w 0xbea441c8c91105 0xea417f49f98596 0xa1c17d49fb851e 0x27fe1bc808e93fb)) (q (w 0x28061d4829305fd 0xbf2501c4291229 0xb1c0474a058742 0xbf412882fe940f) (w 0x1214243808e9413 0x10a420e890a9417 0xd2c39f830e9217 0xe640474a0d868a))) (q (q (w 0x27fe0f289fe941f 0x27a2508c6670fdd 0x8bc0b249e988f2 0x285633f87fc9427) (w 0x285e245848d011d 0x14ea3a3c7470815 0x13fc2e94a199112 0x287627086e09437)) (q (w 0xbfa50fc37d05f9 0x183c5094a218766 0x1f4423483e89427 0x1e1c1d087b29447) (w 0x289e3ee8402944b 0x1fc63f987b70fe1 0x1fce28c809b0a29 0x1a32514c5870b7d)))) (q (q (q (w 0x1b5a515c1ed0c5e 0x12ba516c73d0e82 0x1402517c099012e 0x2042518c5050e5e) (w 0x1b1c36c4a3391a6 0x28de20e83d0946b 0x203e40788870a75 0xdd60578375011d)) (q (w 0x28e61db83a3011d 0x14be02a84e30a5d 0x1b8251dc10b0b61 0xe840474a3d8ebe) (w 0x290614386e2947f 0x12aa521c25b07a1 0x4e40474a4583ee 0x29263be8704948f))) (q (q (w 0x292e14c84ed0dcd 0x293627087270dcd 0x3d440688d11071 0xa6417d40f5800e) (w 0x20cc46488749073 0x11d6043847510eb 0x293e11b83b10989 0x2946159871b05d1)) (q (w 0x1c54529c2b305cd 0x295e39482f694ab 0x296627f87270e15 0x13ba4d7c227135d) (w 0x1b8c37385610052 0x292c14c82fb14b7 0x29063948a4094bb 0x1b6252fc423134d)))))) (q (q (q (q (q (w 0x13943734a618f7a 0x11c2fd815094c7 0x299e0f4818c94cb 0x29a61bb82570649) (w 0x29ae157846507cd 0x2232536c07906b5 0x22a440cc53b1032 0x29be20f84a8911b)) (q (w 0x1ed2538c26b05d9 0x55c17a4a738e6e 0x29d632f86c082af 0x1b8a53bc0e90b3d) (w 0x11c0aa4a798e52 0x29ea53ec5f114f7 0x133c2d14a7f8412 0x2a0e32f869c9503))) (q (q (w 0x167a542c5e91501 0x2a12543c6db0f82 0x2a2e0778a898c7a 0x53a533c0cb14cd) (w 0xb9a546c5ed042a 0x4f42e74a8f8552 0x2a4e36386d69523 0x12aa54ac5870b35)) (q (w 0x222c29d4a97840e 0x2a662108a969117 0x29fa54dc04705d9 0x1c943714a9d81c6) (w 0x2a862c3859c953f 0x632551c20f0961 0xe342584aa583da 0x2aa606883d2954f)))) (q (q (q (w 0x21a555c6c70de9 0x17dc53f482f905e 0x2ab63b787b094ff 0x23a557c2090d45) (w 0x1be2558c3ab0736 0x1f5c1f44ab389ee 0xbaa55bc129156b 0xab437c4ab98552)) (q (w 0x2af62678a929577 0x263a55fc27107a9 0x1672560c1250242 0x1b3c4c44ac38f7e) (w 0x133c2cf4ac58d9a 0x2b262c385d9158f 0xf7a565c0e902a9 0x114c2554acd888e))) (q (q (w 0x2b462b9851a959f 0xf4a569c41d07a5 0x224429d4ad581c2 0x2b5e07783d29123) (w 0x2a4012815d00c1 0x2b663c1870482bb 0x542412c8cf1049 0x17c17e4adb8242)) (q (w 0x21f6467887c95bb 0x1a56fc7c10b79 0x16f2570c8d1101a 0xd42330c58d0cc2) (w 0xc8a571c283062e 0x197c2e64ae58e9e 0xecc2624ae7823a 0x2bae08e85cc95d3))))) (q (q (q (q (w 0x195a41cc0571071 0x1c1a32bc65d0a7a 0x1cc4370465d8e4a 0x2bbe2c385c095db) (w 0x166a578c7bb0b39 0x16405a4af38f7e 0x2bde09e816a95eb 0x2be62478491011d)) (q (w 0x23ea4f0c3b113c1 0x1c5c482494f929e 0x14a2482c94f0e46 0x11fc047494f8992) (w 0x15642944afb8902 0x18ac2e44afd8abe 0x2c063b787ec95ff 0x1d2c2a14b0388a2))) (q (q (w 0x1ecc3da8b058aca 0x2c2601486e6960f 0x1732372c2930dc9 0x165c36d4b0b826e) (w 0x176c2cd4b0d8f82 0xe42984b0f8b0e 0x1dfc3b087b09623 0x196e0c7865a9627)) (q (w 0x1eca58ac1f70985 0x23b258bc72b0f06 0x11f426149b5936a 0x130a58dc43b1633) (w 0x1f2c4974b1d88a2 0x176c4af492f8f92 0x96c17c495f8bd6 0x17ac2f988e2963f)))) (q (q (q (w 0x20ce464883291c7 0x21d62398875010d 0x474590c03902c9 0x2c9608e81669647) (w 0xf9a2e8c4ff0ba1 0x234c4294b278552 0x2ca63b386e490a7 0x213641688d11099)) (q (w 0x16f210cc0870432 0x21a595c69b0a12 0x2b943fd484d909a 0x28e40bf8419078e) (w 0x11f421e83a3100a 0x2cbe586859a965b 0x2cc6338866d138d 0x2c62599cb2507d1))) (q (q (w 0x1baa58cc43d165a 0x3a41ea4b2d8ece 0x15642b287b0966b 0x2ce602f816c966f) (w 0xd5a59dc13d0b95 0x1fa59ec5650ace 0x2bd40b685670056 0x15f435e4b3f80b2)) (q (w 0x230a5a1c60f1683 0x14ec3bc888911a6 0x125c04684949113 0x125e32f87ee892b) (w 0x5dc0038813108d 0x2d16264859a9027 0xebe1d7839d011d 0x1a0c360879f0ffd))))))) (q (q (q (q (q (q (w 0x234445c875a968f 0x21423adc53b110e 0x1c13f880d11a2 0x203607483d284ff) (w 0x1b72057c0af13c9 0x197c4004887899e 0x2d2618c835293cb 0x14625a5c2b305d1)) (q (w 0x14417a4b4d899e 0x20464088006969f 0xfaa5a8c1291271 0x201458d4b538252) (w 0x1c519883c9637 0x21a5aac1311467 0x4a42df48339066 0x13fc3824b578b0e))) (q (q (w 0x201c33f86be96b3 0x2d7636386f696b7 0x2d7e24188050989 0x255a572c37b15c9) (w 0xddc4d1495792be 0x268e3998a0092bf 0x14ba500c7111469 0x1ca4372452f8c1a)) (q (w 0x28d61d68b1a8dcb 0x2d5a565c5f31595 0x1c544c94b1b8bba 0x2d5e2ed8aa09327) (w 0x25da54ec5e91539 0x28d458c49778fae 0x2c662ef8b2a946b 0x1a40bc817000d)))) (q (q (q (w 0x20c404340079036 0x20b641680869037 0x14ea043c835010d 0x227c2c8453b911e) (w 0x20d645085909063 0x22b22c8c89d0b21 0x234442e488f91a2 0x227646888c090bb)) (q (w 0x20aa416c8d11059 0x234c41d482b91a6 0x21ae469886a9077 0x229243dc8d310f5) (w 0x234c45d489f91a6 0x204646988109143 0x2202452c8d31431 0x233c41f4881919e))) (q (q (w 0x21664678858907f 0x22622c8c8cf0b21 0x232446348999192 0x205e4648816915b) (w 0x21a003c8b5000d 0x22d429d4087916a 0x209e43b88268a77 0x212a421c8771085)) (q (w 0x21dc438484b90ee 0x21de3eb8b1a90e3 0x150a45ac8051469 0xf1c00748bb8ec2) (w 0x58c30081449183 0x5fc20c48c782da 0x1f0a464c9e9011e 0x20c440e88cf8d96))))) (q (q (q (q (w 0x198c33388911032 0x234e36487c291a3 0x2d250cc0510169 0x230251ac05b0b02) (w 0x17d446e48c18792 0x17ec4704b1b8bf2 0x26cc46e4b2b8bca 0xe9425e49b39656)) (q (w 0x2d8602c808e9657 0x1d425b1c3a7141d 0x2c941f54b658f12 0x1c41a84b258552) (w 0x32c0a24b678886 0x1edc20140cb83d2 0x2da6157830307ce 0xbb25b5c7d107cd))) (q (q (w 0x15842774b6d84da 0x13f25b7c6e70dc6 0x9741744837906e 0x13442d14b718556) (w 0x2dd61558ac096e7 0x2dd25b4c46516d1 0x9ac0104b75855e 0x3b403384d1007e)) (q (w 0x25a45ba8b6a96ef 0x2dd457883e692d3 0xec02089690c7a 0x25a60718155029e) (w 0x288c578cb7507cd 0x29ba5bcc4690fa2 0x27640984a6f871a 0x6324ecc0bf02ee)))) (q (q (q (w 0x2dee0e381c301fa 0x2df600388630619 0x1c845a64b7f8e8a 0x70406789bc969b) (w 0x21c46587789703 0x102c1b487451707 0x100a5c2c7dd0fda 0x21ac4174b878fbe)) (q (w 0x804109843710d7 0x18940bb4b898412 0x2e362c5859c9717 0x17b4349820912d1) (w 0xe3c032834a92d3 0x162c09080c48697 0x2e3e01d82e8818b 0x2e4618386cf049d))) (q (q (w 0x5540a780411581 0x10410981549727 0x198c33589c6972b 0xc340bb840a972f) (w 0x21c41988631092 0x2e6e07188f49733 0x2e040e3802d1599 0x34407188f5088e)) (q (w 0xf541378b78959b 0x133c5434b81972a 0x1b1c37c4b9d8e42 0x1f541598715173f) (w 0x206c44084fa9743 0x28463e78a109747 0x2e962b9856f172d 0x2e9e31a863b1121)))))) (q (q (q (q (q (w 0x26225d4c4cf0db5 0x298a5d5c0dd01e2 0x1f745084bad8542 0x38c31e859c975f) (w 0x133c28e4bb18bda 0x1f7422c8a109767 0x15dc40e889a976b 0x2ee64078892976f)) (q (w 0x1c5436c4bbb8aea 0x118c40d4bbd8d8e 0x9a41ec4bbf88c2 0x13d43b787049783) (w 0x2f162c38bb09787 0x10225e3c5f11739 0x116454c4bc982e6 0xb9c15487069797))) (q (q (w 0x2bb626f8aec979b 0x16725e7c46d0fdd 0x28e25e8c5890c6a 0xb7c36d4bd38902) (w 0x2f5e22c87ee97ab 0x1c1a5ecc29b07bd 0x18ec26d4bdb8ede 0x20442c5859d0b3e)) (q (w 0x167a43dc82f10f6 0x20442c587c30daa 0x20425eec26104e6 0x1f0a5efc59f09ae) (w 0x2f8613086cb161a 0x2f8e3ee866b179d 0xafc31d86cd1149 0x162c17587c30b3a)))) (q (q (q (w 0x20443918047072e 0x20bc43d886510b6 0x17cc5e8882d010e 0x876426821c90f7) (w 0x2f960e781d10fdd 0x16742cf854d09b5 0x20bc43c88110b16 0x76c5e74be7905a)) (q (w 0x28cc0994bcf8fba 0x2fae2c3858b17d3 0x16725f6c0e915a5 0x53a5f7c5890c32) (w 0x12ba5f8c1ff03b6 0x53a5f9c3930422 0x2fd63ee8be5179e 0x2fde1c584550951))) (q (q (w 0x7fc5fcc4570955 0x2ff65f7867297f7 0x1f742348ab70fde 0x190436888a497ff) (w 0x18a2368c59d0f86 0x16240ba863917de 0x300e0cd859c9803 0x301623489791709)) (q (w 0x1f0c26a86c91149 0x142c58be70b3e 0x1bc427d4c07905e 0x199c2de87c30fd6) (w 0x2f4460381330b0e 0x206c44088331082 0x2ffc15f4c098fba 0x215a605c857115e))))) (q (q (q (q (w 0xec5bc4c0d9022 0x16742a68642981f 0x22cc339858713ba 0x2fbc41688331146) (w 0x206445486429823 0x27742ce854d1827 0x15342cf4c158b0e 0x7c1764c178b3a)) (q (w 0x234c26d4c198076 0x2f442cf8c17114a 0x4cc2298af09837 0x2292578c5870b16) (w 0x2bc460b8c1b0fbe 0x20bc41988791082 0x12ba60dcbd1105a 0x307e1c58c1d88aa))) (q (q (w 0x10da3a3c7470f85 0x3086438881d060e 0x22943ef830b0815 0x15d444b8895102a) (w 0x15d433b86a08617 0x20b441988931166 0x8542f98a7d183e 0x92412682e6983f)) (q (w 0x10240a8803b1022 0x211442081770266 0x1154250882f1066 0x168a611c20708a6) (w 0x1a8a612c5490a8e 0x199434f4c278aea 0x30ae36786f89853 0xba2616c6350d3d)))) (q (q (q (w 0xd943f64c2f808e 0x30ce22c8a6e9863 0x30d6176814d095d 0x30de173801505d5) (w 0x167461ccc171825 0xe2c4174c3b97de 0x1a5c45284af0726 0x1f0c2ce8c170e82)) (q (w 0x10844ca4c3d8b16 0x310612d82e6987f 0x104621c21102a9 0x8040ec814e988b) (w 0x3126087800e988f 0xbaa625c2610db1 0x313615583eb0296 0x313e238846f105d))) (q (q (w 0x12c2628c7cb122d 0x1f245144c53842a 0x1fb41b682e698ab 0x315e3ee846b070e) (w 0x3166020820502a9 0xbb262dc57b0d81 0x10844dd4c5d871e 0x35c08f814e9377)) (q (w 0xee4499411f8be6 0xfa2630c12518bf 0x114425e4c6388ce 0x307c402894698cb) (w 0x1f143e48c1712e6 0x17cc60fcbd10f76 0x31a601d8c1a98cf 0x12bc53e815508aa)))))))) (q (q (q (q (q (q (q (w 0x31ae5ca8215151a 0x1fb4636c3ad18c9 0x1b643aa873d122a 0x2a1c26a88910d92) (w 0x207c4178bdd0fba 0x2de462f4c6f8fba 0x1fb41b68c3718e3 0x25cc3ee8c6f08d6)) (q (w 0x319c6358947100a 0x31ce2f98bd1172a 0xb9c3398bdd115d 0x30441b68775182a) (w 0x11643f787ed17de 0x26ec62287c50fba 0x2024401894712e6 0x31ce2f98c7312ce))) (q (q (w 0x224263ac7cb18bd 0x1b6c3ef87e109aa 0x2054365826117c2 0x307263bc81f1036) (w 0x31041ef4c1d842a 0x1f7423587ed06da 0x30744a3880512e6 0x39c06b80d118ee)) (q (w 0x31e612d83de9883 0x31d4620804105da 0xbaa620c0d111ce 0x31dc0a68c7b86da) (w 0x11645f984af0fda 0x251c4b987c50fba 0x31044b388091006 0x239c63980d701ce)))) (q (q (q (w 0x17cc5ca8c1e829b 0x3106104814e983f 0x31c62f98b9518e1 0x1a5c48a8c6d0fdd) (w 0xbb40aa85a304d6 0x1f74638803b1832 0x31ac4a3880512e6 0x205260fc5f3183e)) (q (w 0x162c00788b1048a 0x43c07e8673186e 0xf7c60a836d1876 0xa745f78c110eea) (w 0x23d448a87ef0fda 0x1f143ee8c3308b2 0x251c4b989bb188a 0x307c4b388091006))) (q (q (w 0x245260ac8e70be6 0xf7c258829d083e 0x251a60fc8e7042a 0x3444738c1f159a) (w 0x96c22c8c34959b 0x200c4a383df12e6 0x34456689671012 0x239c0a6896d182a)) (q (w 0x29f46348154829b 0x2e5410a8a8d0716 0x31bc6328c30959b 0x251c40289730fba) (w 0x2f445ca8c67159a 0x1fba60ac3850be6 0x2f2c22c8c1f9822 0x31141c587c50fba))))) (q (q (q (q (w 0x2024401894712e6 0x2452634c5f312ce 0x251c4cf8c6b871a 0x25cc4b888050e4a) (w 0x5da636c7c50f8e 0x25a45bc8c050002 0xd94419884918be 0x25cc3ee8c650fda)) (q (w 0x31b45668947100a 0x2f445ca8c1512da 0x25a61c285f318d2 0x30561c9838b18ed) (w 0x10dc20387450619 0x2184436881b071e 0x2f843f6881506ca 0x20144b987dd18ca))) (q (q (w 0xf3463a8c15128e 0x2452203c16f070a 0x10de1c683df053a 0x25c43b782a90cb9) (w 0x31944bc87ed07ce 0xee44b989330fba 0x31b421b8947100a 0x23d40e0840712da)) (q (w 0x34407180d701ce 0x239c0a6838512d2 0x5bc09f81f4829b 0x2ebc205865f12ca) (w 0x11ac57d808f0fde 0x24cc180807106ba 0x2e041a9835b10f6 0x1d9c5ca87c50fba)))) (q (q (q (w 0x20144b6896712e6 0x9c447a83ad1012 0x251c12d826f04be 0x2fb41ea8425122a) (w 0x2494074880d14be 0x53647385f3029a 0x101e22b81ff095d 0xc2a32ec7c517e9)) (q (w 0x1a7c350803b0a92 0x47c53e815503a6 0x2f446238a8d17e2 0x20144b389470402) (w 0x17cc32e89731006 0xb4c1c1411f8102 0x25c41808af90f0e 0x1f1c20589731266))) (q (q (w 0xb4e3db87c50f96 0x1b243a385970dad 0xc2e205830d0e7e 0x13542678599184d) (w 0x2054430830a8b2f 0xc2e07380d717c2 0x222c2cb863b0b35 0xc545b2473f912e)) (q (w 0x6142a1875312e2 0x93c00786d9055a 0x1cfc40a824504c2 0x1efc3ef87e107fa) (w 0x200c4b3830b0f7a 0x38c47a80e701ae 0x2d023a3c91502de 0x11c4b289510c06)))))) (q (q (q (q (q (w 0x1fbc0a9865f0ce2 0x25cc40587dd179e 0x1d404782d30e8e 0x25b448a807900e2) (w 0x10dc53784ab070a 0x127422b81ff080e 0x72404080850be6 0x5bc0e380e9124a)) (q (w 0x34407188f50382 0x47e473814d023e 0x259c4b987c517c5 0x47c4a38809100a) (w 0x47e4ae893f029a 0x5364b3880312e5 0x12c4254821508b2 0x31a46338acc8e8f))) (q (q (w 0x112c5cd85f3188a 0x24943a3838d122a 0x315a3a3c41b101a 0x2de46048beb04ba) (w 0x2a740a781550076 0x1f140718c591762 0x25cc47a89150412 0x2014223844512ce)) (q (w 0x24943a389471012 0x1d1e2f9841b101a 0x38c0fc8c61029d 0x2034492844711ea) (w 0x251a3dbc5f30836 0x106c3a387b717f6 0x239c4ae893f023e 0x200c6298966823f)))) (q (q (q (w 0x1d1c61989728e8f 0x24923a3c41f071a 0x1d1c48a899f15a6 0x3a438f896d0e1e) (w 0x1d1c48a899f124a 0x1d1e38f896d0e1e 0x2ebc3b78b5912c9 0x11a462f487b8fda)) (q (w 0x21ea4b4c80512e6 0x259c4b4887b8fba 0x20144b989511012 0x2b3612f8be692d3) (w 0x3a45ca83d504de 0x2d044b489249683 0x20244b3887b08d6 0x11b4402897312a2))) (q (q (w 0x259c4b987c510f6 0x1d1c4a38809100a 0x1c8c38c895112e2 0x24fc08f870f0e3e) (w 0x47e473895d0be6 0x1f7c3f08c171121 0x9cc17647478f7e 0x1cac5ac487b8076)) (q (w 0x25cc3c1896512a2 0x265c57c87fe92d3 0x8544b38b418cfe 0x25c43c1896914fa) (w 0x1f1c4b989651266 0x25a63e287c90f96 0xec60d838b1839 0x8545468a7d02aa))))) (q (q (q (q (w 0x1b1c3e14b65988a 0x161c2de84fb1703 0x1b0432f867f12ca 0x2f745e389510afa) (w 0x207c41788850e8e 0x23c0388b7a9737 0x2eca5bdc6830cf6 0x15b42be8951008e)) (q (w 0x23d45bd89149767 0x2fdc4dd8a6f0836 0x2e6c1ae838b08aa 0x2fb44928bb30d82) (w 0x2d944b38973188a 0x2e6e49f85f312d2 0x9145f382811535 0xf7c08780fd001e))) (q (q (w 0x25b44738327053a 0x2a6e4168851124a 0x29bc5e7c45318bd 0x26ec47a8a9b122a) (w 0x17cc6228bed124a 0x141c2774a9b91ce 0x3c1228be70dd2 0xac4ae80fd14da)) (q (w 0x2fae4b6829d06b6 0x2054368caf10da1 0x81c60080b7029e 0xac5f588f50232) (w 0x24543b3829d06b6 0x2a6c1c2838d086e 0x206c4b68bed124a 0x1d1c4198841105e)))) (q (q (q (w 0x239c2f98c45103e 0x14dc5cc411992ba 0x9ac2c486431846 0xbb42cf89dd0b46) (w 0x1d1c41688a31832 0x40018c45103e 0x17cc01d8155040e 0x2a6e39884ee9147)) (q (w 0xa74536899f0dd2 0xe141c689150ece 0x55410388f51146 0x25b408c80110076) (w 0x239c2f98bed124a 0x2f3c254411992ba 0x2bc620d8bed124a 0x29f40a786d117cd))) (q (q (w 0x112c47a82071802 0x2494578838d122a 0x20cc420882f17da 0x17cc622881f0e8e) (w 0x245422588f48da3 0x5541c6820715e3 0x464368803b1146 0x239c2f98bed124a)) (q (w 0x13bc374411992ba 0x1b04087857d0af6 0x1d9c14e8b7b07be 0x29bc20d88f5122a) (w 0xe2c22a8bf71376 0x2e6c4b6811906ba 0x24944b98b6512ce 0x47c2f9896917da))))))) (q (q (q (q (q (q (w 0x4664ae88e7127e 0x30f40aa8c0f0265 0x210410a8a8d176a 0x2f2c62288331822) (w 0x11643f78bef0fda 0x25421aec5f30fba 0x259c02386c10afa 0xe2c1b68c1d05d6)) (q (w 0x1fbc3f6865f06ba 0x25a408c87dd08b2 0x257408f88e7127e 0x1604169808e8233) (w 0xd763e38971162e 0x1b1c368c4f90df1 0x2c5c44b89711102 0x228e4a8856d0aea))) (q (q (w 0x259c5d9867f0d81 0x2a1c26a88a30d42 0x228e4b285f314fa 0x228c4b68731133d) (w 0x74c17282e306ba 0x25cc48a8951024e 0x29f40a78155070a 0x7fc203865d14de)) (q (w 0x4640e48bf108ae 0x24fc5f68925188a 0x257408f88e70be6 0x12bc22887fa8233) (w 0x9842cb86da86bb 0x224c40a843712da 0x2454416881b0896 0xd741c683930716)))) (q (q (q (w 0x1e0c5a08967042a 0x1f1c4b2893312e2 0x24943dc87c90f96 0x35c06885f317da) (w 0x239c07188f501ce 0x8545e784ae86bb 0x21dc62f48a391ce 0x25a632f867f12ca)) (q (w 0x12c44ddc2111035 0xf7c40a841b17ee 0xbb4175825b048e 0x1b042be8951008e) (w 0x344451896712d2 0x228e47380e701ae 0x24544b6844b086d 0xd74451838d182a))) (q (q (w 0x35c0688bed124a 0x239c07188f501ce 0x239c63c8c3486bb 0x10dc4b648a381a2) (w 0x245422588a3182a 0x25cc3e28c3308b2 0x3445f6892506ba 0x38c47a80e701ae)) (q (w 0x2ee42cb435d91ce 0x205413086db09aa 0x1efc3ef87e10e7e 0x39c06b830b0f7a) (w 0x2c4c33d85428617 0xc2c4b38bb30d82 0x1e40e0816f070a 0x38c47a80d1038e))))) (q (q (q (q (w 0x2ecc360430b922a 0x2f8c3f789670cbe 0xb4c18589730fba 0x5bc038896d011e) (w 0x106c0e081c7086e 0x29bc2558385122a 0x72422b81ff080e 0x23d41ae80850102)) (q (w 0x249408c80d101c6 0x17cc08f893f17da 0x317a08cc8e712ba 0x1302169c2eb055e) (w 0xabc1f3430b8906 0x24cc0e783e886bb 0x101e630830b029e 0x10de1f38b7507d1))) (q (q (w 0x2f1c1558c071029 0x207c3a38bdd05ce 0x10dc232881b105e 0xaac173445790f6) (w 0x29945f3459784ba 0x24542cb873f9582 0x114423284c3075a 0x2f445ca8457086e)) (q (w 0x5dc20244578be6 0x20bc3df8b89108a 0x167c4e783e304d6 0x5540a882ed05a6) (w 0x401d8c19186e 0xf345e88b9508ae 0xc2c49985f318ea 0x2d1c51c42d3928e)))) (q (q (q (w 0x19fc4b244578986 0x11445058ab7132e 0xcac205445788ae 0x8241cb8177080a) (w 0x55442288650e8e 0x484417882d103e 0xf9c1f4836105c6 0xb4c1c284c308a2)) (q (w 0x115c4b38bd1172a 0x251c63a830b1266 0x226445942d38be6 0x1a7c61286770aea) (w 0x82454e85870d46 0x31645e88bb10c7a 0x205401d8a708657 0x2dc456048658b2e))) (q (q (w 0x25440238a6516ee 0x21dc4b28b5b0c06 0x22cc3a38c010cea 0x24cc5b48833103e) (w 0x316419589670772 0x111c22288f5122a 0x251c2f982d30836 0x313440a42d392e6)) (q (w 0x1194261881b070a 0x25c2195c43708a2 0xacc3ff88998f06 0x28e44b282eb0d16) (w 0x54c2618129070a 0x24402082131416 0x24cc22b89670656 0x39c47a84470616)))))) (q (q (q (q (q (w 0x31d416980e301ae 0xb4e4b989470be6 0x245420d83ad098d 0x239c4928a5f101a) (w 0x24cc22884368657 0x101c18584c301ce 0x2040e487b71472 0x25cc1958c7505a6)) (q (w 0xb4e4a388e70be6 0xc2e2638bd30981 0x5540bb820917fd 0x20cc01d88451166) (w 0x4846028ac1105e 0x1f743f78bef1446 0x11a41f382af0556 0x15f428e89508657))) (q (q (w 0x27c36088111832 0x5544b38c0b013a 0xabc1958041172a 0xf9c090865f0556) (w 0x11a451189790fde 0x17cc62f832b8fba 0x23343bc44078f8a 0x10140418c210e8a)) (q (w 0x2de420589790fda 0xc2c0b7893308d2 0x39c47a84470382 0x251c06880e301ae) (w 0x101a22bc3cd0fba 0x1f142f984570cba 0x1d9c4d48afa880f 0xeb447a896d0986)))) (q (q (q (w 0x109412d82711266 0x197419589150836 0x3a452f880d07aa 0xb4c3e28407124a) (w 0x17cc49f8119128e 0x46608f88e712ba 0x259c2be8a750b79 0x25942c387c916ca)) (q (w 0x25cc56c84f509fe 0x5242e042d38be6 0x25942c387c90962 0xb4c56c84f509fe) (w 0x107c1c68c3312e6 0x2fb449242d38be6 0xb4e1698915133e 0x25ca195c127029d))) (q (q (w 0x259427f8ad90cba 0x2a9a195c1ff0656 0x24944cf8915083e 0xb4c0ff832b01d2) (w 0x120c49942d38be6 0x170432f81290ffe 0x25942c387c90b7a 0x1e0c56c84f509fe)) (q (w 0x29644b2432b8be6 0x11a41f38ab70552 0x26dc57d84c2880f 0x245420d825b075a) (w 0x249452f880d07aa 0x1f1420389330772 0x2492203c32b12e6 0x1f1420380e908ae))))) (q (q (q (q (w 0xb4c4a3832b12e6 0x1c644b6895112e2 0x464387871f0e46 0x2574473893f023e) (w 0x47e5178c428233 0x2682169c119120d 0x1c9c371432b81a2 0x115e3658c4a880f)) (q (w 0x19760ec81d30815 0x146a3dbc14b05d1 0x17ec4a448a3808e 0xe4c10884b092d3) (w 0x1dd63ba87ec9343 0xe5a4d4c53b117d 0x11a4205439790d2 0x26de23487ec90d3))) (q (q (w 0x282e417825f1021 0x29be26b8273150d 0x1cac538c2d10e0d 0xe2c23084a894eb) (w 0x2c5e1f182ea9627 0x2d0644586cb1029 0x1be25a3c77f0ff1 0x73453e4b5b8f82)) (q (w 0x4946314b6594ca 0x2dde36486d696d3 0xba25bdc3651111 0xd941734b898502) (w 0x162c3e14b9986da 0x217c46187789737 0x7340ed869e9763 0x2ee63c087b09767)))) (q (q (q (w 0x167a5e5c6c91321 0x119440d4bd38b16 0x11a45d74bdd88ce 0x2f9e3a087c2975f) (w 0x276a550c5dd1541 0xa8400745dd8bba 0x1b5c3e0859a93b7 0x2fb61bf82d497d7)) (q (w 0x2fbe1d68445098d 0x9ac5fac38f1581 0x29445b883eb05d6 0x11c38d87d50566) (w 0x16f45e187ea97ff 0x199c3f54bc38f9e 0x1f443f74c058f9e 0xacc1754c0788be))) (q (q (w 0x222c337881a9813 0x303e1e2800e9817 0x15b43d74c158786 0x16342c789889833) (w 0x2f2e3aa8bca9837 0x38460ec42507a5 0xec06f81549843 0x309e06681449847)) (q (w 0x30d62d7803309e1 0x1a7a61ec57d0a65 0x222a621c14f15ce 0x9bc5054c479102) (w 0x312e1e0893e9417 0xfa2626c4c90a55 0x1f7449f4c5788be 0xed61da8a3e98c3))))))))) (q (q (q (q (q (q (q (q (w 0xf5251fc2570645 0xddc51f4c6384f6 0x204443f84f8947f 0x161c2c586f918cb) (w 0x21040984c678f76 0xfac1f3881703b2 0x31b610184aa98d3 0x13b40074c6f88ba)) (q (w 0x31c62d883bf077a 0x31ce145829f001d 0x1a8263ac55f0dd5 0x3a455f4c778fd2) (w 0x31fe1d884c698fb 0x1a6a640c215095d 0x13dc37a4c838cce 0x321e01a84ee990b))) (q (q (w 0x2eae31a863b1755 0x2ef2644c4f50b85 0x38453f4bbd84e2 0x32362718a3a9917) (w 0x5a2647c7db0fd5 0x324608585b10052 0xbd2649c7c10de9 0x172a64ac039070a)) (q (w 0xe46264c97823a 0x1f6c4e34c4d8db6 0x326e2c385bc9933 0x1aa64cc7d91931) (w 0x1b8264ec82d1052 0x157c2794c87990e 0x328621584aa993f 0x17240f880c70281)))) (q (q (q (w 0x3442d84ca38b9e 0x329e08685b0994b 0x11d6333866908e9 0x31c2654c0d10b5d) (w 0x2e40974cab821a 0xd443a68324995b 0xc417d4caf86b6 0x118c4e34cb1804a)) (q (w 0x9c436e4cb388c2 0x32de06a83d2996b 0xf6265cc82f1022 0x7dc0b14cbb81c2) (w 0x32fe0f88144997b 0xe4c660c2170961 0x116c10b89c69987 0x331625484b118de))) (q (q (w 0x331e22881f70979 0x12a41f382df07a1 0x332e22f8b6a9993 0x54a666c0d31029) (w 0x39c4084b17962e 0x33460a88ccf81ae 0x173a669c7d516a5 0x1be466ac11d09ea)) (q (w 0x155c2774cd787d6 0x1b8437187b5053e 0x50266cc3ad0ece 0xaac4c74cdb83e2) (w 0x22bc33a4cdd855e 0x338627b85c299bf 0x1eb2671c24707a1 0x38c5ab4ce58752))))) (q (q (q (q (w 0x6060c0863099cf 0x1a82674cb5b0b79 0x1fe2675c09b012e 0x2b62676c67f1006) (w 0xa4c3714cef8e4a 0x2fb45ac4cf18ece 0x8840474a5994b2 0x29b61d48a6c99e7)) (q (w 0x1c1a67ac4f51935 0xecc17b4cf78efa 0x33ee3be8b5899f3 0x267a679c23119e5) (w 0x9dc1ca4cfd8e4a 0x33fe1338814872b 0xf4a1cac2710729 0x9ec4088d0181b2))) (q (q (w 0xd8437b4d0384ce 0x216440d4d0586ca 0x2840ee881a9a0f 0x34261b186a30d3e) (w 0x342e0b681e302d1 0xbe2686c13902d5 0x2b5a687c7370552 0x21e426c4d118856)) (q (w 0x17bc5434d1395c2 0x18042d84d15899e 0x65c0ce86a29a2f 0x4f430085ce9a33) (w 0x347609c83f69a37 0xec41cf8afb011e 0x2d063648b409a3f 0x1f0a690c2a905e9)))) (q (q (q (w 0x222c4188d238fb2 0x18dc331869e9a4b 0x34a621789a49a4f 0x34ae2cf87c10dad) (w 0x34b613880d507a9 0x2d5a697c7611691 0x109c2024d3181de 0x1efc24b86309a67)) (q (w 0x11c2fb8154892f 0x34de143800e9a6b 0x10ac4a34d398532 0x3bc07088de9a77) (w 0xbdc05582fa9a7b 0x2400682a68157 0x24042eb88fe854f 0xa4279490191fa))) (q (q (w 0x59c012816a9a7f 0x350e031816a9a83 0x34d26a2c77d0e19 0xd7c4c74d35842a) (w 0x85c25184030492 0x352602e82fe9a8f 0xf7a6a5c05f05fd 0x1e1c3fd4d4d8896)) (q (w 0x4040074d4f890a 0x15842794d518b5e 0x354e449857489e7 0x1fb26aac29905fd) (w 0x355e3e684610eee 0x24526acc2631029 0x14b26adc9250846 0x17026aec05709ca)))))) (q (q (q (q (q (w 0xa4417f4b5b96b6 0x35861d380511abf 0x358e17b802705f9 0x16c42d7855f09e1) (w 0x194c32585429acb 0x35a603681bc9acf 0xbd26b5c6490c61 0x1efc2de4d6d8052)) (q (w 0x26226b7c6671422 0x14726b8c4cd09a6 0x1b1c5594d738ae6 0x15cc3504ab38e26) (w 0x15cc10b86a29aeb 0x35e618487489aef 0x1c1a5cfc713173d 0x38c5444d7b858a))) (q (q (w 0x35fe01986e69afb 0x1461d8805105fd 0x3606045806113c5 0xe7c6c0802705ed) (w 0x174a1cfc9e3058e 0x1ca43854d8187e6 0x361607f800e9b07 0x1cd43704d878222)) (q (w 0x1cd441c4d8989c2 0x362e1488b4e9073 0x35225a7c3b1169d 0xb2c6c14d8d8762) (w 0x324e64985c09b07 0x363e36387130db1 0x3646269827b0db5 0x22402c814502d5)))) (q (q (q (w 0x334e1598cd29b27 0x31026cac45312f1 0x16c22f1c1290bc6 0x1c4c5d44c4189c2) (w 0x7dc0b34ba98d8e 0x207c5d34d97823a 0x366e31586909b33 0x206a61ec60f1879)) (q (w 0x12a42588455042e 0xde41c087509b3b 0x102c18083569b3f 0x6be0b781af1b43) (w 0x33ea5a4c28b1691 0x176c62a4cfb8e56 0x2bb63b28aec98ab 0x35726a7c8051a9d))) (q (q (w 0x1c4c55e4d5d8e6a 0x362e1d38d8a957b 0x29625a4c7631691 0x1da45364a598e4e) (w 0x20e641c8a5c94db 0x22ea464c43d1191 0x1c9467848bb8ed2 0x324e3e98c9294bb)) (q (w 0x35ba600c7e11801 0x1eec24b4cf18f9e 0x1eee2fb8ad0892f 0x312633c7c118cd) (w 0x10c3dd40c581ae 0x35be02c81628f77 0x1d426d1c1870c61 0x369618d87610efa))))) (q (q (q (q (w 0x2f6a6d3c1870389 0x1f4462b4bdb8552 0x1f5415983ea98af 0x2db63908b6c9b53) (w 0x3a6d5cd670b5d 0x86a6d6c2890536 0x1d7c2a1484d909a 0x20526d8c7651b5f)) (q (w 0xd426d9c26f04be 0x1d7c3714db58626 0x1b8c2af8a9a9b6f 0x21c4654a9b8dd2) (w 0x36ee02081529b73 0xdbc3f54dbd8426 0x1d41ad4dbf8fde 0x370e13b83d89b83))) (q (q (w 0x371626785ef1a55 0x22ec1ab4dc78e3a 0x1ecc2ad87ac9b93 0x372e27685b28ab7) (w 0x29ba23cc4790831 0x3a42ce4dcd81ce 0x271629f89c49b9f 0x2b425b5c46916d5)) (q (w 0x6b42d84ad1808a 0x1dac2a141ad8b56 0x374e10a88e69ba3 0x12ba3b1c7631ba1) (w 0xebc6e44dd19ba6 0xa2c3b183589b93 0x25ac55f89229ba7 0x15ae329856a92d7)))) (q (q (q (w 0xd443a9825b0db1 0x2afc4b64dd586ae 0x376632981c69baf 0x32b26edc54d1111) (w 0x28ce07880dd1466 0x1fba6eec0dd1021 0x1ee41f34ddf95ce 0x37861c28a8e8f73)) (q (w 0x20ba6f1c12107d5 0x22941c48de58722 0x1ccc14b8cf89bcf 0x37ae05c83ea9bd3) (w 0x2daa6f6c27105d1 0xc9c3b64def8566 0x2844663869e9be3 0x18042e44cc78cce))) (q (q (w 0x37d62dc86f89be7 0x37026fbc28f07bd 0xacc1f24dc18522 0x37ee10b881e9bf3) (w 0x206a660c3911981 0x26526fec04b104a 0x114c61f49958856 0x37fe08e85c2987f)) (q (w 0x93a700c25705a9 0x65c6014e038d96 0xafe68382be9807 0x341e0ce81970d3d) (w 0x712702ccdd07d5 0x91c4c74e0780ea 0x382e27b85bc9c13 0x383606a80e51039))))))) (q (q (q (q (q (q (w 0x2212707c50d02a1 0x21c42194e11903a 0x385621783d29c27 0x2b4a70bc4c90a59) (w 0x114c2544e1981de 0x12aa70ec41f1c37 0x23d270fc459083a 0x38864ae8d679ace)) (q (w 0x388e34f85490d41 0x36964b88da51229 0x3882712c7671229 0x31f44b64e278a82) (w 0x38ae2ff89749c53 0x38b605680b305f9 0x38be2d580330b5d 0x295a718c02909e1))) (q (q (w 0x34ec47a4a579a72 0xa7c27586ea9c67 0x280c4a3476b8ed6 0x38de3b38a1c9c6b) (w 0x38e635186190ced 0x19da66dccdb0b91 0x94416a4e3b916e 0xaa422883f69c7b)) (q (w 0x390622884aa9c7f 0x2572721c1d902a5 0x25ca722c96d18fa 0x312c4994e478f8a) (w 0x1ba2725c41d1c93 0x2454276829f1c4a 0xf0c1e28aa7001e 0x8543e58e4b1266)))) (q (q (q (w 0x16b2726c967128e 0x1f2c7254e4f89c6 0x39464cd896c9c97 0x241c4a38e4d1c96) (w 0x255427f8cee9c9b 0x1d9c60c851a9ca7 0x2a9c2588911070a 0x13d44a48723008e)) (q (w 0x33bc3c187251ca6 0x391c725880d12b6 0x17e43e487c71c9a 0x241c7268e45042a) (w 0x33b2488c967128e 0x391c4b889650f06 0x24463e487c71222 0x2526402878313d9))) (q (q (w 0x1f1c488893312e2 0x150a488ce470f96 0x252449744e789ce 0x27b62ba869a92b7) (w 0x3066391871f1299 0x2ae2725c42511e9 0x139c3734ab9870a 0x394e3bf88009c9b)) (q (w 0x1cb43c182cb0e0d 0x1f2c49989111c8e 0x3052488c7c712e2 0x305272ac7291496) (w 0x258a6b1c2cb1ac6 0x25c24b1c7c70f92 0x18f434e4e578f8e 0x250420e89369cb3))))) (q (q (q (q (w 0x251c20e8c4a9283 0x24fa72ec9331cb7 0x25247234e5f883a 0x10ac20e88ec9293) (w 0x397e72f89469cc3 0x140439687830e11 0x1c3451887068f07 0x25a62f989689463)) (q (w 0xbd2279c4f30f5d 0x35040b480af0062 0x1ca441c4e6380a6 0x32c405781629073) (w 0x14c16583f71ac6 0x399e02d808e9ccb 0x27f26a3c2031a8d 0x2cc3d649fd8586))) (q (q (w 0x1e363c68a309cd3 0x25f2518c2cb011e 0x8ac047497d876a 0x5b409d8b609cd7) (w 0x4dc0b44b6182ce 0x33963968ce49cdb 0x39be2d880291ac9 0x23a738c56d0a39)) (q (w 0x1ba2739c237044a 0x39de2768e75853e 0x1ed273cc55f0ca9 0xb2c68f4e7b876e) (w 0x28ee2768a3a9cfb 0x305273fc2cb07ed 0x24444734e659cca 0x13c11581649d03)))) (q (q (q (w 0x389454f404f8206 0x3a0e1e889a704b6 0x3a0a742c0ad0f5d 0x396e3e589331cb6) (w 0x396c3e58e5d1ca1 0x396e1e089329ca3 0x23d24a4c9491ca1 0x24ca224c9150892)) (q (w 0x351a4a4c7cb1292 0x96c51b4e518176 0x397602f872f13f2 0x20e616588391829) (w 0x4f43008c91001d 0x3c029897c9923 0x28c402c897c9d07 0x23fc7238e7f0272))) (q (q (w 0x24443e488e11292 0x24e472e878292fb 0x391c4a1897d0912 0x23fc165891111c2) (w 0x391c4ad87c91292 0x14643f980488f07 0x24464a4890691c3 0xf1424883c31d05)) (q (w 0x391c740813d1cfe 0x1f2c49989110f06 0x42c60a44919cae 0x454007478382d2) (w 0x10ac1ec49118202 0x107422c84049287 0x3746a349498fba 0x25f61348a3692b7)))))) (q (q (q (q (q (w 0x28c607b8103001d 0x18a6a3c9c311e9 0x2240f28163004e 0x395e72f89249c8f) (w 0x2a1272ec2030d3d 0x2eaa542c4cf165e 0x2a145ce86c90d96 0x107c4844bab8db6)) (q (w 0x2492484c90b1232 0x9c45d5490b9406 0x9bc4ad4a03899e 0x256e51b8ad30952) (w 0x1014254826f1ca1 0x116470f8a3715a6 0x2eae47e89370fba 0x2ed64b28bb5127d))) (q (q (w 0x206c5df838b095d 0x3b413088149d03 0x18f45448a8501b6 0x3a1e68888f49d07) (w 0x3a263ec8be71809 0x1f6c27d8547188d 0x33c4587869b0fb2 0x326a745c6671422)) (q (w 0x118c6364e8d8cce 0x388c31a88a498db 0x36cc1e84e8f8d3e 0x7ec105881a9d23) (w 0x2efe1c98bbe9d27 0x3a4e74984b10956 0x233432285390ef1 0x8346ba48ab9156)))) (q (q (q (w 0x358e3968d629aeb 0x259274ac0b901e9 0x3a663f88e978cce 0x241c49f8c331229) (w 0x3a74ec44b1d37 0x23d274fc0f90212 0xf7a750c4ab041e 0x199c62a4ea38836)) (q (w 0x3a9e14689da9d4b 0x3aa6214838d0951 0x388c35083931775 0xe442584eab895e) (w 0x305c4208cac9d5b 0x80c10b8c991066 0xe2c27b88889d5f 0x3ac62578e231d56))) (q (q (w 0x1f643ed87771d5e 0x161c3338a110fe2 0x12ac7488bbe9d5f 0x83c2158d011546) (w 0x3ace10f81bc977f 0x4ba698c63d1a61 0xe4c426412f9082 0x86275ac4a90956)) (q (w 0xebc1ad4eb7813e 0x112c6354eb98ece 0x18f447a4c6b8952 0x2594300895c9d77) (w 0x3afe029800e9d7b 0x1f745eb4ec182c6 0x355c3b88b9697af 0x281c1fb4ec38fda))))) (q (q (q (q (w 0x3b1622c893e940f 0x39aa763ce331d41 0x8ac0b14e6b843e 0x39442544ec980b2) (w 0x11643ee84051c3e 0xf4c1e8801b083a 0x13dc4a84e51883a 0x3b3610f808e9d97)) (q (w 0x14c0818ec902c6 0x1fbc71f86f89d9f 0x38fe2de87bf0f82 0x3b4640888570575) (w 0x2132764cec91d99 0x12ac254809d0712 0xa4416382f49d9b 0x3b4e0298ecf0732))) (q (q (w 0x3b56210841d11d5 0x3b5e2c780b90b81 0x241a76cc8c30ef5 0x28dc49f4edb954e) (w 0x241c4b68edd84e2 0x30b63318c2c9dbf 0x256e20e895b0955 0x28c2770c3931035)) (q (w 0x2b4c49f4ee3878e 0xbb40fb8b209dcb 0x3a466808e909643 0x1a82773c5e112c9) (w 0x10b45534ee98142 0x25064a08baa9dd7 0x2f025d5c7311439 0x1cc42944eed8852)))) (q (q (q (w 0x2c4c7494eef89c2 0x3bc62158e911d27 0x2492779c17f1d65 0x10fc48a4bbf977e) (w 0x1f7422c895a887f 0x250448e493d927a 0x256e728893e9283 0x3bd61dc83c1124a)) (q (w 0x3bde2c38b19161d 0x3b8e5df8ee311e9 0x251a77cc10711e9 0x33ac1754ef59dea) (w 0x3bd677a89669df7 0x38fa77ec5810a61 0x14c2774dff9bfe 0x1ccc4d18a6d165a))) (q (q (w 0x28240074e3f8526 0x248468888f29dff 0x34e44fc48f392b2 0x13dc6ff49218e52) (w 0x42c00749f98e2e 0x3a1e743895c9bff 0x2fe2780c0531829 0x3bd44b94bf98406)) (q (w 0x282e5fb8a0a9deb 0x16c24b7cba912dd 0x24ca781cd65006a 0x11644934f0588be) (w 0x117c4bc492788be 0x16fc757892c9e0f 0x284467887bf12f2 0x1bcc3f84eaf8cce)))))))) (q (q (q (q (q (q (q (w 0x117c784c3e71d1a 0x3c2e33388f911fa 0x3c363e187e70ded 0x20ba787c2af1111) (w 0x22942578b990726 0x1b2431d86970fda 0x133c36d8a850f7a 0x243a788c66b0cc6)) (q (w 0x301a789c913099e 0x3c4c78886db0f7a 0x243e60c8913121e 0x244e43788ad0ef1) (w 0x6f401b862d1cf1 0x2a1201bc075038e 0x1a6434a84af05ca 0x39e626785150a32))) (q (q (w 0x2094025801314dd 0x80c10b82af1036 0x1c7c25782e705da 0x3c4e26b86da9e23) (w 0x301c3f887d91705 0x3a762208e9c9e2b 0x3c5e48a841f127d 0x3a2c43f863b1149)) (q (w 0x284427d87d90fb6 0x4ac66e4e8b9d1a 0xaf278cc3e707d2 0x222c3f6836d10b2) (w 0x1ef436486cb0f72 0x2a1436d85510c6a 0x1fb278dc4cf0dba 0x18d43de87b91e1e)))) (q (q (q (w 0x2f2c54286db0c76 0x1de2787c4cf04da 0x2747744f1d855e 0x1c141288bec9dd3) (w 0x135c4c54bed8e16 0x1f641f486db0256 0x1fc43f6866d0f7a 0x3c862a886dc9e3f)) (q (w 0x25c2791c4d5161e 0x3c9677a893312f2 0x166a793ceaf1d15 0x79424c4f298a8e) (w 0x3cae1e4800e8933 0x1b8454f8f2d806a 0xf1c4b68e250e4a 0x33247548e5f1406))) (q (q (w 0x24cc49285d512a2 0x2542797cef51e4a 0x3cbe7978f318e46 0x12bc64c86990fdd) (w 0x146428a82e30ade 0xb8e6bb8bb3106e 0x2592797cf2f12b9 0x175428386ed1d16)) (q (w 0x85c78a4f338c0e 0xf9c4bb8eab055e 0x199c60387d90fb6 0x181c799892d12aa) (w 0x3c943768f2f0a0e 0x3c964a385d51dea 0x276e1de83bf13b5 0x106c6354f2f87be))))) (q (q (q (q (w 0x3c3c4b64c6b9e5e 0x3cbe1df800e9e1f 0x243c799c29b0512 0x31ac60c89791e1e) (w 0x254408283df04b6 0x17544ae89331d3a 0x51c7938964921f 0x243c30385070baa)) (q (w 0x3c1477a8f2512ba 0x1a6a487c9471dea 0x3c6a635c69f1d6e 0x243c4834e9d93a2) (w 0xbc278490f92ce 0x3c3e30089649d6f 0xabc78a82171d61 0x1f643ed83e71e37))) (q (q (w 0x28446788f258fe2 0x117c2ea897912ee 0x3c3e4998f0f0cce 0x251c4878ef5120e) (w 0x2bcc3f6490f92ce 0x1f643ed8eaa95e7 0x25b2755c45f180e 0x25e4741897119fa)) (q (w 0x259430389510e46 0x270c33586671d02 0xe4c4ae8933122a 0x2efc75084af085a) (w 0x23d478285d5041e 0x37ea487c90f1dea 0x243c4834dfb8406 0x16742c58db2921f)))) (q (q (q (w 0x251a741c0ef07aa 0x10b4254490f921e 0x82c2574ea1871a 0x243c4b34f058726) (w 0x16f475887f0921f 0x301c3df87d90fb6 0x243a758c66708be 0x243e4838ef51e1e)) (q (w 0x251a787c2b31565 0xdb478a490f921e 0x243e48789669e2b 0x24ca4d4c9a90eb9) (w 0x19ac7554f359dea 0x3c41c984a519ba 0x9c455f8f1101ba 0x246c4a68cc907ce))) (q (q (w 0x44007491b88be 0xaac05c80f5078e 0x315c1f383c9157e 0x51c48e894112b2) (w 0x40c703494188be 0x3c02a81689c0f 0xf241e380d1023a 0x248c49e896b18ae)) (q (w 0xa7c10f8eb89247 0x3b8c007816700ea 0x397c08e83c70792 0x3aa46648c57122a) (w 0x2494664841b08be 0x280c4b6493d88be 0x306448d89250bd6 0x4742e7491b8bd6)))))) (q (q (q (q (q (w 0x3aae27f83e912d7 0x117c487891b1246 0x24f44a081471e0e 0x246e4838f35121e) (w 0x3c92491c63b1111 0x25dc6788a111d5e 0x24f622f89550cce 0x199c62a8d971d61)) (q (w 0x24f45da89651dc6 0x3bd4487814712ae 0x248a49ec91b1e6a 0xf9c77b87f106da) (w 0x3a2c60387d90fb6 0x23fc48086671e16 0x3bd448d893d11fa 0xfa2480cf3508be))) (q (q (w 0x301a2e8c5d1023a 0x2bac1f4491b98c2 0xeec48d865f127b 0x240479a845f121e) (w 0x25061398f129203 0x2ed610b8391095d 0x1f6479389231ded 0xd743f887ef0fb6)) (q (w 0x3a5c22f897912ca 0x3bd40a3895d12ae 0x23d448389011e6a 0x13542a58bea86bb) (w 0x2efc1ae49018aea 0x1c7c73c89009247 0x20dc67e896d0bd6 0x207c783889b12e2)))) (q (q (q (w 0x24541c5866b0cce 0x3c1425789c30d46 0x83c31e85eb1dd6 0x3cd4491895d08be) (w 0x2844c2490186ba 0x255e1b083e69247 0x1a8c216866b1246 0x17ac25784ab1386)) (q (w 0x23e447e845f0c7a 0x3bd41ae820f1202 0xacc5ae435d928e 0x1a8c04a81a091f3) (w 0x206c2c5820d02f6 0x3bc741859d108e 0x13d464b41a18c7a 0xacc38c86fb1356))) (q (q (w 0x24061558e94841b 0x172a501c5e91405 0x4245ec45cb8276 0x2e3606e8b8c97b3) (w 0x325e2c3858b0261 0x315c66582af05c5 0x117c4a885f50e46 0x16c431984c909c2)) (q (w 0x38cc66442e38b5e 0x117c78382e3020e 0xaac00880f485c7 0x315c665800f0172) (w 0xf5472b83c9078e 0x51c4b6827107a2 0xb8c5df83cd0b26 0x241c2da83cd1266))))) (q (q (q (q (w 0xb8e77a835d121e 0x332c2de8f1b1d31 0x1efc3ec87db025a 0x199c2f08c0707d2) (w 0x24cc22f8f0712ca 0x3bd41718bbf920e 0x33262a589a885c7 0x3a6a6cbcf0712e1)) (q (w 0x365e6cb83bb19fa 0x24f45158eb30d19 0x4342d7864b00ea 0x3aac6b28e9b0896) (w 0x3c1c22f83bb12e2 0x249447a8d97021a 0x150c315893c8897 0x16bc2d889c50abe))) (q (q (w 0x112c0c78925021a 0x243c77a893308be 0xb8e483835d05c6 0x3c1409682af1705) (w 0x207a1aec3e907ce 0x1de444488cd0ae2 0x1a841b686f30897 0xf9c4bb85bd0fe2)) (q (w 0x301c3df87d90fb6 0x15c62f0866708be 0x251c77a82e3177d 0x243e6ef83e885c7) (w 0x177c38d84f719d1 0x9b459084ae8bbf 0x2b9c60349c5871a 0x259a573c7dd1446)))) (q (q (q (w 0x10a44d342e385c6 0x377413183d09643 0xe4441783d301e2 0x10a463684a90712) (w 0x83c21684aa977f 0xe661cc8db4980f 0x3a72674c1591d92 0xe1458f4d978e3a)) (q (w 0x332c25483d10552 0x133c6cb4b1f88be 0x14c14882f89b2f 0x2f4e06e8bd29cf3) (w 0x3cc1b6801d15e5 0x20f4420883b1066 0x20ca079c0b90262 0x325c3f6884106da))) (q (q (w 0x3ce079859d0f7e 0x117c3338f091d15 0x2bce0788c629077 0x85c25780a10d45) (w 0x85c27b8f14992f 0x20ec4bb8e8d0fe2 0x117c2f586670ae2 0x3a2e1b089229d07)) (q (w 0x12bc35183651245 0x39763358e5c9247 0x3ce1f380f307d1 0x3a0e22f8e8307cd) (w 0x83c2578e8b0d45 0x325c72e83e701e6 0x325c0798c0708be 0x117c2f58e831cba))))))) (q (q (q (q (q (q (w 0x3a2e12382bc81e7 0x36d2555c7111555 0x87c257808f070a 0xa4401b4db583ee) (w 0x117c5df89149d2b 0x256c74a88c0977f 0x259274ac8f5177e 0x20ee30885071076)) (q (w 0x1d41488ce91d29 0x256c46080530206 0x25b2674c8f5177e 0xb7422f89511b2e) (w 0xf7c492829704b6 0x365e47a8925020a 0xf7c74ac10511e9 0x3a66492828f1d2f))) (q (q (w 0x20ec2ea86071b2d 0x251c49985d519d2 0x33a606883de9077 0x18f416e814701e5) (w 0x3a6e22f820f1942 0x20ee41d8933128e 0xa1414a8137001d 0x4141ef8e9d82d2)) (q (w 0x365c492805f11ea 0x36d401b4d97977e 0x40c03a8291009e 0x315c460811d00a6) (w 0x3a6422f8ec712b6 0x259201bc9331b2e 0x17ac49980371d06 0x251c41d89331d36)))) (q (q (q (w 0x256a01bc2e31dea 0x24cc7438bbf0886 0x246c34b80f2809f 0x12ac10788f50882) (w 0x106c499892508be 0x251c0a382dd009e 0x257401b82e31dea 0x20bc68183d0806f)) (q (w 0x3ce18d8356809f 0x1fc410b86f31e29 0x332c2b8897719e2 0x263a2b8c66708be) (w 0x85c1b082470036 0x12ac25483d10172 0xf4c6658c5718da 0x30d42d5469788be))) (q (q (w 0x14c09b89bc9077 0x256e086816d02ce 0x25924c7c1e70d19 0x175449985718ae2) (w 0x389c0e24bbf8c02 0x5942e68a2b131e 0x14c03a8c57023a 0x41c1e383c9001e)) (q (w 0x10ac7198e351cbe 0x24cc34b85930836 0xdc77a8bbf05c6 0x3b9c2b84697924a) (w 0x15c677a86971266 0xf7c34bc3bf1301 0x362c3808d60931f 0x4ec64682410a06))))) (q (q (q (q (w 0x17242e6844d001e 0x18ac58583bb077a 0x157c4c781b70cb2 0x18042d885af12b6) (w 0x106c4c74241821a 0x199c1dd891a889b 0x15c4120893312ca 0xde01b82e31dea)) (q (w 0x28b2120c81d1069 0xdc4a342e38e3a 0x14c4c382fe806f 0x2f944264571852a) (w 0x1c06255809d06ca 0x13ea01bc03712cd 0x3a44770483590fe 0xd84704491b8962))) (q (q (w 0x12a425583e7013a 0x2044660882e92b7 0x11466e4a2b84c6 0x42415083de977f) (w 0xfa405c895a986b 0xdc4b9495b8036 0x33066f38cc4806f 0x3302662c1051a99)) (q (w 0x238c46f4cc198de 0x153479048e38bf2 0x1f6c33187ee9a07 0x358639e888a9a9b) (w 0x2b026cbc7d91149 0x12ba6dac24706c2 0x1fb264ac155192a 0x11c5664de79246)))) (q (q (q (w 0x5407482710082 0x38262c387c2959b 0xf9c6e88a2f1b69 0x2cd400a8e5b08be) (w 0x238c10a8a8d02aa 0x239c72f80e912ce 0x20344734015806e 0x564ae8037002a)) (q (w 0x190a546c4d50b45 0x5da321c815114e 0x5526dac5890b16 0xe417c4dd18076) (w 0x16443e14e838552 0x3a1e67581528b23 0x15d402688271135 0x55404d8c250a26))) (q (q (w 0x3a662f685a30d46 0x27b274dc36b0ded 0x226e40f8b971136 0x166a00ac015128d) (w 0x5c74c494f929e 0x2dd24f6c9cf02aa 0x54c174813301ce 0x2dd62f68b9b02aa)) (q (w 0x166c66787c11575 0x2aee2f687190b46 0x1d045cd81771709 0x21246168b971d86) (w 0x8542f6866b1066 0xe345b64b858fda 0x20b43ec87749d5f 0x15d444a8893114a)))))) (q (q (q (q (q (w 0x3ac63908a848aeb 0x1f6c21a88711121 0x2612438c7dd0fb2 0x21c2618c8711862) (w 0x2aea759c7bf1e52 0x14dc2a3844b09f2 0x2dd229bc82f0aea 0x11c3918ba50e82)) (q (w 0x3a04440883f0a6e 0x3acc3f6892306ca 0x325c61684af0956 0x1a7c33386a31cba) (w 0x15d229bc5ed042a 0x273c61281550a26 0x39743518c9701c6 0x8542f68c2d0a6e))) (q (q (w 0x15d661c8ac28a6f 0x21c2491ce5d1bcd 0x2e1255dc5370c76 0x21bc29b84350c76) (w 0x2aec3f7866b1066 0x266464083930716 0x2dd431e853696eb 0xe346404b75920e)) (q (w 0x544738b75120e 0x117c62f4b75806e 0x11c39182ec970b 0x24945c28b74984b) (w 0x33a40aa4b75802a 0x12bc3358c310132 0x18ec20d8abb0fde 0x14dc255828f0c7a)))) (q (q (q (w 0x8542f682dd122a 0xb144b8453791ce 0x2aee1dd893e858b 0x8542558c39883e) (w 0x2dd45c2853711ce 0x14de01b8015124a 0x3ae25bac7670f69 0x39c6e84de7853e)) (q (w 0x3ace1c984369ba3 0x1f8c24e85930a6d 0x3ae601784ee8a6f 0x3b0e24e803711cd) (w 0xef4624cc4911e9 0x168a763c3bf07be 0x1f8c7614ec9803e 0x37447598c5e9d87))) (q (q (w 0x2e1410a85ed1902 0x2b0c4914c819d86 0x1fbc3358c309247 0x248c31e863b10e2) (w 0x17b42578155145e 0x12bc19a8ce9042a 0x85412d84ab0836 0x545c28ec31902)) (q (w 0x14dc3f1849d0b26 0x12742c98015124a 0x12840a740158fc6 0x248e14686e28a6f) (w 0x2f6e5b58bdb0fd9 0x2612618c211105d 0x544b34c8186ca 0x33a621f893e802b))))) (q (q (q (q (w 0x5ee313858b02f5 0x382a759c7e91925 0x33122ecc5870bb2 0x1cdc4e94ec3851e) (w 0x3b861c884ac93a7 0x274a771c0990a35 0x14144a8860f00be 0x82c7704ee78dda)) (q (w 0x13542cd4ee1885a 0x1d4c5004ef58c82 0x86e041821a9def 0x3c260b582c7135d) (w 0x5aa785c05902d9 0xed44d78f118276 0x183c17d82ff06e2 0x5b24d7c73700be))) (q (q (w 0x23a789c22f020a 0x352639b83b51a92 0xed46a482c705ed 0xf40104f158e6e) (w 0x3ad2010c06704f2 0xf658984ab03a2 0xbaa78dc1cd12b5 0x93415e4f21808e)) (q (w 0x3f46244f258806 0x7fc4dd40fd91ea 0x31260e8884c9377 0x295220ac4150379) (w 0x30c2793c38d04da 0xf43f74c3183fe 0x3ca622f8e5a807b 0x1f643ed87bf0ae9)))) (q (q (q (w 0x3c4e02f8f128aeb 0xf7a79ac11d15dd 0xa3c21f83c71d3e 0x183c7894f37922a) (w 0xf4c78d83d09e27 0x328262bcc570956 0x82c2584ca1840e 0x3ce606e83d29e37)) (q (w 0x38022d0c7c10b41 0x158c75b4e0186ee 0x3cee2228df69d6f 0x395a713c5931c4d) (w 0x1a4c4714e57893a 0x3cf624883e891c7 0x38da6b7c2371add 0x1f4c5594e378e4a))) (q (q (w 0x32363068c8c9567 0xfaa2ecc7d30bb1 0x1f5c7874f3f8922 0x3a363e78e8c9e1f) (w 0x35fa47cc71511f1 0x1ca47324d7f8532 0x391e0f78e469ccb 0x822efc7d30bbd)) (q (w 0x6c40d7402189a6 0x280e3908a02835f 0x3c622e8c7d10ba1 0x12444874f198fae) (w 0x246e215891a921f 0x3a32515c4291455 0x1f5447c4e8d8bae 0x221e38e888691f3)))))))))) (q (q (q (q (w 0x3772542c5e91509 0x37c0104ddd81e2 0x37e3ea820c8043 0x28aa106c3cf12b5) (w 0x274624495b84ea 0xfa2515c4ab0952 0x3c945b54c4983a6 0x7341f44f258fba)) (q (w 0x3a426c84d1e83 0x4f44734f438062 0x2ea44a84f4592ca 0x110622088f49e8f) (w 0x253638b87111299 0x3d2602f80531ac9 0x4ba5dfc03f177d 0x139461e412f902e))) (q (q (w 0x3a7a5c73100aa 0xe4c78d4f4d806a 0x42e0858e4e9e37 0x3432166c2cd07ed) (w 0x1cd44f94e4f844e 0x3d4626985189e9f 0x35426c2ce2f1b09 0x3adc2d64f539c5e)) (q (w 0x3d5e6d689149eab 0x377e3ee8ddf1445 0x16ba7acc111038d 0x1f445ed4d859b0a) (w 0x3d6e3b286e097b7 0x3d7641688930aed 0x1056038841516cd 0x53a5b3c7650dd5)))) (q (q (q (w 0x1a827afc0d5017e 0x150a6a9ce231aa6 0xa5c37344dd89ba 0x2b027b0c4e10e6a) (w 0xf9c1f482b9056e 0x3d964d289249ec7 0x237a7b3c05f13f5 0x1f8c24e8037002a)) (q (w 0x116462540378f8a 0x24927b4c45f1266 0x386449f4f6b8772 0x150a70cc3c11ed6) (w 0x194445d83af01e6 0x6f40e3818702fe 0x28c41e4800f00ea 0x24541178443078e))) (q (q (w 0x1fb2079cea911ea 0x12a449f87dd0e02 0x12741e08f6b1cbe 0x1f147b480370d26) (w 0xce45d447019c32 0x1cdc3d94e19957a 0x65c0cd85a29edb 0x2c3a0cdc4a9095e)) (q (w 0x3dbe2678ac90332 0x3d74172854b110d 0x3dbc27e85150a32 0x12ac74981fb1102) (w 0x133c2f78f050e3e 0xe938716 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,222653386473476),(10,1008876143438897217),(16,3726571090403085459461),(27,1008922873286893592),(30,21103969179240050875516140370232836120),(39,30527590793274302839103504),(40,8560158537849054044293),(67,222654191878160),(85,1044928033423917201),(87,12819243169),(98,382836206641291283),(101,117659959255191),(111,67103352950386161659338793),(121,557129540605484562237842858012),(122,25388696716618210033680388),(126,99516675170332),(133,8117540287063193231493),(140,8117522257818525302825),(143,3246919725035198513169),(151,16321753078515690612342788),(166,17248010336),(171,53198971810228306418278551),(174,109961968525449),(189,10404346509174138716187),(192,999920078253449373),(197,1004422574141300882),(205,26599504284294885417549853),(208,16118715083659572337251583732801060893),(214,972894630655008923),(215,4787195889158277701776605744447547),(262,292173496603562474859313479701),(268,19344510362924130330935312),(269,87046200998802779254521880),(270,29016581061176261829951504),(288,27204004159657835187290116),(297,584378427639960483573290868876),(319,30224768984008544149979140),(339,1026919682362613907),(351,30829600855720030204313616),(354,92919941062758),(358,855784546259722390),(361,8117522257819062239384),(369,499958389288804420),(389,1153027620096893088),(405,887291046114533458),(421,32643210941568358499459089),(430,19608364547767633607675240496390021149),(442,131403519107230),(458,91882088771732427979923472),(459,14905257468874591666192),(460,56826413392396192471875724),(463,70125077104573321095487640),(471,11879686302),(474,11879653534),(515,1062976521022021796),(522,31739131955413126791725489957255676049),(539,35665599322617221809831940),(543,103916399665196),(544,103916399665180),(548,106115556016156),(549,274854729019146898384798203934),(550,99517144924221),(555,486445941138989091),(570,240189082819596848264777154576),(572,7121289991997915218074),(584,974901),(586,1144019871287689398),(587,8117553765421515694142),(588,9371810785588483047585),(622,1053962173867958469),(627,1053968221517553861),(633,589329584810048834439105347716),(663,8560248627436069265541),(667,26598766392011737392136212),(669,222658218901580),(685,1153052362061488304),(693,71334482607099957166186636),(696,574458888357442630302051057724),(698,38387933104200557290291220),(712,982961267783963188102464962578),(715,3837170491702391414819),(720,445906946349367316),(741,8191327264457341788313),(744,571995401502796123194444464183),(748,463922444504834121),(750,391859901389021204),(751,31133418946813199529615398),(753,3579060193705750372372),(801,237712598388855278441920086020),(811,123160135106716),(813,995415378645057565),(814,549471592951046167),(816,4353868500592994476102),(843,12148088997),(872,807172572763133262769930436646),(882,8707903660212067082409),(896,7822243715809351835672),(927,1115157053443850429061733371390255158077292548),(931,15053097155285377048596),(941,4021867644610805334060),(945,130307497607341),(949,1044961021390069893),(954,4686022498755132506159),(961,7969952807178739040392),(966,9408879926765283516582),(987,31433584114150981452881941),(988,54429986775078),(989,3837359656632313913361),(1016,69826371108926),(1017,3837319124235667931153),(1030,46733271146521),(1031,213862125879372),(1032,216056316706820),(1033,27202085455049552476389380),(1034,218255339962372),(1035,220454363217924),(1036,220459195646028),(1037,217706389553168),(1038,224852409729028),(1039,224853215133712),(1042,3252489),(1043,3350793),(1045,3219725),(1046,213858098855952),(1047,215507366297616),(1048,14757800630218742456338),(1049,220455168622608),(1050,215511124738119),(1051,3763523139640452431888),(1052,127008962437289),(1053,8412706208291128705224),(1055,3252503),(1057,3350807),(1058,3219739),(1061,3350811),(1062,2393562036458819456097143222370320),(1065,3219749),(1068,3252519),(1070,3186987),(1071,3219755),(1074,982955825293259964260374749202),(1076,4686022466316049661978),(1077,174275680256016),(1080,38387933014113719121444892),(1082,38083524784860919274651664),(1083,423386199433338905),(1085,3837377657284981891077),(1086,3252549),(1088,3252551),(1089,3285319),(1091,486444290798067748),(1092,4095654622005155168302),(1093,217710416576588),(1094,191871893323852),(1095,3187039),(1096,224307486343244),(1100,17114718310),(1101,21103644608691702721597055422102224912),(1102,3187055),(1103,3219805),(1104,3219821),(1105,31435318297265438485454873),(1106,216061149134924),(1109,1010192623511919282263966466076),(1110,3285359),(1114,1148524020402225309),(1117,15906586797),(1120,1532036),(1123,527417468764034219185229938824),(1124,7121285481251126616208),(1127,549504032503906339),(1128,172883715516359266454637735784897296089092),(1129,549504032906715218),(1136,5354813653491273922465216791248900),(1137,116558433886297),(1145,8412670159699074383937),(1148,495452590638030889),(1152,1703858592503990330643491647037444),(1154,126457260343401),(1156,837768498280669245),(1157,98967589756989),(1158,97318120980524),(1159,65289926931165897587875893),(1160,117110136389781),(1161,1427702111886164014),(1165,19647000130797662296588317),(1168,8523427186985137225864),(1169,1062977070777671843),(1171,837769594772398143),(1175,14362787959),(1182,8191327264451972284471),(1184,3837377684775725506565),(1185,292763115253374996),(1188,571992890763812890),(1190,125357748199527),(1191,4706053881015717925476176705003602),(1195,531458844581568559),(1197,240180014621494573192085487634),(1199,126456052408487),(1201,15436791927),(1204,116561655046169),(1205,118761685827607),(1207,76775201828336747751743524),(1210,1031445275444158665),(1211,47833118335007),(1212,56629010030633),(1213,3726656682439264059465),(1214,292766414929240105),(1215,815244452360896658),(1216,99517145063570),(1217,123706736386205),(1218,1807988108998335512592),(1219,97311141642300),(1220,3911115109376611991556),(1221,262473817026242664836754456580),(1222,864796144299327633),(1223,103366241099924),(1224,3984965149814423920681),(1225,486445391383207977),(1226,436884902144024605),(1227,9445746397716004733073),(1228,436884902144081945),(1229,55529364168745),(1230,1044928033423827089),(1231,127558718234797),(1232,292766963879583761),(1233,125905692598408),(1234,55529364168749),(1235,32988905971753),(1236,490950639540076588),(1237,56628540129302),(1238,8818575088861592231974),(1239,8302003217601444216985),(1240,990910679572750483),(1241,117661167190105),(1242,8634089657920746111004),(1243,4686022498755333808183),(1244,35667370430758769427669033),(1245,1783461189653897241),(1246,12147900548),(1247,1482884),(1248,1071983720276500646),(1249,3579091737048842248221),(1250,35892259466288833152295144938457636905),(1251,3911115109377417396240),(1252,4686022498754260066359),(1253,9445804950007913652393),(1254,9445804952208547520681),(1255,436895897662758932),(1256,56631627382820),(1257,8302007721203017785480),(1258,69218419556783805007446152),(1259,7121258459103539544200),(1260,27204003916433218269806615),(1261,15369412773),(1262,47834460618772),(1263,102258675392541),(1264,106114751733918),(1265,8560158545546373832840),(1266,140203706007647),(1267,869295345141883030),(1268,106115691405456),(1269,4161200166),(1270,1967621539120944699269416508137492),(1271,8560050448707338371116),(1272,70124191579785292424700040),(1273,1044961021927170212),(1274,8560158544446727987336),(1275,1040450275608436886),(1276,453124442127117468929402527817),(1277,1044934630963486856),(1278,8560320675132556468360),(1279,105014837387408),(1280,59380540940324),(1281,3726679198787327926313),(1282,1044931332160143496),(1283,7010586999660775391376),(1284,1044931881915932808),(1285,1318505194875684202045080468602896),(1286,6044306632224107511002792215199756),(1287,797232253143072912),(1288,572024229395619902),(1289,68009493651589786521206920),(1290,1153061707440644286),(1291,140200551866512),(1292,62870636635070970534658181),(1293,1040453574143320214),(1294,1062977070777934025),(1295,8560149534498828394632),(1296,1044941227764777096),(1297,69822948237334),(1298,9445881511201578803369),(1299,571991241563529258),(1300,4353854988144777797654),(1301,237713201929364845971105873944),(1302,499958389490360388),(1303,35738288791561),(1304,89070979195029),(1305,210466129132587454921537937429),(1306,7416383839136856023180),(1307,35738087759908),(1308,12953460894),(1309,1031443076219084933),(1310,129208187396292),(1311,128654404575399),(1312,1062976521021759651),(1313,11073454133),(1314,88515048620092),(1315,824254399589310608),(1316,129208187412678),(1317,1044961021926908037),(1318,1040457422299799716),(1319,9445602264932320223377),(1320,3800358072196287201288),(1321,3837386668332997222436),(1322,3800484172986323378212),(1323,8523427183136846692498),(1324,69823915659915026832359586),(1325,8560320691077555454089),(1326,127008962355369),(1327,32439150157865),(1328,554002134774620196),(1329,1044961021121560709),(1330,328785314464317460),(1331,119859250946199),(1332,128655344099495),(1333,531457195314110505),(1334,7564011842069960360093),(1335,31435797948646747076198405),(1336,1071984270166646947),(1337,9445795929614049476777),(1338,1071983718397567139),(1339,3247009808025748152345),(1340,1062976521021759652),(1341,3246955742287815188500),(1342,3136275277845557878804),(1343,3578997135614385790996),(1344,3726656682439263985684),(1345,8227684756621756071968),(1346,31435797989182994966454308),(1347,31435797948646748888268820),(1348,3726679198787327729684),(1349,3726679198787327926301),(1350,3726656682439264018452),(1351,752158315597078564),(1352,972895730301067417),(1353,486445941273698372),(1354,414379550068875332),(1355,292768064666312729),(1356,292768064599203865),(1357,8707894648615839498372),(1358,3579051196402905620505),(1359,129757876101284),(1360,414379000178352148),(1361,436884902009765917),(1362,1004422576154566802),(1363,292766964148150304),(1364,9999712309),(1365,531485236082286662),(1366,1153051260939010159),(1367,3579082729849251667993),(1368,106114751766686),(1369,463926292795432998),(1370,47832917008406),(1371,47832917008409),(1372,797228950245154824),(1373,1482810),(1374,486445391383535689),(1375,55528894308372),(1376,16624427273292065200537604),(1377,553993337607725076),(1378,3800475185030400983044),(1379,3726638666391285735444),(1380,454911396825079828),(1381,382835107532316680),(1382,1785062510947989906970636508667913),(1383,292766965087789088),(1384,31435650374687562276347921),(1385,35738087759892),(1386,32988905840665),(1387,46733271146525),(1388,140203303690438),(1389,3246874668697624141832),(1390,8560194570494699421849),(1391,4353877509441516658758),(1392,213857293451268),(1393,56826413396899792099238028),(1394,131403183644834),(1395,7969961783585761878071),(1396,1153027620230996128),(1397,122060287959063),(1398,15369609417),(1399,4353827965997123420182),(1400,103915995889692),(1401,55531041890309),(1402,62870636635070971071570060),(1403,7969961814378463568008),(1404,140200551833744),(1405,106115691372688),(1406,8560284664479895593158),(1407,995415928669397190),(1408,1076430138118160446),(1409,1076465322825826422),(1410,131407546130650),(1411,9445777922363506688176),(1412,1044961018638311557),(1413,999917878961709203),(1414,3837377677628765667349),(1415,50583374045252),(1416,8560262142083443769353),(1417,571992890830872617),(1418,9445602264933595480097),(1419,2109588495269298967992738181750792),(1420,292183169190877664491053064261),(1421,109961364119641),(1422,9445602263833278414911),(1423,574455260362381546575653953589),(1424,35737685041193),(1425,7969714099905477402633),(1426,65288156192370657376256055),(1427,91817140273207),(1428,1044961020786090153),(1429,7121298999746791547040),(1430,1044961020786090148),(1431,257522056942901639629253148693),(1432,38387305910397901178519568),(1433,65287897906425677258145847),(1434,46732801245209),(1435,1153052361323290800),(1436,7969898756287098986644),(1437,8191327264457341984921),(1438,8154384221869138354346),(1439,36724304899068945175001638352756875409),(1440,3726688208735562776580),(1441,8302034753246343725209),(1442,887259710033141842),(1443,140754603040990),(1444,8671001142324062691491),(1445,3837386668332527419400),(1446,30528623955072464741277704),(1447,7121204412059384684677),(1448,7896044164967907401751),(1449,531472588476825625),(1450,25993159635432724009992196),(1451,50583374045204),(1452,1071984270166909129),(1453,292185285143085369019565654038),(1454,4353927054535982620710),(1455,1148524020133920928),(1456,65289927142860925175013524),(1457,97318390276254),(1458,3136275277845490769940),(1459,1044961021390258340),(1460,531457195313979417),(1461,69822948237350),(1462,3726571092053426774024),(1463,8560320691077555454084),(1464,3837170490052855488520),(1465,3394597273063909392389),(1466,9445777926760881848493),(1467,486447590608248900),(1468,38385571736285695195611140),(1469,4095654622005155168305),(1470,32038231518424479794610180),(1471,33549388792942766262992900),(1472,549504032638279762),(1473,4095654622002202001424),(1474,99514325671999),(1475,481919249016119338),(1476,48518931464351934650942240337627774980),(1477,10404391516031340994578),(1478,414379549934395411),(1479,3837107435809445978117),(1480,3800295016303744548899),(1481,1784988232429828100859857903714308),(1482,3579064689608527872017),(1483,38387305919409498479771664),(1484,499956736397221924),(1485,549504032302604307),(1486,30528623955072462795079700),(1487,4353895527687310065702),(1488,463926291654434857),(1489,3763460089245669244944),(1490,38387305919409498815537198),(1491,1837526928593756245),(1492,463926292661215268),(1493,129757741752521),(1494,1044961021121699973),(1495,572010484828954679),(1496,1346637318593495086),(1497,436899747295649815),(1498,436884902143959057),(1499,29017208385583305726230532),(1500,9445795944457926213807),(1501,3911115112128210075664),(1502,486445391383273513),(1503,22064925534484117701410825),(1504,270245117720600596),(1505,574473998380521677947751030866),(1506,436896998315237401),(1507,30528513220547232487645204),(1508,4501275802401184653331),(1509,481942341511651369),(1510,71939646596709328875757604),(1511,99510164906043),(1512,436899197540278292),(1513,396363501016621075),(1514,31435797993673398038110247),(1515,572022030170857531),(1516,846776247359053957),(1517,70126220505434772992385079),(1518,1783460091014864912),(1519,973051399502263973480839151634),(1520,302093036734689096261987229717),(1521,572022030372134943),(1522,572024230804463647),(1523,549504033175199826),(1524,25993897523213369436422148),(1525,32644834507276465109377092),(1526,8560329690579020873893),(1527,1153027619627049120),(1528,3505277726508231893012),(1529,292768063391211537),(1530,1115653860228999157785186401443844),(1531,292766965087723561),(1532,436884902009856031),(1533,292766965087592473),(1534,866587045224714681586307809300),(1535,31132533327434734136270873),(1536,3357703784915550838804),(1537,3247009808025278226461),(1538,572024230268117079),(1539,436884902143959069),(1540,3837386668332997222408),(1541,119687567279481713177509904),(1542,162180246945796),(1543,12282249348),(1544,1947346557157528768147616837042192),(1545,3911142140323983622172),(1546,1499268),(1547,396363501956341780),(1548,125357748199465),(1549,3911101602428839280644),(1550,32439150026772),(1551,1416263397509812254510286798310637203380928528),(1552,32439150026777),(1553,3246811622151735681029),(1554,328789163828871193),(1555,117659959279767),(1556,3579082731499056005151),(1557,4353900032386247475235),(1558,4685909893919766388768),(1559,3837251552646923583513),(1560,1765446791144415257),(1561,571992890763747369),(1562,1031427680908812421),(1563,468400752277372933),(1564,99510164889645),(1565,262472306053449106885578031124),(1566,8560302670631463493768),(1567,436884901942714397),(1568,1031443076219478164),(1569,534855080313171294920592531476),(1570,3246919713490326421521),(1571,179777265418316),(1572,531458844581421083),(1573,1499194),(1574,4381515518200931344485162485579785),(1575,1765480877145907216),(1576,100067638698036),(1577,436884902009765913),(1578,51682885672982),(1579,38387748497133936417628213),(1580,3246811620502199762961),(1581,9445746397716005101728),(1582,3837125451857222836232),(1583,1482806),(1584,12483289211),(1585,55528894136325),(1586,3173164278886158188548),(1587,257522661147534504764931063812),(1588,292179843205784462990648688644),(1589,1967626492090138448963675242070040),(1590,572010483352567839),(1591,436884902009823263),(1592,1031443076219314324),(1593,125905692565650),(1594,8707908163813372436644),(1595,38387490386846387553165344),(1596,103366240927781),(1597,4095645585116200509448),(1598,454910295165706265),(1599,9445602263832808652945),(1600,4095397884937202024464),(1601,4685909894469522219088),(1602,35667370430758769427931209),(1603,71335183677954199131848869),(1604,7342335617775384059926),(1605,3578997142212260896793),(1606,117111478493317),(1607,572022031244836955),(1608,7933059319031923941522),(1609,33249297426088779860983830),(1610,3428138268679380571823183807848468),(1611,3579082729848245305361),(1612,4686026979260921790480),(1613,4353854988144777797702),(1614,22971287808256118655918084),(1615,1026942225304035460),(1616,292768064196550681),(1617,7969961822626277163157),(1618,118761551593493),(1619,972894630655205529),(1620,120960776314901),(1621,1031443076219314329),(1622,10256632915856673923093),(1623,465521676315952699018382164108),(1624,1044928033423794309),(1625,38387305887873854989656080),(1626,3984965149812410720297),(1627,32988905807891),(1628,148568824678609120487421378564),(1629,270245117116522521),(1630,689133216292995105),(1631,1004420376862843026),(1632,262472608100382515613655293997),(1633,436884902009708561),(1634,815246651317002393),(1635,3914970572156965780336074509975639),(1636,490950639540117548),(1637,69823350890534),(1638,14646867932857311076356),(1639,1769961385082691605),(1640,118780208786918950998032392),(1641,463918594066292761),(1642,118761684787223),(1643,534855081087988597462688784422),(1644,77379812776027344736886957),(1645,65289927250954462520598674),(1646,16624242828372074685399044),(1647,14462814860124271362078),(1648,35667112131297494144983062),(1649,32988905922595),(1650,9445804952208480247977),(1651,414379000178384921),(1652,103915996004396),(1653,436900846807162889),(1654,140203706294487),(1655,140203236565190),(1656,4685909892270431715390),(1657,106114550341789),(1658,7342335617775384059989),(1659,129208187412646),(1660,1044941227764793508),(1661,129208120172745),(1662,127008962420909),(1663,14647169687227289714692),(1664,32988905840659),(1665,468429892825489444),(1666,4353900032388126613551),(1667,3579091737047231340565),(1668,119687235224578136406892576),(1669,972864940955304072),(1670,7969817686545936883848),(1671,7416383844085396471847),(1672,46733606690845),(1673,25390246441303525124358148),(1674,3837377677628094578708),(1675,968391031027605652),(1676,3579064711051420606485),(1677,968391031162069145),(1678,855784545655709849),(1679,7121267468501817540761),(1680,792726454156722215),(1681,572022031043543122),(1682,66469431937921276612810667208731099154),(1683,4685909893919765954589),(1684,55528894341149),(1685,32644834507274265884655636),(1686,454892702174224403),(1687,8670816488142069334179),(1688,436896998315434013),(1689,4501284809600640720922),(1690,3578997148809330630676),(1691,1031417234474549380),(1692,125905424130194),(1693,105557210341405),(1694,954846687443263509),(1695,1026937276964839561),(1696,972865490711134341),(1697,534850549461091679044652630148),(1698,129208120033446),(1699,5755821051844187824193),(1700,905319193955827870),(1701,8560194570494699405465),(1702,572022030372397118),(1703,17114341551),(1704,8117540287061851127940),(1705,117269383594356077916061712),(1706,8560320671284265549957),(1707,572024229798092847),(1708,14646953510047129419780),(1709,98967589724219),(1710,8449545644995675234437),(1711,8560081978854747472005),(1712,1783486482649661516),(1713,127005875372201),(1714,8412688192242478907524),(1715,128657693253660),(1716,56825417187140972093513861),(1717,1013431976647172250),(1718,7268809891495854506117),(1719,7121204404911619604625),(1720,32040260867454665727688722),(1721,31435650374687562141933576),(1722,3579091737048036646929),(1723,3579082729848782200849),(1724,36876296268389996135145517),(1725,1071984270166532259),(1726,3726679198787327729689),(1727,1044961018973954181),(1728,999917328065290407),(1729,1040457421293019305),(1730,990910679572824221),(1731,117108861280405),(1732,1062975420436652201),(1733,779215655408902277),(1734,8560194579840548241553),(1735,486445391383437348),(1736,3837377684774920298501),(1737,534854781218009700555769921681),(1738,463906499706937385),(1739,1769984480800096332),(1740,32040113307019470459617296),(1741,1144036915731415198),(1742,119687235102965553036656670),(1743,129758144225455),(1744,4787114185115684790099122768535578),(1745,999920078253678749),(1746,129205166456876),(1747,66499000599488434212601996),(1748,56628540153878),(1749,1053961074355970196),(1750,99517413499026),(1751,130307497607372),(1752,15906676954),(1753,1787958191875989522),(1754,10404346509172259651611),(1755,129208187396260),(1756,201763470950416),(1757,3246811622151467221009),(1758,3579064689608527888401),(1759,572024230804963375),(1760,71333560125763489614766213),(1761,454896551270391828),(1762,3984965149813551734804),(1763,486444290798067732),(1764,8043627187986475761804),(1765,1031445275242299525),(1766,31435797948646747076239365),(1767,3394597273064513642521),(1768,3247009785483343634437),(1769,69219046800125506727731340),(1770,465518653890705165458709717090),(1771,125347882672148),(1772,64382863906313925882445964),(1773,33551602663467881345884206),(1774,1769961386357833749),(1775,65289926931163698564653111),(1776,797228950245154852),(1777,531454995149824019),(1778,14462540114705189806110),(1779,8449455557607280443525),(1780,1031430429688012966),(1781,531454995149791251),(1782,3837377660033761067016),(1783,572013781484757033),(1784,1067481769849749549),(1785,999917329072046233),(1786,292185285143130405016711774231),(1787,846776247359185044),(1788,463904850170945558),(1789,1842025578270933025),(1790,21762361988639290457923588),(1791,959355791340642450),(1792,100067035119783),(1793,454886654659035171),(1794,292170473514137580156185870340),(1795,66497856833785376934142085),(1796,549504032302620757),(1797,35667112131297494145056841),(1798,1842001386934575125),(1799,26599061575950111810437140),(1800,179772432990212),(1801,15089724916209562255388),(1802,29140078272532),(1803,8560226109437932273733),(1804,3800484189480675581997),(1805,292766965087789104),(1806,292766415063482413),(1807,571992890763812896),(1808,128657692196892),(1809,436900846807654432),(1810,15906676780),(1811,121510733455388),(1812,1026867447841759257),(1813,1031445275377049801),(1814,1044950023857815697),(1815,120960776315013),(1816,1026932878649893001),(1817,105563585749045),(1818,105564659490869),(1819,1040457422299799725),(1820,7099155351487940967603626408411166),(1821,15053110669932885622814),(1822,819750800968704165),(1823,567040618440688142582923108505),(1824,105007723020320),(1825,3246910701343672049672),(1826,1026937266830123033),(1827,60453338393663073563123860),(1828,475190),(1829,85766001090613),(1830,8634121187518332969124),(1831,8302007711304795758728),(1832,572010483352559669),(1833,140203504943294),(1834,1040457422299652265),(1835,102266661511229),(1836,29319919509904116704083997),(1837,1531958),(1838,4685909894469522038815),(1839,105565599014965),(1840,837755296960454709),(1841,65289041676625739242455173),(1842,8523427186985137283222),(1843,905319193217540233),(1844,9445804952208547651729),(1845,95668317429913),(1846,7969961797884983795848),(1847,8412688192242478907529),(1848,7711207445555250233352),(1849,106114550341785),(1850,1062975419295572101),(1851,1062975420436422789),(1852,70124191570778093304094853),(1853,9445795942808658911377),(1854,8523265057399088947353),(1855,1040435979809530006),(1856,119688341907599528437202960),(1857,8560081976655387877385),(1858,8781713156152967176329),(1859,29319919509874975954878481),(1860,4686004478308638187602),(1861,10847144907794660253733),(1862,572010484829167686),(1863,118780872923781789647544352),(1864,1787962040972025885),(1865,1416236172095849080958996596002865652288528413),(1866,99516071190556),(1867,846776246755074076),(1868,240188176051341563911030865924),(1869,35667370430758769427734575),(1870,534855083412571118814423580808),(1871,99516675203221),(1872,292768063659778077),(1873,99516809379901),(1874,572010484829167638),(1875,125906229436562),(1876,292768064196681769),(1877,69823436044569106088181815),(1878,292766964148076561),(1879,3726571101399275610120),(1880,250093207781369743351019282468),(1881,2576123542325278635753786657202198),(1882,1947272272896231480638395224653848),(1883,125357748953229),(1884,954875284611965069),(1885,85768417288277),(1886,119307279974484),(1887,761197407736316041),(1888,51083093344458027612405906),(1889,815246651652546713),(1890,102263104741439),(1891,103366241058844),(1892,3394597273061493473285),(1893,109958075703367),(1894,237704134875028256363372576792),(1895,6420228132309881241733),(1896,16322195845417702990692356),(1897,55314739582013447204946053),(1898,810733699196231739),(1899,4353827965996116385811),(1900,1765480330611736622),(1901,756640475553046560),(1902,837725060390625321),(1903,1026922980896677941),(1904,292768063659679761),(1905,31435318297265438485520401),(1906,102258943893524),(1907,8301998696408556560456),(1908,436900846807425041),(1909,292758717542432797),(1910,292763115857453076),(1911,8449581680390435315910),(1912,571992890361061405),(1913,56826413320329801267052684),(1914,3726638666391285768221),(1915,130299040931876),(1916,117108257234972),(1917,257520848090868980952139612177),(1918,8560262138234951311496),(1919,8560081976654180712580),(1920,100616656593033),(1921,8412688192242479046804),(1922,292768063391244305),(1923,572013781887410217),(1924,557138306424949844814251344008),(1925,7969754636150751002769),(1926,314472437127551913359810486310),(1927,3800484190580187258921),(1928,7969961801734012739720),(1929,8301940156211544694937),(1930,905324141758152862),(1931,102266124640317),(1932,26296424220603846041403396),(1933,292766963879616529),(1934,110620808149360572291686439),(1935,172883050740097145406961799039123047350306),(1936,3837251556495415623705),(1937,3837377678728411848740),(1938,5963342891073465657916917121663016),(1939,3800484178484351311913),(1940,102812860555327),(1941,12550684804),(1942,108314446045346),(1943,12148031620),(1944,13422633001),(1945,12148121765),(1946,5571448183400665096262),(1947,842272647463247916),(1948,46733271146515),(1949,869294245496037524),(1950,34088551882774),(1951,30240126844950),(1952,531458844581437471),(1953,90720582148242),(1954,100615448084504),(1955,900776557101621284),(1956,68916741670833345115881609),(1957,1031448023216103557),(1958,108312969625746),(1959,1031441426146468004),(1960,31435797948640151952490501),(1961,990910679572979874),(1962,68916889258320926084333709),(1963,99516876472364),(1964,66498779238544706290942085),(1965,127558718431428),(1966,3542139695506580029456),(1967,3246865665347129909267),(1968,1031441426146566313),(1969,35667111987164159966052356),(1970,98962824986669),(1971,8560194573243746951321),(1972,8523358271),(1973,1499188),(1974,9445804936813304217769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480832,get4 s2480832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a4a4a1c0ef1285 0x3a4e25489331e0e 0x18cc5ab80ed1e31 0x1af62e886bd12ca) (w 0x1fbc3f887d90ef1 0x15f446586bd0cbe 0x7ec4a880870c1e 0x2c4c2558e9303ee)) (q (w 0x3c1c4b88f050d26 0xfa235ec7c51266 0x233440f8e9383b6 0x1fb43f78a2d0ef2) (w 0xf9a78cc7c50e3e 0xe2c78c87bd17aa 0x3c142f784cf0336 0x28b25eac7c50e3e))) (q (q (w 0x115c3bc881509ae 0x2bbc3a988cb0256 0xe2c27d87af010e 0x3a042578881070a) (w 0x25942c386711806 0x1fb43f7876f16b2 0x2f544a8872b1e0a 0x3a063e2871f12e2)) (q (w 0xb7c4b2835d1e3d 0x47415584af13ee 0x1f641f483e71806 0x2f544a88e810f7e) (w 0xb7e3e2871f12e2 0xb7c2ed8eab12c9 0x2f544a8860f0afa 0x24cc78389710d7a)))) (q (q (q (w 0x3d0475a42df8f8a 0xd763e28b130956 0x2224427821b095d 0x19b4338881916f6) (w 0x12bc022884c8437 0x9b41c68b9905da 0x3c72338c71f0f8a 0x47443783e5115a)) (q (w 0x181457385cd086a 0x147417087b88d7b 0x3c8c2a885490dae 0x17bc783821b161e) (w 0x133c3f68a2d0fde 0x3b722a4c7c50e3e 0x15244b240f381e6 0xd7432f87e50d7a))) (q (q (w 0x133c51680f31e0e 0x1526349871f0ce2 0x21c436b85510b35 0x15243f787bd0f7e) (w 0x1a4c38f835d0ce2 0x133c2f787c501e6 0x9b42a888708a93 0x1efc36b86db0b36)) (q (w 0x133c2a487ed0f7a 0x1a4c38f835d0bde 0x21322a4c7c501e6 0x2e6417684af145e) (w 0x1c7c3e2826d071a 0x135439d821a8ce3 0x19243288b0f0a86 0x17445a189650c66))))) (q (q (q (q (w 0x8bc4b886930cbe 0x244a10dc60f11ea 0x1f741f38435055e 0x19c410d87ef0fb2) (w 0x3cc783869306ba 0x86e3e2854912a2 0x271421acda50a85 0x2d0c08e86490ca2)) (q (w 0x1f7432f83e9127e 0x183c10d87ed0fe2 0x2494082854912a2 0x3c1c47a822f01e6) (w 0x1f1438f82df1266 0x24ca079c8e7006e 0x28244bf421b8e02 0x1cdc02f89af1616))) (q (q (w 0x38644a88ee70c1e 0x382433942df870a 0xb7c3bc85390d92 0x1a4c3e287ef0cbe) (w 0x13543ab86d685bf 0x1fb22a4c7bd1932 0x22cc465854905be 0xe240fd8833010e)) (q (w 0x315c25484ab124a 0xb7e3e2842d1dc2 0x82c0fd89571309 0x15263e284a90956) (w 0xeec2e8c42b1249 0xb7c2a48421127e 0xa5427942df920e 0xbf417f8c3d0e06)))) (q (q (q (w 0x183c2be805f13a6 0x241c4b88951124a 0x2b5c21684a9070a 0x6644ee44f3885a) (w 0x13fc2648965161e 0x183c02f89d3187a 0x12ac483897112a2 0x241c79b89248a93)) (q (w 0x1524210842b127e 0x1c3c388871d09e6 0x3b0c48a42df85be 0x315c4928f411d9a) (w 0x241c3e284ab11ea 0x27ec47444f38d26 0x152602f87371e26 0xc9c20f8abb1215))) (q (q (w 0x33144608e568ce3 0x1d4c12d835b00ea 0x19ce20d8abd1752 0xf1c08e8a311425) (w 0x17c4928e571e7a 0x3a2a4c8f50a92 0xf1c15483c91cf2 0x1cb47618e571996)) (q (w 0x15244a8867312e2 0x23d433889150752 0xdc16f84f3120e 0x3da438080f311ce) (w 0x3d0476640f38436 0x25b210dc7c50956 0x3d9a079c95d01e6 0xcb46c742df8e6e)))))) (q (q (q (q (q (w 0x137c5b3432d8652 0x152613a83d889e7 0x110c71f467181e2 0x1af622f8e488ce7) (w 0x3c17e81351e11 0x17c72789fd076a 0x1c06399860f1e96 0xbfa3f2c297135d)) (q (w 0x66c4928385052e 0x3da4349821b18ae 0x1ccc02f8c3d0992 0x239c01b87c501e6) (w 0x86e3f289248337 0x315c3f2c3bb1249 0x3da43e283c11266 0x259458f821a909b))) (q (q (w 0x1c04499819b0bb6 0x1ccc473803700be 0x15c45b7419b81e6 0x3b3456b8925052e) (w 0x66c3f784ab03a2 0x1a4c426893f0fba 0x3cc39988e7006e 0x332a0cdcf690f8a)) (q (w 0x1c044ea89330552 0x23d20e8c3a900be 0x1f941e980ef0ce6 0x1fb45f28c808437) (w 0x27410d893f0fba 0x24540e884a90956 0xdc16e8f690336 0x66e3e288e701e6)))) (q (q (q (w 0x12a45c289a71249 0x7460cd8907071a 0xf449987dd1895 0xdc3498f6906ba) (w 0xde0cd89070f8a 0x33f44b88f0718bd 0x24947788036807b 0x241c0e88915007a)) (q (w 0x1b8a01bc0f30336 0x158c75c403d990e 0xea41ad8b2d0337 0x242c39987670526) (w 0x30420e8c41b120e 0x1fbc4b88bf11aae 0x5434984590fba 0x29f210dc7c50be6))) (q (q (w 0x1cc408c893503ee 0x23b4087899f1536 0xf7c0688c450436 0x51c3b38cfd053a) (w 0x3c5c20d85f30b26 0x108455d421b8776 0x3c5a10dc21b053b 0x1ccc483435d933e)) (q (w 0x86e10d83bb06ba 0xd76074825b07a9 0x1cc459684e51e55 0x31ec6084563878e) (w 0x7fc25287ed0fde 0x1c8c0238a7d1e52 0x15d41ae856312a2 0x1a4c49280e9188a))))) (q (q (q (q (w 0x395c3e285f3002a 0x158a1aec21b1216 0xd740e889070526 0x86c72b890b0ba2) (w 0x31f449241d18b26 0xd760e8821b92da 0xf1c1d48dc11e55 0x125c4698c3a8ac7)) (q (w 0x61c79480e90fde 0x15d42b188bb0c92 0x24940748e3312da 0x1a4c24e890b120e) (w 0x106c3e285f3002a 0x174472b835d03a2 0x30421aec3bb03a3 0x1cdc030411f823e))) (q (q (w 0x2c16182f505ee 0x158e02e80b4892f 0x106c07e8f3307bd 0x15c61ae8f1703a2) (w 0xc641ac81b907bd 0x192432888bb0a86 0x6cc1ef43198512 0x260c1d7831106a2)) (q (w 0xa2418c81190446 0x164c0a389070ae2 0x3c5c0e8841b002a 0xf7a0d9c7c506ba) (w 0xdb408f428981fa 0x2fc424b893316d6 0x7040e180d100e2 0xa2469785430c92)))) (q (q (q (w 0x1fb400a8693028e 0x1f742f984590fde 0xa3c53683a9127e 0x106c3e281d10366) (w 0x325208fc35d1e2e 0xf7c06880fd0582 0xa3c08f81f71306 0x74420d80150366)) (q (w 0xd7449f84591e2e 0x74208fc7c50be6 0x36820d9c41b1d8e 0xebc0d781190356) (w 0x6140be89071176 0x5bc0d98dad051e 0x24fc22c87dd023e 0x106c2c981471e2e))) (q (q (w 0x47e47a835d03a2 0x47c2108abb03a1 0x1f142ba8c1e823f 0x6161838a2682fb) (w 0x24920d7cb410db5 0xeec08f81b3901a 0x1012144cec503a3 0x30c406b88451716)) (q (w 0x1fb43f7836502fa 0x54349893f0fba 0x81c254809d03a2 0x17cc14484ab03fe) (w 0x1aa00ac11f0f8a 0x661a483470032 0x326a035c62f0315 0xed42b1411f8f92))))))) (q (q (q (q (q (q (w 0x260c328899682fb 0x1bdc28884f88317 0x28544b241d18dfa 0x18ec54641ff9006) (w 0xb063f2893e8513 0xb0218cc63d0345 0x259a160c925179e 0xd6647a83478ca2)) (q (w 0xd7612e82ad1721 0x2aea24bc5890b39 0x462288c93308a6 0x114c49941198c66) (w 0x15c666e82e68ac7 0x17cc07485371019 0x1bfc3818cb08a6f 0x1ac435c8503038e))) (q (q (w 0x20042e985cd0c06 0x25c2339ca150cfe 0x7444b686fd94ba 0x2b0444282670496) (w 0x197c3b78ceb103e 0x4a424887fd0ff6 0x1e8417f41d1920e 0x259c0e883a906b6)) (q (w 0x259408e80750ce6 0xe412d80110252 0x2b2c5668e33120e 0x106c2508e3507aa) (w 0xf241e3800f07a6 0x117429b893f07c6 0x1274499845308b6 0x17cc16080e908a2)))) (q (q (q (w 0xf0472b83d283a3 0xb0407483cd03a2 0x92e01c8e1683a3 0x74600a81d112e5) (w 0x12ac10a81ff12cd 0x1dfc2a141ff83a2 0x260c4cb86490316 0x14de3288c5a8317)) (q (w 0x285c33f818b0ff1 0x854245896512ce 0x62e47a81d10956 0x259a328c1d11331) (w 0x12ac10a86ff9006 0x62e0ff81d10316 0x14dc4da86310a85 0x19fc3fc88ed0efe))) (q (q (w 0x7ac4c6808e83ff 0x33b40ff8a150702 0x24ec25581f71006 0x74424e89390ca2) (w 0x744255418b8316 0x36d430f859c83ff 0x21143a3840502ee 0xd841088c31103e)) (q (w 0x12ac25481210292 0x7441f483e716d2 0x150a30fc7cb0be6 0x260c0f585371ad6) (w 0x1fe41c0877f0926 0x24ca29bca150cfe 0x2ada0c5c18b0c3e 0xee40c5893303a2))))) (q (q (q (q (w 0x1d9439887aa8317 0x19466678bde8c3f 0x14b2380c1db0ce9 0x1d14127405d80ba) (w 0x6ca381cac50dee 0x794249418b8316 0x62c10381fe8367 0x25b455e89508317)) (q (w 0x124e55b893283ff 0x62c3a3c01512e5 0x260c1d384148317 0x19cc4b243a7811e) (w 0x1d479e8ab7023a 0x38d420d81d11182 0x1f9424e818b1266 0xe9c1e4811a882b))) (q (q (w 0xf54154825b1b16 0x122c1e6814713d6 0x24cc20a8a17091a 0x3a420d81d10b26) (w 0x62c3f2849d1c6a 0x96c64a411b8782 0x24cc4f583d50552 0x8541e080e903a2)) (q (w 0x1f942f9811b12ce 0x7445f984368237 0xe9c13783d4874f 0x241c49980e90922) (w 0x46e1e087e50236 0x2adc4b288030a6d 0x46c24e893303a2 0x5dc3ef840a882b)))) (q (q (q (w 0x205442288a5049a 0x19dc07388b1115e 0x3ba431d863502aa 0x12bc00a8c97145e) (w 0x261200ac21503a2 0xd845b4832705ba 0x102e3e5893f07ce 0x102c4838dd1074d)) (q (w 0xfa42578121002a 0x8545b48ab707ce 0x24cc3e5841512ce 0x63c2f981d1127e) (w 0x560c5811b1e2e 0x18ec31a8599035d 0x395c1dc801483a3 0x1f9200ac11b0316))) (q (q (w 0x540c5849d1c66 0x24fc21088f48237 0x560c580150236 0x60208dc77f0ea1) (w 0x543a341818d12 0x62e13d8cfe802b 0x9fa1d3c2771b1d 0x139c7ad440b848e)) (q (w 0x47432f85c2882b 0x2ac50782f68a6f 0xa4c2708b2c8157 0x192c6d346738e6e) (w 0x200e32f8ee88e8f 0x2572422c7650f69 0x844756484d802a 0x21c66dc877a909f)))))) (q (q (q (q (q (w 0xd22456c54d0dad 0x73c72143498aa6 0x23a613882ec8aa7 0x1f2427b87170df1) (w 0x244e3988efc91db 0x86249ac1db1e79 0x18040d649398942 0xa5c39982fe835b)) (q (w 0x78e0f181429277 0x251a4bfcea71499 0x9b461249839e2e 0x1e36164878c932f) (w 0x37407881d11509 0x133c2f4871d150e 0xac0a28d6e8bd3 0x1ccc5ba499f8012))) (q (q (w 0x16f40968ba2935f 0x15043b649b58b7e 0x3acc2e1476d8a7a 0x100c1b487ec938b) (w 0x38c2f1436988d6 0x83c21684b093a7 0x9dc21183d093fb 0x10140eb87ee941f)) (q (w 0x199c2e141d788da 0x284e2c087b288db 0x2dca50ac71b1e41 0x35c0e84a2f81ce) (w 0x1c846e68eb1173a 0x29765b48e048e43 0x13ec0208cd110fd 0xacc15781dd1746)))) (q (q (q (w 0x21dc1f58ab70556 0x29b609485870b82 0x27be12d827713dd 0x178a2e2c5c50a01) (w 0x84c0a945e381c2 0x1f744db4a8d8086 0x2a6e2348dde936f 0x32e2573c85b0579)) (q (w 0x3a2a1e7c01b079e 0xaa44f54b0f85c2 0x2cb67258924963f 0x1fb405c824716fd) (w 0x11a45118b6b144e 0x2df25a1c3690036 0x1fb43a282490176 0xda400d8a27080a))) (q (q (w 0xf9c0ec813096cf 0x1d4460413187d6 0x2dd60c381c516e7 0x350a5bdc237098d) (w 0x8dc4f44b7d9a82 0x146a5bfc4c7097e 0x20bc2b78811007e 0x173a5c5cad1138e)) (q (w 0x1f743e14b9d826e 0x2a925eac491179f 0x4f43c14aa58c5e 0xbea3c1c05f0c02) (w 0x2e2a5efc05f0e5e 0x1ee41f5836f0256 0x1bec33486cf0d9a 0x13dc2ef88ed0cc2))))) (q (q (q (q (w 0x2e2e39187c90566 0x2fc6395877d0f59 0x10435180a105d9 0x39c5434c038426) (w 0xcf41a08c2481cf 0x1d8e3b186e89823 0xc3260fc0751eb1 0x3a5d8c2ab1762)) (q (w 0x12044f04c3b9d9e 0x2aba61ec4c70982 0x7f434f4aaf8c7a 0x311608a83de83fb) (w 0x1b2c1558307049d 0x19dc2378774860f 0x21e4447882d101e 0x49400b854709b6))) (q (q (w 0x1a7c55785130136 0x53c4e78bd11586 0x17cc3e580e302aa 0xd8441b40178c7a) (w 0x4940fc814e89b7 0x1dd61028dba83f3 0x272241bc1730189 0x9c05a48798fba)) (q (w 0x27266618a0a911f 0x15224bdc58712f5 0x12442c8454981ca 0x282e30085ae8b23) (w 0x39ca62bc0531aa9 0x2d7e1d98b5f1a9e 0x131c62dc3b713d1 0xeac4f44c7b8982)))) (q (q (q (w 0x2bda640c4c70982 0x18f40fe4af78c0e 0x321e0c5888a83fb 0x279a64ac0f107a5) (w 0x2d9a0acce7302b2 0x1f745a14b678fba 0x10641e4806a9687 0x1fec3fe83c715ca)) (q (w 0x325e2158ad480d7 0x1ff201bc015006d 0x3946314cc5900a 0x280400f86d698c7) (w 0x333e1098e869997 0x309452884db05d1 0x11c5a544db808e 0xb9c04c82e89697))) (q (q (w 0x33b62288ab699a3 0x1ed267fc1cd0955 0x1eaa697c3b30e66 0x114425f4d438ebe) (w 0x1c9639289709aab 0x1e3a281c6ed0a05 0x1bb4282478f8dda 0x1c1638289708a0b)) (q (w 0x25c2385c70b12e1 0x1c244b847078e0e 0x1c3638689708e13 0xb5a16dc6ed05b5) (w 0x1bb416c42d78dda 0x257e376895e85b3 0x25c2395c72b12e1 0x1bb439c47278e4e)))))))) (q (q (q (q (q (q (q (w 0x1cbe39789708e73 0x25c2394c72912e1 0xb2c4b8472d8e5a 0x1df63be89708597) (w 0x25c23c4c78912e1 0x13fc4b847858f0a 0xb46168897089ff 0x25c2164c2c912e1)) (q (w 0x27dc4b842cf859e 0x2936526897093ef 0x25c2520ca4112e1 0x1bb448246e58dca) (w 0x2f365e68970920b 0x25c2538ca7112e1 0x101c4b84a7594ea 0x2f0e5e18970880f))) (q (q (w 0x25c2677ccef12e1 0x33dc4b84a9f953e 0x33ee67d897099ef 0x25c252cca5912e1) (w 0x2d644b84ad995b2 0x33f667e897096b3 0x25c26a2cd4512e1 0x38dc4b84a1b9436)) (q (w 0x295e52b89709aaf 0x25c26b5ce6512e1 0x39fc4b84d6f9caa 0x339667289709b17) (w 0x25c241cc83912e1 0x1bb44b149c19382 0x258e73e89708ddb 0x25c25f6cbed12e1)))) (q (q (q (w 0x360c4b849219242 0x35ee6bd89709b07 0x25c2524ca4912e1 0x25fc4b84bdb97b6) (w 0x358e6b1897092ff 0x25c25efcbdf12e1 0x1e344b84a7994f2 0x25c65f889708f1b)) (q (w 0x2fc63c384850ffd 0x173a6c7c65f0fe9 0xb2c3854cdb99b6 0x160402e4da18e5a) (w 0x17fc2e4405d8e6e 0x19ac5f2869e9b4f 0x15ae274856a9b5b 0xf3c22a83890951))) (q (q (w 0xf4413183d317f6 0xf3e211884f0846 0x30aa427c42f1781 0x4f46a04bc189f2) (w 0x9b44434c2b982a 0x36e61b882d49b6b 0xbaa6ddc2771401 0x2bd26e0c2e9066a)) (q (w 0x8945584dd18762 0x37f270bcc8116fe 0x29546f683630132 0x12441f5897903b2) (w 0x4345054dfd8566 0x2f4c0788b409c33 0x38de0948a229c67 0x8321ebc42507ad))))) (q (q (q (q (w 0x10bc6e1420d99fe 0x12fc23f8e7299ff 0x10941e84dc38616 0x1e0c2818d1a9c7f) (w 0xaf40908c0c8f07 0x2b02606cb6b1446 0x8160aa8151040a 0x12aa721ce7302d5)) (q (w 0x17fc4fb4e4988be 0x393e39687089c97 0x1fe272ac45f156d 0x13fc5ce4e579132) (w 0x39e61128a389ccb 0x4046204dc39b86 0x4e45be497f92fe 0x3c07d85b09cfb))) (q (q (w 0x13847a782870532 0x3a061b7877a9cff 0x22d2743c3b31ac5 0x16417f4e8b99e6) (w 0xdc61b88e3c9d4f 0x1312755c60d1881 0x2fc43ff8e73135a 0x2fc611b8f0a935b)) (q (w 0x2f7a531c73514c5 0x1cb467c4ead858a 0x27ca142c285058a 0x3a2c0354cf98e62) (w 0x206a035c8051a9e 0x219643282eb0082 0x352a745ca6906a9 0x19746564eb18e6e)))) (q (q (q (w 0xf4c10683e88cbb 0x12fa106c49107a2 0x279a656c3a5088a 0x55e73982c702ae) (w 0x2946528850d1741 0x11a45ed4eb393a2 0x385e21d8e1697b7 0x1a7a3adcc870eb5)) (q (w 0xf1c6c24c878fd2 0x3ae62f28e0a9d6b 0x2b72451c5fb1145 0x1c8c4514add8766) (w 0x1c2e27f870a9147 0x31d2761c3b30985 0x353c6794c758aca 0x22446448b5916a))) (q (q (w 0x18244b348c9811a 0x8d611a89668c13 0x259a403c80712cd 0x1ac44b3460b8c16) (w 0x202640489668d63 0x259a352c6a512cd 0x8bc4b342338466 0x193e3278966845f)) (q (w 0x259a326c64d12cd 0x19fc4b3457b8af6 0x19ee33d89668cff 0x259a33ec67d12cd) (w 0x1a044b346838d06 0x1a9e35389668d03 0x259a354c6a912cd 0x15fc4b3457d8afa)))))) (q (q (q (q (q (w 0x160e2c189668aff 0x259a357c6af12cd 0x1aac4b346b58d6a 0x1ace35989668d57) (w 0x259a307c60f12cd 0x18144b346038c06 0x1ae635c89668c0b 0x259a2fec5fd12cd)) (q (w 0x8ec4b346ad8d5a 0x191e32389668477 0x259a35bc6b712cd 0x19e44b346498c92) (w 0x8a611489668cf3 0x259a113c22712cd 0x8f44b342238446 0x8e611c8966847b))) (q (q (w 0x259a362c6c512cd 0x1afc4b346bb8d76 0x1b0636089668d7f 0x195a361c6c312cd) (w 0x1a4c34746578d26 0x1a36349868c8d1f 0x184a2c2c6930b09 0x1a4c32a46138d26)) (q (w 0x196634986588cab 0x8fa121c6930485 0x1a4c30a423f8d26 0x184634986108c2b) (w 0x42a349c6931015 0x1ccc594410b8c1a 0x259e3258da29017 0x187a594c4291349)))) (q (q (q (w 0x1f4443c45798af2 0x21e63e889b68c3f 0x39924dbc2371ba1 0x1cdc56e4cf38c0e) (w 0x5f6044817c95bb 0x11b22fbc5f71519 0x1f4c705446d8f9e 0x2a363068e7e8f9f)) (q (w 0x3122035c47d00d5 0x14f420a4c498fa2 0xc1e1328306882b 0x3ae238dc71b1695) (w 0x73c7a04b4b8fa6 0x75e3ee81d69a9f 0xda249cc1cf1271 0x1f5c4da43698fba))) (q (q (w 0x27e63e689f8936b 0x377a6e8c4691e49 0x1f547b14ddf8fa2 0x5e10480169c17) (w 0x1b12381c0050e05 0x1eca732c60f0476 0x39fe0478a390f0a 0x1aec36281e7047a)) (q (w 0x3b1e2be87b49d8b 0x3b3614a810907bd 0x3b7635f80b10d75 0x2872770c4ff1b4d) (w 0x18244bf4a1d8e4e 0x15ec32686ba9dcf 0x33ec26e85289dfb 0x15f4304867909fe))))) (q (q (q (q (w 0x13fc301852899f7 0x15fc11e86c29e0b 0x3c2608e8a229e0f 0x130426384811561) (w 0x14ae2bf852a9e17 0x45a6e1cdc30615 0x2d4446d4117831e 0x2bea46dcb6b07d6)) (q (w 0x341514b51847a 0x15ec362400d8012 0x2ebc1558b549e27 0x150a5aacb6b1446) (w 0x3c5e3268baf8c8e 0x2d1e33f86ff168d 0x136626c887d1115 0x22ca43ec77d1a85))) (q (q (w 0x34c0d14d439106 0x1cac67d4f1982e6 0x25d267dc4ff1b4e 0x36dc7264da78c8e) (w 0x8f41148e7e9c9b 0x2bf469f4e7f9012 0x39fc78286c50a62 0x15f4395860309fe)) (q (w 0x3c76317868c9e0b 0x3c7e0868e6f02d9 0x3c8604787810f59 0x39f2791c23b1855) (w 0x23143bc4e7d8112 0x12fc11e89e89e4b 0x1eca640c43b1902 0x1cdc7634f29876a)))) (q (q (q (w 0x10f411a84c29d8f 0x3cde04585849e67 0x2dc4135838717e9 0xacc023871b142a) (w 0x3d062c186c297eb 0x19127a5c57d0a61 0x8f4047488d911a 0xebc3d84f598452)) (q (w 0x3d8e30186ba9eb7 0x27fa0aec15d098d 0x27fe1ad8353014a 0x29ca7b3c67f0b91) (w 0x14043824a738752 0x5cc0ba89889ed3 0x2bec11e8c3c82e7 0xf7469083ec9edf))) (q (q (w 0x12cc0b5816d023a 0x17021f6c451096a 0x199c4fc4f718256 0x24470549f98bca) (w 0x313662682ec9ee7 0x1b0a512c7371449 0x1a8a7bac2290d02 0x2a3c6a24f779776)) (q (w 0x3a9e753808e951f 0x3a7bcc67b1cad 0x155c3d54f7b858a 0x30d40074f7d8dc2) (w 0x23a61ac3bd077e 0x1c5c6424f7f8466 0x35ac09a8920990b 0x26ec00d88149243))))))) (q (q (q (q (q (q (w 0x2b4c65b835f0492 0x100c25484ab146e 0x116c2544249883a 0x330c40d838b1377) (w 0xe8416d4d6b98de 0x14c62b83b905f6 0xf9a17dc2970016 0x9944c44f8188a6)) (q (w 0x162c0768b0d1f07 0x3e162cd85a30b12 0xd0c13281730349 0x1cb41658cf69f0f) (w 0x18e432088909f13 0x6c06d859b103a 0x1b745bb87c10d96 0x1c7426786d71b8a))) (q (q (w 0x1d547c14dc58bde 0xb245024f838eae 0x1cdc2be8532940b 0xdb451688709f17) (w 0x2acc37a87f303b6 0x1b1c26785d915de 0x20245f745d989ee 0x3e3e14b8db69f1b)) (q (w 0x2c8e6f68b2307d5 0x2e3a6f6c3bf19b5 0x180451d4b8f84e6 0x135c2d089409f23) (w 0xaac40845a181da 0x3e4e1f483e70242 0x206c56088811781 0xf525e0c129024a)))) (q (q (q (w 0x13ba7cac26f01ca 0x20244e64f978af6 0x3c14d8c44939b 0x20247b74c45877e) (w 0x3e6640484be9edf 0x30227b7c3b31ede 0xef46224c098726 0x3e6e22f820c988b)) (q (w 0x13127cec6671dd1 0x3bea7cfc8090476 0x147277dc6671f3a 0x22047924ddb9bb6) (w 0x1efc3ec85bd09f6 0x199c2f08a110fe2 0x3e8604f869a9f3b 0x24e04980950d41))) (q (q (w 0x1c3c7ce8ceb1bb5 0xaa43b784f50e12 0x16f4379844b0d36 0x4b41f3836d0f7e) (w 0x1f6c3f887d9156a 0x199c3e585e11422 0x12400182bc812b 0x216c2a6851d177e)) (q (w 0x21c4da8c991042 0x1c3c34d8095105a 0x13d437987090896 0xf9c2de82a906da) (w 0x1efc3ed87d90ede 0x28443f8812d0256 0x199c2f087cb156a 0x18340b64003956e))))) (q (q (q (q (w 0x1bc4602409580be 0x37d4786444b8f7a 0x1f0422585bc8a9b 0x15341f5444b8cce) (w 0xf8c64487088a9b 0x341c1e845bd8552 0x3e8434f46f187aa 0x298e14c8a62977f)) (q (w 0xae0e0802b0385 0x161c2cd8b191369 0x18344ba49b5977e 0x1c64225854c92eb) (w 0xc2f087cb0566 0x322639287ae9633 0x1a6a683c3b30979 0x1bcc2a64ddb8a12))) (q (q (w 0x11c45d1844b0dde 0x11a455d454d88de 0x170a377c9250006 0x199c0948ccf0a9a) (w 0x1d0462384fa8a9b 0x388439d87788e83 0xf5458781509747 0x184c5d185af01a2)) (q (w 0x30142a686f30a0e 0x21c3df885b1196 0x3cfc2df85c312ba 0x4a443b85e3199e) (w 0x11c433385b511ce 0x1f2c2f0800308de 0x112c3a0454d8dde 0x241a309c7e70f86)))) (q (q (q (w 0x1d062288b191a0e 0x8b4234893f087a 0x1bbc4ae8d3111ea 0x1534001845f128e) (w 0x30146cb887e90ef 0x3bea309c61309f6 0x2c3e68389070e46 0x18ec31a8613138e)) (q (w 0x3a24333811f08a2 0x21dc4da85e10b0e 0x23d41f1843d045a 0x24fc4ae8d3118aa) (w 0x11a422f8667128e 0x1784001846f08e2 0x47e2a686ef0f96 0x326429c87791809))) (q (q (w 0x227c4658e230c8a 0x31ac62780870432 0x199c22f847108de 0x42e08588c08c27) (w 0x16ca3bcc5e1161d 0x1c3c28e88778992 0x1efc602876f0b7a 0x15cc3bc83e30b7e)) (q (w 0x184c675810b12a2 0x24fc4a3859308a2 0x63c635863308d2 0x11c423787cb028e) (w 0x1784333800308be 0x42e08f854d020e 0xc22f8741128d 0x184e7128a9e8b7b)))))) (q (q (q (q (q (w 0x241c138826912da 0x23d4378825b1a0e 0x114433385bd0216 0x117c4a386ef0bc2) (w 0xb2417b410b8006 0x32222dec3a30e5a 0x9c4134896d1c4a 0x96c3c285bd120e)) (q (w 0xf8c23645bd8746 0x3ac44a884f711da 0x16f458c844b120e 0x15b4378825b0746) (w 0x8b473986a111ea 0x1f2c2f0866703ee 0x117c4a3854d0dde 0x35d44a8444b8006))) (q (q (w 0x25b4483881b1e9e 0x34a41348263102a 0x23d406c80eb04b6 0x10f41e983d1122a) (w 0x112c085841b0876 0x117c3338947127e 0xc237847108d2 0xe08f86ef0bc2)) (q (w 0x42e2c7812b0b7d 0x106208fc57d0f55 0x183c59c41898312 0x11b673f86c08897) (w 0x22422a6c8091d85 0xaa45b545bd9c26 0x1d062be86c48ddf 0xb1438547798c12)))) (q (q (q (w 0x26d61548f3e858b 0x2c3e1c883891035 0x15fe11c857f0d85 0x2be450b83810365) (w 0x36720d9c7f90ffa 0x2fe41318815161e 0x23a58cc429146e 0x145259cc239044e)) (q (w 0x3d9a5d1c54f0a96 0x258c6b14c898bfa 0x333e6ff895c92c7 0x23d26cbc3c3078a) (w 0x24944a88a311516 0xf0c6cb873712da 0x58c3998f9f0772 0xbfc0ab83f307de))) (q (q (w 0x55e78083b305ea 0x20221f9c0591a41 0x59a690c95113f2 0x365e7398bf1148e) (w 0x13dc38b87c716b5 0x183c0b54d9d8bca 0x18144b24df580be 0x16457d83f69bff)) (q (w 0x58a178c15705e2 0x390a709c9e71ce6 0x3ec7094e4393ce 0x182c0b64e89826a) (w 0x27e47a24ec38476 0x2d7c4b98963028e 0x55c0188e131d86 0x27e44b14efb92a2))))) (q (q (q (q (w 0x2cfe59f86c49e03 0x3e7c4048afb0b06 0x8ec0ab82f30506 0x20247a08afa85e7) (w 0x3a786c23b1f3e 0x182c761810705e6 0x25444b28e891e02 0x3bec4b185031a36)) (q (w 0x41c5af8972820f 0x2822083c73712ba 0x14bc686800f13c2 0x3a244f18e730c1a) (w 0xbce4b187830a0a 0x3472686ce89001d 0x347c5044d1d8902 0x254a128c15704a2))) (q (q (w 0x2d7c4b28d9d1a42 0xbf415483f5149e 0x47409c89e1011e 0xbcc68680311c26) (w 0x278c0ab89630f06 0x174308425184a2 0x41c128895c80bb 0x9466988964820f)) (q (w 0x303a179ca3111e9 0x384c0ab80310586 0x28c6241897293c7 0x286202ec05d1f3d) (w 0x3d0c6cb4a19805a 0xb1c4f182c3026a 0x23c282805d02ae 0x4e409e83f51e9a)))) (q (q (q (w 0xb0c17789e3026a 0x164c0ab8963058e 0x18442c1405d820e 0x184209cca190a4a) (w 0x4e457d8f9f0e6e 0x41c2c98157001e 0x17468e89e105fa 0x9540ab413982b2)) (q (w 0x5641e2813882b3 0x2bec2c186c48273 0x2024348862b02b3 0x8ec5af8f0d1f3e) (w 0x4e402e8d1d13c2 0x96c7a3896c8587 0x3a944a942ef850e 0xfd44fc896e87eb))) (q (q (w 0x247c12888f087eb 0xbbc083425187ea 0xbf439b815712c6 0xbbe02e8d1d13c2) (w 0x2d7c007829504a1 0x258c0ab825b15ba 0x390c09a811d00ba 0x8b417781070586)) (q (w 0x3a02ec13902da 0x4d40ab805d0532 0x3d0c17781391c86 0x4e4721813505de) (w 0xf0c7a1405d82ae 0x17409e83c51c26 0x9c007405d82ae 0x55c02e82f1026a))))))))) (q (q (q (q (q (q (q (q (w 0x357a02ec15704aa 0x1b3c13f410780a6 0x3b4209ac8ed1566 0x34444ae413986da) (w 0x2b4a0abc9650f06 0x64670f89490322 0x39443f783691455 0x94622c87dd0f8a)) (q (w 0x14fc2b080731d15 0x9562b2854280e7 0xb0e1e28ed3001d 0xf0448c89091cc2) (w 0xbbe1dc813d0786 0xbc648a80fd1bed 0xbc476a82c31211 0xbbc1fc8421083e))) (q (q (w 0xb0e20d813d0786 0xb0c177c05d128d 0xbc661d8d468587 0x2474767815711dd) (w 0x197c1788157801e 0xf141e185031b02 0xee43c183f7058e 0xbbc4b2813d1b16)) (q (w 0x305453188f285e3 0xbbc02f8af71cd6 0x1e0c1fb82c70772 0xfd64b2813d1b16) (w 0xfd44a885f505e1 0xf141e1815685e3 0xbbc1dc8783058e 0x259409e8d8b07ee)))) (q (q (q (w 0x16465e869e82af 0x20740688a07174e 0x2f4c13383d30d16 0x3cc16189731b22) (w 0x360432f85d5028e 0x55c2678a2d1752 0x13d4548860712a2 0x1e0c36986f70df2)) (q (w 0x1f1c1fb82a905de 0x4f46c587110d8e 0x23aa1fac2f112ca 0x270c1fa800f1d9e) (w 0x36042ea865f02ae 0x1c4437c84f51522 0xf0c17886c70f8e 0xaa41e283b905de))) (q (q (w 0x4f46c583f7058e 0x8e4503415792ca 0x30542e68d410d02 0x259409e81570c0a) (w 0x4f41f78e6282af 0xbc64b2860502ae 0xfbe02c823902d5 0x2592178c2f11829)) (q (w 0xb0c25543f59856 0x55c0fb845105de 0x39021fac96507ea 0xbbc4b281570586) (w 0xa640798972883f 0xb1c247837305ea 0x18040ab82ef028e 0x55e4b2805307ea))))) (q (q (q (q (w 0x34408483d311d5 0x107c0fb820f02c6 0xb0c02981571d9e 0x259409e82f105de) (w 0x55e1e283c3001e 0x271a161c35f0801 0x3a0b8c17502e2 0x183c7a5417598ae)) (q (w 0x229466f42ef80be 0x2cfc0dc86c485e3 0x8e402c80b502da 0xfdc3c68a468373) (w 0xb2c0ab85b515f2 0x107e01b895c87eb 0x14ac0b584f51e69 0x14960478e670472))) (q (q (w 0x3ac2295c5010e19 0x1cdc17746118752 0xd601a8d6c85df 0x173a0f4c1e90c61) (w 0x16040be47838bfa 0x20247ac84c482fb 0x23ae39a82fe8f1b 0x161c2eb86671785)) (q (w 0x2efc6d6821891df 0x198c3ed8c2d1b7e 0x23ce326854291e3 0x1c2a162c72f0589) (w 0x252616889098e56 0x84465c88130585 0x9243f084ab0952 0xf4c06a80e51942)))) (q (q (q (w 0x102c09a421197f6 0x102e71286ea8587 0x254e65b8ce31da1 0x1bd437c836d0575) (w 0xdbc1b284a892c7 0x270e2fe85aa92df 0xb2a4b7c96f0ef5 0x32e24f1c2a916ba)) (q (w 0x2aa42d949a19342 0x153c2a5851c93f3 0x28664048ec6940f 0x3072515c2291471) (w 0x366c3624a4781de 0x120457d80b30afe 0x3c8c26084c70906 0x5b2059c23b0c1e))) (q (q (w 0x22c02d85250656 0x12fa02dc5870c1e 0xcae40484c11456 0x30ba241c41b07a1) (w 0x313c21b45258e46 0x15f430786c28aff 0x1f2c38c89b89457 0x4c00d82e89373)) (q (w 0x2a463c28382949f 0x1ffc56c867f0a01 0x2b6637f88990e5a 0x2d611b83b70169) (w 0x1b9a57bc65f1695 0x8046144af98e4a 0x7b60f68f1c967f 0x58c5aec11d1e79)))))) (q (q (q (q (q (w 0x2f0e20d899a96bf 0x10da60ec7891001 0x540794c298122 0x30be004818c985b) (w 0x252475c05f11d5 0x4342d64c3b821a 0x312433581de9943 0x128c1064cbd824a)) (q (w 0x3b241ea4cdf894a 0x338e5c688111bba 0x10623a1c74317cd 0xaa451f89eb08a2) (w 0x34363048da697cf 0x15fa68fc5fd0b5d 0x4542d8457f9022 0x308c5c94d2189c6))) (q (q (w 0xfac6688bc09727 0x3e4c408836f04c2 0x2e846f184f910fe 0x1c7c3e582b311f2) (w 0x8242fc8c231a83 0x183c11d816c9a8f 0x8042388cbc9abf 0x3d7c0e581788403)) (q (w 0x2244062884b07fe 0x318c74c41cb9312 0x18f40748017157e 0x3a46e343ff8412) (w 0x32f621183d29097 0x1b725edc7dd17b5 0xcd41e94d6d84ee 0xb2417a4d8187aa)))) (q (q (q (w 0x100c0ea88129b17 0x14e418487df0812 0x189413a88128813 0x1fbc5f183d1017e) (w 0x12445118405030a 0x3d3a05fc7dd0846 0x29d42954625850e 0x39a42c242d185a2)) (q (w 0x29d62be8f968a57 0x166a6cbc2231efd 0x2a6a6cdc5890c72 0x133c7c24a9b8bfa) (w 0x36763ab87550e3a 0x21c446186651149 0x1bd41b68b970ef6 0xaea6d3c6c7173e))) (q (q (w 0xce4258436b86d6 0x1c7436b86db0682 0xdbc74d4ddd8d8e 0x235e1dc88d69bef) (w 0x1f1c4178df70951 0x235a709c2170406 0x386c49f48d782ae 0x249449983bb1c37)) (q (w 0x166a46bc90711ae 0x13dc33046358c6a 0x85470988a511ae 0xd043aa87571bba) (w 0x1b5c13682770672 0x1c743e385f50db6 0x35dc6594ddd8d8e 0x1dec32284ad1967))))) (q (q (q (q (w 0x224446188a91bf6 0x1d0a256c8a51032 0x76c75c4e138b1e 0x163c0438e418b82) (w 0xdb44b18ed110b6 0x390e3e384f70dea 0x20bc728ce131021 0x198472189771982)) (q (w 0x17d427b86f506da 0xcd45004e618f8e 0x321c6784e63867a 0x22a46fd877b0c8a) (w 0x229440c88911186 0xf8c5da882e990f 0x163c4088ed112ee 0x17d43e387cf0b86))) (q (q (w 0x384c40a4bb589ee 0x20bc6bb8645114e 0x19a4728836d0bea 0x280413284d3176a) (w 0x2acc1b68c870eaa 0x133427b86f50cc2 0x17d43638ddd099e 0x321c5e587c70e3a)) (q (w 0x19846ee84cd099e 0x1b1c27b86f506da 0x1f1c38e85f51566 0x191472e89c68cd3) (w 0x230c45483910ef6 0x12b64528819095a 0x1a845dac1dd0955 0x80c63789630a12)))) (q (q (q (w 0x28a643c7c70bea 0x85c678c57319d6 0x19dc41780930722 0x17d442b88af190e) (w 0xfa406087428127 0x128c643c50912c6 0x216433b869f0d36 0x1dc440f881b116e)) (q (w 0x1a7a709cd771022 0x647098203176a 0x20ac44f86451aee 0x134c50082650126) (w 0x12b43a287710cd2 0x1b1c6ee84cf099a 0x1d542fa87c70e3a 0x377426684cf095a))) (q (q (w 0x207c71d40938bea 0x12b634f84af03ba 0x216433b8c870d35 0x80c6fd881b116e) (w 0x19146bb84ad0942 0x12b63b8889f1022 0x20ae1018217105d 0x1174350850912c5)) (q (w 0x19dc6784bb583ba 0x20ac2578bb5105e 0xcfc2568857115e 0x1d543b88a0104ca) (w 0x24c73184d30d8e 0x1f1c38e85f5099a 0x12b66ee84cf0cd2 0x1dec25786451965))))))) (q (q (q (q (q (q (w 0x2064461882b1152 0x24c73184ad114a 0x17d46ee84cd099e 0x12b630c86a08127) (w 0x1f0a643cd770ae6 0x1a7c30e8cb38c36 0x1f1c2fa86c70cca 0x1f9c659869e8ccb)) (q (w 0x1b1c33288710fd2 0x17d43e38c870a72 0x12bc73184aa8ccb 0x186c6ed47e78cca) (w 0xd1412687c3173e 0x235a126c6c7141a 0x128c22c824d04ee 0x198c3ed87ef0942))) (q (q (w 0x20ac4388c9d10be 0x1f9c1018217042a 0x19a426980930a72 0x1f1c2fa8ddd099a) (w 0x1fbc2508a0c8127 0x327442f8c330fb6 0x80c4158871138e 0x1142898da70d42)) (q (w 0xb9c5b686f3055a 0x24c1368bcb071a 0x133438e87c70bea 0x323a049cddd09a6) (w 0x187434d424d8cc6 0x186c34d43458c46 0x37ec71d45138c42 0x1914351869b0406)))) (q (q (q (w 0x227c1a288a50fb2 0xca462988d6868b 0x1d241d38a01065e 0x1f0c28988a50eaa) (w 0x14241a2850d1d5e 0x133433480930dea 0x1c743638ddd099e 0x1a8a194c5f50f8e)) (q (w 0x31bc6f2432f895a 0x20ba1a2c82b0962 0xcfc25780a3176a 0x99415d83451cc6) (w 0x22a440c87551402 0x20ac351832f0c8a 0x1434757832910ae 0x24c37a86f70a12))) (q (q (w 0x1b1c38e87c70bea 0x24e6ee84cd099e 0x55c49982b907cd 0x12bc10a890711ce) (w 0x24c1c486c71bee 0xca63e3871d0cd2 0xca413682b105cd 0x24e38e80930712)) (q (w 0x24a194c5090de9 0x1fa433b434593fa 0x1bdc28487e70d42 0x83c6ee8b9f1566) (w 0xe2440f88b70126 0x1f1c2fa83450722 0x67a256c6c70e3a 0x1bd43a180bd0186))))) (q (q (q (q (w 0x117c33b86a10a12 0xcdc15d88151cc2 0x271c3aa8a0104ca 0x207c45b842d099a) (w 0x24c1078eeb095a 0xe241c8881b10b2 0x17d46ee84d3068a 0x30e363871d0f8e)) (q (w 0x1b1c19786650651 0xca63e3871d0bea 0x215c05e87431149 0xcdc15d8ed1033e) (w 0x230c74044ad84ca 0x12b45008755114a 0x1a842848b9f0dea 0x31b463781dd03aa))) (q (q (w 0x133436383290186 0x17d47758ddd09a6 0x10b410787c70e3a 0x30e1a283890126) (w 0x7560ab8d1b11fd 0x24e04980c3180d 0x30e3aa87571149 0x1722194c45f12e5)) (q (w 0xdc2ec43458bfa 0x118c3f744ad8b26 0x30c3bd866f0fb6 0x1bd45008f5d0eaa) (w 0x13dc36387c70e3a 0x224c44e88950712 0x142604984cd0aee 0x30c605858d0f9d)))) (q (q (q (w 0x1d542668823104a 0x163409389c68c3b 0x49e27b87cf0b86 0x21c4461866f0185) (w 0x1240938b3112de 0x398c28d87550c3a 0x1f1c38e86f51402 0xe3427b85e50d8e)) (q (w 0x142426984cd0712 0x48c2e0412793a2 0x12641288150092 0x306c0248c0b1695) (w 0x133427b85e50f8e 0x2054096881a8093 0x1f1c75c85c30b1e 0x206a091c4f70bca))) (q (q (w 0x16dc40a83e908ba 0x12409187430b1e 0x390c27b87c70dea 0x1c7436385e51566) (w 0x48c0ee8e928093 0x390c024851b1eba 0x2acc27b85e5099a 0x1b5c363871d0f8e)) (q (w 0x49c13c82650672 0x1b1c38e838d0712 0x39047ae40498126 0x145417187571836) (w 0x1f1c38e86f50dae 0x24c27b85e50d8e 0x1b1c37a836d04ca 0x2acc27b871d0f8e)))))) (q (q (q (q (q (w 0x13dc2f2871d0fe6 0x9e44e8412393a2 0x188c3e741238246 0x54a093c58d0f86) (w 0x27e021851b013e 0x33fa096c43b127d 0x308449f433981c2 0xc841bb87068713)) (q (w 0x175c2cd437795ca 0x2efc6df889a8a13 0x187621d89148baf 0x2452310c3ad1229) (w 0x220c36846239cea 0x2fa442086cf055a 0x2efc41746658266 0x285c40046699b7e))) (q (q (w 0xd7e1af830c8cdf 0x1b0a368c469144d 0x1bfc35d46f39672 0x73455a47e78afa) (w 0x1fbe1ac8542839b 0xb6a3f9c4211c41 0x22c05688259412 0x156c441c5851c5a)) (q (w 0xa4c48a455b8f66 0x226e3ea8cd69127 0x239244ec01307b1 0xa2c48a489f802a) (w 0x1b0433e8a388517 0x22de4048e7f0f6a 0x1b0a46bc57d1cc9 0x39fc46b88e58c56)))) (q (q (q (w 0x1fba506c57d0c1e 0x289e47a87ef8c92 0x130a5b6c015128d 0x25b221dc3ad0876) (w 0x353c0ef4bb58e3e 0x19ac2388bb31892 0x181411d8f1e83bf 0x62623d81888cd7)) (q (w 0xa4e39a82931a95 0xc163b983050e91 0x2aaa379c57d0de5 0xd9c20047738f8e) (w 0x1ed2200c46513d6 0x11961c2838d1c4a 0x942555c4f715a1 0x237a0c8c191083a))) (q (q (w 0x19fc72b42518bde 0x1d947be4bbf8dfe 0x1cac73f4c0b8e4a 0x2bec25f4c338afa) (w 0x23c44c5859a9893 0x29be0788a6e9317 0x3d2629cdeb18d1 0x2b02636ca4f1bd6)) (q (w 0x5245278b1706c6 0x30dc63241498296 0x293c5ca4b17942a 0x21fc4428811103e) (w 0x321e47c896c98cb 0x34347158a3d11e5 0x25444b2873109c2 0x17ec2f9895d11e7))))) (q (q (q (q (w 0x305c31c89c6991f 0x32760718c590b3a 0x327447a82350989 0x49458b838506c6) (w 0x25e44d586fb08a2 0x1f0436786cd1bc6 0x544a389b91012 0x321c64787cb12ba)) (q (w 0x323e38c82b311ce 0x17f4159896b1355 0x23cc4b285070a06 0xe5a479cc87191e) (w 0x52469a8397810e 0x1ba20a4c363024a 0x38940a48d730992 0x11c38d8bf504b6))) (q (q (w 0x2c5c1b18c6509f2 0x1bec4bc81250d9e 0x1f2c6f189ab1372 0x17e464382b30e32) (w 0x5264738cd311e6 0x18042e78c410a05 0x25ae61a892491e7 0x334258bcc870292)) (q (w 0x2044374882f04b6 0x319606d8a4f0992 0x1ecc4ae856d1cb1 0x25443c389750e62) (w 0x13145c581f71ce6 0x18ac3428a3912ca 0x1c644d6865f0d12 0x5246d888050566)))) (q (q (q (w 0x1a26643897908a2 0x18f42ce8c650b35 0x2e2c5d58950935b 0x257408688f312ca) (w 0x29ac4b98689135a 0x10e447a893f1bde 0x5244928947088e 0x26ac0ec811d0f96)) (q (w 0x1f0438c89790566 0x2c5c64389b90d9e 0x1bac5d38b448d13 0x25445d5873112ba) (w 0x20f40988b8b1c4a 0x293c12d8811103a 0xf4c4d383d11bd6 0x1f2c0a481470d12))) (q (q (w 0x1b3c3e082b30e32 0x23ce64389b90d9a 0x39cc5968313127d 0x2dcc47a49ad845a) (w 0x37c300895d0342 0x11bc4b2893f0cbe 0xc1268def0fd6 0x26b4261880512e6)) (q (w 0xeb41e6835b06a6 0x1f2c0a48947162e 0x1ef415989ab03b2 0x106c4bc84511372) (w 0x2454643876711e6 0x33441b18396875b 0x96c1d6476785ce 0xacc4d581d90ece)))))))) (q (q (q (q (q (q (q (w 0x1a221d6c71912f2 0x2c5a344c3ad04d2 0x26ac0ec887514be 0x334447983ad0836) (w 0xacc34482e706c6 0x10c23b3c71912f2 0x14346c085550c7e 0x13e444880b9174a)) (q (w 0x9346f787eb0262 0x21bc44287670006 0xcec419881f1082 0xb9c6688363067a) (w 0x23cc1d68dc10d12 0x1f2c37d8149028e 0x25e415989ab03b2 0x26e436687bd0e32))) (q (q (w 0xeb671c86a08677 0xd2200cc7590031 0x14d433b869b0aa2 0x143c1d684a10032) (w 0x2084414830f0096 0x20b44598863117e 0x13e200cc833010e 0x26c02283ad1a86)) (q (w 0xbac00c82170097 0x661c689fd186e 0x2e22025c04b1811 0x4c427c80010a1e) (w 0x210442a8885075a 0x20cc043881f1166 0xa02000c2b30096 0x20ac1738c3710a6)))) (q (q (q (w 0x117c15980010946 0x37ac40a400188b6 0x128461b8d6b07a6 0xbaa043c7cb19be) (w 0x2e428783d3093e 0x22141d6813109f2 0x20cc40f88b31082 0x1c643e580870096)) (q (w 0x116c22f81d90566 0x12c00c80008097 0x1bec47c8149028e 0xacc4d581d90f96) (w 0x117c4dc86cd0d9e 0x25e419d845b08a6 0x33ac40d40018e32 0x6661b82eb102a))) (q (q (w 0xe4c251882d1aa5 0x2e2c09585bb0032 0x1b3c19d845b0002 0x26e437d897903b2) (w 0xacc38c87cb1356 0x2544715895c8003 0x96c67c401992ca 0x1384653891f07aa)) (q (w 0x17544b089551296 0x4c405c88f90bd6 0x1bec27c88851086 0x1f2c0a481470bea) (w 0x1c644d580010bc2 0x1d8c48a404b8566 0x26ac66a86fa810f 0x175402582b30e32))))) (q (q (q (q (w 0x37f2000c7cb0002 0x1bea025c271149e 0xca44bc40b989ee 0x253a140c0010dfe) (w 0x15f446b87310c66 0x161c05c89510c1e 0x1192187c8090bb6 0xe44a382eb0502)) (q (w 0x1cc44ae8531061e 0x15f447c896d1dde 0x259405c89510c1e 0x52415987190f96) (w 0x1ed205cc5050002 0x314a140c57d0e62 0xc3e1e883d304de 0x8ec194cf8d1229))) (q (q (w 0xd263278eb48677 0x31e0b580c702d9 0x197c33f87eb12e5 0x1f2c4dc80df0f7a) (w 0x52400080b90c0a 0x37e12f83d08173 0x2dac4b94149861e 0xc3e1c7887082d7)) (q (w 0x1fea0b5c2b302d5 0x2e43b7816b100a 0x36544a3897908a2 0x25c04e82ea82d7) (w 0x2f644df42eb8432 0x14bc0074431888a 0x33cc27f872f058a 0xd461a88914858b)))) (q (q (q (w 0x12e159804b157d 0x27aa232c1dd1269 0x245224fc36d06de 0x8945b043138626) (w 0x11a405f44a1811a 0x44403b8dd8817f 0x305c00f81ca8947 0x3a43df87d90b3e)) (q (w 0x72e30286be803f 0x27a21ffc00307fd 0x2b6a287c4511ee6 0x154c40d452f81ae) (w 0x37e41c78387102a 0x2fd450a8b7104d6 0x14d615980470e36 0x494560838f10c9))) (q (q (w 0x378c135836f07d6 0x13e21b7c25d0566 0x1ee41f286f90252 0x974408887f06de) (w 0x9761598de304d6 0x2e6401d8bc107d5 0x14d412e82e919a2 0x1c646f180b90be6)) (q (w 0x317201dc7cb0566 0x111448a425d8082 0xdbe221891484d7 0x24521d5c3ab1229) (w 0xea448a428f851e 0xa7e14f89148753 0x245214dc29b1229 0xa4448a42838506)))))) (q (q (q (q (q (w 0xf963b489148523 0x113a1f5c7611229 0xd6c48a4443864e 0xd4e1a9891486b7) (w 0x245203cc0791229 0xd5448a435786ae 0x94e129891486ab 0xc8a190c3270641)) (q (w 0xc9c03e4323864e 0xa8e19382a280fb 0x2452152c3270549 0xc5c48a43a5874a) (w 0x1d603a8914862f 0x24521a7c34f1229 0xc9c03f431b8636 0xe6e1cd891480ff))) (q (q (w 0x24521cec39d1229 0xc4448a434d869a 0xc5618a89148623 0x2452037c06f1229) (w 0x275c48a407180e2 0x113e4ea8914888b 0x24522a9c9fb1229 0x268c48a468993ea)) (q (w 0xebe1d789148df7 0x2452397c32715c9 0x2cf448a475995c6 0x1d8e55889148ec3) (w 0x24523b3cb2b1229 0x31cc48a476997de 0x20ae1938a3e9053 0x2452416ccd91229)))) (q (q (q (w 0x374c48a4853995e 0x218e6ea891490ab 0x2452432cb491229 0x1dac48a486f9176) (w 0x21c679d89148ed7 0x38d237ec6fd1229 0x381c48a4891864e 0x22ee193890a9167)) (q (w 0x245245fcde71229 0x19cc48a42df85be 0x202e40589148ce7 0x2452055c0ab1229) (w 0xc9c4c143998732 0x242e4d7891491e7 0x1db248fcb751229 0x307c48a476d864e))) (q (q (w 0x252e6728914926b 0x24524a7cd571229 0x1b9448a495599fa 0x36193800c8dcb) (w 0x24524b0ccad1229 0x2d8c48a49839e16 0x1ae193806a9347 0x24524d5ce171229)) (q (w 0x39dc48a49ad93fe 0x26e65398914935f 0x24524eacc451229 0x3d6c48a49d79902) (w 0x27ee1938d5a93eb 0x2452039c0731229 0xc9c5f346118c22 0x4b6096891493fb))))) (q (q (q (q (w 0xdda0dcc3270371 0x41c48a4327864e 0xdde6e48914820f 0x245221dc43b1229) (w 0x10c448a42938526 0x15842b285aa8863 0x227e44f89448b57 0x24561bc837306a1)) (q (w 0x25161df829b001d 0x2562073c4d701cd 0x5446c489f913e 0x167246cc929125a) (w 0x1992494c58b01b6 0xcc64f46659766 0x1ccc6db49598b52 0x341404e839493ff))) (q (q (w 0x1c4436384a90956 0x269c48343958922 0x2f605e8830947f 0x1b0a17ec82505f9) (w 0x6ce04786830366 0x3a412c84d11cd 0xf241b783c71166 0x39e45bf484d830e)) (q (w 0x18c06348b38982 0x316c5bf4a738012 0x1b82459c4391166 0x10bc65d4ab19c4a) (w 0x8f463d4adb84d2 0x191c41d4ae393d2 0xe7c3c64ae58bfa 0x3cca58bc3b30e66)))) (q (q (q (w 0x15ec4224b2b9472 0x1e1416489c0908b 0x35041598b8e9383 0x1df44e64b2d8e3e) (w 0x1b142648e70967b 0x21a5a2c5fd1386 0x3cdc3d740878516 0x30941b083969693)) (q (w 0x2b021b0c5730a4a 0x14bc29a4b6384be 0x1c0c4d44535808e 0x1624543854f1722) (w 0x2f8422b82ad04c2 0x1c0e3638941119e 0x235a467cf751471 0x16c04748d79012))) (q (q (w 0xaac1fe8e0280b7 0x1f7c46943fd97c2 0x5dc3f0840291a7 0xaf4042840106ce) (w 0x216248845307ce 0x5de084805302d9 0x1cb4165899d07e9 0xa4e1d28292857b)) (q (w 0x9263ee84590491 0xacc63641918322 0x2fec4d0436787a6 0x28dc137825f17ee) (w 0x13843068ca687eb 0x2024571832a8803 0x20247ac843a9343 0x24fc1388e3e95c7))))))) (q (q (q (q (q (q (w 0x239c55b896496e7 0x8d611a88f496eb 0x2e263048c330e81 0x2f425c5c3bd1221) (w 0x23d25c7c5eb01de 0x1645af4bb38c9e 0x27c25e0c9e916bf 0x1edc79f49f1850e)) (q (w 0x1ede12f82ab07aa 0x11224fec18713f9 0xadc65c4bd995ae 0x2f9e6c288f497c3) (w 0x32c20c81ef184d 0x1640638d928197 0x2fd611788f497df 0x396a5fbc0ef19fd))) (q (q (w 0x37c22b833d0b2e 0x2c344c545978e3e 0x2afc57980dd03a2 0x1b4c2c98c2d0922) (w 0x20242f58597031e 0x297c5e5893f128e 0x164c61681470e3e 0x2b722cbc2770da6)) (q (w 0x24cc4a88451163e 0xf0421e85e91a0e 0x9dc507893f120e 0x25cc2cb822d1012) (w 0x25cc2c98c2d128e 0x17449945978da6 0x2c7e2178ad69317 0x3c922cbc59711ea)))) (q (q (q (w 0x1b1c6d04c099b7e 0x307e7bc8972982f 0x3440828ebb16ad 0x41454488f4984f) (w 0x36746e2410581a2 0x311651c8f9e986f 0x2d6a629c5ff1881 0x44c47a4b5b89ee)) (q (w 0x1e063c08e6a8227 0x249262dc00312c9 0xfac6d8896d1b76 0xe6262ec7530a82) (w 0xeec62e42918522 0x39ac18f87810ea2 0xdbc03a8290863f 0xb24396870698bb))) (q (q (w 0x31462488c5098cb 0x251c45d8edb1b49 0x1e0418f8da518ca 0x39ac11681f70776) (w 0x13a432985b2863f 0x180434789670a86 0x51c4b980f31b56 0xc7c117821f0206)) (q (w 0x13a61898376845f 0x22ec76d465386de 0x1dc329c6530d1f 0xc7c0fb83bb0a86) (w 0x213218fce6b043e 0xeec0fb831f0d1e 0x6d43158652863f 0xeec3c3866f063e))))) (q (q (q (q (w 0x87c1158e6b03ee 0x117c75441b5845e 0x2492115c92d11fa 0xc7e45d822f947e) (w 0xc7c1b78075117d 0x251c10f83bb036a 0x1ccc62b41b5845a 0x87e10f81b5076a)) (q (w 0xeec49288911349 0x3174116821f12da 0xdda0dace6b036a 0x6f431684171de6) (w 0x1d408181b5038e 0x1f4448b421f86de 0x104c6b4431f8922 0x103650b840d0827))) (q (q (w 0x194e37084eb0079 0x1a3e0e38411037d 0x32fa3c0c0271611 0x171e0b681630b8e) (w 0x2136327860b1b09 0x6f44b2802f1a2d 0x1ac4b981ed0006 0x10f410f893312ba)) (q (w 0x251c1e08103036a 0x1ef46fb87f080d7 0x1fc66358dbf0eee 0x6f431580770ca9) (w 0x22d40f6402b8056 0x10f403585930056 0xae08181b5128e 0x27a2035c43d1341)))) (q (q (q (w 0x1aa0f6c43d0826 0x2caa015c9470056 0x3e6c499406b9012 0x24944b9849d1122) (w 0xf041dd802b043e 0x8e01185c68827 0x150a2e3ca430dd1 0x36c42e384eb0236)) (q (w 0x103c0df862b0237 0x105c08d440f8822 0x103c0e381bd0c56 0x6d408183c90046) (w 0x127449284131122 0xf0410f83bb0056 0x8c594896c8047 0xeec015821f124a))) (q (q (w 0xae3af86e88047 0x15aa08dcc8d12a1 0x1e743bf854300ee 0x10343fe88010f26) (w 0x180449e440f92ce 0x24cc001845f12ca 0x6d4081840f12e6 0xeec49284910046)) (q (w 0x224420f440f8782 0x1b8c4b64411893a 0x22444d283d104b6 0x20043cc8793093a) (w 0x10444b9840d0ffa 0x40c1dd8925081e 0x103e011821f036a 0x10462d9802f0d1d)))))) (q (q (q (w 0x3cc4b9877f0cdd 0x1a3c03b854300da 0xbc2a1802b1b46 0x368c3478077005a) (w 0x8c0da8103028e 0xae1e3840f109a 0xdc115829913fd 0x1ff2036c49d1122)) (q (w 0x8ae4b9840d0dfe 0x8c0da810300da 0x87c49283c7109a 0xd1c2a183c10776) (w 0xae207802b0c92 0x213401580f30455 0x40c1e38147081e 0x394a015c023036a))) (q (w 0x4483406d881a 0x24cc683877d00d6 0x251c464843d0ede 0x1cbc1e081b50056) (w 0x251c0f683c7043e 0x1ae08181b50056 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,495452590369595433),(1,69825498636343),(3,222653386473476),(6,810740302977589293),(10,5704785945),(11,30226724546072329909936153),(12,1031445266718949448),(15,1416264753986819686305211834429493231170584601),(16,3726571090403085459461),(17,1004405531778162821),(21,842259452249808961),(26,887305894957990021),(27,954832945695694908),(29,3800412115392084123673),(30,8707908163812768448712),(36,255046176679795873351557554192),(37,257522661737780766182893494296),(39,30527590793274302839103504),(40,8560158537849054044293),(45,33400382929555617483793549125005008981),(46,106115154387097),(53,8818602115960472281221),(54,631420452618642929491394068613),(55,79724056453164),(56,86321394720812),(57,507614962566603453970093580332),(58,86321126219820),(60,112710479093804),(62,918813498284212269),(63,918820095353978925),(66,3278593399642863871845090410203098414867251218),(67,1031444174589943852),(73,3800484196077745479725),(74,7859218291844841676948),(79,31435318265738588806365201),(85,8560050449808729817132),(87,12819243169),(89,77378668915751992878637152),(90,7674714813513627435144),(92,60480052191273),(94,14757800630218742456341),(95,38386973706857394091696156),(97,1769974583719051309),(98,382836206641291283),(99,972865490711109768),(101,7896053243094186147991),(111,32988905938979),(115,31435797948646746740695045),(122,25388696716618210033680388),(126,99516675170332),(130,54709538712340401603911753),(131,8560081976654650449964),(133,4353854988144777551891),(137,117110136283164),(139,6641512495602214141981),(140,7822257244754672328745),(141,117108257103944),(143,9445804952208547586144),(145,31133566489232894897692717),(147,35667112149313541989130313),(150,106115556130860),(151,16321753078515690612342788),(152,84024698282157930170220562),(154,2089303612807477411444746507927556),(156,33549683922831348083081220),(164,292179843390328475367910981656),(166,17248010336),(171,100616656592982),(172,633891799004056244939211931744),(174,77378632022263844989739145),(181,56628808704041),(184,32039338390624545710235664),(185,32039338390617948640468996),(186,70126146939160705130242194),(187,7969808684294551576709),(189,10404346509174138716187),(190,905316444572622988),(192,1148538865956675741),(194,4685752250888431706147),(196,8080543202379509874847),(197,1787984580960362514),(200,69823350923317),(205,116561655931021),(208,16118715083659572337251583732801060893),(214,7933059326178413994137),(215,257522056869060610790890029060),(217,633902377105045427488052871264),(218,842261651541663877),(220,5192831711502435547876374994485293),(229,77379443800615120482279520),(230,391847256132952095),(232,2109620691987591973784272165289988),(234,7859204788742070648872),(235,572022027889106975),(239,38387748641265619046948895),(241,963858841145106578),(244,999920078253449367),(246,58337718294903116514099333),(252,3246874671996763054100),(254,3579091737048841969693),(255,1026930673451851861),(256,572010482681241625),(258,1784988232429569823920979206799364),(262,292768064666525749),(264,19647332235251280865673241),(268,19344510362924130330935312),(269,1026919676791562265),(270,29016581061176261829951504),(271,842259452249808940),(273,88521357631584),(275,88521357598816),(276,106113677910112),(279,98967321280557),(281,88521223315552),(282,106113677393948),(284,88520954880096),(285,106113677860960),(286,106113677795424),(287,5940563246247708852321),(288,27204004159657835187290116),(289,7084274890716094791777),(292,571992890763812889),(293,8560226109437931724809),(294,572022031244861531),(296,954846689859543064),(297,584378427639960483573290598444),(298,130307833176282),(302,3837125451857222901777),(309,106115557138476),(319,30224768984008544149979140),(320,9445795941158921568352),(321,92919806844972),(322,869294245227552870),(324,3726679200437400870932),(325,125905155678252),(327,99517145063468),(328,56826413392393991502209068),(329,8449514115398290841644),(333,99516876365868),(334,99510164889629),(335,125905155432492),(337,6641584561993418833965),(338,8412471993069535789101),(339,1026919682362613907),(350,1148518521636069478),(351,30829600855720030204313616),(352,4362592308),(353,2089335803480809129154869171732484),(354,7933059328927998353510),(356,96218610196582),(357,100616656707686),(358,855784546259722390),(359,96218475946086),(360,1071974371340607590),(361,8117522257819062239384),(363,783718705347706983),(364,819750800968704103),(365,819750800901554279),(367,905323042246434860),(369,499958389288804420),(373,2109529069008961982502910709432344),(375,905332388095271008),(376,38085074460002242498494494),(377,89070710726684),(381,70126146961678702662951015),(382,70124412945220525681082471),(386,36876222476907902646214701),(387,3726508045506934284323),(389,1153027620096893088),(391,311994441502340580534131171358),(392,96218744381484),(393,102816082649132),(394,129204361715756),(395,102815814148140),(396,29319587342380859885043732),(397,129205167022124),(399,100067638763639),(400,837765199679471661),(401,1053937981793255469),(403,8560127013751039508525),(404,869294244623024172),(405,106115624304736),(406,3800484182881995169835),(407,436899197540237344),(412,454892702442692633),(413,869294244153262124),(418,999917329072046176),(420,972894630051029088),(421,32643210941568358499459089),(422,97318255829036),(423,130304812867628),(424,6936768498718703976492),(425,8707709976289287110700),(426,8707655929794820931628),(427,8707709976289286914092),(428,121509792972828),(429,8707709976288884260908),(430,463903200232415267),(431,10994736876432382058530),(432,1967594299905833852116760302698521),(435,160630559239924339899699236533196367822872),(436,572022027889106991),(437,10846969271807239315490),(439,103916399468588),(440,819752450236145829),(442,131403519107230),(443,8043627186336402866220),(452,102258138390553),(458,752698677451901354793912148005),(459,2361403943108284235792),(460,56826413392393993112879148),(461,106114751782956),(462,11879702572),(463,70125077104573321095487640),(466,106114751733804),(467,3984960646213118894125),(468,11879653420),(469,106114751537196),(470,866596112242148767599620784158),(471,11879563308),(474,11879653534),(487,292766414929240089),(491,265741517489152020),(498,15906480172),(501,15906725932),(502,35893070864196456771269215828688420919),(503,7969754632302258954336),(505,6494015112453010104359),(506,2398346977999034064921),(510,160630559199361996874853504309298022604821),(511,38386973823950984403197977),(512,1031441426146566297),(515,1062975419631042662),(516,264937304471284079640568807428),(517,1044961020786016300),(520,66498779234041106663637125),(522,1053969871523193037),(527,116556755902524),(536,106115020038188),(538,981896881502994476),(539,35665599322617221809831940),(541,9445602264933528240172),(543,103916399665196),(544,103916399665180),(545,851282596235280429),(546,7121258456904314716204),(548,106115556016156),(549,7416352313939464454240),(550,99517144924221),(551,69218419556781605782618156),(555,486445941138989091),(562,52230493741087),(566,633895426002997624247709122656),(570,240189082819596848264777154576),(572,7121289991997915218074),(577,12684009508),(584,974901),(585,100061397106713),(586,1144019871287689398),(587,414381199403425812),(588,9371810785588483047585),(591,7449534511),(592,65289927228429318027944084),(593,7859236316688711655557),(598,19608222563472465615807667543755726908),(620,32039855012065095822385156),(621,17281708413190526589696146536373886992),(622,1053962173867958469),(627,1053968221517553861),(628,65893393987038353002954796),(633,1044961021390299300),(639,118210990497894),(641,13423403111),(642,14362927207),(644,3579082729299831832644),(647,58337718294871773586595844),(648,100067705364543),(649,436899197540261968),(658,328785315336847385),(661,633897239908289924001361887329),(663,3247009793179455217672),(666,2109625641027370819234528208691225),(667,8227927965295285297222),(669,222658218901580),(676,270245117720469509),(678,7121298999746523037792),(681,1044934630694780972),(685,5192886188118604524571224812871777),(689,100059920719931),(696,2109506786692717746456427784962052),(698,38387933104200557290291220),(700,1153052361860161737),(701,14027432032),(702,14027399264),(703,2576158190137276299437504876118020),(705,14026940512),(706,941364485729419361),(712,982961267046057394157906206738),(715,77682855545335642956668973),(720,31435797966661145585754117),(725,130306625151181),(734,262470491963635310554046103580),(738,122610110759111),(739,1062975419294646325),(741,8191327264457341788313),(744,98960409075741),(747,172883715516359265245601222197226005659678),(748,2555875795345253617333719280558153),(750,391859901389021204),(751,31133418946813199529615398),(753,3579060193707361017881),(756,3726679198787327926308),(763,436889297707253777),(766,119311441764448),(769,119311441666144),(770,119311441272928),(772,119311307448416),(773,119311307055200),(775,119310501748832),(776,905316444841123884),(777,125905088069676),(778,977397680794959969),(782,106115557187628),(783,69825297080375),(784,12953460780),(785,1062975419295244332),(786,1031441426146468003),(794,3579078226249960276036),(801,237712598388855278441920086020),(803,121510733455456),(804,121510732996704),(806,121510330736736),(807,121510330343520),(808,973051399502263973480839192594),(809,8707908163812768415877),(810,995415378645057633),(811,121510263226465),(812,995415378107793505),(813,995415378645057565),(814,688331536257128697202701688853),(816,4353868500592994476102),(818,10779734354278186541230661527931663916847421603844),(820,7951019038278024659525579240570910),(821,564565645536151493112904228960),(824,382838957232463877),(825,1031441426146467884),(828,122610245099616),(829,140202699612256),(830,122610244640864),(831,140202699579488),(832,122609976205408),(833,140202699120736),(836,8560158544446459281452),(838,1144036915529629793),(839,8117409653533988520076),(841,141304291393633),(843,12148088997),(850,122610379333728),(851,122610379268192),(852,122610378874976),(853,122610110832736),(854,122610110439520),(855,121510599204960),(856,141302077005920),(857,141302076940384),(858,121510061940832),(859,141302076547168),(860,141301808111712),(861,9445732885817342951520),(862,69823350956090),(863,9445732885817342558304),(864,9445732885816805687392),(865,9445732883617782431840),(866,9445723876418527690848),(872,571990141984759850),(882,8707894634869057962028),(886,14362271847),(887,91817744228407),(888,3579091737046694527005),(889,77379443782593026330927200),(893,125905423892524),(894,125905423613996),(895,17249067104),(896,12913288357932669026327),(897,20273120517575859696745923714935496739),(898,130857454583910),(899,130857454321766),(900,1071984267951915110),(901,1044953324540182630),(902,130855172620390),(909,3800358072196287201305),(912,250093207633782273363243466777),(914,15638241382),(915,128108474212454),(916,128108473950310),(917,15638012006),(918,15637749862),(924,1049464070926041191),(927,1115157053443850429061733371390255158077292548),(928,9445723876418057928800),(929,64878635999314),(931,66196547783655892404306060),(940,56826413396897592673140780),(941,269902968419188923580549472274),(944,8154384221869138329644),(945,106114751643692),(947,7121298999746523037740),(948,1153027619626942508),(949,1044961021389742124),(950,130307430506541),(953,60480052568134),(954,3246811620502199779345),(956,9445723874768790487136),(958,16040943718),(960,127558717874309),(961,968391031161798752),(962,16040452198),(964,140203773485158),(966,869299193499730016),(967,1144045712696524903),(987,3837170494450901999641),(988,54429986775078),(989,3837359656632313913361),(999,3800452665933491224649),(1010,1531956),(1011,9408839397669923790944),(1015,1053963819376443420),(1016,1416257950665934526024136065653015732939882520),(1017,8634071568197569978427),(1025,1004356049123549201),(1027,141304358510688),(1028,17248559200),(1029,125907236102188),(1030,46733271146521),(1031,213862125879372),(1032,216056316706820),(1033,27202085455049552476389380),(1034,218255339962372),(1035,220454363217924),(1036,220459195646028),(1037,217706389553168),(1038,224852409729028),(1039,224853215133712),(1042,14228324417),(1043,3350793),(1044,125905155538988),(1045,128654337433645),(1046,77379812776027344736886828),(1047,215507366297616),(1048,14757800630218742456338),(1049,220455168622608),(1050,215511124738119),(1051,3136212235147154759699),(1052,125906363687014),(1053,8412706208291128705224),(1055,3252503),(1057,3350807),(1058,9445777926760680521824),(1061,3984951630217771130905),(1062,959355791609110624),(1063,238715522013962260),(1065,465521676315952694070445441068),(1066,69219046800123856990339116),(1068,3252519),(1070,3186987),(1071,3219755),(1073,465518653779889573236220641324),(1074,8671001142324062609452),(1076,4686022466316049661978),(1077,174275680256016),(1079,15906586668),(1080,869294245227429932),(1082,38083524784860919274651664),(1083,120960574455877),(1084,69826370822199),(1085,3837377657284981891077),(1086,9445791439210440949862),(1088,3252551),(1089,4706036548646205145038142409859169),(1091,486444290798067748),(1092,4095654622005155168302),(1093,217710416576588),(1094,3911128627875431415836),(1095,62870636617056572025176197),(1096,105557210341421),(1097,125905424130092),(1100,17114718310),(1101,65289926827572663213809702),(1102,270245117116358661),(1103,1026937276159164516),(1104,3219821),(1105,360328107062009881),(1106,216061149134924),(1109,1010192623511919282263966466076),(1110,3984965149814424313933),(1113,1153027620029767833),(1115,584377824357790933357278576736),(1117,98960409075757),(1119,8449455549359735218220),(1120,1532036),(1123,527417468764034219185229938824),(1127,77379222417164391754899552),(1128,172883715516359266454637735784897296089092),(1129,531483586680471611),(1131,990902431893364832),(1132,954868686333870134),(1133,64684394222795051067957286),(1136,5354813653491273922465216791248900),(1137,116558433886297),(1138,77379406902623926412902496),(1140,3837377660034230853640),(1141,8449514106052442095769),(1142,463924643527991334),(1143,70122383560138450501558357),(1144,21103887997606946652376657574936936472),(1145,105565599014957),(1148,495452590638030889),(1152,1703858592503990330643491647037444),(1154,109962437927015),(1156,118210990227558),(1157,9445764404414980104236),(1158,97318120980524),(1159,65289926931165897587875893),(1160,117110136389781),(1161,8449581673792694001800),(1162,7047503009105268801580),(1165,19647000130797662296588317),(1167,66499000599488434212601900),(1168,8449433037409784758374),(1169,1062977070777671843),(1171,837769594772398143),(1172,414379549934198803),(1175,14362787959),(1178,66498779238544706290884652),(1180,19042832368891128747065360),(1181,1031423832282701960),(1184,3837377684775725506565),(1185,382841706011459613),(1186,99516876603436),(1188,968384433085505638),(1189,9445804952204318916652),(1190,125357748199527),(1191,1031441426145919020),(1193,148569127168372489870674960388),(1194,125906228920364),(1195,531458844581568559),(1196,125359158239381),(1197,240180014621494573192085487634),(1199,100067035111527),(1200,9445602264933125660716),(1201,5963320608758734235036160794886178),(1203,999919528095211677),(1204,116561655046169),(1205,125906699100212),(1207,13503584176538449879100),(1208,9445795944457456451686),(1210,1031445275242733721),(1211,47833118335007),(1212,56629010030633),(1213,3726656682439398301769),(1214,292766414929240105),(1215,8449581680389965389926),(1216,99517145063570),(1217,9445602263833748176940),(1218,1807988108998335512592),(1219,97311141642300),(1220,3911115109376611991556),(1221,106114214731830),(1222,864796144299327633),(1223,103366241099924),(1224,3984965149814423920681),(1225,486445391383207977),(1226,436884902144024605),(1227,3726571092053426774041),(1228,436884902144081945),(1229,55529364168745),(1230,1044928033423827089),(1231,4340913555048982131126227610738821),(1232,106115490078816),(1233,97318121750572),(1234,55529364168749),(1235,32988905971753),(1236,490950639540076588),(1237,1153027620029538348),(1238,71333670860272776332451884),(1239,1062975420436095020),(1240,990910679572750483),(1241,117661167190105),(1242,91812912341014),(1243,7674714822310257369228),(1244,9445795929614049419308),(1245,292766964819296303),(1246,12147900548),(1247,1482884),(1248,125905826816102),(1249,990910129817288800),(1250,2576158204948905229210320479182870),(1251,3911115109377417396240),(1252,1967554681895383379292078330855442),(1253,9445804950007913652393),(1254,8781713156154108223584),(1255,436895897662758932),(1256,56631627382820),(1257,3579060210200169652249),(1258,117110606307372),(1259,9445602263283522076716),(1260,27204003916433218269806615),(1261,15369412773),(1262,47834460618772),(1263,102258675392541),(1264,106114751733918),(1265,55314591999032214910992485),(1266,140203706007647),(1267,869295345141883030),(1268,106115691405456),(1269,4161200166),(1270,1967621539120944699269416508137492),(1271,70123933149690484916396069),(1272,70126146939164004134969480),(1273,1044961021927170212),(1274,9445804952206936621100),(1275,972895730502123622),(1276,990909029163696181),(1277,98960140623917),(1278,579422134010999906264972451885),(1279,129207985578148),(1280,59380540940324),(1281,3726679198787327926313),(1282,1044931332159897702),(1283,4021858630813608386568),(1284,1044931881915932808),(1285,990910129816936596),(1286,633895425892231583163510210656),(1287,55529297059885),(1288,572024229395619902),(1289,9445804950007443751057),(1290,3800358068347996520473),(1291,140200551866512),(1292,8707768532430694457440),(1293,999917328266346598),(1294,1062975420436652134),(1295,8560149534498828394632),(1296,1044941227764777096),(1297,69822948237334),(1298,9445881498006969508009),(1299,128657692295196),(1300,4353854988144777797654),(1301,9445732875368223940704),(1302,499958389490360388),(1303,3394597273063909433349),(1304,106115691372670),(1305,210466129132587454921537937429),(1306,7416383839136856023180),(1307,35738087759908),(1308,12953460894),(1309,1031443076219084933),(1310,129208187396292),(1311,92363003699245),(1312,1062975417483550822),(1313,11073454133),(1314,88515048620092),(1315,46733204037661),(1316,129208187142246),(1317,1044961021926908037),(1318,1031441426146426982),(1319,468396903785209861),(1320,31133566426180300218638372),(1321,3837386668332997222436),(1322,3800484172986323378212),(1323,8449401512213265662054),(1324,69218936178212807294337126),(1325,8560320691077555454089),(1326,2393470426779775550215495604109316),(1327,32439150157865),(1328,554002134774620196),(1329,125907571646597),(1330,328785314464317460),(1331,119859250946199),(1332,128655344099495),(1333,531457195314110505),(1334,292180448849497581097935249433),(1335,31435797948646747881676805),(1336,1071984266945257574),(1337,65289373713512167852105872),(1338,954878033189175392),(1339,3247009808025748152345),(1340,1062975417483559014),(1341,3246955742287815188500),(1342,3136275277845557878804),(1343,3578997135614385790996),(1344,3726656682439263985684),(1345,8227684756621756071968),(1346,31435797989182994966454308),(1347,31435797948646748888268820),(1348,3726679198787327729684),(1349,3726679198787327926301),(1350,1031441426146467993),(1351,71031697281443092557537316),(1352,7010555477762724118630),(1353,486445941273698372),(1354,414379550068875332),(1355,292768064666312729),(1356,292768064599203865),(1357,64987621689283748714471479),(1358,3579051196402905620505),(1359,129757741351014),(1360,414379000178352148),(1361,436884902009765917),(1362,122608030015634),(1363,292766964148150304),(1364,9999712309),(1365,257522661590278888780783230993),(1366,1153051260939010159),(1367,3579064713801474744345),(1368,127558718357548),(1369,463926292795432998),(1370,47832917008406),(1371,47832917008409),(1372,797228950245154824),(1373,1482810),(1374,486445391383535689),(1375,55528894308372),(1376,16624427273292065200537604),(1377,553993337607725076),(1378,3800475185030400983044),(1379,3726638666391285735444),(1380,454911396825079828),(1381,382835107532316680),(1382,1785062510947989906970636508667913),(1383,292766965087789088),(1384,31435650374687562276347921),(1385,35738087759892),(1386,32988905840665),(1387,46733271146525),(1388,9408740301982292295776),(1389,238715522013962265),(1390,905329639316308121),(1391,4353877509441516658758),(1392,213857293451268),(1393,7121298999197102243884),(1394,68916852360329179306721376),(1395,14905428604010761609250),(1396,1153027620230996128),(1397,122060287959063),(1398,15369609417),(1399,4353827965997123420182),(1400,103915995889692),(1401,55531041890309),(1402,62870636635070971071570060),(1403,1004359347591594057),(1404,125907236061286),(1405,106115691372688),(1406,8560284664479895593158),(1407,995415928669397190),(1408,1076430138118160446),(1409,1076465322825826422),(1410,131407546130650),(1411,9445777922363506688176),(1412,1044961018638311557),(1413,999917878961709203),(1414,3837377677628765667349),(1415,1783461189855322142),(1416,8560262142083443769353),(1417,571992890830872617),(1418,9445602264933595480097),(1419,567036991404983894360278106208),(1420,29318849468125857821376516),(1421,109961364119641),(1422,9445602263833278414911),(1423,46732801318941),(1424,35737685041193),(1425,294030552683181666027296840680247660978214),(1426,65288156192370657376256055),(1427,91817140273207),(1428,55529699713069),(1430,31133566484728744641896473),(1431,257522056942901639629253148693),(1432,38387305910397901178519568),(1433,65287897906425677258145847),(1434,46732801245209),(1435,1153052361323290800),(1436,95668317397088),(1437,8191327264457341984921),(1438,71335294371918992561193056),(1439,3579082731499055996953),(1440,3726688208735562776580),(1441,314472435504040252847715295253),(1442,42539758527608709396449622265197830152),(1443,140203504885856),(1444,589330793883406368461481697377),(1445,463922444504809545),(1446,30528623955072464741277704),(1447,7121204412059384684677),(1448,869299743725199456),(1449,531472588476825625),(1450,2576106197865068673442598728384516),(1451,50583374045204),(1452,1071984269093052518),(1453,292185285143085369019766980630),(1454,83017289097269),(1455,418472095956613417101620076597),(1456,65289927142860925175013524),(1457,1115663763749165848855449471942660),(1458,3136275277845490769940),(1459,314472435577831734941204127765),(1460,531457195313979417),(1461,69822948237350),(1462,12885598233),(1463,8560320691077555454084),(1464,3837170490052855488520),(1465,837725059585220637),(1466,117657945227319),(1467,486447590608248900),(1468,38385571736285695195611140),(1469,9445602263833278357649),(1470,65289373713512167852130448),(1471,9445602263834016743577),(1472,549504032638279762),(1473,4095654622002202001424),(1474,99514325671999),(1475,481919249016119338),(1476,77379369982105933885259872),(1477,14295670933),(1478,414379549934395411),(1479,436899197338689565),(1480,3800295016303744548899),(1481,1784988232429828100859858172190740),(1482,3579064689608527872017),(1483,38387305919409498479771664),(1484,499956736397221924),(1485,549504032302604307),(1486,972895730300821651),(1487,4353895527687310065702),(1488,463926291654434857),(1489,4021858630813608386630),(1490,38387305919409498815537198),(1491,1837526928593756245),(1492,463926292661215268),(1493,129757741752521),(1494,1044961021121699973),(1495,1053963823135424608),(1496,2251609940123301666887350513639463),(1497,121510329843740),(1498,15301681193),(1499,29017208385583305726230532),(1500,9445795944457926213807),(1501,3911115112128210075664),(1502,486445391383273513),(1503,140202161782880),(1504,32071499801586050615113495847228596277),(1505,103910627254313),(1506,436896998315237401),(1507,30528513220547232487645204),(1508,4501275802401184653331),(1509,481942341511651369),(1510,71939646024751076688076836),(1511,572022030439432251),(1512,436899197540278292),(1513,396363501016621075),(1514,572011034249224245),(1515,572022030170857531),(1516,7121294439514731094060),(1517,1044904939383906359),(1518,1783460091014864912),(1519,7416352317238737576038),(1520,17115027526496435249639788472753586180),(1521,572022030372134943),(1522,572024230804463647),(1523,990910679572824092),(1524,25993897523213369436422148),(1525,32644834507276465109377092),(1526,8560181062994285076582),(1527,65289890285401574774874257),(1528,7969862727489610219665),(1529,292768063391211537),(1530,88520954478620),(1531,454910295165739037),(1532,436884902009856031),(1533,292766965087592473),(1534,866587045224714681586307809300),(1535,31132533327434734136270873),(1536,3357703784915550838804),(1537,257520848017082000808675057681),(1538,572024230268117079),(1539,436884902143959069),(1540,980486899010330981967573336158),(1541,1153052361860161638),(1542,2576118577265461549768844085764100),(1543,12282249348),(1544,4021719004379605180441),(1545,3911142140323983622172),(1546,1499268),(1547,891813342875525219),(1548,125357748199465),(1549,3911101602428839280644),(1550,1148547112495464550),(1551,1153041909586640992),(1552,32439150026777),(1553,3246811622151735681029),(1554,328789163828871193),(1555,6678410487345971912789),(1556,43827914671885119255683076),(1557,972895729294246041),(1558,1026937271796539457),(1559,981886983952621701),(1560,1765446791144415257),(1561,905329638778912864),(1562,125906699329689),(1563,30528771542542450570928157),(1564,99510164889645),(1565,7859218298442515480729),(1566,9445602263833748250784),(1567,436884901942714397),(1568,1031443076219478164),(1569,534855080313171294920592531476),(1570,869299192291598432),(1571,179777265418316),(1572,9445602263833748308112),(1573,1499194),(1574,35893375125102029574022451082675167268),(1575,1765480877145907216),(1576,12215287927),(1577,1031442526463664276),(1578,51682885672982),(1579,8560320671284265689221),(1580,3246811620502199762961),(1581,117656267792439),(1583,1482806),(1584,12483289211),(1585,55528894177285),(1587,257522661147534504764931063812),(1588,292179843205784462990648688644),(1589,1967626492090138448963675242070040),(1591,436884902009823263),(1592,1031443076219314324),(1594,1044961022464073892),(1595,38387490386846387553165344),(1596,103366240927781),(1598,454910295165706265),(1599,9445602263832808652945),(1601,4685909894469522219088),(1602,4353927053985891147849),(1604,1148536116775272544),(1605,3578997142212260896793),(1606,117111478493317),(1608,7933059319031923941522),(1609,33249297426088779860983830),(1610,46733271146501),(1611,35737684910105),(1612,4686026979260921790480),(1613,4353854988144777797702),(1616,8117540287062857916569),(1617,7969961822626277163157),(1618,118761551593493),(1619,972894630655205529),(1620,120960776314901),(1621,1031443076219314329),(1624,1044928033423794309),(1626,3984965149812410720297),(1627,32988905807891),(1628,148568824678609120487421378564),(1630,32439150157844),(1632,262472608100382515613655293997),(1633,436884902009708561),(1634,140202632290494),(1635,3914970572156965780336074509975639),(1636,490950639540117548),(1637,3984965150914137309189),(1638,14646867932857311076356),(1639,729667262273962068),(1640,468396903785332753),(1641,463918594066292761),(1645,7969961822626277163154),(1646,16624242828372074685399044),(1648,35667112131297494144983062),(1649,14499555221485641965602),(1651,414379000178384921),(1652,103915996004396),(1654,105009199374361),(1655,140203102093414),(1658,7342335617775384059989),(1659,129208186880102),(1660,125908377215140),(1661,968391031362732128),(1664,32988905840659),(1665,468429892825489444),(1667,869299194304995488),(1668,119687235224578136406892576),(1669,972864940955304072),(1670,1031444725486919776),(1671,7416383844085396471847),(1672,46733606690845),(1673,25390246441303525124358148),(1674,3837377677628094578708),(1676,3579064711051420606485),(1677,968391031162069145),(1678,869295344537821337),(1679,990910129816895584),(1680,972894630990749829),(1681,572022031043543122),(1682,66469431937921276612810667208731099154),(1683,4685909893919765954589),(1684,55528894341149),(1685,32644834507274265884655636),(1686,454892702174224403),(1687,9445795941159391469737),(1688,436896998315434013),(1689,4501284809600640720922),(1691,1031417234474549380),(1692,125905424130194),(1693,105557210341405),(1694,954846687443263509),(1695,1026937276964839561),(1698,129205905178726),(1699,2089338282383681990406944527196185),(1700,905319193955827870),(1702,572022030372397118),(1703,64874877296671),(1704,8117540287061851127940),(1706,1153027620096835647),(1708,14646953510047129419780),(1710,8449545644995675234437),(1711,7416460396481895006304),(1712,1783486482649661516),(1713,100617126486118),(1714,8412688192242478907524),(1715,128657693253660),(1718,3984965149812410720301),(1719,1031441424938508390),(1720,32040260867454665727688722),(1721,31435650374687562141933576),(1722,3579091737048036646929),(1724,36876296268389996135145517),(1725,1071984266005733478),(1726,3726679198787327729689),(1727,1044961018973954181),(1729,1031433178601300070),(1731,117108861280405),(1732,1062975420436652201),(1733,6494042136800291520614),(1734,8560194579840548241553),(1735,8227819881105265115198),(1736,3837377684774920298501),(1739,95668317429856),(1740,32040113307019470459617296),(1741,409875950307147805),(1743,129758144225455),(1745,999920078253678749),(1746,129205166456876),(1748,56628540153878),(1750,38387896309796549945917471),(1751,130307497607372),(1752,15906676954),(1753,1787958191875989522),(1754,3984951630217771065385),(1755,129208187396260),(1756,819752450236145826),(1758,3579064689608527888401),(1759,572024230804963375),(1760,3837197511650619736072),(1761,1153027620096893081),(1763,486444290798067732),(1765,1031445275242299525),(1766,31435797948646747076239365),(1767,3394597273064513642521),(1768,727947130257982405570657108008),(1771,125347882672148),(1775,7969961783585560551479),(1776,797228950245154852),(1777,531454995149824019),(1780,1031430429688012966),(1781,531454995149791251),(1782,7969961822626277400728),(1783,572013781484757033),(1784,1067481769849749549),(1785,999917329072046233),(1786,7416352313939464470624),(1787,4353900032388126728239),(1791,119307280056406),(1792,100067035119783),(1794,292170473514137580156185870340),(1796,549504032302620757),(1797,3800308532599312220164),(1798,1842001386934575125),(1799,26599061575950111810437140),(1800,179772432990212),(1802,29140078272532),(1804,990910129817165977),(1805,837705268845797424),(1806,292766415063482413),(1807,571992890763812896),(1808,128657692196892),(1809,436900846807654432),(1810,15906676780),(1811,121510733455388),(1812,1026867447841759257),(1813,1031445275377049801),(1815,120960776315013),(1816,1026932878649893001),(1817,2048768509300675169246986050641941),(1819,572004985391734809),(1822,819750800968704165),(1823,32439150084125),(1826,1026937266830123033),(1827,60453338393663073563123860),(1828,571992890830938144),(1829,968391031363125350),(1830,1044961022262812836),(1831,1071965574308085862),(1834,572004985794387993),(1837,1531958),(1839,105565599014965),(1841,463926291050405933),(1843,905319193217540233),(1846,7969961797884983795848),(1847,8412688192242478907529),(1848,7711207445555250233352),(1849,106114550341785),(1852,106114751668377),(1853,9445795942808658911377),(1854,65289373781070560779034777),(1856,1648386740300103743),(1857,8560081976655387877385),(1858,8781713156152967176329),(1859,106115154387046),(1862,572010484829167686),(1863,118780872923781789647544352),(1864,1787962040972025885),(1866,99516071190556),(1867,846776246755074076),(1870,534855083412571118814423580808),(1871,99516675203221),(1872,292768063659778077),(1873,99516809379901),(1875,70124191575281692797288601),(1876,292768064196681769),(1877,1031441426146336916),(1878,7416352316139158839398),(1879,3726571101399275610120),(1880,905320293467455641),(1881,3800484182882397790244),(1883,125357748953229),(1886,119307279974484),(1887,761197407736316041),(1888,51083093344458027612405906),(1890,633895425929192633554361434208),(1891,9445795925764081000544),(1893,109958075703367),(1894,846776247090618501),(1899,4353827965996116385811),(1900,1765480330611736622),(1902,9445732885817342435424),(1903,1026922980896677941),(1904,999917329072070758),(1905,31435318297265438485520401),(1906,102258943893524),(1907,8449568162992670687328),(1908,436900846807425041),(1910,292763115857453076),(1911,8449581680390435315910),(1912,571992890361061405),(1914,3726638666391285768221),(1915,130299040931876),(1916,117108257234972),(1918,9445732883618118344800),(1919,8560081976654180712580),(1921,8412688192242479046804),(1922,633894216818887559941291032672),(1923,77379443782593027605930080),(1924,83021651206199),(1927,3800484190580187258921),(1928,7969961801734012739720),(1929,9445723876418326364256),(1930,905324141758152862),(1931,128657693253728),(1932,27807507726155288311701523),(1933,292766963879616529),(1935,68916741670850389425258649),(1936,77379960377012525682901136),(1937,7969961819877565210720),(1939,3800484178484351311913),(1940,9445804950007913455774),(1941,12550684804),(1942,108314446045346),(1943,12148031620),(1944,13422633001),(1948,46733271146515),(1950,34088551882774),(1951,30240126844950),(1952,9445732883614561083488),(1956,68916741670833345115881609),(1958,108312969625746),(1960,31435797948640151952490501),(1961,990910679572979874),(1962,68916889258320926084333709),(1963,99516876472364),(1964,106114550341728),(1968,1031441426146566313),(1969,77379443800615123703898208),(1970,98962824986669),(1972,1071984269025935462),(1973,1499188),(1974,9445804936813304217769),(1975,869298094457823328),(1976,35666558697446785790959635),(1978,77379222417164391754752096),(1979,2150175606163313090140031286509584),(1981,761200156045508710),(1984,531460494117494822),(1985,32946955232150242298314756),(1986,17614380564840611566207290790702850077),(1987,1215534909826863055775326001372958301314326532),(1988,129204898570342),(1989,7969898771131109802080),(1991,1058473471150301353),(1992,1031442526463271045),(1993,118781315487992128087465988),(1994,29139809804293),(1996,869299194305052768),(1997,571992890830938165),(1999,869299193499557984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251c21e81ed0981 0x3ce0da802b0206 0x24944ae859712d9 0x70420b87510ebe) (w 0x14fc32a8693087a 0x87c011806d0a82 0x1ac1dd8103036a 0x20244a3406b81e6)) (q (w 0x1ac079802b00db 0x1a3c03b854280d7 0x63c3f740779b46 0x1fc43f489788457) (w 0x1c3c39280018002 0x77c000434783be 0x36c44fe87068003 0xf0452c86530f26))) (q (q (w 0x1c64000440d878e 0x165c4b68347081a 0x8ac2f5800312ca 0x51c499895d120e) (w 0x3cc015821f031e 0x8c03580770c66 0x25cc18f8103036a 0x251c21e83c10776)) (q (w 0x10f468389250056 0x6d401583bb128e 0xac662894680d7 0x251a035c02300d6) (w 0x6d4081806b03da 0x316c499406b8056 0xbc2d8860100ef 0xf1c42689730782)))) (q (q (q (w 0x24ca079c10300d6 0x6b403b421f8006 0x1a8c04b8218835b 0x11bc6358ba50a2e) (w 0x46c2fa83e903be 0x32c6f984f51266 0xa42d28165023a 0x6f420b81ad0992)) (q (w 0x63c0a3897301e6 0x259c25185430e76 0xeec62884110c66 0x21344a3843d0782) (w 0x8c015806b078e 0x3312035c103036a 0x8c015894703da 0x3c0358103036a))) (q (q (w 0x28fa011c3c9078e 0x38c70a402b8852 0x34cc181817080d7 0x38c60040978806) (w 0x1b243aa86d88197 0x46e11d84c681e7 0x5967ac86b51771 0x1ec43da87390ef9)) (q (w 0x2ea20b8c6af0c1e 0x18145b041ad84da 0x9e47c141b59672 0x8662f78c3683db) (w 0x72a115c6791ec5 0xc543a841cb8cf2 0xc5641289468607 0x3440708bb31a3d))))) (q (q (q (q (w 0xd1e2728622863f 0x10361898f590981 0x7bc1f880cd0281 0xfc618f83d2819b) (w 0x2a6a207c4691bbd 0x29a41a844118f96 0x2682209c445074a 0x28342a144a38872)) (q (w 0x20242be887d15da 0x145e5ab896489d7 0x31c22b5ca5f127d 0x1d422cbc10d0c16) (w 0x2d2471e45a59c02 0x30545f6437186e2 0x19f435f85fd0a02 0x191c45b8583011e))) (q (q (w 0x1e143be8f5909ce 0x202437084ed0dc6 0x188e29087ae89cf 0x27ca329c8091711) (w 0x160473d466f851a 0xc2c5a8832a8d1f 0x19e436146939012 0x160c3da472f8c06)) (q (w 0x35e23cccafb0966 0x202478247ef8eaa 0x1e141be87088fe3 0x71e0e388f4909b) (w 0x22d630586470b5d 0x2f22295c52b0f55 0x206c4e388150612 0x9ac1d28350916f)))) (q (q (q (w 0xf441348bd89193 0x36cc66848fd8836 0x11ce239887510e6 0x46a439c0f91cd9) (w 0x25ca43ac3b31012 0x1ab43fe493d8cfe 0xf2400789350d72 0x193c1e3836f0692)) (q (w 0x54c2b68b108693 0x27dc32f811d0d42 0x17fc3958ee109fe 0x28f420a85428d73) (w 0x259e68684e10e62 0x1b724f9c7170a39 0x27622a5c5470a96 0x1cb408341d383a6))) (q (q (w 0x2efc28049d98752 0xdbc47a49fd99de 0x29a66ac8b0e941b 0x2f5a54dc95f06a9) (w 0x3b2c2e04aed8f8a 0x28cc15e86110b0e 0x239c24883e102ae 0x114c1ca8084857b)) (q (w 0x219c42d82bd1266 0x99c0c58007108e 0x241c12d841d002a 0x24cc1e28174810b) (w 0x1ccc12282471f02 0xea4042896d04fe 0x239c4e48b19120e 0x2fe451b8d11002a)))))) (q (q (q (q (q (w 0x2b4c2f58c951e72 0x107401b89730922 0x29a44dd403792ba 0x23d2042c3d112b6) (w 0x544738d110046 0x249401b893f12ba 0x10a46378084806f 0x3ce46ac83d0810b)) (q (w 0x89478841758ce2 0x14fc20a422593c2 0x38c10481a684ff 0x69c0338172857b) (w 0x13a404741a38346 0x71449a81e10e8e 0x361c1e4800f00ea 0xd421cac3c7104a))) (q (q (w 0x1d1c1bb44158636 0x1d40e281e106ef 0x361c1e4800f126a 0x397c1e3841b104a) (w 0x10ac47a8429093a 0x3c03a81c5082e 0x106c4128d870792 0x23d424e8e5f078e)) (q (w 0xdda20bc4290856 0x361c1e4800f00ea 0xc6c47a841b078e 0x164c21584171c42) (w 0x10a424e8e5f104a 0x6f450b849886ef 0x2240bf83c10832 0x388418d8377011a)))) (q (q (q (w 0xf240078075082e 0x106c41285931b0e 0x10a424e8e5f078e 0x23d4011842b11ea) (w 0x8e24e8e5f0856 0x1bfc3f38efd175d 0x25444b2867f168e 0xdde2ea85fb0bce)) (q (w 0x8542558e1f0d79 0x241a20bc9730046 0x24d46cb82911336 0xf1c1e4800f00ea) (w 0x193c011893f06de 0x544ae896d082e 0x25cc1248c9711ea 0x254409a8ad8882f))) (q (q (w 0x15f451281b2883b 0x1bfc099841d0c12 0x12c4048809902a6 0x115415d8c311972) (w 0x20f442b845108a6 0x3b7c13388110422 0x3545fd83f5146e 0x8c24e83d301ca)) (q (w 0x544ae841706ee 0x122c1a4413387f2 0xf2400789351b2e 0x4cc49f836f078e) (w 0x23d400a895d0c9e 0xd6a099c417192e 0xf4403a825b10de 0x23d449f88c106de))))) (q (q (q (q (w 0x85401184b1070a 0x150c3b98c1c8367 0x1914469854512de 0x54c32f85bb0b6e) (w 0x26477483ad065e 0x22c44628d090142 0x99c0c58cb9114e 0x540d98bf9146e)) (q (w 0xd8c2288cb70fc6 0x39410a84b10956 0x17e4248802307a6 0x197c3c388008367) (w 0x32e40488ee9011e 0x11445fc8a3704ce 0x85425884ab06c6 0x17e401183d301ca))) (q (q (w 0x24fc1b7891e8423 0x6cc32581810422 0x8c09983d301a2 0x325c47a801512ba) (w 0x25b2099c96d082e 0x8c0998181934a 0x17e44b389508267 0x4cc00a895d0bf6)) (q (w 0x84633d89728367 0x25ca1a4c0230a91 0x24d4795437793ca 0x23d21d6c3c706de) (w 0x13244fc4417992e 0x32244b284f70a32 0x105c32781b30046 0x140c4a880471e62)))) (q (q (q (w 0x544ae813312ce 0xeb41198394883b 0x2574327814706de 0x3941614233802a) (w 0x25cc4b28613083a 0x2b4c12483f104b6 0x2544119893f146e 0x544ae86d312ce)) (q (w 0x8c0998cb7082e 0x254426489f281cb 0x19cc40580a10132 0x96c48389850c26) (w 0x257451b8bf907ea 0x4cc2558363002a 0x39401182150962 0x13b42e340998366))) (q (q (w 0x389404c893f1182 0x4cc00a895d0046 0xd240428e5a8133 0x8c1e7893f196e) (w 0x11745f040858132 0x324c1b68953156e 0x1c5c0d9802316b6 0x259c4a884910692)) (q (w 0x544ae8133010a 0x52c1e940a18132 0x254402180230142 0x2574099808512ce) (w 0x13dc28c8047002a 0x8c38b83f112ca 0x2144b389510366 0x28600a895d0266))))))) (q (q (q (q (q (q (w 0x25746b78e551265 0xfc44b2802b002a 0x8c05089fd12e6 0x4cc04289670132) (w 0xae264801512ba 0x96c48387330dcd 0x8c06883d91dda 0x16cc01580990266)) (q (w 0x544ae80850c9e 0x522015c02b082e 0x16d428040858922 0x328204cc1571b06) (w 0x30b44ae40a18c16 0x4ce2fd895081cb 0xe7a0a4c73109e5 0x8c1e841b380ba))) (q (q (w 0x9261d4890a8467 0x26b2161c5f1145d 0x1cb45024349815e 0xe563998f8e86df) (w 0x3c8a1cfc72510f9 0x1f5c08543ad8c1e 0xf3e1d98a188217 0x23221ecc29711d5)) (q (w 0x17b455743f1851e 0x105e2fd8a7a87eb 0x18d217dc73305f5 0x183c379441d8b12) (w 0xc1636683048853 0x1fba215c71f120d 0x33ec3f844558fbe 0xaf631e82bc8933)))) (q (q (q (w 0x267a274c7d11a9d 0x1f4c64244f380ba 0x1261c880488a93 0x732187c365061d) (w 0x17458b41cd839e 0x11b6404846c839f 0x1c8225bc4b70f31 0x1f4446d45b78bda)) (q (w 0x49e3e981268b77 0x1faa2e3c46f12ad 0x1f5c5a945fb8f8a 0x192e3638cca8c6b) (w 0x12b22ecc7d30bb1 0x1ac40b844ad8fa6 0x193e3eb8a6c82e3 0x77a26dc72309b5))) (q (q (w 0x36b433441df8fa2 0x16e59c805a8cd3 0x14d204bc427012d 0x17fc2e645358be2) (w 0x19c640289728be3 0x25ca244c48912e5 0x22644b9467b8fee 0x1ac63bf89728cff)) (q (w 0x25ca35ec78712e5 0x1a2c4b9447d88fa 0x1a1634289728d17 0x25ca247c48f12e5) (w 0x121c4b94485890a 0x12362468972890f 0x25ca245c48b12e5 0x1e244b946cd8f16))))) (q (q (q (q (w 0x1bfe40389728de7 0x25ca341c68312e5 0x1fec4b947218ffe 0x1dfe3fe89728e8f) (w 0x25ca3c3c7f912e5 0x1f8c34847899002 0x12563f184948d23 0x1a323c5c7e30f1d)) (q (w 0x1f8c24d468d8fc6 0x60e0c188f48937 0x23d20d5c1ab11e9 0x6c447a417f82fe) (w 0x61e0c388f48363 0x23d203cc07911e9 0x3dc47a40ff81fe 0x111e22388f481ef))) (q (q (w 0x23d221ec43d11e9 0x8c447a422d845a 0x6ee0dd88f48463 0x23d20d4c1a911e9) (w 0x44447a410f821e 0x40e08188f48223 0x23d203ac07511e9 0x1c447a41b7836e)) (q (w 0x88611088f480e3 0x23d2324c64911e9 0x70447a42238446 0x7160e288f48383) (w 0x23d20dfc1bf11e9 0x6f447a41c38386 0x1ee0c7807a837b 0x195a03fc18f00fd)))) (q (q (q (w 0x63c2214657831e 0x19660c786588887 0x15220c7c18f047d 0x8fe3b7867f0d8e) (w 0x27d23c7c6bd0e8d 0xed47b6479987d6 0x3b74111808e8fa3 0x1a0c04742238d7e)) (q (w 0x268c1648ea68fa7 0x2ae12d82770156 0x14023ebc2a91bc5 0x1bcc3c3870d127a) (w 0x154081816c8fbf 0x14262c3850880ab 0x173c346c1f10d19 0x16ae2d5883a8b9f))) (q (q (w 0x16b23f1c74d06b5 0x1d1a3f3cef91766 0x389c2d747ef8912 0x122c24482d48fef) (w 0x1fe677c8a0a8913 0x3be43fdcbb30b5d 0xd3420c47fd8c16 0x1cac08f47ff8386)) (q (w 0x197c08e8a1a823f 0x17f449e85cc9003 0x201e33f8e4e900b 0x222241dc72b1425) (w 0x1612423c36d145a 0xa9c0c640a7814e 0x131a42bc1bd06b6 0x21f61d98867845a)))))) (q (q (q (q (q (w 0x18fc03484cd0aa9 0x1a3477040698eae 0x34fc298468d9c96 0x1f645dd45318a52) (w 0x32f2350c6a11c46 0xc8c0c4489981d2 0x7a20c4c541011a 0x9b454341e983e2)) (q (w 0xef416a4323899e 0x19c43a384851193 0x121c3a348d38cfe 0x236e33f86711472) (w 0x111c32c86b50989 0xef416a837d097e 0x147c5f648eb8f66 0x12fa28fc97f149a))) (q (q (w 0x161428f8df104d6 0x96416a808b06fa 0x15043d987ad0c8e 0x111c25f42d591d6) (w 0x286c62d451f8cae 0x27a41be849b03de 0x18ac469883b0a3e 0x2c4263451f9266)) (q (w 0x195c223851f0b0a 0x2c616a88eb0f66 0x126c0f785cd1ed1 0x1abc26289e906fa) (w 0x2c42be86b50b06 0x1ecc46988eb0c56 0xb5667389648163 0x38dc4b2451f91ce)))) (q (q (q (w 0x239c4998657927e 0x3a5472383de91d7 0x23ac47ac1f30852 0x131c1d983a31472) (w 0x1a4c2518809046a 0x1cac299490b8656 0x111c349491f8afa 0x255e518877e926b)) (q (w 0x12cc2c1878b0f65 0x196a4b7cafb08fe 0x7d430581b10c5a 0x23d451c41b18d86) (w 0x111c19584c70746 0x30ac34841f58476 0x12042c186c30c56 0x202411d8a3115f6))) (q (q (w 0x25ce35e872091eb 0x28c4262878d0d52 0xb2c17b497f9012 0x160c030499f8e5a) (w 0x1e1a4d6c7b305fe 0x307c2a149bb829a 0x7cc79449c9829a 0x1cb43c387470d4e)) (q (w 0x58c302814493cb 0x14c17a803102da 0x20244e549f38012 0x196a4e5c7370afa) (w 0x23a4fcc4471e3e 0x196a4fec487090a 0x8ec22389f90c16 0x111c26349f990ea))))) (q (q (q (q (w 0x37c41474a05846a 0x1644fe4a13852e 0x285e1c0878b05fa 0x2dba50ccf590651) (w 0xbfc75880530b2e 0x57c472865a8b2f 0x24c2472c10d1d2a 0x253437b86c70f72)) (q (w 0x6c422884950cfe 0x1dbc2b286c302b6 0x59a0adc7950f26 0x24bc0ad86a503e2) (w 0x23941ef81b5087e 0x154c16f8059011e 0x1e4c3c885651426 0xcec71287950e96))) (q (q (w 0x251a0adc2a91672 0x19fc32381b181ca 0x15940ad82d90a86 0x56e19d8e250e96) (w 0xb6648380b91265 0x240c47f85d911f5 0x24ac55e8930887f 0x19fc482843f0172)) (q (w 0x1814307895d0362 0x10fe3b785d50c16 0x1256361862b0a85 0x1e4c2b28753087e) (w 0xcec71287950e96 0x154e50982f6887f 0x159459c815b087e 0x56e3cb874b0f22)))) (q (q (q (w 0xdfc3c2855305b1 0x1e443b7856502b6 0x1e120adc7970e96 0x19fa21fc76f05b2) (w 0x5407288d511f2 0x236444f89470ede 0x28642a1864712ba 0x38943a58565087e)) (q (w 0x191c18a443f82b6 0x154c1bf8a190a86 0x1e442b2815b087e 0x12520adc7970e96) (w 0xee40ad443f8baa 0x1256135869282b7 0x1d2c3c88a130b2d 0xb6433f45538f2e))) (q (q (w 0x107a352c3e10ede 0x1a944a387b9885a 0x37c42a98c5f0b26 0x289c2b2874b02b6) (w 0x296c0b146a58e96 0x7bc5ab80d11c8e 0xb6433f849b12ca 0x18ac36184290c0a)) (q (w 0x3e7c32d83811ed6 0x1a942518a050476 0x1dbc1e686330b26 0x1e543cb87930f22) (w 0x1d2c0ad8df10aa6 0x2ebc4ae45538aca 0x154e3a585650aa6 0x1d2c352c565175d)))))))) (q (q (q (q (q (q (q (w 0xb6c6f482d8913f 0x1dbc4bf86bd0cfe 0x15940ad8df10f2e 0xefc4de800b0e96) (w 0x239c07185a28f2f 0x1e2c21f8af90992 0x25743ca86331eb2 0x19241df89bd0542)) (q (w 0x154c44f87930a86 0x1d2c2b2815b1be2 0x2e462f443f8f2e 0x1e146f48793920e) (w 0x37c43b7843f06fe 0x56e3a5856502b6 0xc5221fcb6d11cd 0x56e2a9889f02b6))) (q (q (w 0x39420f842d1c49 0x24cc1dd85ba8aa7 0xdf47cf81410f06 0x234c46482a9011a) (w 0x29246a287a50e5a 0x1b720a0c3b90d4a 0x16ee483896d04da 0x3c08a85b10992)) (q (w 0x1cb428085fd077a 0x1d7c3a9870f0e56 0x1e5e0a086a507d6 0x2884058cdb90161) (w 0x3c08a8e6f1e06 0x202428085fd04b2 0x272c12c80b08f4b 0x5043cb87070f4a)))) (q (q (q (w 0x1d7c404815b0aca 0x2c61df83b90d4a 0xbfc57c80291359 0x1da45098df10b2e) (w 0x1ecc32d86b50a82 0x15941d989cb140a 0x506058880902b6 0x5b447580cd0b99)) (q (w 0x2be45b780290066 0x1db44fe8afb07b6 0x1da426384c50cb6 0x1ad42c186af140a) (w 0x2c42b287a70d4e 0x1c1a066c4a31012 0x2dbc00583b91b72 0x1ecc0a080b113b6))) (q (q (w 0xf6e0ad8809019a 0x241c4b68db512a1 0x1ecc31083db0d4b 0x25740ad8753019a) (w 0x3360a088090162 0x5064b485ef11b9 0x128c27583b911d5 0x15943af89c916b2)) (q (w 0x236a1edc72b02b6 0x1db432d84471216 0x1ecc31083db0932 0x56c2b2857d0e56) (w 0x371a1edc0b11012 0x239c4b6895101c6 0xcec3a9864909d7 0x33439285651be2))))) (q (q (q (q (w 0x150c058895d07b6 0x1a941f546b58aca 0x334392872d0d6a 0x1d4c058895d07b6) (w 0x2c43a981fe8163 0x2c438b8950819b 0x24ec58489ac83ff 0x20241d98733052e)) (q (w 0x241c29a8c5e87b7 0x7fc1ed88e712a2 0x2c40ad80cd1c4a 0x24cc2348404819b) (w 0x1f7426681730772 0x128c49f89df0dae 0x2804010873b04ca 0x150c437894d0d8e))) (q (q (w 0x239c6d8896d12a2 0x191c5d985650ea6 0x33605880cd12ba 0x284c0ffc7330b2d) (w 0x2eba1edc5410eda 0xf6c32d89f90ebe 0x20242b283b3140a 0x264c4b643db8676)) (q (w 0x24fc6f78932880b 0xf6c48383b90a6b 0x2c440480cd1166 0xf6e2028906819b) (w 0xfac2a145978ea6 0x272c05885650b2e 0x165e4b3864702b6 0x257235acdef127d)))) (q (q (q (w 0x191c324876995ae 0x1aa44b98f588f2f 0x24f41a247a59012 0xaec2c78f708f4f) (w 0x9e44628859102a 0x2804123836d0ef6 0x179455984f70a92 0x1b1c3e387a712ca)) (q (w 0x254448389e50a06 0x1cec3a5814d0ea6 0x21bc4b685651be2 0x24f43c342bb8c8e) (w 0x1b742868ade913f 0xaa432f82e91322 0x17944c987df0f0e 0x9b444f89650f92))) (q (q (w 0x150c437896d0e96 0x191c15d8c1912a2 0xaee0a685650ea6 0x1c742f784cf17d5) (w 0x23264a8896d12ba 0xaee3a986330576 0x2494324842f0f2d 0xaec712815b1b62)) (q (w 0x36c4323895c8f2f 0x1d0c17848d38576 0x2b14577854903b6 0x7406d8b4b0996) (w 0x2d5c2c38a9509ee 0x1f1c4a889650bde 0x185c3248c1f113e 0x234c3cb814d0c66)))))) (q (q (q (q (q (w 0xaec3af85650a86 0xbc62b28dae8577 0x12167ac84850f49 0x1d4c395873707b5) (w 0x9541f582f10576 0x1b0c304831487b7 0x1f443418721015e 0x2be2be814d120e)) (q (w 0x141405782ef120d 0xaec2be814d0f66 0x2bc4f28906815f 0x9b417340af829a) (w 0xaa45da83eb12da 0x5343d983850e0e 0x2bc20282bb0afa 0x1c82057c3eb0ea6))) (q (q (w 0xedc51c89fd0d06 0x9541ed87b3015e 0xbc415d857d029a 0x9561038bb2815f) (w 0x534057862b0f0d 0x2c14057c14d113e 0x239c2c38dce85e3 0x25743198965124a)) (q (w 0x121439786c30baa 0x191c0ad857d128e 0xaec178862b0852 0x20940a680af0d7a) (w 0xbc431586470852 0x53415d80af0d7a 0x7dc575814e815f 0x18ac16a86030e5e)))) (q (q (q (w 0x17cc32480e30afa 0x191c4ae88e70c66 0x249458f8e2485ab 0x257421f80cd1192) (w 0x2bc3a9863305aa 0x249216ac6490c8e 0x389405780cd163e 0x232471287b9128e)) (q (w 0x191c05787530c66 0x8ec51542f18c92 0x18ac4ae894705e2 0x2bc32386490aa6) (w 0x19242a9806d05aa 0x2ce2036c0af0c8e 0xb5602f8c3b06de 0x2f9415fc45f057d))) (q (q (w 0x2a9c78d8ea105ce 0x251c216838d1626 0x1ef46948925019a 0x9b44c984571322) (w 0x21bc05787c5120e 0x2ecc4b689510e3a 0x1d4c0368db11192 0x1cb467b42f18c66)) (q (w 0xee40868dec86df 0x12a21edc5fd0b62 0x306c3e785490fd2 0x12636385e50092) (w 0xe9c4b283db1249 0x99426484cd0092 0x1b1c500864b0dae 0x1c7439d836f0a06))))) (q (q (q (q (w 0x814473404992a2 0xee4068810d1266 0x1ddc26485fd0b62 0x1b5c4b2850b0a1a) (w 0x1b1c5598b9f0dee 0xf9a102c7c50e3a 0x994102436f88be 0xe9c500864b124a)) (q (w 0xaa41b789331f12 0x1f144a3842d0092 0x2492024c9510e3a 0xbc402480cd1a52) (w 0x1d4c31988c91766 0x36c44b6886f015e 0x1262b2806d0a86 0x36c44b6826d07a1))) (q (q (w 0x196c2cb8925085e 0x1244e5890710de 0x159403685430e96 0x81659a8924819b) (w 0x9b43a989930162 0x1d2c02489cb120e 0x36c44b685650a86 0x2ecc4ae806d10de)) (q (w 0x33d44b240b1819a 0x264c39584990a62 0xbc64ae896d0afa 0x176c4b28a010931) (w 0x183c361865f05e2 0x8d44ae80b111ce 0x241c13680cd1766 0x1f143a988091396)))) (q (q (q (w 0x36c44b6886f015e 0x159403685430e96 0xafa058c0490afa 0x2c4c75082e708ae) (w 0x2804258820b03f6 0x10b438f826d071a 0x7ee5948924819b 0x1c44549420b85aa)) (q (w 0x17c29984c90416 0x241c39b86090afa 0x251c0728bb3019a 0x21bc6d8896d0162) (w 0x1243a980af00da 0x69c05d88148093 0xe4419b881b034a 0x99413c846108c6))) (q (q (w 0x10b450084ab0962 0x3e2472489328177 0x12447382070176 0x2ecc21680cd120e) (w 0x25b4058894701ca 0x1b46d8854310de 0x18cc3a98565015e 0x1eb435987ae8093)) (q (w 0x117c4c3806d8092 0x1df43968f891266 0x2c632686470a86 0x182c086803902d9) (w 0x3bc447382ed124a 0xe3425881f7040e 0x2c4483842b04da 0x347462240b19766))))))) (q (q (q (q (q (q (w 0x266c33589248177 0x30944738d450a02 0x254436982e70552 0x2492066c26d0e3e) (w 0x228c4738f1f1336 0x6964a886d309ea 0x2dac49288b3127d 0x2bec7cf41a7934e)) (q (w 0x149447381a71266 0x1abc0d28d450552 0x5943d8856d0b06 0x254413680cd070a) (w 0x2c44a38809023e 0x193432385430efa 0x1cb44e640cd8092 0x2c44a380cd120e))) (q (q (w 0x191c2a1877d0092 0x128c4a340b18c9a 0x10bc4ef842d124a 0x1ec2058cbb30162) (w 0x1fbc19040cd919e 0x1d446cf8e0104ae 0x279408f87470fbe 0x150c3be80b1029a)) (q (w 0x2c6024864d0c8e 0x69654a889f12c9 0x47c4a885ef099e 0x25740248633029a) (w 0x7b458641a78162 0x166c2d185890b16 0x232438e85ef099e 0x251c404811f12a2)))) (q (q (q (w 0x12431981a701ca 0x69e058895d0da6 0x239c17680391abd 0x9b45ab80d101c6) (w 0x259448383850e3e 0x1cac24c83cf0f6a 0x289c10c89510afa 0x1df407289471012)) (q (w 0x2c44ae81a70cfe 0x2c636980490c66 0x24fa0d3c76f0f25 0xf044c488e70196) (w 0x24cc15482ad1a3a 0xe1451c8a5505ce 0x24a449281a70f62 0x1d543ab84d717ee))) (q (q (w 0x251c388899313a2 0x9b4369859301ca 0x1dbc59b41a7920e 0x3dd42a182d91472) (w 0x259411d872f075a 0x17542f985db11ce 0x251c40483cf034e 0x1b4c024863301ca)) (q (w 0x289c2c9857d0162 0x1ec41b98720834f 0x259449e84290d7a 0x15f42f985db11ce) (w 0x13d4626420b829a 0x1dec47387730c1e 0x204424b88c301c6 0x1d5c15682b11312))))) (q (q (q (q (w 0x264c2d08bcb05ce 0x1cdc1c2890704da 0x15f436387ab0f62 0x2c43888929029a) (w 0x1240d3820b144e 0x2bf4298420b8c66 0x183c301851e857f 0xe344bf894685ab)) (q (w 0x241c16c826d189a 0xb5415f87370f36 0x82c3b7877309ea 0x1b4c3198a27034e) (w 0x15f405886c70e22 0x297c62541a78b26 0xb5649a89250417 0x1ac416c80e5128e))) (q (q (w 0xbc648386d30ede 0x9b42be838d1899 0x24cc1c28a528643 0x1c4417882d50f62) (w 0x2024483826d0b26 0x1c44190894705ab 0x1cdc483857d0d8e 0x53449e86c285e3)) (q (w 0x251c18a80e517ea 0xbc428282d50643 0x164c2be86d30e6e 0xc841e782d485e3) (w 0x12417882bf0a0a 0x196c2be80b10da6 0x164c0d3853f0a82 0x249449a8932857f)))) (q (q (q (w 0x161c4838dcf0076 0xc544738965079e 0xafc2ea860f0c06 0x69c29f85410cb6) (w 0x2c402486330b26 0x1a4424084c4834f 0x1dbc35886c305b2 0x31341c287b102ca)) (q (w 0x15f436387110092 0x193432385430c12 0x241c13681a712ba 0xafe05885051012) (w 0x2b6c48342d592a2 0x2ecc72242f191ce 0x239c48386d305e2 0xafc30480cc85e3))) (q (q (w 0x33640480490afa 0x1dbc066871b12a1 0x241c136893305b2 0x1312066c8e70162) (w 0xe143498165096e 0x191c066854305da 0x6b4023895d0c9a 0x1b4c02489510e72)) (q (w 0x241c136871f1012 0x3daa0b2c8e70162 0x69c4ae80cd05e2 0x2ab416c40cd82ca) (w 0xb547ba83ad1472 0x124283857d0c1e 0x59605880cd1012 0x1a9c51c813b0b99)))))) (q (q (q (q (q (w 0x1dbc4b287ab0f5a 0x12449982d91e1e 0x1ce44a889071012 0x311215fc60b0da6) (w 0xafc6e184b71cfa 0x1ce40d6895d0c16 0x124058816512a2 0x8ec48388090da6)) (q (w 0x2b244b240cd819a 0x110c653895d0b9a 0x59c06881bb12b2 0x1b4c0f9847b03de) (w 0x21d402483cf12a2 0x202406683b3098a 0x8644ae41658476 0x26944928ca7088e))) (q (q (w 0xb564b689510836 0x1ec4928a4306a9 0x13c416a84490676 0x106c319873313e6) (w 0xdf42bd83e1098e 0x23c1c087ad06f2 0x202411d84c50b06 0x51216aca390092)) (q (w 0x160c16a8b7d14e6 0x19ea0a2c3e10476 0x1b0c3d8862b0d22 0x23d449942d58092) (w 0x28e426282d5028a 0x25b20a2c23b1012 0x6e416c80cd0e4a 0xe04047849b13ae)))) (q (q (q (w 0x1ed43d8893d0ede 0x8ec40480490d86 0x2df20dccc451472 0x27f411d89331e12) (w 0x6e42c189e9127e 0x1722178cc451e46 0xe043d6872d0a06 0x6e43538583011e)) (q (w 0xecc2628049079e 0x6e602e823b1012 0x6e40f981ef0b99 0x8ec40483b3098a) (w 0x3441e989248373 0x7bc0b281670676 0x1241e781b9028a 0x8ec40483b3098a))) (q (q (w 0x5964b688750836 0x18144ae897b12c9 0x18cc0b285d50c16 0x25b402483cf12a2) (w 0x6e62d486e082cb 0x1bac40582970885 0x59c0dd81b914ea 0x27a41c0849b03de)) (q (w 0x1abc4e68c5713fa 0x59469787330b06 0xecc43a805d098a 0x59611d88090092) (w 0x5160b282f10289 0x107c20d802312d5 0x246b241b981ca 0x1084522816c852f))))) (q (q (q (q (w 0x24fc493800f0052 0xeec1de85b10ffa 0x6e4086860b0772 0x239a190c3bf05e3) (w 0xcde0fb82071876 0xa741b7cb850955 0x44c2264373866e 0xe9e483895106e6)) (q (w 0x239c10a86090ff5 0xdbc0fb8c3b075b 0x25441b98113074e 0x39438f871d120e) (w 0x44c1d6436f92da 0x12ac0fb83371876 0x2e2c2264337970a 0xcde072833706e7))) (q (q (w 0xc321d3c3730955 0x374415b8745065a 0x2aec5b586d110f2 0x206c417885910be) (w 0xee449985c709d2 0x3941d384a5013a 0x25443e282dd12da 0x12a204ecb85066e)) (q (w 0x71a196c373170a 0x27419643379d6e 0x103c55d409d81ca 0xc196c9650c02) (w 0xdce07283b91266 0xdcc305829705e1 0xa5e28380e5021a 0x27443368545108d)))) (q (q (q (w 0x259426484f10a4a 0x347c2d9825b0536 0x44c5788bb307be 0x1f7454c8aed0fda) (w 0x3abc28380e508b2 0x25b414b88e7008e 0x2743e2836f120e 0x81c20b42f19576)) (q (w 0x3d5a1b7c0d10226 0xe9e1ef8373877e 0xbc45c289990836 0x239c0238eaf06de) (w 0x241c4b680e5052e 0x1a845084297813a 0xbc63e28d4d0cce 0x17fc1b7cd21137d))) (q (q (w 0x2fcc1788965075b 0x2e1410a85f912a2 0x1b1c2828c4c85e3 0x101608987fa87b7) (w 0xbc4210c60906dd 0x27448380e511ce 0x1a32178c29712a2 0xc4b283bb0d6a)) (q (w 0x18343fb83b91266 0x30fc55d442b821a 0xc842158c5f089b 0x241c14b895105e2) (w 0x230204ec0e5013a 0x17f42d54297991a 0xcde19b87e685e3 0x266a0c8c1911249))))))))) (q (q (q (q (q (q (q (q (w 0x644625442b8046 0x24940118f9b1266 0x254a22bc09d0323 0x1b1c55985490eee) (w 0x32e42fb8f6e88b3 0x11241e8826717d2 0xe24507836903ae 0x32dc22c83c1127e)) (q (w 0x251c1f0805d11ce 0x1b1c6c882dd08ae 0x349222cc49112da 0x35346b9845f899a) (w 0x10c08e87830922 0x140c2488e0b07d2 0x16d43638d910a0e 0x118e7aa81c688c3))) (q (q (w 0x11ee5d985fd046a 0x15cc6b9832f08bd 0x313c021847b0426 0x141c24885b508c2) (w 0xcbe07080d10d8e 0x13dc094809f189d 0x11241978965156e 0x3840c588171022)) (q (w 0x115c4a38133196e 0x1b1c6c8895d0a0e 0xf4413389a507a6 0xc43a409f92da) (w 0x118675b85b088bf 0x2fc4250808f0732 0x239c22f89650c02 0x2d0c49f809f025a)))) (q (q (q (w 0x26941e880d104b6 0x251c22c893307a6 0x141c248896d08ae 0x39bc6c5409f92ba) (w 0x18045f884a1011e 0x117c4b24459874a 0x96c5a1812d08b2 0xf4c4d283d101a2)) (q (w 0x115c4a3805d1266 0x2b9a22fc49112da 0x99c2378f3f000e 0xf4455b812918c6) (w 0xf140f14485996e 0x2d9c22883f7097a 0x283c16583a50892 0x24fc1c483d307a2))) (q (q (w 0x259424289330782 0x25b416e8457128e 0x27c22f88e70922 0x32e20f1c50712ba) (w 0x75e248836903ae 0x1fb428c87d91ae1 0xfa46a6836d0296 0x8046278cb913d6)) (q (w 0x75c49f83c11266 0x384224847b0f76 0x115c4a383d301a2 0x13f440882770266) (w 0x32dc133881d110a 0x141c4ae845f11ce 0x16d44b6827b0922 0x27e1e8809f03c6))))) (q (q (q (q (w 0x2d0c2288bc1127d 0x112449983a5097a 0x3bc02e8277045a 0xf4c47383d101a2) (w 0x115c4a3809f101a 0x239a04fc49112da 0x75e1d2880d1d62 0x24fa0f1ceb112a1)) (q (w 0xda622889e916ce 0x1b1c37c800309f1 0x352478a82c91266 0x24ca1b6c2a912a2) (w 0x12f4228848113d6 0xbdc154836d0442 0x96c4a884910e6e 0xdb613b8449074a))) (q (q (w 0x71c25e807106d1 0xe941b68bb3046a 0xf4c0eb895d01a2 0x11244a8825b0922) (w 0x1d446041d784ee 0x383444281d686d3 0xf4c0f188e701c2 0x9dc1d2826704b6)) (q (w 0x115c04f83d1128e 0xaa456e409f92da 0x181c0b4811d1e7e 0x17c6af800312ca) (w 0x17449983d501a2 0x75e26485b082d3 0x25942b781af0c02 0x17d40018d191a4e)))) (q (q (q (w 0x65c068805d1266 0x3ac077895d10ea 0x25441ea841b01b2 0xc75e419782d2) (w 0x4740b388750bd2 0xf54068845107d2 0x5a44a8805d1266 0x65c1168d070922)) (q (w 0x11dc24941978836 0xc7420c41e388a2 0x44407f81a9001e 0x63e045808d031e) (w 0xf34064c0c9022d 0x12f40c7808f0442 0xbd44af872c822f 0x45c018802505fe))) (q (q (w 0x23c1e081e10832 0x1cb208bc4bd031e 0x63c72d83e105b6 0x2c0188051169e) (w 0xf3408b82310192 0xf1c667400b897a 0x25747cc800b01f6 0x25745c589250766)) (q (w 0x2f7c6588d368017 0x37d4063811d136a 0x24cc307823b1abe 0x312a028c05f1242) (w 0x45e47380c99842 0x40c0e3418f80ba 0x1bfc262410380ea 0x3d5c1ef41a99462)))))) (q (q (q (q (q (w 0x96c309431d84d6 0xfe45b9896d1c7e 0xf0449f805d120e 0xee4492822d08bf) (w 0xee422f8924890b 0x112431084bc8927 0x12162428afb0926 0x124e33f86710e8d)) (q (w 0x17424bc20b120d 0x13a61dc8925094b 0x297c7b54485890a 0xedc33884c48a17) (w 0x121411b8a310a3f 0x4446b381c6846f 0x1564447835a8a63 0x1402037c06f0aca))) (q (q (w 0x1c32299c705113e 0x24922a2c6f30b4a 0x13e43b945538056 0x8542fe89648acb) (w 0x24cc22984ab156e 0x257471783b9127e 0xef41df800f002a 0x154c1dd849d11e6)) (q (w 0x81c57881c68b43 0x26343bf420783ee 0x17f455281e10486 0x106c4b281c7038a) (w 0x114c2558ab71532 0x81c49f809d1266 0x38bc1dc83bb0b42 0x372c2d984e31d6e)))) (q (q (q (w 0x24440a383bf001e 0xef424e801512ba 0x2aec2a941e18aa6 0x5342298998840f) (w 0x3d34751809d1266 0x24446e585b3040e 0xef41df800f03c2 0x154c1dc801512ba)) (q (w 0x266454b8bb2813b 0x78604e801512ba 0x544ae821504a9 0x8562b1893e840f) (w 0x154c1dc83bb03c2 0xe143f1835083c3 0x2a643f984af00ea 0x81c00a893f042a))) (q (q (w 0x2741dc83bb0836 0xefc007829b03c2 0x24ca0f0c553077a 0x8542554243987e) (w 0x81c0f0849d11e6 0x154c1dd83b9013a 0x10dc6668bdc813b 0x29ac183825d1726)) (q (w 0x27f424941e184da 0x5cc3f08d32840f 0x15bc03442559312 0x13f4568895080d3) (w 0x3e4c43f89651c96 0x4a408e83e30566 0x2b04535893e8537 0x9c413089250776))))) (q (q (q (q (w 0x2cb472543518022 0x4a44b2811d12a2 0x136c7a88cdc88a7 0x484092812905d2) (w 0x26fc4924125808e 0x114c092827106a2 0x852174c9070f96 0x8c3f24351878e)) (q (w 0x12c4774898488a7 0x105429844af8bea 0x28341a8800f00ea 0x12bc4d181f7041e) (w 0x2e7432f868b04b6 0x24943008df30466 0x117422983bb006e 0x241c0ab8933042a))) (q (q (w 0x1e221a8c45712ca 0x3b8a20ac3f70a6e 0x3d440d8aa30ae6 0x8cc6c883d30316) (w 0xeec2e089250b1e 0x11741f182b708a6 0x1dbc20a8933042a 0x2acc27b82a90ee6)) (q (w 0x11440a383510bb2 0x17d404986d308ae 0x1b1c6fb85070a06 0xb021a8c7110f8e) (w 0xb061a888e70056 0xdba1a8c09d11cd 0x10b474b436f8c1a 0x21240bd44158836)))) (q (q (q (w 0xe4441983190b3a 0x2b3c258845d08b6 0x2574107863d0956 0x5ee068810d1d2a) (w 0x55a18cc3851d61 0x17ac0bd8933184e 0x371a0bdc10d12ba 0x2a1c2cf858b03da)) (q (w 0x864267871d0c72 0x7fc4a8896d0bde 0x257474a80d11d62 0x7fe07c8981021a) (w 0x167c35f85871bfd 0x17bc10c84cf0c66 0x25b43998b6e8723 0x10a44a8839108a7))) (q (q (w 0xed41d08683044e 0x424068814d03fe 0x2604086895d1d2a 0x1a0c2e5439181f2) (w 0x5ec1c843a18c0a 0x1ee407c8981082a 0x24ca0bdce95021a 0xe463e487cb02ae)) (q (w 0x5ec4a383b303fd 0x254410c845283ff 0xecc0ff8eb10c7a 0x4244c0817b128e) (w 0x4344ae8e9501f2 0x11443b8874682f7 0x277c18484030e92 0x1e843e08989127e))))))) (q (q (q (q (q (q (w 0x2b0c49487530f22 0x13443748bd10b3a 0x1c944e784c90996 0x3c122828d0776) (w 0x34431e810901f2 0x3a54086895d0bd6 0xc8e391832283ff 0x25b414681ff16dd)) (q (w 0x3c06889510646 0x5ec483810901f2 0x3e6086895d0bd6 0xf62084cbad137d) (w 0xf1441441ff8766 0x114e2c087b08807 0x175a265c5e11905 0x210c09844db9b5a))) (q (q (w 0x1b3c63444e3910a 0x293c27184f90df2 0x138e38c82b31bd6 0x14c611d88090d85) (w 0xf7c0bb81b70b5d 0x8f463f41b7852a 0x154e118808e8a6f 0x88411887631891)) (q (w 0x160c10345639306 0x6f22c0c67f0f66 0xaac4c4458f8306 0x16960208e048b43) (w 0x16a63b780b90cfd 0x31121cbc5c7072d 0x16ae33887210d06 0x28e22e0c67b0d81)))) (q (q (q (w 0x8b426084c7090e 0x1b122e3c671088e 0x28e45bd42d585aa 0x52e0a585a48b97) (w 0x7f22d2c21112ad 0x2a820fec1a108ca 0x11f43a3446581d2 0x176615b8b908baf)) (q (w 0x20540fb81191719 0x97c566881b1596 0x17e40a38b9504de 0x29a208cc0e90b26) (w 0x8cc22e80d901d6 0x1796011820d07a6 0xcda2fbc6210985 0xcde5d9860b1df2))) (q (q (w 0x1d8a324c17f0ffd 0x192e26384c1090e 0x6f2335c317001d 0x106418b834d05e6) (w 0x112425e876302fe 0x1bc33542f3845a 0x61c0c186550ec2 0x1be03881c7037a)) (q (w 0x27f21a6c0231f35 0x1302335c45116be 0x8d437f847d087a 0x160637f85808d17) (w 0x324a350c3b30e5a 0x4a455b84f71d02 0x1ace49e8b3a8d5f 0x10a235ac13d1009))))) (q (q (q (q (w 0xe741d786cf8d06 0x255c49e8142873b 0x8a47ac89e7078a 0x81a0a1c6ff00ba) (w 0x1e3a3a4c6711076 0x214413e47618916 0x6c3658e33101e 0x371c36e86d716ee)) (q (w 0x6e2f784cf0e3a 0x1242a186b113e9 0x1b14341821106b2 0x53413ec57d0d86) (w 0x283461781be86b3 0x3adc27886830422 0x1de478986bf066e 0x3be45d98bf5029a))) (q (q (w 0x251a3c1c60b0fce 0x24923c7c96d0856 0x692202c60b080a 0xd7c32e41a58c66) (w 0xb9c62a883f10ba 0x186445e88b91f02 0x1c34609875d0552 0x1b6c3de86c90d96)) (q (w 0x1f2454a88870aa2 0x5b430289650a02 0x71c038807500c6 0x19fc1dd893f034a) (w 0x2fd40a38ba9150e 0x2bc474a814d0e3e 0x31e44a885ef099e 0x18e5788e9512da)))) (q (q (q (w 0x2494031860f04f9 0x1e3c202895d029a 0x18e4838bf5128e 0x8442808a8f0a85) (w 0x53435f8f13127a 0xb9c154870c834b 0x19fc0d286050a02 0x1c7c4a881ad0162)) (q (w 0x69c36241a584da 0x5340d2860f0afa 0x243b08aa4834b 0x1a0c27881bf011e) (w 0x1afc7898eb70b06 0x182c3f387790d8a 0x6944ae8bb31df2 0x25b40a68947071a))) (q (q (w 0x18e483806317ea 0x160c3418761011d 0x6960a686c50d7e 0xe9a0d6c48f0e41) (w 0x239a13ecaf10226 0x257413e89250056 0x9f60318947087e 0x16ba1afc3851799)) (q (w 0x44c4cb89510c12 0x544ae8bb3124a 0x251c1c688e70056 0x241c031896d04fa) (w 0x9f6307874080c7 0x1e62046c08d0d9d 0xe9e35886830d4e 0x6b2202c6b1113d)))))) (q (q (q (q (q (w 0x9c44a141ad8d7a 0x25b4031892512ba 0x15846f8443f928e 0x1cac48f8cf7023e) (w 0x67454a448f8cfe 0x15862ed84cf1592 0x147230cc4510e8d 0x129c1c982e50aee)) (q (w 0x98440a88970c32 0x36c0768199035e 0x2b2411f8a951b36 0x176c2c38ef5099e) (w 0x1aea14ec71f053a 0xe4e057886f0422 0x176c3e486bd00b5 0x129e1c989f480b7))) (q (q (w 0xaa401c83db091d 0x9b41c682e705da 0x15f4046805b094e 0x259414e89510c1e) (w 0x140a02dc96d0e3e 0x19fc16c8b3b0852 0x181449e876f0d7a 0x251c031805b113e)) (q (w 0x239c0a6843f12ba 0x16e4a3895d002a 0x2ce44a88f170ef1 0x53435886bd047e) (w 0x24942e8899a853b 0x18e4b6894700c6 0x140439c85450a85 0x1ec43d6857d0af6)))) (q (q (q (w 0x3c3c52442ed829a 0x254428085430f52 0x1a0c0468efd0d86 0x259417683af044e) (w 0x182c4b6886f113e 0x5341f0810d116a 0x2ce40d242278b52 0x25b479380b10ec2)) (q (w 0x16ba0d2c14d0c16 0x69410a89790162 0x25b41f0810d0c16 0x251c02d8063044e) (w 0x1dea02dc06318be 0x16c1a840638e8a 0x201a02dc907128e 0x1af444f41a58596))) (q (q (w 0x1f42113c14d036a 0xb2e2be867f011a 0x3a5a176c2771669 0xf6e14783af95e2) (w 0x12b44a58c1f10dd 0xd62214c5db047e 0x10a21accbf50c1e 0x8c1ac89510e3a)) (q (w 0x3b1a1acc3db124a 0xea4307857d0726 0x1c742b084288727 0x25941ac839312a2) (w 0x257400a88e712ba 0x8e47a04359829a 0x23c28183a08473 0x227c11c86bd0cfe))))) (q (q (q (q (w 0x534302893d0726 0x25b402d894706b2 0x836011820c86b3 0x257400a835911cd) (w 0x5341654359928e 0x8fc39687048597 0x141c26785010246 0x1af43e8412392ca)) (q (w 0x342c59c814d0afa 0x2544307805f0896 0x16c0fd817b0246 0x89a1d0c96d128e) (w 0x25b41d081fb02f6 0xd644ae894700b6 0x251c4ae801511ce 0x89e15b898882f7))) (q (q (w 0x1d1a1acc78302f5 0x160c25343a1829a 0xe84245848d011e 0x18c5c343a1829a) (w 0x1b1c15c85490ef6 0x8547c082a9100e 0x207446683a1127e 0x99c13d83d301b2)) (q (w 0x2594280823f07a2 0x254401187cb07c2 0x227c281867e80c7 0x5341c980630f4e) (w 0x16c4b6892506b2 0x7ec0bd860b128e 0x1e1a031c94712da 0x2ce435b86a90d9a)))) (q (q (q (w 0x3d242d7816d1e2e 0x5ec305805b021a 0x152406c8138847f 0x9ec4cf8ad311da) (w 0x24fc1e8825b04ce 0x254428087ef182e 0xea40a68393053a 0x24cc0ab86b50ffa)) (q (w 0x8c0bd896d05ba 0x16c11f8063124a 0x283c49f4139928e 0x55c14e87ef06b3) (w 0x249409c814d1266 0x16c4b6823f00c6 0x251c04e88e702f6 0x18e31084c680b7))) (q (q (w 0x8d422486ff0c95 0x24f416a413980b6 0x121c4fe85830472 0x3c4a0bdc23b0dfe) (w 0x8ec32542398c9a 0x2dca11fc26b0dfe 0x239c11f892508fa 0xb560778abe853b)) (q (w 0x2e42a186f30e8d 0x1afc3b7864d0c8e 0x130c3b186830e42 0xb544ae860b1786) (w 0x8fc4928139053a 0x25b448388e70476 0x5ea09cc05b0dfe 0x36d20bdc4871472)))))))) (q (q (q (q (q (q (w 0x1ec44a8895d0ea6 0x28e42c188d70c16 0x27f406685a902f6 0x16c37f896d090e) (w 0x4e647389070272 0x239c09c85a90b55 0x130a09cc05b120e 0xb5a0bdc2350892)) (q (w 0x121411fcd1d0786 0x13141d587630736 0x239c499823b1462 0xa7609c805b0dfe) (w 0x16ac341879f0d81 0x28c426280cd188a 0xa7447389330476 0x16c37f896d0272))) (q (q (w 0x175478381328273 0xb5e37f89d6853b 0x16021c9c6031e0d 0x29721cdc70f0e22) (w 0x1dd40fb893f1846 0x11440bd84c505ae 0x179c0948ab50216 0x1a0c49e876312ca)) (q (w 0x1f2c48386ff0cbe 0x20144ae42d79266 0xfa413980e7023a 0xa7455b8965086e) (w 0x1bfc22889fd0122 0x1c82139c7cb0e3e 0xb5c139c2730b52 0x25b402d86ff1266)))) (q (q (q (w 0x5ea16bc139120e 0x4e434187630192 0xb5c1dc89251462 0xb5c4ab805b0dfe) (w 0x20d216bc05b0dfe 0x264436d80c31ae2 0xaac15987c10b1a 0x42c31a85c30b7e)) (q (w 0x179c5e5826d0252 0x396c085c71f0f92 0x241c32f893d12ca 0xaae4b682d70272) (w 0x24cc155850b127d 0x197c49e89650216 0xb5c09c890712da 0x1bfc13989328557))) (q (q (w 0x4e41558957120e 0x4e602d86ff12da 0x130a139c6bd1395 0x2fba155c235087a) (w 0x1fa16bc23d0c16 0x278457a84f30ad2 0x6d40dd82228743 0x106c4d241b58c0a)) (q (w 0x28147b284488447 0x14dc20d848713c2 0x1da21d5c6ff13fa 0x259455b88e705ae) (w 0x2d741f742d79266 0xe2447343ef8c0a 0x24cc49282d707de 0x14dc20d847d08a2))))) (q (q (q (q (w 0x4e41d586ff13fa 0x1ec216bc96d00b6 0x1bfc33d86ab0742 0x121c4f089fd047a) (w 0x159c03f43a184d6 0x8f44db86c109e6 0x239c5f783a10b06 0x8f42288965156e)) (q (w 0x9ac1d584871266 0x8f637f89fd0a6e 0x1f2c02c860507d9 0x7b468a43a19266) (w 0x38c4b6895109d6 0xe4c1f6c8e712ba 0x484402895d0196 0x239c14e83e9023a))) (q (q (w 0x9ac11e893d0742 0x14dc1cd83ab05ae 0x121c4fe893f13c2 0x1f2c37f845108fa) (w 0x25b402d81391266 0x1bfc11d8ae8847b 0x53c654895c853b 0x7dc35486ad1452)) (q (w 0x197c34189e1098a 0x2ba216bc5e70dfe 0x1af47ac43938dfe 0xb5c1c9c7210726) (w 0xb5e37f87cb0252 0xb5c4b2893d0725 0x24cc11e829d11ce 0x8f602d81390dfe)))) (q (q (q (w 0x50e0a183b30351 0x16e02d8139047a 0x28d209cc037128d 0x25141d741a980e2) (w 0x10ac492423d877a 0x387455d429d92da 0x1134499823d071a 0xa741dc805b1266)) (q (w 0x8f6483894711ce 0x1c7c023812502a5 0xb5e04e8946853b 0x3bc1ea423d847a) (w 0xe4e31b8628871b 0x31645e880f31eed 0x135431e8a9d0412 0x17e413680e3150e))) (q (q (w 0x3afc17c439b8e3e 0x35ec05b8deb0552 0x55c12143a18cfe 0x3441ef850919d2) (w 0xb7c4a884cf1512 0xdc14783af0c7a 0x251c02d896d12ba 0x3d2121c23d11ce)) (q (w 0x96c13d82670742 0xe4439683d30466 0xb7e011859311ce 0x25446f5805f1a1d) (w 0x9ec13382c101ea 0x8cc1e9820d04b6 0xf6c492802305be 0x164c473839105ba)))))) (q (q (q (w 0xddc25742df8752 0x8341b1845108ba 0xdde011820f1546 0x116c02788030f11) (w 0x12c44bb899508a2 0x254416289650bc2 0x83c16e802306ee 0xefc4ec800e809f)) (q (w 0x19fc6bd804f124a 0x1d0c3bd404f8e5a 0x4c437c86f70b72 0x1cdc17c82a91e7e) (w 0x2544462884100be 0x116c1608815102e 0x96c13d826701b2 0x8c11983d3041a))) (w 0x1b1c473839105ba 0x30fc49f87e50e22 0xea447382df009e 0x9f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1416257950665934526023531455061164490555097112),(1,69825498636343),(3,222653386473476),(5,58337681405933412934656084),(6,810740302977589293),(10,5704785945),(11,30226724546072329909936153),(12,1031445266718949448),(13,267425577183384189787259109416),(15,1416264753986819686305211834429493231170584601),(16,3726571090403085459461),(17,4362575925),(21,4362510361),(26,887305894957990021),(27,116560312934465),(29,3800412115392084123673),(30,8707908163812768448712),(36,15906611296),(37,257522661737780766182893494296),(39,4320571707395974255882290434768920),(40,4706086065340823882561690524188725),(42,7969898751338826735644),(45,15301853280),(46,106115154387097),(49,1153027620096704556),(52,3726679194389281349661),(53,382835108404764697),(54,1071984269495500896),(55,35228355444348530478410571729640718364),(56,79724055724060),(57,507614962566603453970093580332),(58,77524495597596),(59,117659959025761),(60,112709404557340),(61,918813498284212253),(62,918813498284212269),(63,918811848412078109),(66,25994118978730491717664792),(67,1031444174589943852),(70,9445638276685834993760),(73,3800484196077745479725),(74,7859218291844841676948),(75,302089408924036929567877996560),(76,8449509606301105332326),(78,532505),(79,8412476475774549327925),(80,8117526766917120106592),(83,941364485729394785),(85,574455261174155399752902418469),(87,130306959982688),(88,995351599520677933),(89,77378668915751992878637152),(90,7674714813513627435144),(92,60480052191273),(93,7121298996997542584416),(94,14757800630218742456341),(95,38386973706857394091696156),(97,1769974583719051309),(98,382836206641291283),(99,972865490711109768),(100,100608870948889),(101,3357703784915550838809),(102,8154330167673459834925),(111,32988905938979),(114,125358553686081),(115,31435797948646746740695045),(121,481942341511651364),(122,25388696716618210033680388),(123,84122639949852),(124,7379512865139014246445),(126,99516675170332),(127,117107988783132),(129,66497856775236381344890908),(130,54709538712340401603911753),(131,8560081976654650449964),(132,127558718398645),(133,30528845324998651228266521),(135,99515802624028),(136,117107988668444),(137,117110136283164),(139,100615514923037),(140,3772768372338461291498327674961945),(141,9445602263833278357600),(143,9445804952206466400352),(145,529889418579055892610771591213),(146,17282012686473387006223721306368696336),(147,3800470681981335298121),(150,106115556130860),(151,16321753078515690612342788),(152,84024698282157930170220562),(153,13422501913),(154,2089303612807477411444746507927556),(156,116561118920801),(160,954873082366599253),(161,869295344738877536),(162,66801121427974143379447904),(164,125907840344228),(165,2393460519027815070151922933637124),(166,17248010336),(171,100616656592982),(172,633891799004056244939211931744),(173,1076490617901981792),(174,77378632022263844989739145),(178,995401631863611488),(180,60755643640040026104307748),(181,56628808704041),(184,4787230567197184505073083910135904),(185,32039338390617948640468996),(186,1787975785337233453),(187,7969808684294551576709),(189,77378373754329411734568988),(190,905316444572622988),(191,102815008776220),(192,125348352532525),(193,102814740275228),(194,4685752250888431706147),(195,120409073868828),(196,66195809913892944357875757),(197,1787984580960362514),(199,869295344738279453),(200,12080635969),(203,3914923523484149392038914238619684),(205,116561655931021),(208,16118715083659572337251583732801060893),(209,17614137114018693305244949292924510228),(210,891813342875730022),(211,8154366159636503633965),(212,60755016410209124541104156),(213,88521089064988),(214,1153043562679885950),(215,257522056869060610790890029060),(216,125358554218623),(217,8560190076241860485289),(218,5192846568899006794637986054799388),(219,534854478949661304902430793756),(220,116558501240897),(221,121508719665180),(222,6936696432327499284508),(223,8117288053044910587932),(224,8117414157133414563868),(225,8117414157133414498332),(226,8117414153834476961820),(227,8117414157133011845148),(229,77379370009135226016702560),(230,47832447066143),(231,69218382739866198042026080),(232,2109620691987591973784272165289988),(233,3320801258230648078359),(234,7859204788742070648872),(235,118761551200325),(239,4685909894469521956895),(240,1315885540961234320674641410417021840544440324),(241,869299743993028633),(244,120960977199255),(246,4021845121112090124306),(250,77378373713792620867354652),(252,3246874671996763054100),(253,98962825027629),(254,16118715083659572337260594780682133533),(255,8449514115399096279193),(256,572010482681241625),(258,98961751048217),(259,106112536789094),(261,100608871079977),(262,35738289102901),(264,122610244370528),(266,102266795728959),(268,3726656680789191008285),(269,1026919676791562265),(270,29016581061176261829951504),(271,100064081748055),(272,106113677910044),(273,103910627254317),(274,65289927228433716745543816),(275,262474421489111932058449625092),(276,106113677910112),(277,77379370009135229238321248),(278,106113677860892),(279,98967321280557),(280,106113677795356),(281,4362510372),(282,106113677393948),(283,869295343665135718),(284,9445705860370549440608),(285,106113677860960),(286,125357211844734),(287,58337423088455540186226791),(288,27204004159657835187290116),(289,8412670166294130425880),(292,1153047412648255532),(293,8560226109437931724809),(294,572022031244861531),(296,954846689859543064),(297,584378427639960483573290598444),(298,2150123603613575565248320113885188),(302,3837125451857222901777),(309,106115557138476),(313,7416460408577932116064),(318,9445723868168969199712),(319,127558718496973),(320,9445795941158921568352),(321,92919806844972),(322,869294245227552870),(324,3726679200437400870932),(325,125905155678252),(327,99517145063468),(328,56826413392393991502209068),(329,8449514115398290841644),(331,117111478771865),(333,2375189994202629604357840425687670670489690116),(334,2048741269480658474229523193995280),(335,125905155432492),(337,6641584561993418833965),(338,8412471993069535789101),(339,1026919682362613907),(341,77378373754335464417656860),(349,1067474621144481888),(350,3579051189255274700812),(351,36724244032038231895088018309325299808),(352,31133566534268890970054696),(353,414377899861417989),(354,7933059328927998353510),(356,96218610196582),(357,7416352310089361440864),(358,855784546259722390),(359,96218475946086),(360,1071974371340607590),(361,8117522257819062239384),(362,454910295165706269),(363,1572889),(364,100066833317991),(365,819750800901554279),(369,499958389288804420),(372,4320569224866803636703383957725200),(373,2109529069008961982502910709432344),(374,454910295165739033),(375,905332388095271008),(376,71637267518374519974199392),(377,7121298999195692531740),(381,8449424030210529992807),(382,70124412945220525681082471),(385,1071986469458272300),(386,4501492001575671291949),(387,3726508045506934284323),(389,1153027620096893088),(391,38085258972453684080091166),(392,96218744381484),(393,102816082649132),(394,14228652184),(395,102815814148140),(396,905316444841123889),(397,129205167022124),(398,869294243818127404),(399,7933059271195852218389),(400,815235653717196865),(401,30528623955072463063556116),(403,8560127013751039508525),(404,869294244623024172),(405,106115624304736),(406,7859128211053986103351),(407,90473503403997785175773602877238353398966211345046618710698916977287014555666),(411,564565040593572278542518714396),(412,454892702442692633),(413,869294244153262124),(418,999917329072046176),(419,1062975419630788652),(420,8707723493684836311084),(421,32643210941568358499459089),(422,69823350890549),(423,130304812867628),(424,1245249),(425,8707709976289287110700),(426,8707655929794820931628),(427,8707709976289286914092),(428,102261359812653),(429,8707709976288884260908),(430,463903200232415267),(431,71939646353514952621629476),(432,1967594299905833852116760302698521),(435,160630559239924339899699236533196367822872),(436,102813799907356),(437,10846969271807239315490),(438,443760277518343758674583069845262558339100),(439,117111478722713),(440,39549320097733549837842482221934747745),(441,12148056108),(442,131403519107230),(452,102258138390553),(454,46732801245213),(456,11342651511),(457,36875816589984887736606746),(458,129207985676457),(459,314472435651596187740347285520),(460,56826413392393993112879148),(461,30528955996450396404162585),(462,77378668843675153561550892),(463,1153050712592744550),(466,106114751733804),(467,77379923429475132065447980),(468,11879653420),(470,118211795820725),(471,815241702775554076),(474,11879653534),(487,1062960025931423840),(491,265741517489152020),(492,8449514108801690968217),(498,15906480172),(501,15906725932),(502,4624914336661137117250239250800658),(504,7121258457454271889452),(505,6494015112453010104359),(506,436895898468065305),(510,160630559199361996874853504309298022604821),(511,38386973823950984403197977),(512,1031441426146566297),(513,125906363654188),(514,1153050711652548704),(515,1062975419631042662),(516,264937304471284079640568807428),(517,1044961020786016300),(518,633883637795520634161420042284),(519,972895725535322167),(520,7933059288241168408631),(521,38883833847283970555225795140625956908),(522,6678460029138748547117),(523,328785314934104084),(526,436899197540278340),(527,116556755902524),(528,117111478722656),(536,106115020038188),(538,981896881502994476),(539,35665599322617221809831940),(541,9445602264933528240172),(542,106115557187612),(544,103916399665180),(545,851282596234371101),(546,7121258456904314716204),(547,106115557138460),(548,106115556016156),(551,69218419556781605782618156),(553,9445804952206467006609),(554,4058765636908144353325),(555,15301861441),(556,310373245954931078223108418780474785972268),(559,58337422993843657013297181),(560,8412688192242478907533),(561,4624934148539719896969594916732956),(562,414379000178581529),(566,70125888882923499357519968),(569,171519594190328402101925363156717838516242),(570,240189082819596848264777154576),(572,7121289991997915218074),(573,4624921768232153031584759398793244),(574,106115691405438),(577,12684009508),(578,869295343665283174),(579,106115691176062),(580,7047498501657552240766),(584,974901),(585,106115623796838),(586,869295345543938092),(587,100616588664877),(588,8412683682045311631456),(589,7047494005754975993983),(591,7449534511),(592,65289927228429318027944084),(593,106115422920800),(594,869295343664537645),(603,71335183515813066667647072),(613,572010485164728400),(620,32039855012065095822385156),(621,21103969179243074370800930443997315144),(622,1053962173867958469),(625,292184982284369091667976978453),(627,39715473597214220588024473990514655328),(628,106115154255917),(629,8412616101107161800733),(639,118210990497894),(641,13423403111),(642,14362927207),(644,436899747228983364),(647,58337718294871773586595844),(648,100067705364543),(649,436899197540261968),(651,117653918883860),(655,869299192425750654),(658,328785315336847385),(661,77380034168492422027870305),(663,3247009793179455217672),(664,8191327260608715497568),(665,77380034150460426097049696),(666,837769594772709417),(669,222658218901580),(676,495452590436966473),(677,468429892020183076),(678,7121298999746523037792),(681,869290396399943708),(685,5192886188118604524571224812871777),(688,3726634162791054286877),(689,9445602263833747226652),(690,12027772588649265938504),(693,102258138521641),(696,2109506786692717746456427784962052),(698,38387933104200557290291220),(700,1153052361860161737),(701,14027432032),(702,14027399264),(703,2576158190137276299437504876118020),(705,14026940512),(706,941364485729419361),(711,56826413324828452689379356),(712,982961267046057394157906206738),(715,71637009232424592725155936),(720,262470491963594767161008209924),(722,9445719360172838600800),(724,131400095686697),(731,30528955996465789567008793),(733,8412471961729561559085),(734,262470491963635310554046103580),(736,633897541549340921010334974048),(738,122610110759111),(739,869294244153507868),(741,9445602263832070398097),(743,67405658196827444154982497),(744,98960409075741),(747,1153052359444095102),(748,3800295021801772449827),(750,391859901389021204),(751,31133418946813199529615398),(753,3579060193707361017881),(754,2398324456702093926429),(756,3726679198787327926308),(760,999917329072070806),(763,9445602264933595349036),(765,69827176546398),(766,119311441764448),(769,119311441666144),(770,119311441272928),(772,119311307448416),(773,119311307055200),(775,119310501748832),(776,905316444841123884),(777,125905088069676),(778,977397680794959969),(782,106115557187628),(783,69825297080375),(784,12953460780),(785,71939794175218854493814921),(786,1031441426146468003),(794,47832447107097),(801,237712598388855278441920086020),(803,121510733455456),(804,4462600586844709339169101179093020),(806,121510330736736),(807,26599578147836221741932569),(808,973051399502263973480839192594),(809,8117526769666704064608),(810,995415378645057633),(811,963872583361945625),(812,995415378107310109),(813,995415378645057565),(816,4353868500592994476102),(818,10779734354278186541230661527931663916847421603844),(820,970583378696047932070993559640),(821,3914977997682798933040615955816501),(823,8560320691627378516131),(824,17248559230),(825,1031441426146467884),(828,122610245099616),(830,122610244640864),(831,16040050790),(832,122609976205408),(833,122606217838688),(834,122610245099646),(836,8560158544446459281452),(837,869297540876206108),(838,65894390228326215200850017),(839,9445795942808189149329),(840,1004422578033639551),(841,106115490046048),(843,12148088997),(848,869287645271605344),(850,8412616109903254822957),(851,122610379268192),(855,60814736653244685496058832783675940889),(856,16040943742),(857,65289927250955012343316576),(860,532378599608658535335627849753),(861,9445732885817342951520),(862,16040452222),(863,9445732885817342558304),(864,9445732885816805687392),(866,9445723876418527690848),(872,571990141984759850),(882,8707894634869057962028),(886,14362271847),(887,91817744228407),(888,3579091737046694527005),(893,125905423892524),(894,125905423613996),(895,141300197212256),(896,12913288357932669026327),(897,20273120517575859696745923714935496739),(898,130857454583910),(899,130857454321766),(900,1071984267951915110),(901,1044953324540182630),(909,3800358072196287201305),(912,1153052361390276734),(914,15638241382),(915,128108474212454),(916,128108473950310),(917,15638012006),(918,15637749862),(919,77379333097628834548940896),(924,1049464070926041191),(927,1115157053443850429061733371390255158077292548),(929,64878635999314),(931,140753461821566),(932,8781555508725532311654),(940,56826413396897592673140780),(941,269902968419188923580549472274),(944,140750039146622),(945,106114751643692),(947,7121298999746523037740),(948,116552259510301),(949,1044961021389742124),(950,130307430506541),(953,60480052568134),(956,9445723874768790487136),(958,16040943718),(959,140752388079742),(960,127558717874309),(962,16040452198),(963,140753462083710),(964,130856783429758),(965,1076488965479981159),(966,869299193499730016),(979,968391031161602144),(987,3837170494450901999641),(989,3837359656632313913361),(999,3800452665933491224649),(1001,1004398384079945824),(1003,752166012648103955),(1010,1531956),(1015,1153052359041409150),(1016,68916704772859192939429984),(1019,986407079945338908),(1020,990910129816936476),(1022,117108256800796),(1024,968384427649130519),(1027,891805646093008998),(1028,17248559200),(1029,125907236102188),(1030,46733271146521),(1031,213862125879372),(1032,216056316706820),(1033,27202085455049552476389380),(1034,218255339962372),(1035,220454363217924),(1036,220459195646028),(1037,217706389553168),(1039,224853215133712),(1042,14228324417),(1043,3350793),(1045,128654337433645),(1046,77379812776027344736886828),(1047,215507366297616),(1048,14757800630218742456338),(1049,220455168622608),(1051,3136212235147154759699),(1052,125906363687014),(1053,9445804932963335544934),(1058,9445777926760680521824),(1061,3984951630217771130905),(1062,1044943978020331622),(1063,238715522013962260),(1065,465521676315952694070445441068),(1066,69219046800123856990339116),(1067,176616994671336776666936687901183828524805379934486556),(1068,3252519),(1073,465518653779889573236220641324),(1074,8671001142324062609452),(1075,9445602263833278357532),(1076,4686022466316049661978),(1077,174275680256016),(1079,15906586668),(1080,869294245227429932),(1081,7969961813278482129032),(1082,869298093518168160),(1083,120960574455877),(1084,69826370822199),(1085,3837377657284981891077),(1086,9445602263832808595484),(1088,3252551),(1089,4706036548646205145038142409859169),(1091,486444290798067748),(1092,4095654622005155168302),(1093,217710416576588),(1094,3911128627875431415836),(1096,105557210341421),(1097,125905424130092),(1100,382838407476650009),(1101,65289926827572663213809702),(1102,270245117116358661),(1104,3219821),(1106,216061149134924),(1109,1010192623511919282263966466076),(1110,3984965149814424313933),(1113,1153027620029767833),(1114,986405426651365472),(1115,1360467971391342600104274465262375585578090500),(1117,98960409075757),(1119,8449455549359735218220),(1120,1532036),(1123,527417468764034219185229938824),(1128,172883715516359266454637735784897296089092),(1131,990902431893364832),(1133,106114751381606),(1136,5354813653491273922465216791248900),(1137,116558433886297),(1140,3837377660034230853640),(1142,463924643527991334),(1143,70122383560138450501558357),(1144,21103887997606946652376657574936936472),(1146,66801121396447848153948256),(1150,869298637636018217),(1152,1703858592503990330643491647037444),(1154,109962437927015),(1156,118210990227558),(1158,97318120980524),(1159,65289926931165897587875893),(1161,8449581673792694001800),(1162,7047503009105268801580),(1165,19647000130797662296588317),(1169,1062977070777671843),(1172,414379549934198803),(1178,869295345543938076),(1180,19042832368891128747065360),(1181,1031423832282701960),(1182,122609975935072),(1184,3837377684775725506565),(1188,968384433085505638),(1191,1031441426145919020),(1194,125906228920364),(1197,240180014621494573192085487634),(1199,100067035111527),(1200,9445602264933125660716),(1201,5963320608758734235036160794886178),(1203,125908377215072),(1207,42540042523427078370521400097104519264),(1208,9445795944457456451686),(1210,1031445275242733721),(1211,47833118335007),(1212,56629010030633),(1214,292766414929240105),(1216,99517145063570),(1218,1807988108998335512592),(1220,3911115109376611991556),(1221,106114214731830),(1223,103366241099924),(1224,3984965149814423920681),(1225,486445391383207977),(1227,3726571092053426774041),(1229,55529364168745),(1230,1044928033423827089),(1232,106115490078816),(1234,55529364168749),(1235,32988905971753),(1236,490950639540076588),(1237,1153027620029538348),(1239,1062975420436095020),(1240,990910679572750483),(1241,117661167190105),(1244,9445795929614049419308),(1245,130856782905440),(1246,12147900548),(1247,1482884),(1248,125905826816102),(1249,990910129817288800),(1250,2576158204948905229210320479182870),(1251,3911115109377417396240),(1252,1053954471447281760),(1253,1071967225186164832),(1255,436895897662758932),(1256,56631627382820),(1257,3579060210200169652249),(1258,117110606307372),(1260,761192458591453228),(1261,15369412773),(1262,47834460618772),(1263,102258675392541),(1264,106114751733918),(1265,55314591999032214910992485),(1268,106115691405456),(1269,4161200166),(1270,1967621539120944699269416508137492),(1271,70123933149690484916396069),(1272,70126146939164004134969480),(1273,3691834353841673389428530494873696),(1274,9445804952206936621100),(1275,972895730502123622),(1277,98960140623917),(1278,106115691053182),(1279,129207985578148),(1280,59380540940324),(1281,3726679198787327926313),(1282,9445602259984987193372),(1283,4021858630813608386568),(1284,1044931881915932808),(1285,990910129816936596),(1287,55529297059885),(1290,3800358068347996520473),(1291,39715433032384132140569281051145478247),(1292,869294245562548268),(1294,1062975420436652134),(1295,8560149534498828394632),(1297,69822948237334),(1299,128657692295196),(1304,106115691372670),(1306,7416383839136856023180),(1307,35738087759908),(1308,12953460894),(1309,1031443076219084933),(1310,129208187396292),(1311,92363003699245),(1312,1062975417483550822),(1315,46733204037661),(1316,129208187142246),(1317,1044961021926908037),(1318,1031441426146426982),(1320,31133566426180300218638372),(1322,3800484172986323378212),(1323,8449401512213265662054),(1324,69218936178212807294337126),(1326,2393470426779775550215495604109316),(1327,32439150157865),(1328,554002134774620196),(1329,125907571646597),(1330,328785314464317460),(1331,119859250946199),(1333,531457195314110505),(1335,31435797948646747881676805),(1336,1071984266945257574),(1338,954878033189175392),(1339,3247009808025748152345),(1340,1062975417483559014),(1342,3136275277845557878804),(1343,3578997135614385790996),(1344,3726656682439263985684),(1345,8227684756621756071968),(1346,31435797989182994966454308),(1347,31435797948646748888268820),(1349,3726679198787327926301),(1350,1031441426146467993),(1352,7010555477762724118630),(1354,414379550068875332),(1357,584362711161498060632718368812),(1358,3579051196402905620505),(1359,129757741351014),(1361,436884902009765917),(1364,9999712309),(1365,257522661590278888780783230993),(1368,127558718357548),(1371,47832917008409),(1372,797228950245154824),(1373,1482810),(1375,55528894308372),(1376,16624427273292065200537604),(1377,553993337607725076),(1379,3726638666391285735444),(1384,31435650374687562276347921),(1386,32988905840665),(1387,46733271146525),(1389,238715522013962265),(1390,905329639316308121),(1392,213857293451268),(1393,7121298999197102243884),(1394,68916852360329179306721376),(1396,1153027620230996128),(1399,4353827965997123420182),(1401,55531041890309),(1403,1004359347591594057),(1404,125907236061286),(1405,106115691372688),(1406,8560284664479895593158),(1407,995415928669397190),(1408,1076430138118160446),(1409,1076465322825826422),(1411,9445777922363506688176),(1413,999917878961709203),(1414,3837377677628765667349),(1418,9445602264933595480097),(1420,29318849468125857821376516),(1421,109961364119641),(1422,9445602263833278414911),(1423,46732801318941),(1424,35737685041193),(1425,294030552683181666027296840680247660978214),(1426,65288156192370657376256055),(1427,91817140273207),(1431,257522056942901639629253148693),(1432,38387305910397901178519568),(1433,65287897906425677258145847),(1434,46732801245209),(1435,1153052361323290800),(1436,95668317397088),(1438,71335294371918992561193056),(1439,3579082731499055996953),(1440,3726688208735562776580),(1442,42539758527608709396449622265197830152),(1445,463922444504809545),(1446,30528623955072464741277704),(1450,2576106197865068673442598728384516),(1451,50583374045204),(1452,1071984269093052518),(1456,65289927142860925175013524),(1457,1115663763749165848855449471942660),(1458,3136275277845490769940),(1460,531457195313979417),(1461,69822948237350),(1463,8560320691077555454084),(1464,3837170490052855488520),(1465,837725059585220637),(1466,117657945227319),(1467,486447590608248900),(1468,38385571736285695195611140),(1471,9445602263834016743577),(1472,549504032638279762),(1473,4095654622002202001424),(1478,414379549934395411),(1479,436899197338689565),(1482,3579064689608527872017),(1483,38387305919409498479771664),(1484,499956736397221924),(1485,549504032302604307),(1486,972895730300821651),(1488,463926291654434857),(1489,4021858630813608386630),(1491,1837526928593756245),(1492,463926292661215268),(1493,129757741752521),(1496,2251609940123301666887350513639463),(1497,121510329843740),(1499,29017208385583305726230532),(1502,486445391383273513),(1506,436896998315237401),(1507,30528513220547232487645204),(1509,481942341511651369),(1511,572022030439432251),(1512,436899197540278292),(1513,396363501016621075),(1514,572011034249224245),(1517,1044904939383906359),(1518,1783460091014864912),(1521,572022030372134943),(1523,990910679572824092),(1524,25993897523213369436422148),(1525,32644834507276465109377092),(1526,8560181062994285076582),(1528,7969862727489610219665),(1530,88520954478620),(1534,866587045224714681586307809300),(1535,31132533327434734136270873),(1537,257520848017082000808675057681),(1538,572024230268117079),(1539,436884902143959069),(1540,980486899010330981967573336158),(1541,1153052361860161638),(1542,2576118577265461549768844085764100),(1543,12282249348),(1544,4021719004379605180441),(1546,1499268),(1552,32439150026777),(1553,3246811622151735681029),(1554,328789163828871193),(1556,43827914671885119255683076),(1557,972895729294246041),(1561,905329638778912864),(1562,125906699329689),(1564,99510164889645),(1566,9445602263833748250784),(1568,1031443076219478164),(1569,534855080313171294920592531476),(1571,179777265418316),(1573,1499194),(1575,1765480877145907216),(1576,12215287927),(1577,1031442526463664276),(1579,8560320671284265689221),(1580,3246811620502199762961),(1583,1482806),(1584,12483289211),(1585,55528894177285),(1587,257522661147534504764931063812),(1589,1967626492090138448963675242070040),(1591,436884902009823263),(1594,1044961022464073892),(1595,38387490386846387553165344),(1596,103366240927781),(1598,454910295165706265),(1605,3578997142212260896793),(1608,7933059319031923941522),(1612,4686026979260921790480),(1613,4353854988144777797702),(1617,7969961822626277163157),(1618,118761551593493),(1619,972894630655205529),(1621,1031443076219314329),(1626,3984965149812410720297),(1627,32988905807891),(1630,32439150157844),(1632,262472608100382515613655293997),(1633,436884902009708561),(1635,3914970572156965780336074509975639),(1636,490950639540117548),(1638,14646867932857311076356),(1639,729667262273962068),(1640,468396903785332753),(1641,463918594066292761),(1645,7969961822626277163154),(1646,16624242828372074685399044),(1648,35667112131297494144983062),(1649,14499555221485641965602),(1654,105009199374361),(1659,129208186880102),(1660,125908377215140),(1664,32988905840659),(1665,468429892825489444),(1667,869299194304995488),(1673,25390246441303525124358148),(1674,3837377677628094578708),(1676,3579064711051420606485),(1677,968391031162069145),(1678,869295344537821337),(1681,572022031043543122),(1682,66469431937921276612810667208731099154),(1683,4685909893919765954589),(1684,55528894341149),(1685,32644834507274265884655636),(1686,454892702174224403),(1687,9445795941159391469737),(1688,436896998315434013),(1689,4501284809600640720922),(1692,125905424130194),(1693,105557210341405),(1694,954846687443263509),(1699,2089338282383681990406944527196185),(1702,572022030372397118),(1704,8117540287061851127940),(1706,1153027620096835647),(1710,8449545644995675234437),(1712,1783486482649661516),(1713,100617126486118),(1714,8412688192242478907524),(1715,128657693253660),(1718,3984965149812410720301),(1720,32040260867454665727688722),(1721,31435650374687562141933576),(1722,3579091737048036646929),(1725,1071984266005733478),(1726,3726679198787327729689),(1727,1044961018973954181),(1732,1062975420436652201),(1733,6494042136800291520614),(1734,8560194579840548241553),(1735,8227819881105265115198),(1740,32040113307019470459617296),(1746,129205166456876),(1748,56628540153878),(1750,38387896309796549945917471),(1752,15906676954),(1753,1787958191875989522),(1755,129208187396260),(1756,819752450236145826),(1758,3579064689608527888401),(1759,572024230804963375),(1760,3837197511650619736072),(1761,1153027620096893081),(1763,486444290798067732),(1765,1031445275242299525),(1766,31435797948646747076239365),(1771,125347882672148),(1776,797228950245154852),(1780,1031430429688012966),(1783,572013781484757033),(1785,999917329072046233),(1796,549504032302620757),(1797,3800308532599312220164),(1799,26599061575950111810437140),(1800,179772432990212),(1802,29140078272532),(1804,990910129817165977),(1805,837705268845797424),(1808,128657692196892),(1810,15906676780),(1811,121510733455388),(1812,1026867447841759257),(1813,1031445275377049801),(1816,1026932878649893001),(1819,572004985391734809),(1822,819750800968704165),(1823,32439150084125),(1829,968391031363125350),(1830,1044961022262812836),(1837,1531958),(1841,463926291050405933),(1843,905319193217540233),(1848,7711207445555250233352),(1849,106114550341785),(1852,106114751668377),(1854,65289373781070560779034777),(1856,1648386740300103743),(1857,8560081976655387877385),(1858,8781713156152967176329),(1859,106115154387046),(1862,572010484829167686),(1863,118780872923781789647544352),(1864,1787962040972025885),(1866,99516071190556),(1870,534855083412571118814423580808),(1871,99516675203221),(1876,292768064196681769),(1877,1031441426146336916),(1878,7416352316139158839398),(1880,905320293467455641),(1881,3800484182882397790244),(1887,761197407736316041),(1888,51083093344458027612405906),(1890,633895425929192633554361434208),(1894,846776247090618501),(1899,4353827965996116385811),(1900,1765480330611736622),(1904,999917329072070758),(1906,102258943893524),(1907,8449568162992670687328),(1908,436900846807425041),(1911,8449581680390435315910),(1912,571992890361061405),(1915,130299040931876),(1916,117108257234972),(1919,8560081976654180712580),(1921,8412688192242479046804),(1923,77379443782593027605930080),(1927,3800484190580187258921),(1930,905324141758152862),(1931,128657693253728),(1932,27807507726155288311701523),(1936,77379960377012525682901136),(1941,12550684804),(1942,108314446045346),(1943,12148031620),(1944,13422633001),(1948,46733271146515),(1950,34088551882774),(1951,30240126844950),(1956,68916741670833345115881609),(1958,108312969625746),(1961,990910679572979874),(1963,99516876472364),(1964,106114550341728),(1968,1031441426146566313),(1973,1499188),(1975,869298094457823328),(1978,77379222417164391754752096),(1981,761200156045508710),(1984,531460494117494822),(1986,17614380564840611566207290790702850077),(1987,1215534909826863055775326001372958301314326532),(1989,7969898771131109802080),(1992,1031442526463271045),(1993,118781315487992128087465988),(1994,29139809804293),(1999,869299193499557984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fc16889d9181d 0x2612168c1570b6a 0x12a41b282170406 0x1b1c16085490956) (w 0xf4412d86108407 0x8c168820312a2 0x24cc0ab83b9124a 0x25b44738243009e)) (q (w 0x251c11e82dd00b6 0x2faa027c947013a 0xfec1f3420389aa 0x1b1c13382b7049e) (w 0x135c13d89d0842f 0xd601a85b28487 0x10745f5863b0035 0x359200dc5eb099e))) (q (q (w 0x6de74a8601036e 0x18ec12d84151981 0x1c745f5888716ee 0xb062f584cf083a) (w 0x2a1c28c801311c1 0x21fc411834109fa 0x1d5c3aa80c31982 0x48c20e85b50582)) (q (w 0xb7438e84cf0126 0x386a009c5eb028e 0x3a541ef83190882 0x4c4a88c390d2e) (w 0x251c0fd895d18be 0x8f44b6805b009e 0x201c1548f808027 0x25440db80930a02)))) (q (q (q (w 0x4c1dd893f0722 0x16c11e804f03f6 0x24ca091c94712da 0x48c0498501034a) (w 0x4c1b78951036e 0x8f4027896d03f6 0x251c1a8805b128e 0x13c0fd896c8027)) (q (w 0x48e50f82fc8127 0x6960f781e502c5 0x301a0dbc2b7049d 0x13c00980930a22) (w 0x251c04983b900b6 0x19dc04d869c8027 0x13e41188af009a 0x19c439b81230989))) (q (q (w 0x3be404a40938766 0x1af477b87ac812b 0x1cdc75882fd04b6 0x17c02e83b30ce2) (w 0x24ca04dc96d0026 0xf4419e890714aa 0x23a0f2c2771402 0x28c4739851f047e)) (q (w 0x7bc3b0844283df 0x26c48341fb9b86 0x8fe21783d0847b 0x121c4fe8a3908a5) (w 0xb0635e81ee856f 0x27f20fdc67103f5 0x1d1a168c4870b96 0x16a44c98753056e))))) (q (q (q (q (w 0xb043a342b78ce2 0xadc49982c19462 0x4c4b6823d0ce2 0x3c0c17f409b8136) (w 0xe8c262423d9e92 0xb7e31e8218856f 0x19c4694822310f9 0x370a111c907124a)) (q (w 0x24fc33881fb087a 0x27445288a5f1266 0x88c13682dd12a2 0x26c009896d124a) (w 0x12fc73c84c08447 0x157c32c42d185a2 0x38646f98685194e 0x3afa18cc05b0c02))) (q (q (w 0xaa412d82f5077e 0x25b436388ed1402 0x30c15c8ed88683 0x1b1c09388ed0ee6) (w 0x25941a0875509ee 0xb7c4ae83bd0632 0xecc4a885f51266 0x26c281805b0b8e)) (q (w 0x4c02e896d0446 0x19c41604127920e 0x2574300889a8573 0xacc78782df12ca) (w 0x25442e382b91266 0x88c09382dd0e2a 0x1b1c009805b0136 0x38470a409b92da)))) (q (q (q (w 0x1dfc0f38552824f 0x11f421e87610986 0x79c1ba42238ce2 0x175c3bf84c1097e) (w 0x22da0f3c47d087a 0x68c5618065060a 0xaf407184d50196 0x19621382090c7a)) (q (w 0x55426b80c3009d 0x274c07189cf0196 0x68e104863d1afa 0x88c1d983c103c9) (w 0x239c507893f0672 0xb061d9822283cb 0x4c4b681e51249 0x8c44fe41e58136))) (q (q (w 0x111c182c4bf098e 0x148465281548633 0x1af417e80390a4e 0xbf639b87ad0f6a) (w 0x95428683e302a5 0x1b1c22a86f70dea 0x382a0a9c7130faa 0x2a0c390425597ba)) (q (w 0xd0640a82548673 0x27844fe82210981 0x241c22383190762 0x280413280648633) (w 0xaf40d185a300ce 0x2da4213863d01c6 0x26fa032c7c70bf2 0x19e39b82ff00ae)))))) (q (q (q (q (q (w 0x2442b989fd0671 0x54c40a876f04aa 0x54e21382091e32 0x55409080430681) (w 0x18cc2d980d1029e 0x19c4a8806902a6 0x96c13282790992 0x19c43638a010dae)) (q (w 0x17e438883b30412 0x27442ec81528347 0x8247c380210bf2 0x843aa8757084e) (w 0x4841228d7082a7 0x40408a814f001e 0x40626485b301a2 0x7b40b980d3033d))) (q (q (w 0x4044e882650686 0x840a986330c6e 0x1d5c3aa82fd12a2 0x1944ae81a30ea6) (w 0x241c1d9820907c2 0xc6421388e70bf2 0xee44998abb0ce2 0x79404d801300b6)) (q (w 0x2da449f406592da 0x1d541c2830f0446 0x1c44473899305ce 0xacc05c826d0f8e) (w 0x317a069c3b91266 0x1f1c611871103c2 0x239c55d82090bf2 0x26c0f2806501a6)))) (q (q (q (w 0x196009805b12da 0x26e20d887d120d 0x121c51c874912a1 0x1d22069c67f0926) (w 0x124a080c67f11b6 0x4c507893f08fa 0x154a08ac96d00ca 0x45449241538442)) (q (w 0x27846c58e72822b 0x3c0c7a484a102da 0xa54797419f8c02 0x1ecc10380ad05fe) (w 0xa1433f872d0766 0x45400980650ce2 0x4a472589648347 0x68c48341e5823a))) (q (q (w 0x1cac1af87488347 0x9b416e86a503db 0x19fc009896d0e3e 0xe4a111c1a300ca) (w 0x119c39089c70cbe 0x1f040b9809708a2 0x2f2c4c884d30f7a 0x1a4535834b0dba)) (q (w 0x9b40808951060e 0x171c4ef896d0e3e 0x8dc49981a30f96 0x175c49f805b022a) (w 0x19400986710cfe 0x1cac3478206812f 0x2b43d841738ce2 0x27f425a84b3118e))))) (q (q (q (q (w 0x124c33882d1090e 0x3e416f895d077e 0x25c3a9817312a2 0x16c4b685c7046e) (w 0x194009867f022a 0x5cc2db8950812f 0x9b402d82230ea6 0x4c04b88e712da)) (q (w 0x7b2056c1a300ca 0x2c5207cc67f0e3e 0x10dc0f6c29d08a2 0x265c2698385071e) (w 0xee449987cb0b76 0x1c7c33882dd022a 0x239c07c89510bf2 0x16c0d1826d012e))) (q (q (w 0x88e032801312da 0x1f2c2dd84d303c1 0x239c4b6871f05ba 0x111c1048c5f12a2) (w 0x9b408a80f90446 0x19fc2eb893f12da 0x239c02d85f90ce2 0x68c0328013012e)) (q (w 0xba40f683e881f3 0x1f2c4cb8385071e 0x9b416e83b91266 0x7820f6c5f90e3e) (w 0x317c38f87cb1846 0x25440f684470412 0x257407c875302e6 0x25c47385f9015a)))) (q (q (q (w 0x19c433f85d7127e 0x454032801300b6 0x299a032c96d0346 0x58c0e381bd0c5a) (w 0xef41528027005a 0x8b474a83bb07be 0x1c442b4027888e 0x11f424389fd0ec6)) (q (w 0x25e03280130892 0x2b622483a510cd 0x1d2207cc4490ac5 0x12c08ac67f0c42) (w 0x1c7c2f4893312a2 0x2b4483827101f2 0xe941824163828e 0x31f40b9c449120e))) (q (q (w 0x2574492816311ce 0x4c02d896d0ce2 0x96c758416380ca 0x273c26783d512a2) (w 0x241c1d2890701de 0x68e49282d5124a 0x5540fc8b8f009d 0x2cd4267826719c6)) (q (w 0x119410480ef139e 0x13e2f6863d15e6 0x241c027818f1265 0xb5402d801312da) (w 0x24944ae81a311ce 0x4c02d896d02c6 0x106c6aa404f80ca 0x24ca0b1c3d3156e))))))) (q (q (q (q (q (q (w 0x112402e87670cd6 0x21bc04b41a3845a 0x27f403881c71c4e 0x8b422486210986) (w 0x13c4928ef90346 0x3cf204bc01300ca 0x25a0d1c9eb1202 0x5ca04bc0130ce2)) (q (w 0x1320b9c01300ca 0x3a0c79f404d8102 0x4a040cac102a2 0x52a0b9c1730ce2) (w 0xe143b188e90392 0x19c42248491060a 0x34b438f8abf1f2a 0x3e20a5c92511ce))) (q (q (w 0x5cc0a589330ce2 0x25b40328013012e 0x26ac71f893e812f 0x4c04b80650ce2) (w 0x2cdc2d6414b924a 0xd3c3d885850aae 0x39cc0b086bd0706 0xbd402c89fd098a)) (q (w 0x4c20b0c2d1074a 0x20f40b082a9026a 0xf4c06880d91022 0x24cc248861112a2) (w 0x99c13d825b00ba 0x239c4d5893f084a 0x81a098c925120e 0x4c439680ab0112)))) (q (q (q (w 0x19c4492890711ce 0x25b402d88e70296 0x4c032804f012e 0x241c1d284be809f) (w 0xe2423e861d0ce2 0x24940328013009e 0x26ac5b9404f812e 0x2ae33888e7124a)) (q (w 0x13c05580e1157d 0x4c4b68925012e 0x1d34209404f80ca 0xd2405280a907e2) (w 0x2584263847d13fa 0x19c414783a504d6 0x1940278013120e 0x239c13582d0812f))) (q (q (w 0x4c032804f0ce2 0x35cc5608a5c814b 0x16dc02382610a5e 0x2a66e68a6b099e) (w 0x1d43a3891510a5 0x18841df8f57001e 0xeec13583bd0b52 0x45203ac6711266)) (q (w 0x2a745e289511a8e 0x2e54174814e8157 0x4562fc871f05ba 0xc7203ac3e100e9) (w 0x25741df811501a2 0x317c03a82090156 0x25b40278097014a 0x4e032801300b6))))) (q (q (q (q (w 0x9c438f8eb30095 0x19c431084be8097 0xc12027c61d08fa 0x16e22486710c42) (w 0x20c2032c1ab0831 0x19c416840759066 0x296342877e812f 0x2ae713862f0381)) (q (w 0x93208ac3850555 0x2d0446888151812 0x4c4b686c90d96 0x4c22b89468263) (w 0x23c40db8988826b 0x269406e85990666 0x28043aa875707aa 0x17ac4e882430d8e))) (q (q (w 0x25b413b80130f8a 0x58602e89068297 0x9dc48381971349 0x4d44b687110026) (w 0x17a40b4895082e7 0x8f20b4c01312da 0x257477c80950c02 0xecc396896502d2)) (q (w 0x58449989070006 0x25b413b8135045a 0x26920b9c1730026 0x5cc4a388090136) (w 0x26e009845712da 0x25b413b8b350295 0x205c40a832e8297 0x3540db8d131022)))) (q (q (q (w 0x239c4b2895d0bf2 0x269420d83330296 0xf544e88757003a 0x115c13b80031402) (w 0x4c4b687110d8e 0x5ce59a88e68297 0x27ec62541ab84ee 0x52c4998907013e)) (q (w 0x1c4404d8013026a 0x143c2a6414b92da 0x274420d893f09a6 0x1de44a883d1141e) (w 0x9dc59a895d1766 0xd620dbc809046a 0x6dc4998f6f087a 0x52c4738947120e))) (q (q (w 0x26c009845712da 0x17fc1e48cda8297 0x133409841b789fe 0x1f1453086d91ada) (w 0x25b438e801304ee 0xad43dd8c988393 0x21fc2c8824f09fa 0x30c44589891682)) (q (w 0x25b43ab82770026 0x1ebc2b6851283c3 0x934098876f0f86 0x1d5c19981e10fb6) (w 0x1c7407981c90ea6 0x24fc06a81b712a2 0x283c1ea8c6312ba 0x17e410082ed134a)))))) (q (q (q (q (q (w 0x239c4b283b30e5a 0xf840018135120e 0x4c4b682770f8a 0x24cc1e08358836f) (w 0x52c04d896d036e 0x726176896c836f 0x2adc068847b12c9 0x106c2a6845107aa)) (q (w 0x7244ae865307a2 0x115c4a3823504ee 0x7264b680b10026 0x72449984831edd) (w 0x6dc4738947120e 0x25b413b809b0296 0x347204dc01308ae 0xe1451c82e70552))) (q (q (w 0x24fc21e8477097a 0x4d4499814b845a 0x297c38f81470096 0x344a0dbc96d04ee) (w 0x398c173887b055a 0x1d5c38f827707a2 0x269a0e4cd2d177a 0x6ac47381c91822)) (q (w 0x25b413b89d1177a 0x168459141ab836e 0x23c42cd860709aa 0x37458681d112a2) (w 0x115c2f585e914de 0x51c3e2896d0e3e 0x4c001896501a2 0x1a340558ee0836f)))) (q (q (q (w 0x18040eb8cb48157 0x25945e581b712ba 0xf5406889330006 0x297c13b871f0296) (w 0x4c09a822d12da 0x207c45585fa8393 0x68c2388c6b1932 0x23a4022803f172e)) (q (w 0x17d40e48757067a 0x2c8c15780ab12a2 0x25940db895d0c02 0xf54001843d01a2) (w 0x52c499893f134e 0x2f2c52f845704ee 0x25b438f80130f8a 0x4d411681470356))) (q (q (w 0x1edc7ca857e807f 0x97472d80458f8a 0x9dc473893f1a5a 0x4c4b68a5f0e3e) (w 0x10f44d0403f807e 0x251c0d1ca5f127e 0x4c22b809b007e 0x21fc3b88564807f)) (q (w 0x26e5cd88111312 0x6ae31d87570405 0x28a01fc03f1249 0x28e10980430ae6) (w 0xfe01f842f0301 0x53a0c0cad511cd 0x1f0c41880bd0182 0x249205ec6c71032))))) (q (q (q (q (w 0x10bc4d3403f807e 0x311a0e8c9070393 0x2e8427184f917a2 0x22220ebc5eb1752) (w 0x11a453588791a9a 0x241c76689be83c3 0xb7401341ed888e 0x239c01f813503da)) (q (w 0x21240bc80c4804f 0x89a0bcc8191312 0x11a45cd8b6b1a9a 0x200451141ed8fba) (w 0xef407e42038c3e 0x7b455d4213807e 0x39c0798c5f0f8a 0x9c2fc81ab007e))) (q (q (w 0x25b438880130d8e 0x4d4223821318f2 0x1f5c49940e7807e 0x3a344b289490e16) (w 0x22944c4887f09f6 0x13543958bd11796 0xc8c543895109ae 0xa14483826d0e3e)) (q (w 0xfc06880fd048a 0x9c2fc87c512da 0x39e009813501ce 0x111c079c98f120d) (w 0x9745bc8aba83db 0x25b40f6871f1b9a 0x9c62f80130bf2 0x31e40738135007e)))) (q (q (q (w 0xfc09a844701ce 0xba45118aba81cf 0x3cc16e871f04ba 0x44c1dc893318f2) (w 0x4d422380e712ba 0x25b401f80270bf2 0x44c46f40278026 0x17ac4f640e79d2a)) (q (w 0x3ce07182090c7a 0x7b600985930361 0x3ac430383dd1d39 0xc4a8896500be) (w 0x4c4b6893305be 0x3a109c05d0766 0x17c3038a0910e6 0xc4a889650e6e))) (q (q (w 0x84c766893305be 0x4c4b683b300ba 0x22cc3ce8b588427 0x181c27f893f0a52) (w 0x75c4b2872b03c2 0x4c3e2896d0006 0x2f2c7c284c918be 0x9b438f89510356)) (q (w 0xfc109890705be 0x9c31e85eb12da 0x3ca0d5c8e703da 0xe6c48341d785ba) (w 0x25b401381ab03ae 0x241c0b5893e8357 0xfa0f0c43903af 0xcb44ae41ed98be)))))))) (q (q (q (q (q (q (q (w 0x317c47380130006 0x2f2109c03f0356 0xbdc4a8872d00d2 0xc241df898100ce) (w 0x1f745b586d10552 0x349c1dd89df127e 0x4c3e2896d0006 0x317c1d982090bf2)) (q (w 0xfc0d58027026a 0xab466640678426 0x222c26c852514fe 0x2f2c4c989d10eae) (w 0x4c6938c230e3e 0x25b413682090bf2 0x259435c895080d3 0x25b42fc8003053a))) (q (q (w 0x1c7c12e8c5f0026 0x2574483826d00d2 0xfc109820900ce 0x9e0d5802712da) (w 0x19e3028177137d 0x38244b240698476 0x26fa034c6c700d2 0x126c74f81a500a6)) (q (w 0xa140338501109a 0x235c7cf80690e5a 0x25b40b283b300ba 0x24fc3ee823b0f8a) (w 0x19e00988091166 0x3b406d8639035d 0x1a9454382190eae 0x17bc483871f04da)))) (q (q (q (w 0x235c4b68951099e 0x25b403380cd03ea 0x251c404803f11ce 0x19e009802708ae) (w 0x282034c10d1e91 0x1a406688d71c62 0x182c086823902da 0x239c11d806712ba)) (q (w 0x251c404803f12da 0x19e013801308ae 0x180c3b78d8f0d75 0xfb42be89cb034e) (w 0x259441b87c30b12 0x20243e28469156e 0x164c00987dd028e 0x317c4b687110d8e))) (q (q (w 0x281403384a3127e 0x251c01f88090766 0x1a6013801308ae 0x1e1436081f30935) (w 0xf3c74384c502b6 0x20242be8c331396 0x1b42050c4a30766 0x4c54384eb0662)) (q (w 0x1c7407185f3028e 0x317c4b68951099e 0x24fc03380690142 0x20241d98a0513be) (w 0x4c22b89470946 0x1a42034c027007e 0x1aec26e82291386 0x18243b6874b0ef2))))) (q (q (q (q (w 0x15f44e583cf0b2e 0x9c404803f0026 0x2f609082408143 0x288c0c28d330c4e) (w 0x1f142348ab7179e 0x1b1c01081ed0fba 0x28144ef893f12da 0x19c25188090766)) (q (w 0x1a44ae80a112a2 0x4c22b8947007e 0x17f47a94021804e 0x11a40588ab712ca) (w 0x2574251893f00ce 0x84142896d00d2 0x9c0098457128e 0x8601f8c5f007e))) (q (q (w 0x1c0c0658b9b1311 0xf0449a893f0fba 0xec50089330eae 0x115c4a3803f0d8e) (w 0x2f2c2f98dcd04da 0x1c7c03380130f8a 0x9c010890712da 0x197c0858c5e80d3)) (q (w 0x1264395846d12ca 0x251c066803f0afa 0x84483801308ae 0x1a4033896d004e) (w 0x1b2c328889480d3 0x35c58687570aee 0xc8c443851d0db6 0x1a44a88047099e)))) (q (q (q (w 0x9b403385f304ba 0x9c01089070e3e 0x3bdc3d8406992da 0x25b413680b90ede) (w 0x1de41148a3918be 0x25b406688090afa 0x1a44ae8021120e 0x9c0098457128e)) (q (w 0x15244b240a1807e 0xe143d689c30ede 0x27444cb87530992 0x2844a887391402) (w 0x19c06688090d8e 0x25b4010890704da 0x115c4a3806912ba 0x1552050c0270026))) (q (q (w 0x66406184cd0a96 0x8743368b31032a 0x25940e6810b105e 0x4940fb8151168a) (w 0x11c1368457053a 0x2f2c4cb838f070e 0x317c4b6871f0026 0x284329813312a2)) (q (w 0x334483806912ba 0xfc40480670042 0x25b40138457128e 0xecc50240218026) (w 0x2ecc3bc40279012 0x25201fc809046a 0x10445ba4067845a 0x1e2a034c93f08d2)))))) (q (q (q (q (q (w 0x6c4009409586f6 0x1cdc4f781688143 0x2844b6895100be 0x26a058c01301ca) (w 0xa245e88267003e 0x3a41ff880d166a 0xc3e286c711ce 0x25b42f5801315e6)) (q (w 0x1b245cd818a8137 0x10cc0bc801f10da 0xa245e8820304ce 0xffc406820107aa) (w 0x239c4b2895101d2 0x3943e280b10136 0x4c57980030042 0x21a204dc96d0bd6))) (q (q (w 0x27a40e9893f0fba 0x114403883011e7a 0x8b425e835b06a6 0xc01089470892) (w 0x96c267841d1516 0x25b42f580130bd2 0x8400d40b1828e 0x21a200dc96d0e3a)) (q (w 0x80400f84331026 0xc0443688e7101a 0x2c42248353102a 0x99c00d8753128e) (w 0x17a420e8bd304b6 0x2bcc04d84cf1516 0x39448685eb12da 0x251a00fc0210026)))) (q (q (q (w 0x1f742de409b9316 0x2c601080130fb2 0x99c1b6858b1c21 0x27c05883d50f86) (w 0x2f4412186c70e22 0x3cc4998e870512 0x26c4a388e701d2 0x3942f587c512da)) (q (w 0x17ea061c01f0026 0x1d6c3b885c90cbe 0xa2405889650a06 0x20342ee8d631a2a) (w 0x24cc473801b01d2 0x10745e9809b0c2a 0x141c38e84cf1516 0x84486801f0186))) (q (q (w 0x17ac009896d01ca 0x944df401f920e 0x249439b88710d12 0x96010894712a2) (w 0x251c492810510e1 0x111204dc02112da 0xd4c12b807100c2 0x1d4c07e810f06b6)) (q (w 0x35f41358871051e 0x251c47389250036 0x243401285070136 0x7c483802112da) (w 0x172200dc01301ca 0x257200fcaff0b9e 0xc34434401b8036 0x26e13589d4804b))))) (q (q (q (q (w 0x3dbc1e083890891 0x30e010809b124a 0x1aec33c816312c9 0xf3c070804910de) (w 0x18842be803f0c12 0x8404d89251012 0xbc2065c0c31266 0x96c20683530092)) (q (w 0x3841c483d50a1e 0x318c40480210c42 0x328c23d40cd92da 0x3362fe8503019a) (w 0x35e20d8ad50891 0x152455b87e90b85 0x3344b2812909ee 0x254406b81330d8e))) (q (q (w 0x239c49980130f8a 0x336010896d124a 0x3b12076cae50a85 0x3f6404864d0af6) (w 0x2b94076886f1679 0x1cb401085fd01fa 0x2b8c2068a9081db 0x38dc22882a9127e)) (q (w 0x3b44b28ab70c6a 0x24cc06580d7019a 0x188400988e70186 0x8404d89251012) (w 0xbdc3d183548187 0x16b407d800f0506 0xde44f9807b09e2 0x7cc2c1808f06fa)))) (q (q (q (w 0x1afc26286c511ae 0x1740b280ad0472 0x2024061860b0476 0x115c4a389070c42) (w 0x27d203dc0210026 0x7cc353849b0702 0xcda056c0210026 0x30e010844917ea)) (q (w 0x24ca065c8f51f3d 0x444007406980d2 0xda40e340cd81fe 0x9c406883d481af) (w 0x4b44d040ed92da 0x9c40108e3f0712 0x35c32b40fd92da 0x24cc11a80ed08f6))) (q (q (w 0x4c07e8bb30892 0x3b603d88e70042 0x1c457d880902f5 0x2ecc2248235038e) (w 0xe146eb80d101c2 0x840768951184a 0x239c4b6807b04e2 0x25b455f807a81db)) (q (w 0x3b401f88e701c2 0x3b60388afa807f 0xeec00983b900d1 0x17da01fc03f124a) (w 0x249207ec44913d2 0xafc21a40ff8862 0x27a42c186c50c8e 0x1ec16e896d0876))))))) (q (q (q (q (q (q (w 0xfc11d860b0472 0x25b45b980211012 0x8403d803f01fe 0x3e7c0a2815881ff) (w 0x1ec16e80ff1cfa 0x188401f823b0c16 0xb6207fc0211012 0x1ec44b8876f0196)) (q (w 0x15f432380490a86 0x202411c80ff11ae 0x1ec16e80210c42 0x1ee01f823b0c16) (w 0x30a065c9e90875 0x1ec01f8bb311ae 0x1ee050803f826a 0x11444f483f313d5))) (q (q (w 0x241c050c3a50ece 0x106c212825b127e 0x3bc11d83d307aa 0x8403d81611266) (w 0xb544b640c3924a 0x30e061892501ff 0x30a082c76f13e9 0x30e03d80210676)) (q (w 0x22c42288bfd0fe9 0x205420681f905c6 0x1efc2c589331312 0x9ec1338353127e) (w 0x167c7b7875304b6 0x345420d84250ac2 0x1c74267890709d6 0x25443108809101a)))) (q (q (q (w 0x8431c8641124a 0x1ec00987c512da 0x30c47380e30be6 0x42c54089508217) (w 0x239c07185f312da 0x1f644c4410b8186 0x165436a80c50f86 0x99c4068d2b0326)) (q (w 0x1f144b68b3504f6 0x18e407185f30026 0x33b44b240c58c82 0x1c4461984990982) (w 0x25b47b78933018a 0x26e43a980c311ce 0x1ec40480210afa 0x314610812c818b))) (q (q (w 0x42c4738925120e 0x316010807b0186 0x124437822b0a2d 0x20242be89071372) (w 0x1ec010810b018a 0x31606188e701c6 0x314061821b11cd 0x1d4c1a48328818b)) (q (w 0x202448384eb12c2 0x254438e8d1504b6 0x84062826b12da 0x30c47380e300f6) (w 0x28641c089ca8217 0x9ac08589070656 0x42e03d8021018a 0x2eda087c5f31501))))) (q (q (q (q (w 0x147450382610b16 0x11c5e38dc7158e 0x31646e68951099e 0x17cc4b6810b0e3e) (w 0x49606188e701c6 0x1ec4395876f05b1 0x8ac4b241458f6a 0x514437864f0092)) (q (w 0x202424a857d1266 0x17cc09285070c42 0x30c03d802111ce 0x30e08582dd018a) (w 0x30c062c03f12b9 0x30c01389068187 0x4c01f80e5128e 0x16242c58642804f))) (q (q (w 0x34542cf826704f6 0xf3c4a8871d099e 0x126a085c7530aa2 0x1b041c0886f0cfa) (w 0x25442be89cb079e 0x25b4319810b1096 0x8d461e84c30026 0x46c47380e90be6)) (q (w 0x30c22488090c42 0x1cbc58341258042 0x180c2be87370d8a 0x1194087896512a2) (w 0x1c40be410f81d2 0x49442580fd12a2 0x17cc074810f0216 0x2024483811b11ce)))) (q (q (q (w 0x9c4b689250c42 0x30c11a80210892 0x4c01f80e5128e 0x6f40c1831c804f) (w 0x112449283691d2a 0x13f45a6895081fb 0x2adc3f8887f0082 0x14d45ba8f9316f2)) (q (w 0x5ec18584511266 0x112449f86211012 0x373406182350042 0x17cc01f80130f8a) (w 0x25b4013871f11ce 0x24cc2288c28807f 0x20241e0817b0196 0x17cc6e6803f0c42))) (q (q (w 0x1c7c00987c511ce 0x8d4010896d004e 0x1b24012403f8186 0x29ac36d816f10c2) (w 0x3c41fe81c1102a 0x266c68a80d101ba 0x1f1446b8951099e 0x24cc3ee82350e3e)) (q (w 0x1124009880901f2 0xcec49282710186 0x25b4013803f0042 0x133c5978d14804b) (w 0x14c42be89510bde 0x289c02480ad02e2 0x249413880250c66 0x202419d817b01f2)))))) (q (q (q (q (q (w 0x30c010893f0c42 0x25b4013871f05ba 0x8422489a1007e 0x21a2012c07b0186) (w 0x4c5b588791762 0x9406240278042 0x11243248762804b 0x1061cb8570807f)) (q (w 0x1ee62782af13d5 0x348a056c0dd07a9 0x2afc58681b70d92 0x9400d871f04e2) (w 0x164c49987c512da 0x9a061c22d0026 0x35340e989410d92 0x288c6f780b716aa))) (q (q (w 0x1f745f18a6b08d2 0x3f474a893f063a 0x239c11680c3124a 0x1f144b6871f0042) (w 0x6c00989330006 0x1f92013c0250b26 0x164c012801b1c52 0x2a410189508187)) (q (w 0x9c061893f0a6a 0x25b42f5871f12ca 0x4c49980030f8a 0x9e01285930036) (w 0x3fc492843111cd 0x8401285930036 0x13fc395824a8153 0x25440aa89cf0ada)))) (q (q (q (w 0x82407183f51a8e 0xc4b280a9153a 0x9c00985eb1266 0x164c4b680250036) (w 0x96c3198a84804f 0x249474a83af038e 0x1c451a89511406 0x1c7c11684bd15f6)) (q (w 0x25b401285930036 0x843108449004e 0x239c7148f6a8153 0x942c9801b0152) (w 0x3fc7b540a9804e 0x942c9801b0152 0x164c0728947004e 0x87c00940278026))) (q (q (w 0x2b4443540a9804a 0x77c27a8433055e 0x18cc00f899b1646 0x103c4a884630bea) (w 0x3be430080ab124a 0x257449989650862 0x112424e8027045a 0x9400987c50042)) (q (w 0x239c054896d0e3e 0x6e00d80248153 0x241c4b28067033d 0x3be401280130006) (w 0x239c05489330036 0x2a6013895c80cf 0x6341e182a710a5 0x1c40e381bd1c4e))))) (q (q (q (q (w 0x12f423f8afb0902 0xf04055c3b90c42 0x1124116805d1df2 0x19c05488e70042) (w 0xbcc03789e880cf 0x247449b862101ce 0x8b400d804b02d6 0x944b688df125a)) (q (w 0x6e0108449004e 0x24cc218804b1249 0x1be033802112da 0x1d9c30084511665) (w 0x24cc001890712ca 0x941168ef900de 0x4c3e680210892 0x6e47380670036))) (q (q (w 0xf040548ef90155 0x84224822d00ba 0xd5a00dc8e70036 0x27a4047831300ca) (w 0x112411082310ec6 0xf1c148800e80cb 0x1be010809a80cf 0x8c40c18067011d)) (q (w 0x33406b81c50442 0x19e2248369078e 0x241c0338da51acd 0x2e8c6b040678042) (w 0x91c27a86d90b22 0x30342e9871d0d96 0x474090865f12a2 0x187c1018d4d093e)))) (q (q (q (w 0x11a443c8b6b1446 0x9c033893f0fba 0xc4b285f90f8a 0x2494009802518c6) (w 0x25b4054893300de 0x54c06b40678036 0x1d6443180cd0626 0xe94224896d06d2)) (q (w 0x353405e40ab8042 0x11a45118bcf042e 0x1b1c01380250026 0xc6c6b340bd92da) (w 0x24fc1b480ab10c6 0x1b1c388809f017a 0x112448383a500ce 0x318c00187c50042))) (q (q (w 0x1bc4928013004a 0x6c4b680a91266 0x36f414d8cd080cf 0x1c7c1388d2d008a) (w 0x1bc4928c6300ce 0x1f142fc80a91266 0x6c012801312da 0x11440fb876680cf)) (q (w 0x4c3318d4d0d3e 0x22b2037c0250042 0x142c840ab8aa2 0x1bdc3f68c0506d6) (w 0x2234453877110b2 0x2f5430d80ab0c8a 0xf8474386c70e22 0xf0449f87dd0f8a))))))))) (q (q (q (q (q (q (q (q (w 0x24940098025120e 0x25b403380270772 0x258c0608e0e8157 0x1c441b68bd50dae) (w 0x3546b183d50d8e 0x19a43ae88d1000a 0x229445c885b1102 0xf84407853b1116)) (q (w 0x24fc63187dd074a 0x2ac037896d0782 0x241c01383b9124a 0x1f14012801b0bf2) (w 0x8422480670026 0x2f63888e86800b 0x96c3b380ed06b5 0x153c35189d103ee))) (q (q (w 0x25b422487531992 0xe9400d80250bf2 0x4fc78a40c18042 0x1a6c4a8865f0be2) (w 0x1b5c12d8547099a 0x1bc00280c11402 0x2ac66389650f8a 0x17e4013895d074a)) (q (w 0x2f41e0893f0fba 0x9400980210892 0x19c4838e870d8e 0x3a002c96d0036) (w 0xf141e180cd006a 0x1cec3b88e2113c6 0xe9405e8e87000a 0x25743e2896d120e)))) (q (q (q (w 0x4c0108067004e 0x33418b8356800b 0xda403281c7007e 0x318c09840358892) (w 0x9c012801317aa 0xd201fc96d1a5a 0x114401f893f10de 0x185c3ed8d4d0c36)) (q (w 0x1c7c68186330f8a 0xee4492800504e2 0x84033802712ba 0x25b400980250036) (w 0x1cf46028590807f 0x229c36487d90db2 0x34b40138645111a 0x94138871f1a06))) (q (q (w 0xfa032c96d0026 0x1943ed861b1702 0x14009801b0f8a 0x25b403383b9124a) (w 0xd8c6128950807f 0x2e644b287ed1dc2 0x19a44e3865f0cce 0x9c4ae87c51b5a)) (q (w 0x1c7c2fc80131806 0x196452802512da 0x1be4b680b11335 0x24fc5ea846b00e9) (w 0x1fb46028451006a 0x388436c87530e7a 0x36b4032873b0d92 0x34b43e2849d00de))))) (q (q (q (q (w 0x4c138803f1806 0x25741dc89250bf2 0x6c0108067004e 0x944b680050e3e) (w 0x11c266851c806b 0x197c4b28ee112a2 0x4c2a5869b0996 0x9c4ae80250bf2)) (q (w 0x2e0a032c96d0e3e 0x198c1268b3f1b7e 0x19401a85390fb6 0x9c401f8c030f8a) (w 0xee449285f90026 0x1438f801b00ce 0x205201ac02512da 0xac4156881b18c6))) (q (q (w 0x36b44d487710dee 0x94010801300de 0x25b45de86c71a5a 0x1d74450866880cb) (w 0x19429c87db0cc6 0xd45de89d10a9e 0x1c7c138803f1806 0x17e41dc8925000a)) (q (w 0x84009896d0f8a 0x19c00d849d004a 0xd8428e4005826a 0x249201acbe30037) (w 0x844ae89470136 0x1544351403f804e 0x349c01089a91992 0x17e400282090026)))) (q (q (q (w 0x15740534065804a 0x1b5c2a386a280cf 0x27aa032c0650c7e 0x25441548043189e) (w 0xe439681e505f2 0x34943ec806480df 0x1bc36387110f86 0x55455f89070f8a)) (q (w 0x178c120881504b6 0x205c40880271a4e 0x25b463183d504ce 0x17e4009814f0242) (w 0x1407080250412 0x24cc55f8907074a 0x25b4002802101c2 0x602032c03f11ce))) (q (q (w 0xfc00280651a76 0x19408b800480cb 0x196013895d007e 0x4c14b8203127d) (w 0x116425c800a80df 0x24fc12d8b7f0142 0x1c7404f8425032e 0x9c4b682c512a2)) (q (w 0x841d28013000a 0x4c012800312ca 0x18044874075920e 0x24fc3ee846912ca) (w 0xc01080750c3a 0x118203ac013004a 0x12e475883990016 0x96c5bf80a11ce6)))))) (q (q (q (q (q (w 0x106c2128197127e 0x259404f83a50c02 0xc03a8711120e 0x25b400280270042) (w 0x19449980250026 0x15cc020400b807e 0x842fa8d1903be 0x1f14012896d0e3e)) (q (w 0x86002819d0026 0xc4b2806f12a1 0x3640108013004a 0x12c1ea899b01d6) (w 0x25b41388065028e 0x24cc002803f0016 0x2dcc483400b928e 0x1744b680050782))) (q (q (w 0x4d4032800b1ed6 0x115c00940058152 0x2e3698005800a 0x38f428086851c99) (w 0x1e1c04583b71076 0x19c410387070e0a 0x4e00287250cfe 0x389431084e70f59)) (q (w 0x144b388090e4a 0x1c9c3378a588043 0x9fc52489c8804b 0x2492013c0050e4a) (w 0x2b0201fc00512aa 0x288c5b58a6b0536 0xeec4df893f0022 0x2544391804716e2)))) (q (q (q (w 0x146e589be8083 0x1ca452589be8097 0x940024065800a 0x17e400189650082) (w 0x9648389330f96 0x150c00287251b6d 0x10602586470c9a 0x13242d38e711d89)) (q (w 0x202454f86e70092 0x10400280470e4a 0x254409989071e62 0x1403280251dce) (w 0x194009800513b6 0x9616b8925007e 0x295a01fc94f0009 0x2d844f081370592))) (q (q (w 0x3be411684a102ce 0x110a020c0050c02 0x19fc33880970bae 0x9fc1b887068097) (w 0x1c94712867f0c26 0x30d4002406f800a 0x1df46dc806c80eb 0xa346a88f1719ee)) (q (w 0x1943928e4d0542 0x1408688b50c16 0x14047c8800e80cb 0x100438283bf077a) (w 0x1b600287250cfe 0x32aa04dcbdb127d 0x1b400189650c02 0x239c002893300ca))))) (q (q (q (q (w 0x12012c025124a 0x1bfc2d240659072 0x38944d78c1480db 0x3aac002409f800a) (w 0x29e39a80048143 0x12054c4e10009 0x1ccc00240ab89be 0x2f671280048163)) (q (w 0x12060c6eb0009 0x1b8c00240c38dd2 0x32e3708004818b 0x1206ac4ed0009) (w 0x1d9400240d78dbe 0x376272800481b3 0x12072c7310009 0xa6400240e78542))) (q (q (w 0x3e6143800481db 0x1207ec6e70009 0x113c00240ff8ebe 0x43637d80048217) (w 0x12087ca4b0009 0x20b4002411b8816 0x4966bf80048243 0x12098cd390009)) (q (w 0x219400241359aba 0x4fe6d88004826f 0x120a2cd890009 0x1dac00241599bd2) (w 0x58652b800482b7 0x120b1ce2b0009 0x2dbc00241699476 0x5be5d5800482db)))) (q (q (q (w 0x120b8ceef0009 0x22fc00241779246 0xf601e800482f7 0x120c1cf610009) (w 0x202c00241858ce6 0x6362bc80048317 0x120c9c2490009 0x244c00241959276)) (q (w 0x66654f8004832f 0x120cec6fd0009 0x1c940024087810e 0x6965268004833f) (w 0x1200bc00b002d 0x290400241a7880e 0x6be53c80048357 0x120d8cc750009))) (q (q (w 0x28f400241b799f2 0x73654680048383 0x120e9cc570009 0x25d400241e594c6) (w 0x7d61ca800483db 0x120fcc39f0009 0xbec00242039c9a 0x84e50e8004840f)) (q (w 0x1210bc3d90009 0x2be400242198c4a 0x87662080048437 0x1200cc0190009) (w 0x2154002421f8516 0x88e60580048443 0x12113c9af0009 0x1b9400242298502))))))) (q (q (q (q (q (q (w 0x8de14980048463 0x1211cc8930009 0x27c4002423d853e 0x73e0e780048483) (w 0x12121cc530009 0x2ac40024247908a 0x92e4e080048493 0x12126c6130009)) (q (w 0x34bc002424f93fe 0x26604c800484af 0x1212ec3470009 0x1e04002426189ce) (w 0x99e4b3800484cb 0x12136c27f0009 0x14400241498292 0x2e005873e80a3))) (q (q (w 0x12138c4030009 0x7fc00241098212 0x967b58024800b 0x1c8c02382010035) (w 0x239c4a889070266 0x96c01084c91266 0x2f4126819d0196 0x6e24e819f007e)) (q (w 0x70e21e81870385 0x2fc0ffc8c1127d 0xaaa13bc0d5004a 0xc7c034896503c6) (w 0x241c1d988e707a6 0x9dc4048025134e 0x1a6499819f01fa 0x94034842303fd)))) (q (q (q (w 0x49c0cf80fd01aa 0x1a601288e70036 0x3d340e08e210b65 0x24fc06883c70792) (w 0x67c2c98bdb07aa 0x268449f427784b6 0x49c13b893284f3 0x94473801b00d2)) (q (w 0x23c16787088037 0x82034c67d0a02 0x18cc3fc4021833a 0x5a420781fe824f) (w 0xe00189650c02 0x333a0ffc9330042 0x1afc2c1879500d2 0x22d476289b10396))) (q (q (w 0x20240cc82030092 0x8ec3058593033e 0x8fc3fe4069834a 0xc0ff806904b6) (w 0xe012801b1266 0xc473802b128d 0xd344a3401b804a 0xe01280031266)) (q (w 0x9c4e484050a01 0x251a013c26d029a 0x141c473802b01a6 0x4fc342850080d3) (w 0x88c29587870e0a 0x34e338867f033e 0x251c00d806980d2 0x7fe47380250056))))) (q (q (q (q (w 0x251c0ff86a10025 0x6c47380250056 0x125c74389468037 0x239c00d803f0056) (w 0x35408885b283ff 0x24fc26480348223 0x93446080cb04b6 0x89c3918047033e)) (q (w 0x6c03289071636 0x7fc24880bd12a2 0x19424b80250056 0xd647380250036) (w 0xac01a8021128d 0x347a64035804a 0x125a006c0cb14e2 0x9400d803500ca))) (q (q (w 0x340cc403591ce 0x36109819f04c2 0xd406982710349 0xac4a380210036) (w 0xd40344021804a 0xf340064069804a 0x1a4036813f00ca 0x8401280350036)) (q (w 0x239c012802b128e 0x6e04f8002801b 0xc00d84e90019 0x340e680988043) (w 0x340b48c148057 0x241c4be8c4a806b 0x6c012802b128e 0x1ba001c0030042)))) (q (q (q (w 0x9a00dc19d007e 0x5a40074021833e 0x6a013c3c9078e 0xfc010401b8006) (w 0x10200dc0030036 0x1c140e685010096 0x3433f819f0026 0x6c0018025079a)) (q (w 0x43c6bd8f2a8027 0x18342e287888043 0x841e380270912 0x19fc0cf87050e0e) (w 0x35c3a84021801a 0x16c434282030a86 0xc9c1e580fb1616 0x1c1c280860104b2))) (q (q (w 0x19fc0cf826d0e0a 0x3aa448381cd001a 0xf344a38021042a 0xc0068013004a) (w 0xc415140138036 0x29c41138c0e8037 0xc33f819f017a 0x180401a40218026)) (q (w 0x6c0504027801a 0x1c140138501034a 0x3433f819f14e2 0x8401283cd0056) (w 0x6ba001c0030026 0x2fb40d3400d8472 0xf2009c72b09fe 0x86001801b833e)))))) (q (q (q (q (q (w 0xd6a00dc0130035 0x9e08d80258336 0xae34381e90b99 0xc669e89cf12b9) (w 0x18c432f8c610fd5 0x2d6446080cf0ede 0x6ac01e80ed001e 0x14f4001872d035e)) (q (w 0xcc01881c4806b 0x6a018c4c90336 0x1f14001853d006a 0xce21781808037) (w 0xf5200dc01b00ed 0x241c074803584d2 0x112201ec95d11ce 0x6a01fc41b0302))) (q (q (w 0x794018401b817a 0xc0c388c10436 0xf5420d825b0136 0x24cc074880d01e6) (w 0xf416e895d11ce 0xc00d819f124a 0xc604d89328037 0x168c12d84c90435)) (q (w 0x257447380e9166a 0x238c00d8633124a 0x14f4010401b8006 0x245c0cf8bda8083) (w 0x65c047404b9232 0x27dc1bf813b1cce 0x1cac5ac84ff1212 0x67c01840698c0e)))) (q (q (q (w 0x74c7bd81608063 0x1a4020406d8e5a 0x24fc58f80be8083 0xc025895d1266) (w 0x6c020807680df 0xecc0364041817a 0x3f4016800e80db 0x3440de819b078e)) (q (w 0x1b4483826907aa 0x8b421e83c9030e 0x1bc4ae8925163e 0x1dc034819f0006) (w 0x4a00dc01b0082 0x94118402d801a 0x960018239074a 0x1c8c5ca852f0089))) (q (q (w 0x254448380e9008e 0x25744738933124a 0x238c30e802d004a 0x2e545bc40418006) (w 0x24fc4838f9501d2 0x12c4ae88e71266 0xc4718041001a 0x163a006c01b10de)) (q (w 0x87c1ea800f01a2 0x56c013807904b6 0xc0cf86210042 0x1ea010c22d0c3a) (w 0x97c0fe8ce30106 0x841c6863d171e 0x24cc49289070bd6 0x1874016802512ba))))) (q (q (q (q (w 0xc4006800307f2 0x3600d886f00ee 0xf41ea825b035d 0x2574473892501d2) (w 0x2672010c003001a 0x11444f489eb0552 0xb639680259a0e 0xc6001819b0195)) (q (w 0x337405a80391b81 0x13d43c28ad1011e 0x6c451c8bed0f5e 0x19542ac817f03be) (w 0xc40e381bd0c66 0x10f411689330006 0x1c8c0cf8951120e 0x344078801312a2))) (q (q (w 0x9a44d383d5015a 0x8b421e802d120e 0x24cc49285eb163e 0x3400d800312ba) (w 0x36006806f0042 0x32009c4c90181 0x3603b801b027e 0x24cc0cf8bdb1575)) (q (w 0x4e2006c00d0037 0xc18a40218006 0x251a018c00d005b 0xc00680310372) (w 0x2c2378436801b 0x3e541ea8b9504be 0x17ac3e280e90402 0xc6001895c8017)))) (q (q (q (w 0x3a020c0ab0181 0x263c1de83bf024a 0xf7c073800e808b 0x11e1df8e95077a) (w 0x34025c10101a5 0x2aea036c02100d3 0x1be3e582a91f02 0x1bc33f819f0e0d)) (q (w 0x1a44a3806d001a 0x1a61e7800d9266 0x180c4b281e311cd 0x2024024857d1d8a) (w 0x1a443a872d0a9a 0x1a60068235087a 0x25944738e37127d 0xf3c0248ec50c06))) (q (q (w 0x1b639688090afa 0x15400780f91d59 0x8d4307805f018e 0x1a4036893280df) (w 0x107a034c00d00de 0x24944a3806d8046 0x1a6001806900df 0xb2c01640798202)) (q (w 0xb6006806900f2 0x1fb4048849f1581 0x153422889e91e7a 0xf542ba827504c6) (w 0x1a6074843d046a 0x257447389330282 0x6740018c51124a 0x10f443a800d005a)))))))) (q (q (q (q (q (w 0x2f6c48c4079801a 0x22640ce407b922e 0x1ec4ae88e7127e 0x1ee03c872d0006) (w 0x92c24d81f30369 0x8e4083816c8107 0x2463968003074a 0x6fc07b815f1dfd)) (q (w 0x7cc0f5807d0d7e 0x1404426849b0112 0x131412381d30106 0x202443a83b302ca) (w 0x1ec04882350e5a 0x1bc016800d00f2 0x53429940798006 0xb403c807b8cfe))) (q (q (w 0x1ed2016c00d0e5a 0x20242be8621017a 0x3c18b822080f3 0x40c0e181c701ee) (w 0x18a03ec3690892 0x2c0c3d640639012 0x202431080bd0986 0x3c44ee4083833e)) (q (w 0x27a449f409189a2 0x1ed425f87dd0b06 0x202431080bd0106 0x112411a800d033e) (w 0x9e2041c00d18a2 0x241c47e89a713f6 0x34492808312ba 0xc037802d0006)))) (q (q (q (w 0x67c080807a805b 0x2660cf807a8107 0x20e016800d0105 0x53413e80af023d) (w 0x251c00a88e70cfe 0x2fd404c800312ba 0x25744a3801511ce 0xc006802d0106)) (q (w 0x239c0358078802b 0xc4ae872d00a2 0xc4048120805b 0x1b44a3802d0e5a) (w 0x25740778e150006 0xc4928015001a 0x1b403c8946805b 0x241c0e4872b0006))) (q (q (w 0x9e05e802680a3 0x96c001819f0c42 0x23f442783d500d7 0x251c48380ef00a2) (w 0x34036802d12ba 0x5649280150006 0x15f40c681f91391 0x19fc0cf814d00f6)) (q (w 0x560068015005b 0x11a022c4470089 0x6c00a4047888e 0x2c02006c00d005a) (w 0xf5408c8b5908d6 0x1f744778be312ca 0x239c483893f01d2 0x257439587c5124a))))) (q (w 0xc0068e870782 0x8f406040158042 0x106c035401b81ba 0x3a44068cbd07aa) (w 0xc449288e7127e 0x8400a800d0782 0x2b 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1416257950665934526023531455061164490555097112),(1,1744998),(2,905329640121639065),(3,222653386473476),(5,38386973823950984403296281),(6,1491046),(9,129757942677573),(10,810731504334061665),(11,3579055706600542281753),(12,120952051105864),(13,1062977068898230316),(15,8154433776309922422881),(17,4362575925),(18,574462515836030891175454122039),(19,70125519857959036362457132),(21,990912329042026655),(22,8456552544),(24,835668),(25,83566440849437),(26,29140078370836),(27,116560312934465),(29,3800412115392084123673),(30,954855490180259885),(31,869298642132312108),(32,1062977069167222948),(34,1044941228570124316),(35,106115020038172),(36,15906611296),(37,106111328632929),(38,9740205152084126932996),(39,106115422470188),(42,7969898751338826735644),(45,106111328157724),(46,106115154387097),(49,869298092913721388),(50,12282306662),(51,114912388030561),(52,17631448850032062990645213042966367887406091436057),(53,7379566927572841627685),(54,116556755902517),(55,116561118920831),(56,79724055724060),(57,507614962566603453970093580332),(58,12617949337),(59,117659959025761),(60,1044945627421343788),(62,66498041364278158012284956),(63,918811848412078109),(64,21193736436933694006246111839862612131782034849796),(66,25994118978730491717664792),(67,119859922100268),(70,9445638276685834993760),(72,391859901724794885),(73,497710233178895315504487972967),(74,1076488965278654567),(75,106115489800318),(78,532505),(79,14295687212),(81,3578997139462407987212),(82,1153041915560050814),(83,15638012073),(84,14295834821),(88,1908905),(89,77378668915751992878637152),(92,60480052191273),(93,7121298996997542584416),(94,1941548),(95,38386973706857394091696156),(96,129757942939812),(97,15839297700),(98,15839592612),(99,972865490711109768),(100,100608870948889),(102,117108861214748),(106,14295801989),(108,1941709),(110,13490495621),(111,32988905938979),(114,1908937),(118,11342749829),(122,25388696716618210033680388),(124,11342749859),(126,15570862244),(127,1941739),(130,9445795929611163263020),(131,8560081976654650449964),(132,15570903221),(133,7416383844085530689580),(134,11342512172),(136,120960574332956),(137,117110136283164),(138,77378373754335459048562716),(139,100615514923037),(140,3772768372338461291498327674961945),(145,70124745013636549728862311),(147,968391028141432860),(150,106115556130860),(151,16321753078515690612342788),(152,11342749842),(153,13422501913),(154,936859236700594309),(155,1058449278337572908),(156,116561118920801),(159,1941722),(160,954873082366599253),(161,869295344738877536),(162,129756667912361),(164,13758963876),(165,477900169165576248200763047964),(166,17248010336),(169,106114550341660),(171,100616656592982),(172,106115020169382),(174,77378632022263844989739145),(177,120960709206217),(178,995401631863611488),(180,118761551241349),(181,56628808704041),(183,15839437001),(184,972894631460675782),(185,83568588398628),(186,1787975785337233453),(187,129757942816931),(188,144294679113623489539858044616911869911044),(189,846763600760578092),(190,905316444572622988),(193,117111478722729),(194,117111478624300),(195,120409073868828),(196,66195809913892944357875757),(197,13154721836),(199,869295344738279453),(200,12080635969),(201,140751448383532),(202,99517614858376),(205,116561655931021),(208,16118715083659572337251583732801060893),(209,7120875587156192862236),(212,60755016410209124541104156),(214,1153043562679885950),(216,127558181560484),(217,8560190076241860485289),(219,14295834788),(221,121508719665180),(224,15772483780),(229,77379370009135226016702560),(230,117111478624409),(231,7379566928677790097504),(232,92362533871645),(233,1044931881915850885),(234,7859204788742070648872),(235,102265856516151),(240,7121294492298537394231),(243,1153027620029317148),(246,120960574890137),(247,58337423088455539783352423),(250,15772065961),(253,3914958193967011518789530981605405),(257,127557980299428),(258,98961751048217),(259,815244451555352679),(261,100608871079977),(262,35738289102901),(264,122610244370528),(267,905323042716328089),(268,117111478624419),(270,118761551634580),(271,11074297900),(274,65289927228433716745543816),(276,1153051260469248096),(277,77379370009135229238321248),(278,106113677860892),(279,98967321280557),(281,4362510372),(282,106113677393948),(283,905329639316201516),(284,11342749740),(285,106113677860960),(288,8560081979954259320968),(289,118211795820692),(291,1153049061714428000),(292,15570862124),(295,15771967652),(296,954846689859543064),(297,584378427639960483573290598444),(298,119687456436870088726020100),(299,1153051260939149481),(302,129755862048812),(306,15570378885),(307,14295834720),(309,106115557138476),(313,7416460408577932116064),(347,1153027620231045280),(348,7121267463552941146215),(349,1067474621144481888),(352,869297543762133020),(353,414377899861417989),(358,855784546259722390),(361,8117522257819062239384),(364,100066833317991),(365,819750800901554279),(373,2109529069008961982502910709432344),(375,905332388095271008),(385,1071986469458272300),(392,96218744381484),(394,14228652184),(400,815235653717196865),(418,999917329072046176),(425,8707709976289287110700),(426,8707655929794820931628),(429,8707709976288884260908),(430,463903200232415267),(435,160630559239924339899699236533196367822872),(436,102813799907356),(439,117111478722713),(441,12148056108),(454,46732801245213),(460,56826413392393993112879148),(462,77378668843675153561550892),(466,106114751733804),(467,77379923429475132065447980),(468,11879653420),(470,118211795820725),(474,11879653534),(487,1062960025931423840),(491,265741517489152020),(498,15906480172),(501,15906725932),(514,1153050711652548704),(516,264937304471284079640568807428),(523,328785314934104084),(527,116556755902524),(528,117111478722656),(536,106115020038188),(542,106115557187612),(548,106115556016156),(559,58337422993843657013297181),(569,171519594190328402101925363156717838516242),(570,240189082819596848264777154576),(572,7121289991997915218074),(578,869295343665283174),(587,100616588664877),(591,7449534511),(592,65289927228429318027944084),(594,869295343664537645),(603,71335183515813066667647072),(613,572010485164728400),(621,21103969179243074370800930443997315144),(641,13423403111),(642,14362927207),(644,436899747228983364),(663,3247009793179455217672),(664,8191327260608715497568),(678,7121298999746523037792),(685,5192886188118604524571224812871777),(693,102258138521641),(701,14027432032),(702,14027399264),(705,14026940512),(736,633897541549340921010334974048),(744,98960409075741),(747,1153052359444095102),(750,391859901389021204),(751,31133418946813199529615398),(754,2398324456702093926429),(765,69827176546398),(766,119311441764448),(769,119311441666144),(770,119311441272928),(773,119311307055200),(775,119310501748832),(782,106115557187628),(784,12953460780),(785,71939794175218854493814921),(794,47832447107097),(806,121510330736736),(813,995415378645057565),(816,4353868500592994476102),(818,10779734354278186541230661527931663916847421603844),(824,17248559230),(828,122610245099616),(830,122610244640864),(832,122609976205408),(833,122606217838688),(837,869297540876206108),(841,106115490046048),(855,60814736653244685496058832783675940889),(856,16040943742),(857,65289927250955012343316576),(861,9445732885817342951520),(862,16040452222),(863,9445732885817342558304),(864,9445732885816805687392),(886,14362271847),(887,91817744228407),(888,3579091737046694527005),(895,141300197212256),(896,12913288357932669026327),(909,3800358072196287201305),(912,1153052361390276734),(917,15638012006),(929,64878635999314),(940,56826413396897592673140780),(947,7121298999746523037740),(948,116552259510301),(959,140752388079742),(965,1076488965479981159),(966,869299193499730016),(979,968391031161602144),(987,3837170494450901999641),(999,3800452665933491224649),(1001,1004398384079945824),(1015,1153052359041409150),(1019,986407079945338908),(1020,990910129816936476),(1028,17248559200),(1030,46733271146521),(1032,216056316706820),(1034,218255339962372),(1037,217706389553168),(1042,14228324417),(1043,3350793),(1045,128654337433645),(1049,220455168622608),(1079,15906586668),(1082,869298093518168160),(1083,120960574455877),(1089,4706036548646205145038142409859169),(1096,105557210341421),(1100,382838407476650009),(1102,270245117116358661),(1114,986405426651365472),(1117,98960409075757),(1120,1532036),(1131,990902431893364832),(1136,5354813653491273922465216791248900),(1142,463924643527991334),(1154,109962437927015),(1165,19647000130797662296588317),(1172,414379549934198803),(1178,869295345543938076),(1180,19042832368891128747065360),(1182,122609975935072),(1197,240180014621494573192085487634),(1199,100067035111527),(1207,42540042523427078370521400097104519264),(1211,47833118335007),(1212,56629010030633),(1220,3911115109376611991556),(1223,103366241099924),(1235,32988905971753),(1241,117661167190105),(1245,130856782905440),(1246,12147900548),(1250,2576158204948905229210320479182870),(1253,1071967225186164832),(1264,106114751733918),(1274,9445804952206936621100),(1277,98960140623917),(1278,106115691053182),(1284,1044931881915932808),(1285,990910129816936596),(1290,3800358068347996520473),(1291,39715433032384132140569281051145478247),(1299,128657692295196),(1304,106115691372670),(1307,35738087759908),(1308,12953460894),(1311,92363003699245),(1315,46733204037661),(1327,32439150157865),(1330,328785314464317460),(1333,531457195314110505),(1338,954878033189175392),(1339,3247009808025748152345),(1342,3136275277845557878804),(1354,414379550068875332),(1357,584362711161498060632718368812),(1361,436884902009765917),(1364,9999712309),(1365,257522661590278888780783230993),(1371,47832917008409),(1372,797228950245154824),(1373,1482810),(1376,16624427273292065200537604),(1387,46733271146525),(1389,238715522013962265),(1390,905329639316308121),(1392,213857293451268),(1396,1153027620230996128),(1399,4353827965997123420182),(1403,1004359347591594057),(1405,106115691372688),(1406,8560284664479895593158),(1420,29318849468125857821376516),(1421,109961364119641),(1422,9445602263833278414911),(1423,46732801318941),(1424,35737685041193),(1426,65288156192370657376256055),(1427,91817140273207),(1434,46732801245209),(1436,95668317397088),(1445,463922444504809545),(1451,50583374045204),(1457,1115663763749165848855449471942660),(1458,3136275277845490769940),(1461,69822948237350),(1478,414379549934395411),(1479,436899197338689565),(1482,3579064689608527872017),(1486,972895730300821651),(1491,1837526928593756245),(1497,121510329843740),(1512,436899197540278292),(1518,1783460091014864912),(1521,572022030372134943),(1523,990910679572824092),(1524,25993897523213369436422148),(1528,7969862727489610219665),(1530,88520954478620),(1535,31132533327434734136270873),(1543,12282249348),(1546,1499268),(1552,32439150026777),(1553,3246811622151735681029),(1557,972895729294246041),(1569,534855080313171294920592531476),(1575,1765480877145907216),(1583,1482806),(1587,257522661147534504764931063812),(1591,436884902009823263),(1595,38387490386846387553165344),(1605,3578997142212260896793),(1608,7933059319031923941522),(1613,4353854988144777797702),(1627,32988905807891),(1630,32439150157844),(1633,436884902009708561),(1640,468396903785332753),(1641,463918594066292761),(1648,35667112131297494144983062),(1664,32988905840659),(1667,869299194304995488),(1677,968391031162069145),(1688,436896998315434013),(1715,128657693253660),(1721,31435650374687562141933576),(1722,3579091737048036646929),(1734,8560194579840548241553),(1740,32040113307019470459617296),(1748,56628540153878),(1753,1787958191875989522),(1776,797228950245154852),(1797,3800308532599312220164),(1802,29140078272532),(1808,128657692196892),(1811,121510733455388),(1849,106114550341785),(1856,1648386740300103743),(1858,8781713156152967176329),(1863,118780872923781789647544352),(1864,1787962040972025885),(1888,51083093344458027612405906),(1899,4353827965996116385811),(1906,102258943893524),(1908,436900846807425041),(1912,571992890361061405),(1916,117108257234972),(1923,77379443782593027605930080),(1936,77379960377012525682901136),(1941,12550684804),(1942,108314446045346),(1948,46733271146515),(1964,106114550341728),(1975,869298094457823328),(1978,77379222417164391754752096),(1989,7969898771131109802080),(1994,29139809804293),(1999,869299193499557984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480832 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x24fc3958cbd00f1 0xc449288e701d2 0x5600a800d0782 0x297c59a844900d5) (w 0x239c49f8065120e 0x541e0892512ba 0x20944a38003001a 0x45c49240158006)) (q (w 0xb200ac015001a 0xc18a80150096 0x1c40bd8c0e802b 0xf0449f8a5f0892) (w 0x121448380890786 0x249400a800d00ba 0x117c58f895c8043 0x540068003124a))) (q (q (w 0xc03740158042 0x1c045774021802a 0x5409c802c8063 0x32001c0210006) (w 0x251a001c0030772 0x2a42d9400d883e 0x389c09f8144802b 0x5610c80cd002a)) (q (w 0x245c47b816b1231 0xd404340218006 0x90c71380d1019a 0xacc31a89650032) (w 0x239c4928933120e 0xc00a80a90a0e 0x359c1f5816e8033 0xb605480cd0b66)))) (q (q (q (w 0x82c016821f036d 0x5400c8925120e 0x389c09f816e802b 0x5405481130b66) (w 0x29c1f28040802b 0x544ae40198472 0xbe402b8f2a802b 0x8e43ac839905b6)) (q (w 0xb600180a7074a 0xb4483800b00b5 0x239c492893306d2 0xb61e08015087a) (w 0xbe416d882b08f1 0x62400789e100ae 0x1504053843d078e 0x4c400181870792))) (q (q (w 0x13429740358792 0x2e9c4c48179104e 0x132407e40418c76 0x98c13a80410b46) (w 0x3a41fc83d517a2 0x5242a140418e76 0x239c49289330082 0x29c16e85eb0a0e)) (q (w 0x8144734035806a 0x241a01ac03504b6 0xd447389330076 0xf0401680150006) (w 0x42c1bd8622805b 0x2f41a9895f064a 0xc11c80a70316 0x148c01540358a82))))) (q (q (q (q (w 0x2594319810b011e 0x168c4af831100e2 0x13241a9835b0bba 0xc11c818b017a) (w 0xe942f58449006a 0x188c085402b81d2 0xd4c060874f12be 0x2494015886f0a86)) (q (w 0xe9411c801911ce 0xae0018449014e 0x5401581d71265 0x24fa015c003005a) (w 0x239c49280359132 0xb400a802b0083 0x2bec0a987668057 0x8e417b8d8d058e))) (q (q (w 0x12e22480a7074a 0x1eb426186bd02a5 0x319a026ca310ce2 0x132408c8a770562) (w 0x39402680c117c6 0x112428380bd0c42 0x96c38c85eb0f8e 0x2cd4001825f04de)) (q (w 0x239c4928907127e 0xac025802d002a 0xb402080148057 0x6c007402b8056) (w 0x6e05e80e502ee 0x6a016c0a70089 0x29c084401b877e 0x241c01d8c5e8083)))) (q (q (q (w 0xc473801b0082 0x48a00ac0150056 0x39402f8d070766 0x3be410e401b8006) (w 0x1164ae802b8c1a 0x188425e81a915f5 0x12e00a8449045a 0x1eb42b68c770ce1)) (q (w 0x2f431080e50f5e 0x764175804d8ede 0xacc4bc8da9093e 0x241c49982d90e32) (w 0x51c24e82370096 0xc00a80450bd6 0x14621e80968097 0xada02bc6071855))) (q (q (w 0x28c402e81ef0ce2 0x2dac49f40658006 0x6c04982a9087a 0x17c499822d15ba) (w 0x313a00dc0150006 0x1fa449c87711d1e 0xe3c49f897900a2 0x269c1738423070e)) (q (w 0xb6438c82690566 0x51c499801b120e 0x11402589250bd6 0x52a00dc003002a) (w 0x241c38c826914be 0x12c492801b00ba 0x540238003002a 0x6e0728078802b)))))) (q (q (q (q (q (w 0xe04406841b0a99 0x3fc36082110f16 0x272c4ae8049027e 0x99c2be8809079e) (w 0x11647382350006 0x6c4ae826902e5 0x2494022890704ce 0xb44834045802a)) (q (w 0x1b0433e813e805b 0x1eac3d980491472 0x39449980b90ede 0xc11a857d1012) (w 0x6a016c935005a 0x11e00189330076 0xb600a802d0089 0x31c00783b31411))) (q (q (w 0x8d4053805f00aa 0x11600a802d0c1e 0x7c405981bb02cd 0x8a43b78a3905b2) (w 0x39429880490f56 0x8d446b857d1012 0xc00a802d0c1e 0x17e46214015808a)) (q (w 0x239c49280e10412 0x58c31985ff002a 0x3e545ca8b62805b 0xb646d4849f07aa) (w 0xc49985f9120e 0x5e00b895c808b 0x239c2da8933005a 0x5449280c9002a)))) (q (q (q (w 0x60c00b402d91ce 0x16d400a83b91266 0xec0268978802f 0x241c104893305b2) (w 0xc4ae80150bf2 0x12c1f086648097 0x38c0a78c231252 0x1c641d6895d0c7a)) (q (w 0x8240168017120e 0x16d447387c70bf2 0x5e00180150a0e 0x3841e9842f0309) (w 0x2572016c925002a 0x54016804b9a62 0x324022402d924a 0x259449280e1005a))) (q (q (w 0xb600b801511ce 0x334c49940418082 0xee4001890712ca 0x5c01688e70082) (w 0x17c1128216802f 0x394124402d8c0e 0x2a41e9842f0083 0x13600a824301a2)) (q (w 0x25740778e15046d 0x1564928015009a 0x9bc12f8c670b39 0x241c38c82b3071a) (w 0x17ac31e80ef00aa 0x54499804d12ba 0x13600189250a0e 0x10941e28c910ed1))))) (q (q (q (q (w 0x39cc49f847f059a 0x13402b83c1027a 0x24ca026c015124a 0x1d401683b903c2) (w 0xb60018017009a 0x5c2020c0a90081 0x102026c4cb0ada 0x7344838925134e)) (q (w 0x154212847280ab 0x25e424f81d90256 0x24cc16c82b31b52 0x24940e689070e32) (w 0x7ec02040558006 0x15400181cd002a 0x18340f68633009a 0x141400b8015093a))) (q (q (w 0x12c001802d12ca 0xb44b28015124a 0x12c00289068097 0x23147404005802e) (w 0xd743a18979102a 0x2a545ab801d01b6 0x1784499807705b2 0x24fc4b285870c7a)) (q (w 0x7600182dd0872 0x136c28485470995 0x199c3ee85fb0ee2 0x7415c80030bc2) (w 0x18f449f800505ba 0x10c403a895d0872 0x1bb44b2804b06de 0x542838017005a)))) (q (q (q (w 0x27f43bf40058006 0x1bfc301893d1e0e 0x5f43e94017800a 0x3d6406c807f0d82) (w 0x5413983cf026a 0x142be801b0dfe 0x272c1bf878a803b 0xb600181f502b2)) (q (w 0x141e780490039 0x14c4315865a803b 0x235c2be80e515fa 0x12e002860f002a) (w 0x6a026c00504cd 0x249400a80050066 0x6c002802c8037 0x124115813e805b))) (q (q (w 0x180c7ba8a390f6a 0x15607288090afa 0x7dc1fb8ab90989 0xe40a88155023a) (w 0x13240e0852d12de 0x15428289650bba 0x15f440480e50d26 0xc00a80e3000a)) (q (w 0xb44838719008e 0x14026895d0be6 0x6a00ac00311ce 0x11a016c0050842) (w 0x141400e89070772 0x5400d88e7002e 0xc016895d000a 0x12c02a8504802b))))))) (q (q (q (q (q (q (w 0x1340018015000a 0x257c03082f8800b 0xd6c06a835300e2 0x112405e818b0472) (w 0x5600183b3000a 0x20200bc1111181 0xcd40518e0b08de 0x96c13a8263067e)) (q (w 0x6e00183d507a6 0x93c0e083c71e59 0x2fc49f80171c42 0x249449980b1002a) (w 0x5e11c80c4802b 0x2c400a8033017a 0x7c3fc4015924a 0x1428180770c02))) (q (q (w 0x257c17b401d8006 0xc05e823906a6 0x7600e8014805b 0x1804068801f0b5d) (w 0x14281807707a6 0x2c41d9802d085e 0x5400e89250006 0xdfc25d87b2803b)) (q (w 0x6c40478b251106 0x282c5f884a105ee 0x18041e880d104b6 0x14499807707a6) (w 0xc20d83b30f9a 0x5449280b1003a 0x8e40588026802b 0x544ae401d874a)))) (q (q (q (w 0x1fa47748a14802b 0x25e46d482b31582 0x241c3db8f950eee 0x254449988e705b2) (w 0x144828b1b124a 0x322c483401f8006 0x5400f402791ce 0x17d40938000803f)) (q (w 0x25444998077120e 0x144828147093a 0x544ae80030f9a 0x2dc007402d803e) (w 0x1bc440d83c71b66 0x24fc3f484711aea 0x1ddc0b5897902d2 0xb6448385f50c02))) (q (q (w 0x25444ae893300ee 0xb40018005124a 0x3a1200ac015003e 0x93c06a80610f16) (w 0x8e40c5810d017a 0x44460a401f8006 0xf4412d824f1c42 0x7c1e0893f13f6)) (q (w 0x249405883b30366 0xcc00a800500ba 0xecc0d9801f124a 0x1400a805d0162) (w 0x27c00a401f92ba 0x7c24b8014805b 0x254200ac925005a 0x544ae401f800a))))) (q (q (q (q (w 0x76002801c802b 0x24cc473800b120d 0x2e2c9803f003a 0x2c41d980e90035) (w 0xf44a8893311ce 0x164c00289250016 0x13ba005c0150bd6 0xa430e806100e6)) (q (w 0x62c00e810d05ee 0x1405883b30472 0x2d5c12f8be88037 0x18cc59a8b8d0586) (w 0x29940fb83c105a6 0x241c0748b6514fa 0x164c00d801f11ce 0x2c1f080150bd6))) (q (q (w 0xd4473401b924a 0x54492801b0782 0x66c54d400b8016 0x8e40c580bd05ee) (w 0xc00280b10766 0x4319807c8037 0x51c3e6849d045a 0xc499816b127e)) (q (w 0x745c781a0803b 0x5ac4bc877708e2 0x241449982d9120e 0x17ac2c980050036) (w 0x303a00dc003124a 0x1c4129817b026e 0x12f457d847f0902 0xf04310822d0892)))) (q (q (q (w 0x2f41e0893f148e 0x5400589250036 0x7605880248037 0x466884711b31) (w 0x1dc413482b312f2 0x7416c89070eee 0x8b405f893f087a 0x17ac24e8933163e)) (q (w 0x24944a88717028e 0x129400187cd000a 0x2c00a89250036 0x5a005c05b0003) (w 0x9c00ac0bd0162 0x2e00f800b124a 0x388402188771ae5 0x34440a824f04aa))) (q (q (w 0x32dc12d827504c6 0x24fc21183d107a6 0x1458d87170582 0x5e001895d11ce) (w 0x5c48382690e35 0x254400088e71266 0xc49280050016 0x27ec160893e802f)) (q (w 0x239c074880d008a 0x2c0008925002e 0x5c0198924802f 0x6cc0a940178016) (w 0x1405883b3098a 0x7633881e68037 0x9649f8a5f120d 0x2494338801d0036)))))) (q (q (q (q (q (w 0x400b8a310016 0x2b6c0c789068037 0x5c00d892511ce 0x1ac450b400b8016) (w 0x2c41d984c50ab6 0x5e0018671000a 0x8b400b80510041 0x11444bc89068037)) (q (w 0x19c400b86210986 0xc2248933045a 0x5c0288024803b 0x6e00d801d045a) (w 0x5c2ad86bd1ce5 0x19c400280b10766 0x2aac5ee40178006 0x10944bc8e91010a))) (q (q (w 0x17d4159804f127e 0x24144a88933120e 0x6c0a38005002e 0xc000800b124a) (w 0x6c492801703a2 0xae200bc00b0002 0x2c00b800300ba 0x9d41eb40018002)) (q (w 0x3e4101400b81d6 0x1afc5f38679002f 0x43200dc5fd1766 0x13242b6851d0072) (w 0x241c404818b0326 0x400ec01f0e2e 0x7400140218006 0x93c33c8542803b)))) (q (q (q (w 0x8e446f8247068a 0x237446a85ef0162 0x140c01081331366 0x18840008809000a) (w 0x96400740218006 0x8e40e98b9d05ee 0x188400285030162 0x259430289070006)) (q (w 0x24ca010c0010042 0x24fc21e8f6f00d2 0x239c4ae80e9197a 0x942013c0030f8e) (w 0x144a880270266 0x25bc07f84b6804f 0x6c01340298006 0x241c11a88090162))) (q (q (w 0x6e0108001124a 0x140e780291edd 0xcc00d40279012 0x6e4b28021124a) (w 0x4fc2a186811e41 0x18140b281cb0d7e 0x1740918059048e 0x8ec1d984c50162)) (q (w 0x259448380031012 0x237a00dc0010036 0x2ada010c1330282 0x4a438b84f7138a) (w 0x9c47389511266 0x16d44d987c70162 0x241c0018001000a 0x2c9c17b401b8036))))) (q (q (q (q (w 0x24cc22883d104b6 0x21d402e8f9f0836 0x249448380b10766 0x400d80030f8e) (w 0x1fb42c181048037 0x2024228848115f6 0x7dc0314027817a 0x3846108417025a)) (q (w 0x18a014c92511ce 0x254401482350892 0x68c4924029800a 0x2492016c0010052) (w 0x239c014802d15b6 0xb600d80298002 0x5ac4bc812d1639 0x1f7401340338006))) (q (q (w 0x24cc1e08f9f127e 0x202411d87c70066 0x452013c0030c42 0x269c1738451085e) (w 0x1c6413482b312f2 0x378405d40338006 0xcc49984771f3e 0x9a438c82dd004a)) (q (w 0x249401380031012 0x6e000801b005a 0x95c3d982bb0b81 0x1bfc00289fd0b06) (w 0x1e9c01040258766 0x8600185031366 0x9e20280a50a85 0x1aba016c0010d15)))) (q (q (q (w 0x259420480071196 0x32dc013827504c6 0x108c012824707a2 0x241c02d80b10766) (w 0x8d401086ff0052 0x6c016893f1266 0x144a88717124a 0x1e001800111ce)) (q (w 0xa40708e150039 0x1400d8021124a 0x1e003800111ce 0x40148143120d) (w 0x1c82003c0070036 0x23b422887c115ee 0x7600187c707ce 0x1bfc058802515d1))) (q (q (w 0xc0c2a140218476 0x27d42c1857b011e 0x1c841088683017a 0x9e00180b90ede) (w 0x259449e86050b91 0xacc05c876f003a 0x241c49980298006 0x1428189510042)) (q (w 0x72010c0030dfe 0x241c4b2876f0566 0x76001895105b2 0x4003801b0041) (w 0x8411d80648043 0x6000801b000e 0x26f2003c0311935 0x241c00dc3bf040e)))))))) (q (q (q (q (q (q (w 0x24fa010c0030002 0x241c1dd81590dde 0x5ac55d402d8002 0xb400180010063) (w 0x5744c7402d9266 0x92019c001000a 0x40ca8033096a 0x182012c6710766)) (q (w 0x943c6808b04ca 0x1405883b3032a 0x66c06140258002 0xc00285030f4e) (w 0x9ac05e862106b6 0x1af41de82da8067 0x2c40ac83b30ab6 0x40028671120e))) (q (q (w 0x1ec201ac003005a 0x2f4310835b00ce 0x4002837304d6 0xe45358bfe8073) (w 0x1dbc3e385d7127e 0xc00f86710172 0x7e016803511ce 0xb400f8025120d)) (q (w 0xec1b98032804b 0x334c4b287a712ba 0xc00080050a06 0x94016801f11ce) (w 0x7e01080059266 0x1400081e100e9 0x24cc001801f05ba 0x251c000c0010772)))) (q (q (q (w 0x7e35889ba800b 0x12010c3670005 0xb64738025813a 0x2e743fb8017001d) (w 0xac281860102d2 0x227200bc003005a 0x9428c88e104ea 0xd62fa89508067)) (q (w 0x6e001801b0059 0x254200ac015120d 0x3b5a01cc02d0056 0x116c4b2895b09ee) (w 0x8cc1e98c6f002e 0x17d477c87c7041a 0x2c6200bc02d0006 0x28dc65e82751dae))) (q (q (w 0x75427b83c1127e 0x241c05880171266 0xac28187c7124a 0xe42fa8005002a) (w 0x2494448802d0006 0x2c6200bc001002a 0x24cc1e0893f0016 0x24945518d010bca)) (q (w 0x5c00a8005085a 0x146c17283d08017 0x22a40ec8832802b 0x198434a86450b86) (w 0x3b5c13780f4802f 0x1a7c23a83d3146e 0xe2c00a856f002e 0x8466184b10956))))) (q (q (q (q (w 0x8c38c85f501be 0xc01284f70f8e 0x177c17083d0802b 0x13dc28a85190d32) (w 0x96c06140178006 0x5400b84c907a2 0x844998d1b12ca 0x254401185f501be)) (q (w 0x1c643e38593124a 0xb401285030016 0x33844b240158006 0x7740ec89331a36) (w 0x140c4a8891b18de 0xb40018023041e 0x12c4255838b006a 0x5410789250046))) (q (q (w 0x2c3e38041017a 0x249200ac003000a 0x2c00280151642 0x5600d89068017) (w 0x5e00180310015 0x24ca010c3b90015 0x2c00a8021002e 0x2c45a82028017)) (q (w 0x1200bc0b1005a 0x5c12d89250466 0x182c2d74017920e 0xe9a010c02d0016) (w 0x24cc00f87ef0ad6 0x150c0a686b10052 0x193449289511de2 0x99c28180211766)))) (q (q (q (w 0x5c00588b5000a 0x2aa200bc02d0006 0x5c77c80050ba2 0x5400bc925005a) (w 0x5c0058320802b 0x317a00fc02d000a 0x53428189510052 0x5c005801f04ce)) (q (w 0x2e001802d002a 0x2c09c401592ba 0x2a6c17c40178002 0xc11c8053005e) (w 0x17c120401f805a 0x14f42a084ef0f16 0x860058003005a 0x13bc1aa853f0129))) (q (q (w 0xa600580030336 0x150c09b841b0019 0x53401080290032 0x3c53a81930f5e) (w 0xea40c58017003e 0x2c05e80b10472 0x1b4492400d8002 0x97200cc00b000a)) (q (w 0x11444bc401f817a 0x24cc001814d004e 0x3400b8019120e 0xf0c083800e801b) (w 0x6601680b10752 0x8601686050d65 0x3ce4013c1db025d 0x13dc06f8b4b15de)))))) (q (q (q (q (q (w 0x25444b285ef0b0e 0x844928023120e 0x4400f85030322 0x5c1f087c7001e) (w 0x94002800d0032 0x8a200cc003002a 0xb40a680bd073a 0x3ce40488026803f)) (q (w 0x161c27b8b4b15de 0x844a889650bde 0x2494011801f0a06 0x1400c82450322) (w 0x341f087c7002e 0x360018015004a 0x14c30780dd1f15 0x24f42824017805a))) (q (q (w 0x15f430782ef0d76 0x660168003029a 0x1afa00bc017001d 0x181449e8405144e) (w 0x860168bf5029a 0x132430b813f0181 0x13dc003c033000e 0x2b84410802112ca)) (q (w 0x98c0ba8f391162 0x2b5c00880ed07a2 0x254400787170bde 0x1b444887c7002e) (w 0xc00a80b105ba 0x8a2007c0010016 0x23400c83b50092 0x4a008c02d029a)))) (q (q (q (w 0x208430b8033027e 0x1f3c4588ae10cea 0x3ce42c384f712ee 0x8413a896502ea) (w 0x1c5c2f78ad707a2 0x3e4008893312a2 0xb74058800f048a 0x54001806d1122)) (q (w 0xdc51f80010016 0x344928891000a 0x3b02000c00b0002 0x6b45778b39023a) (w 0x25445a584f70cbe 0xf0c00885870bb6 0x107c0a687c702ae 0x5401680371176))) (q (q (w 0x22ec117800b0006 0x360068001000a 0x449283c11dc9 0x600680d1000a) (w 0x2c0c58a750325 0xb43028b9c801b 0x3c00e8932801f 0x53400f8503001a)) (q (w 0xdc00080090322 0x260058003000a 0x204441088af000d 0x96c131827515c2) (w 0x1c5c2f784f707a2 0x140c007895112ca 0x1f1c16e80b10022 0xc00a841f016e))))) (q (q (w 0x22ec4928a3f0016 0x1401b80010012 0x600083c50016 0x2001c16b0005) (w 0xeec00040058036 0x24fc0018932800f 0xee40028007120e 0x2)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h60 h62 h64 h89 h92 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480832 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3263 u123 123) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,Z765,(R (R Z1468 u25 25) u157 157),Z2253⟩,⟨⟨(R u7 Z304 7),Z3645,(R u7 Z304 7),(R u7 Z304 7)⟩,Z889,Z1585,Z2415⟩,⟨⟨Z476,Z3992,Z476,Z476⟩,Z1023,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2630⟩,⟨Z629,(R u71 Z1175 71),(R u120 Z2056 120),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3351,(R Z61 u130 130),(R Z61 u130 130)⟩,Z787,Z1503,(R u37 Z2287 37)⟩,⟨⟨(R u7 Z344 7),Z3706,(R u7 Z344 7),(R u7 Z344 7)⟩,Z910,Z1609,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z496,Z4028,Z496,Z496⟩,(R Z1070 u69 69),Z1857,Z2663⟩,⟨(R Z674 u142 142),(R u120 Z1215 120),(R (R Z2142 u58 58) u170 170),(R u120 Z2896 120)⟩⟩,⟨⟨⟨Z158,Z3427,Z158,Z158⟩,Z808,Z1532,Z2347⟩,⟨⟨(R u1 Z402 1),Z3818,(R u1 Z402 1),(R u1 Z402 1)⟩,Z944,(R Z1655 u92 92),Z2485⟩,⟨⟨(R Z540 u67 67),Z4070,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1094,(R u101 Z1901 101),(R u37 Z2712 37)⟩,⟨Z701,(R u121 (R u89 Z1274 89) 121),(R Z2194 u171 171),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3521,(R Z189 u67 67),(R Z189 u67 67)⟩,Z868,Z1562,Z2383⟩,⟨⟨Z452,Z3952,Z452,Z452⟩,Z973,Z1752,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z590,Z4141,Z590,Z590⟩,(R u7 Z1135 7),(R u101 Z1937 101),(R u120 Z2783 120)⟩,⟨(R u71 Z733 71),Z1341,(R u60 Z2229 60),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3310 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z771,(R (R Z1472 u25 25) u157 157),Z2260⟩,⟨⟨(R u71 Z320 71),Z3663,(R u71 Z320 71),(R u71 Z320 71)⟩,Z895,Z1592,Z2424⟩,⟨⟨Z480,Z3999,Z480,Z480⟩,Z1032,Z1819,(R Z2643 u113 113)⟩,⟨Z641,Z1184,(R u57 Z2070 57),Z2843⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3372,(R u65 Z65 65),(R u65 Z65 65)⟩,Z794,Z1511,(R Z2299 u173 173)⟩,⟨⟨(R u71 Z365 71),Z3746,(R u71 Z365 71),(R u71 Z365 71)⟩,Z917,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2465⟩,⟨⟨Z503,Z4035,Z503,Z503⟩,Z1077,Z1865,Z2677⟩,⟨Z679,(R u120 Z1221 120),Z2161,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3446,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u1 Z817 1),Z1540,Z2359⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z3823,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,Z950,Z1712,(R u57 Z2493 57)⟩,⟨⟨Z547,Z4105,Z547,Z547⟩,(R Z1100 u150 150),(R u37 Z1907 37),(R Z2722 u181 181)⟩,⟨Z705,(R u121 (R u89 Z1280 89) 121),(R (R Z2217 u105 105) u123 123),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z267,Z3550,Z267,Z267⟩,Z875,Z1566,Z2389⟩,⟨⟨Z456,Z3961,Z456,Z456⟩,(R (R Z994 u28 28) u148 148),Z1756,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z596 u92 92),Z4152,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u7 Z1145 7),(R u101 Z1941 101),(R u120 Z2795 120)⟩,⟨(R u71 Z742 71),(R (R (R Z1364 u25 25) u28 28) u155 155),Z2234,Z3231⟩⟩⟩,⟨⟨⟨⟨Z35,Z3319,Z35,Z35⟩,Z775,(R u89 Z1479 89),(R Z2270 u124 124)⟩,⟨⟨Z334,Z3670,Z334,Z334⟩,Z902,Z1598,(R Z2434 u103 103)⟩,⟨⟨Z484,Z4008,Z484,Z484⟩,Z1050,Z1828,(R u60 Z2649 60)⟩,⟨Z653,Z1196,(R Z2086 u33 33),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R u65 Z69 65),(R u65 Z69 65)⟩,Z798,(R Z1523 u62 62),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z369 71),Z3753,(R u71 Z369 71),(R u71 Z369 71)⟩,Z924,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2473⟩,⟨⟨(R Z515 u3 3),Z4044,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1083,Z1869,(R u120 Z2685 120)⟩,⟨Z688,Z1225,(R (R Z2167 u105 105) u122 122),(R u120 Z2909 120)⟩⟩,⟨⟨⟨Z179,Z3488,Z179,Z179⟩,(R u65 Z840 65),Z1553,Z2370⟩,⟨⟨Z440,Z3866,Z440,Z440⟩,Z958,Z1727,(R u57 Z2506 57)⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R (R Z4112 u62 62) u126 126),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1123,(R u37 Z1913 37),(R (R Z2748 u113 113) u125 125)⟩,⟨(R u7 Z714 7),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R Z2221 u123 123),(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z287,Z3604,Z287,Z287⟩,Z879,Z1572,Z2401⟩,⟨⟨Z460,Z3972,Z460,Z460⟩,Z999,(R Z1761 u97 97),Z2606⟩,⟨⟨Z602,(R (R Z4160 u62 62) u126 126),Z602,Z602⟩,(R u71 Z1161 71),Z2026,Z2817⟩,⟨(R u71 Z749 71),(R u89 Z1379 89),Z2238,(R (R Z3235 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3324,(R u1 Z41 1),(R u1 Z41 1)⟩,Z779,(R Z1497 u125 125),(R u37 Z2278 37)⟩,⟨⟨(R u7 Z340 7),Z3692,(R u7 Z340 7),(R u7 Z340 7)⟩,Z906,Z1604,Z2444⟩,⟨⟨Z488,Z4018,Z488,Z488⟩,Z1056,(R Z1842 u164 164),(R u60 Z2656 60)⟩,⟨Z665,Z1209,Z2135,(R u120 Z2890 120)⟩⟩,⟨⟨⟨Z141,Z3412,Z141,Z141⟩,Z802,Z1527,Z2336⟩,⟨⟨(R u1 Z389 1),Z3810,(R u1 Z389 1),(R u1 Z389 1)⟩,Z935,Z1642,Z2480⟩,⟨⟨Z525,Z4057,Z525,Z525⟩,Z1089,(R u37 Z1885 37),(R Z2697 u124 124)⟩,⟨Z696,(R u121 (R u89 Z1265 89) 121),Z2185,(R u57 Z2920 57)⟩⟩,⟨⟨⟨Z184,Z3501,Z184,Z184⟩,(R u89 (R u65 Z851 65) 89),Z1557,(R Z2379 u126 126)⟩,⟨⟨Z446,Z3943,Z446,Z446⟩,(R Z968 u67 67),(R Z1734 u33 33),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z579,Z4134,Z579,Z579⟩,Z1127,(R u101 Z1933 101),(R (R Z2774 u56 56) u62 62)⟩,⟨(R u7 Z722 7),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2225,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z293,Z3632,Z293,Z293⟩,Z883,Z1581,Z2409⟩,⟨⟨Z469,Z3982,Z469,Z469⟩,Z1019,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2618 u179 179)⟩,⟨(R Z623 u5 5),(R u71 Z1169 71),(R u120 Z2049 120),(R (R Z2829 u39 39) u56 56)⟩,⟨Z759,Z1447,(R u60 Z2242 60),(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z3298 120),(R u1 Z6 1),(R u1 Z6 1)⟩,Z768,(R (R Z1469 u25 25) u157 157),Z2254⟩,⟨⟨(R u7 Z305 7),Z3647,(R u7 Z305 7),(R u7 Z305 7)⟩,Z891,Z1586,Z2418⟩,⟨⟨Z477,Z3993,Z477,Z477⟩,Z1025,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2639⟩,⟨Z631,Z1177,(R u120 Z2057 120),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,(R u65 Z62 65),(R u65 Z62 65)⟩,Z788,Z1505,(R u37 Z2290 37)⟩,⟨⟨(R Z360 u136 136),Z3742,(R Z360 u136 136),(R Z360 u136 136)⟩,Z911,Z1614,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z497,Z4029,Z497,Z497⟩,(R Z1072 u69 69),Z1859,(R u60 Z2667 60)⟩,⟨(R Z675 u142 142),(R u120 Z1217 120),(R (R Z2143 u58 58) u170 170),(R u120 Z2897 120)⟩⟩,⟨⟨⟨Z159,Z3430,Z159,Z159⟩,Z809,Z1534,(R Z2353 u62 62)⟩,⟨⟨(R u1 Z405 1),Z3820,(R u1 Z405 1),(R u1 Z405 1)⟩,Z945,Z1656,Z2486⟩,⟨⟨(R Z541 u67 67),Z4071,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1095,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2714 37)⟩,⟨Z702,(R u121 (R u89 Z1276 89) 121),(R Z2195 u171 171),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3524,(R Z190 u67 67),(R Z190 u67 67)⟩,Z869,Z1563,Z2385⟩,⟨⟨Z453,Z3953,Z453,Z453⟩,Z976,Z1753,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z593 u92 92),Z4142,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u7 Z1137 7),(R u101 Z1938 101),Z2786⟩,⟨(R u71 Z736 71),Z1358,Z2230,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3313 u124 124) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,Z772,(R (R Z1473 u25 25) u157 157),Z2262⟩,⟨⟨(R u71 Z321 71),Z3665,(R u71 Z321 71),(R u71 Z321 71)⟩,Z897,Z1594,Z2427⟩,⟨⟨Z481,Z4001,Z481,Z481⟩,Z1041,Z1820,(R (R Z2644 u113 113) u123 123)⟩,⟨(R Z647 u69 69),Z1187,(R u57 Z2074 57),Z2847⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3373,(R u65 Z66 65),(R u65 Z66 65)⟩,Z795,Z1512,(R u101 Z2304 101)⟩,⟨⟨(R u71 Z366 71),Z3749,(R u71 Z366 71),(R u71 Z366 71)⟩,Z919,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2466⟩,⟨⟨Z509,Z4038,Z509,Z509⟩,Z1078,Z1866,(R u120 Z2679 120)⟩,⟨Z680,Z1222,(R (R Z2164 u105 105) u122 122),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3449,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u1 Z821 1),Z1543,Z2362⟩,⟨⟨(R u65 Z424 65),Z3824,(R u65 Z424 65),(R u65 Z424 65)⟩,Z952,Z1723,(R u57 Z2497 57)⟩,⟨⟨Z548,Z4106,Z548,Z548⟩,(R Z1102 u150 150),(R u37 Z1908 37),(R u101 Z2729 101)⟩,⟨(R u7 Z707 7),(R u89 Z1282 89),(R Z2218 u105 105),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3599,(R Z269 u5 5),(R Z269 u5 5)⟩,Z876,Z1568,Z2392⟩,⟨⟨Z457,Z3962,Z457,Z457⟩,(R (R Z995 u28 28) u148 148),Z1757,(R Z2593 u122 122)⟩,⟨⟨(R Z597 u92 92),Z4153,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u7 Z1146 7),Z1957,Z2798⟩,⟨(R u71 Z745 71),(R (R (R Z1365 u25 25) u28 28) u155 155),(R u60 Z2235 60),(R (R Z3232 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3321,(R u1 Z37 1),(R u1 Z37 1)⟩,Z776,(R u89 Z1485 89),(R Z2274 u124 124)⟩,⟨⟨(R u7 Z336 7),Z3689,(R u7 Z336 7),(R u7 Z336 7)⟩,Z903,Z1600,Z2435⟩,⟨⟨Z485,Z4011,Z485,Z485⟩,Z1051,Z1831,Z2650⟩,⟨Z662,Z1199,Z2117,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3386,(R u65 Z70 65),(R u65 Z70 65)⟩,Z799,(R Z1524 u62 62),Z2329⟩,⟨⟨(R u71 Z370 71),Z3754,(R u71 Z370 71),(R u71 Z370 71)⟩,Z926,Z1634,Z2475⟩,⟨⟨(R Z519 u3 3),(R (R Z4048 u62 62) u126 126),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1085,Z1870,(R u120 Z2686 120)⟩,⟨Z689,(R u120 Z1226 120),(R (R Z2168 u105 105) u122 122),(R u120 Z2910 120)⟩⟩,⟨⟨⟨Z181,Z3489,Z181,Z181⟩,(R u65 Z843 65),Z1554,Z2373⟩,⟨⟨Z441,Z3868,Z441,Z441⟩,Z961,Z1728,Z2541⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4113,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1124,(R u37 Z1914 37),Z2753⟩,⟨(R u7 Z716 7),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R Z2222 u105 105) u123 123),(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z289,Z3609,Z289,Z289⟩,Z880,Z1577,(R Z2404 u39 39)⟩,⟨⟨Z461,Z3974,Z461,Z461⟩,Z1009,(R Z1763 u97 97),Z2613⟩,⟨⟨Z605,(R (R Z4167 u62 62) u126 126),Z605,Z605⟩,(R u71 Z1163 71),Z2029,Z2819⟩,⟨(R u71 Z751 71),(R u89 Z1381 89),(R u60 Z2239 60),(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3325,(R u1 Z43 1),(R u1 Z43 1)⟩,Z780,Z1500,(R u37 Z2281 37)⟩,⟨⟨(R u7 Z341 7),Z3696,(R u7 Z341 7),(R u7 Z341 7)⟩,Z907,Z1605,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z490,Z4022,Z490,Z490⟩,Z1058,(R Z1843 u164 164),Z2657⟩,⟨Z668,Z1210,(R (R Z2138 u58 58) u170 170),(R u120 Z2892 120)⟩⟩,⟨⟨⟨Z155,Z3413,Z155,Z155⟩,Z803,Z1528,Z2340⟩,⟨⟨(R u1 Z392 1),Z3811,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z938 u3 3),Z1648,Z2482⟩,⟨⟨Z526,Z4058,Z526,Z526⟩,Z1090,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2700⟩,⟨Z697,(R u121 (R u89 Z1268 89) 121),Z2188,(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z185,Z3505,Z185,Z185⟩,Z864,Z1558,(R Z2380 u126 126)⟩,⟨⟨Z447,Z3944,Z447,Z447⟩,(R Z969 u67 67),(R Z1735 u33 33),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z581,Z4135,Z581,Z581⟩,Z1128,(R u101 Z1934 101),(R Z2776 u56 56)⟩,⟨(R u7 Z723 7),(R u89 Z1319 89),(R u60 Z2226 60),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3633,(R Z295 u69 69),(R Z295 u69 69)⟩,Z884,Z1582,Z2411⟩,⟨⟨Z470,Z3987,Z470,Z470⟩,(R Z1020 u92 92),(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2619 u179 179)⟩,⟨(R Z625 u5 5),(R u71 Z1171 71),(R u120 Z2051 120),(R (R Z2830 u39 39) u56 56)⟩,⟨Z761,Z1449,(R u60 Z2243 60),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3299 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z769,(R (R Z1470 u25 25) u157 157),Z2256⟩,⟨⟨(R u7 Z314 7),Z3651,(R u7 Z314 7),(R u7 Z314 7)⟩,Z892,Z1588,Z2420⟩,⟨⟨Z478,Z3994,Z478,Z478⟩,Z1027,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2641 u113 113) u123 123)⟩,⟨Z632,Z1182,(R Z2059 u103 103),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R u65 Z63 65),(R u65 Z63 65)⟩,Z790,Z1506,(R u37 Z2291 37)⟩,⟨⟨(R u71 Z362 71),Z3743,(R u71 Z362 71),(R u71 Z362 71)⟩,Z913,Z1620,Z2462⟩,⟨⟨Z499,(R (R Z4032 u62 62) u126 126),Z499,Z499⟩,(R Z1075 u69 69),Z1861,(R u120 Z2674 120)⟩,⟨(R Z676 u142 142),Z1219,Z2154,(R u120 Z2898 120)⟩⟩,⟨⟨⟨Z160,Z3443,Z160,Z160⟩,Z811,Z1537,(R Z2354 u62 62)⟩,⟨⟨(R (R Z410 u25 25) u137 137),Z3821,(R (R Z410 u25 25) u137 137),(R (R Z410 u25 25) u137 137)⟩,Z947,(R Z1657 u92 92),Z2487⟩,⟨⟨(R Z545 u67 67),Z4073,(R Z545 u67 67),(R Z545 u67 67)⟩,(R Z1097 u150 150),Z1905,(R u37 Z2716 37)⟩,⟨Z703,(R u121 (R u89 Z1277 89) 121),Z2201,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨Z261,Z3545,Z261,Z261⟩,Z871,Z1564,Z2386⟩,⟨⟨Z454,Z3954,Z454,Z454⟩,Z982,Z1754,(R Z2590 u113 113)⟩,⟨⟨Z594,(R (R Z4145 u62 62) u126 126),Z594,Z594⟩,(R u7 Z1139 7),(R u101 Z1939 101),(R u120 Z2791 120)⟩,⟨(R u71 Z739 71),(R (R (R Z1362 u25 25) u28 28) u155 155),(R u60 Z2231 60),Z3225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,Z773,(R u89 Z1474 89),Z2264⟩,⟨⟨(R u71 Z330 71),Z3666,(R u71 Z330 71),(R u71 Z330 71)⟩,Z899,Z1595,(R Z2432 u103 103)⟩,⟨⟨Z482,Z4002,Z482,Z482⟩,(R Z1046 u5 5),Z1822,(R (R Z2646 u113 113) u123 123)⟩,⟨(R Z651 u69 69),Z1193,(R u57 Z2076 57),Z2850⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R u65 Z67 65),(R u65 Z67 65)⟩,Z796,Z1514,(R u101 Z2311 101)⟩,⟨⟨(R u71 Z367 71),Z3750,(R u71 Z367 71),(R u71 Z367 71)⟩,Z921,(R (R Z1630 u64 64) u160 160),Z2468⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,Z1080,Z1867,(R u120 Z2680 120)⟩,⟨Z685,(R u120 Z1223 120),(R Z2165 u105 105),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3469,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u1 Z823 1),(R Z1550 u126 126),Z2366⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z3825,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,Z954,Z1724,(R u57 Z2499 57)⟩,⟨⟨Z557,Z4108,Z557,Z557⟩,Z1105,(R u37 Z1910 37),(R u101 Z2736 101)⟩,⟨(R u7 Z710 7),Z1288,(R (R Z2219 u105 105) u123 123),(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z284,Z3601,Z284,Z284⟩,Z877,Z1569,Z2394⟩,⟨⟨Z458,Z3964,Z458,Z458⟩,(R (R Z996 u28 28) u148 148),Z1758,Z2594⟩,⟨⟨(R Z598 u92 92),(R (R Z4156 u62 62) u126 126),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u7 Z1148 7),Z2011,(R Z2804 u126 126)⟩,⟨(R u71 Z746 71),(R (R Z1367 u25 25) u155 155),Z2236,(R (R Z3233 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3322,(R u1 Z38 1),(R u1 Z38 1)⟩,Z777,Z1487,(R Z2275 u124 124)⟩,⟨⟨(R u7 Z338 7),Z3690,(R u7 Z338 7),(R u7 Z338 7)⟩,Z904,Z1601,Z2437⟩,⟨⟨Z486,(R (R Z4015 u62 62) u126 126),Z486,Z486⟩,Z1053,(R Z1839 u164 164),Z2651⟩,⟨Z663,(R Z1205 u56 56),Z2122,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3388,(R u65 Z71 65),(R u65 Z71 65)⟩,Z800,(R Z1525 u62 62),Z2330⟩,⟨⟨Z386,Z3756,Z386,Z386⟩,Z928,Z1635,Z2476⟩,⟨⟨Z522,Z4053,Z522,Z522⟩,Z1087,(R u37 Z1875 37),Z2689⟩,⟨Z693,(R u120 Z1227 120),Z2170,(R u120 Z2911 120)⟩⟩,⟨⟨⟨Z182,Z3495,Z182,Z182⟩,(R u89 (R u65 Z845 65) 89),Z1555,(R Z2376 u126 126)⟩,⟨⟨Z443,Z3940,Z443,Z443⟩,(R Z964 u67 67),Z1729,Z2551⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4132,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1125,(R Z1931 u166 166),Z2760⟩,⟨(R u7 Z719 7),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2223,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z290,Z3610,Z290,Z290⟩,Z881,Z1579,(R Z2406 u39 39)⟩,⟨⟨Z462,(R (R Z3978 u62 62) u126 126),Z462,Z462⟩,(R Z1017 u92 92),Z1765,(R Z2615 u179 179)⟩,⟨Z609,(R u71 Z1165 71),(R (R Z2034 u39 39) u56 56),Z2821⟩,⟨Z754,Z1384,(R u60 Z2240 60),(R Z3237 u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3327,(R u1 Z44 1),(R u1 Z44 1)⟩,Z782,Z1501,(R u37 Z2284 37)⟩,⟨⟨(R u7 Z342 7),Z3701,(R u7 Z342 7),(R u7 Z342 7)⟩,Z908,Z1606,(R Z2457 u176 176)⟩,⟨⟨Z493,Z4025,Z493,Z493⟩,Z1060,(R Z1844 u164 164),(R u60 Z2661 60)⟩,⟨Z671,(R u120 Z1212 120),(R (R Z2140 u58 58) u170 170),(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z156,Z3424,Z156,Z156⟩,Z804,Z1529,Z2342⟩,⟨⟨(R u1 Z396 1),Z3813,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z940 u3 3),(R Z1653 u92 92),Z2483⟩,⟨⟨Z529,Z4060,Z529,Z529⟩,Z1091,(R u101 Z1891 101),(R u37 Z2703 37)⟩,⟨Z699,(R u121 (R u89 Z1270 89) 121),(R Z2191 u171 171),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z186,Z3517,Z186,Z186⟩,Z865,Z1559,(R Z2381 u126 126)⟩,⟨⟨Z450,Z3948,Z450,Z450⟩,Z970,Z1749,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z583,(R (R Z4138 u62 62) u126 126),Z583,Z583⟩,Z1129,(R u101 Z1935 101),(R (R Z2777 u56 56) u62 62)⟩,⟨(R u7 Z725 7),Z1331,Z2227,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3635,(R Z296 u69 69),(R Z296 u69 69)⟩,Z885,Z1583,Z2412⟩,⟨⟨Z472,Z3990,Z472,Z472⟩,(R Z1021 u92 92),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2620 u179 179)⟩,⟨Z626,(R u71 Z1172 71),(R u120 Z2054 120),(R u120 Z2833 120)⟩,⟨Z762,Z1456,Z2250,(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3300,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z770,(R Z1471 u157 157),Z2258⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3661,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z894,Z1589,Z2421⟩,⟨⟨Z479,(R (R Z3997 u62 62) u126 126),Z479,Z479⟩,Z1028,Z1818,(R (R Z2642 u113 113) u123 123)⟩,⟨Z635,Z1183,(R u57 Z2067 57),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R u65 Z64 65),(R u65 Z64 65)⟩,Z791,Z1508,(R u37 Z2294 37)⟩,⟨⟨(R u71 Z364 71),Z3745,(R u71 Z364 71),(R u71 Z364 71)⟩,Z914,(R (R Z1627 u28 28) u160 160),Z2463⟩,⟨⟨Z500,Z4034,Z500,Z500⟩,Z1076,Z1862,Z2676⟩,⟨(R Z678 u142 142),Z1220,Z2158,(R u120 Z2901 120)⟩⟩,⟨⟨⟨Z161,Z3445,Z161,Z161⟩,(R u1 Z814 1),Z1538,Z2356⟩,⟨⟨(R u65 Z415 65),Z3822,(R u65 Z415 65),(R u65 Z415 65)⟩,Z948,(R Z1658 u92 92),(R u57 Z2490 57)⟩,⟨⟨Z546,(R (R Z4077 u62 62) u126 126),Z546,Z546⟩,(R Z1098 u150 150),(R u37 Z1906 37),(R u37 Z2719 37)⟩,⟨Z704,(R u121 (R u89 Z1279 89) 121),Z2203,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z264,Z3547,Z264,Z264⟩,Z873,Z1565,Z2388⟩,⟨⟨Z455,(R (R Z3958 u62 62) u126 126),Z455,Z455⟩,(R (R Z992 u28 28) u148 148),Z1755,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z595 u92 92),(R (R Z4151 u62 62) u126 126),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u7 Z1141 7),(R u101 Z1940 101),(R u120 Z2792 120)⟩,⟨(R u71 Z740 71),(R (R (R Z1363 u25 25) u28 28) u155 155),(R u60 Z2233 60),Z3226⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3318,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z774,(R u89 Z1478 89),Z2267⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3668,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z901,Z1597,(R Z2433 u103 103)⟩,⟨⟨Z483,Z4005,Z483,Z483⟩,(R Z1049 u5 5),Z1825,Z2647⟩,⟨Z652,Z1194,(R u57 Z2080 57),(R Z2858 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R u65 Z68 65),(R u65 Z68 65)⟩,Z797,Z1517,(R u101 Z2317 101)⟩,⟨⟨(R u71 Z368 71),Z3752,(R u71 Z368 71),(R u71 Z368 71)⟩,Z922,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2472⟩,⟨⟨(R Z514 u3 3),Z4042,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1081,Z1868,Z2683⟩,⟨Z687,(R u120 Z1224 120),(R (R Z2166 u105 105) u122 122),(R u120 Z2908 120)⟩⟩,⟨⟨⟨Z178,Z3472,Z178,Z178⟩,(R (R Z833 u25 25) u145 145),(R Z1551 u126 126),Z2368⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z3854,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,Z956,Z1726,(R u57 Z2503 57)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4109,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1111,(R u37 Z1911 37),(R u101 Z2742 101)⟩,⟨(R u7 Z713 7),Z1305,(R (R Z2220 u105 105) u123 123),(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z285,Z3602,Z285,Z285⟩,Z878,Z1571,Z2395⟩,⟨⟨Z459,Z3971,Z459,Z459⟩,Z997,(R Z1760 u97 97),Z2600⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,(R u7 Z1149 7),Z2022,Z2806⟩,⟨(R u71 Z748 71),(R u89 Z1378 89),(R u60 Z2237 60),(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3323,(R u1 Z39 1),(R u1 Z39 1)⟩,Z778,(R u89 Z1490 89),Z2276⟩,⟨⟨(R u7 Z339 7),Z3691,(R u7 Z339 7),(R u7 Z339 7)⟩,Z905,Z1602,Z2439⟩,⟨⟨Z487,Z4017,Z487,Z487⟩,Z1054,(R Z1840 u164 164),(R u60 Z2655 60)⟩,⟨Z664,(R Z1206 u56 56),Z2126,(R u120 Z2889 120)⟩⟩,⟨⟨⟨Z87,Z3390,Z87,Z87⟩,Z801,(R Z1526 u62 62),Z2333⟩,⟨⟨Z387,Z3757,Z387,Z387⟩,Z932,Z1636,Z2477⟩,⟨⟨Z523,Z4056,Z523,Z523⟩,Z1088,(R u37 Z1876 37),(R u120 Z2692 120)⟩,⟨Z694,(R u120 Z1228 120),Z2183,(R u57 Z2919 57)⟩⟩,⟨⟨⟨Z183,Z3500,Z183,Z183⟩,(R u65 Z849 65),Z1556,(R Z2378 u126 126)⟩,⟨⟨Z444,Z3942,Z444,Z444⟩,(R Z966 u67 67),Z1732,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z577,Z4133,Z577,Z577⟩,Z1126,(R u101 Z1932 101),Z2772⟩,⟨(R u7 Z720 7),(R (R (R Z1313 u25 25) u58 58) u154 154),Z2224,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z291,Z3613,Z291,Z291⟩,Z882,Z1580,(R Z2408 u39 39)⟩,⟨⟨Z467,Z3981,Z467,Z467⟩,(R Z1018 u92 92),Z1773,(R Z2616 u179 179)⟩,⟨(R Z621 u5 5),(R u71 Z1167 71),(R (R Z2035 u39 39) u56 56),Z2824⟩,⟨Z758,(R (R Z1392 u92 92) u123 123),Z2241,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3328,(R u1 Z45 1),(R u1 Z45 1)⟩,Z785,Z1502,(R u37 Z2285 37)⟩,⟨⟨(R u7 Z343 7),Z3703,(R u7 Z343 7),(R u7 Z343 7)⟩,Z909,Z1608,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z494,Z4026,Z494,Z494⟩,Z1064,Z1849,(R u60 Z2662 60)⟩,⟨(R Z673 u142 142),Z1213,(R (R Z2141 u58 58) u170 170),(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z157,Z3425,Z157,Z157⟩,Z806,Z1531,Z2344⟩,⟨⟨(R u1 Z398 1),Z3816,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z943 u3 3),(R Z1654 u92 92),Z2484⟩,⟨⟨Z538,(R (R Z4063 u62 62) u126 126),Z538,Z538⟩,Z1093,(R u101 Z1892 101),(R u37 Z2710 37)⟩,⟨Z700,(R u121 (R u89 Z1271 89) 121),(R Z2193 u171 171),(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z187,Z3519,Z187,Z187⟩,Z866,Z1560,Z2382⟩,⟨⟨Z451,Z3951,Z451,Z451⟩,Z971,Z1750,Z2586⟩,⟨⟨Z587,Z4140,Z587,Z587⟩,(R u7 Z1132 7),(R u101 Z1936 101),(R u120 Z2780 120)⟩,⟨(R Z728 u143 143),(R (R Z1340 u92 92) u122 122),Z2228,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3644,(R Z298 u69 69),(R Z298 u69 69)⟩,Z887,Z1584,Z2414⟩,⟨⟨Z473,Z3991,Z473,Z473⟩,(R Z1022 u92 92),Z1799,Z2626⟩,⟨Z628,(R u71 Z1174 71),Z2055,(R u120 Z2834 120)⟩,⟨Z764,Z1457,Z2251,(R Z3262 u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
