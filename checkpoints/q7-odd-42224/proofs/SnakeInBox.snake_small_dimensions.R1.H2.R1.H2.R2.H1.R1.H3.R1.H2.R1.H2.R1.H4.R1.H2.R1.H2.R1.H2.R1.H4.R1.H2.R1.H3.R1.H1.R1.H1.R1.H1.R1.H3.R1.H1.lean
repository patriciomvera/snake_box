import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (lf 128104447402121) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 9961593105864873607174) (lf 136349643374616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605713) (lf 14564368595) (lf 13577312604388730732592)) (node (node (lf 1261038684137005078) (lf 116560447045686) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 1414163272302936090) (lf 139103053766869) (lf 140203706269886)) (node (node (lf 8265006124671490523280) (lf 126457259802696) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551833775) (lf 1062977070778040516) (lf 3473729))) (node (node (node (lf 4630585349) (lf 11274616839) (lf 4630585349) (lf 4630585349)) (lf 129204227498147) (lf 1053962173398220994) (lf 68727060930605)) (node (node (lf 3288604689) (lf 15302099044) (lf 3288604689) (lf 3288604689)) (lf 106114751766673) (lf 119311441649815) (lf 1859763)) (node (node (lf 981871590655615122) (lf 123157785346106) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953559227) (lf 69825498701915) (lf 3162383)) (node (node (lf 24741763391493) (lf 16107823216) (lf 24741763391493) (lf 24741763391493)) (lf 106115624304816) (lf 1071984270166999238) (lf 3342667))) (node (node (node (lf 1237127) (lf 14228185172) (lf 1237127) (lf 1237127)) (lf 130304007577765) (lf 909391) (lf 139104127590573)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 136904298930389) (lf 16712007896)) (node (node (lf 14966595743) (lf 131954281152576) (lf 14966595743) (lf 14966595743)) (lf 16980091037) (lf 1843297) (lf 3195163)) (node (node (lf 8412490009117514285188) (lf 125358687682646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530236715013) (lf 66528037642341) (lf 3277151))) (node (node (node (lf 7379454313395251101828) (lf 92369177608216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 132506252353737) (lf 132507192090855)) (node (node (lf 30238247673875) (lf 116559775957036) (lf 30238247673875) (lf 30238247673875)) (lf 100617260679318) (lf 14967087323) (lf 139105000063164)) (node (node (lf 106113677910173) (lf 15435874371) (lf 106113677910173) (lf 106113677910173)) (lf 69823216672815) (lf 1013431976714764448) (lf 3309873)) (node (node (lf 8486285992611741450374) (lf 139653278580836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7896134315035445444742) (lf 132506789404841) (lf 3391851)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (lf 1044928033423917192) (lf 876623) (lf 15906726115)) (node (node (lf 1695889) (lf 11544002604) (lf 1695889) (lf 1695889)) (lf 62126769446953) (lf 14564368581) (lf 132507057856689)) (node (node (lf 10805780631) (lf 126456051843126) (lf 10805780631) (lf 10805780631)) (lf 7010609527555859234970) (lf 139103322218709) (lf 3195139)) (node (node (lf 11208532131) (lf 139651399532616) (lf 11208532131) (lf 11208532131)) (lf 9371810785588483047582) (lf 1062977070777794724) (lf 3178821))) (node (node (node (lf 13221568645) (lf 12214255623) (lf 13221568645) (lf 13221568645)) (lf 1053944579064422562) (lf 5167947789) (lf 139104396091627)) (node (node (lf 11879456909) (lf 16912711804) (lf 11879456909) (lf 11879456909)) (lf 132503030800529) (lf 999917878962077846) (lf 991333)) (node (node (lf 10805813389) (lf 138550948364346) (lf 10805813389) (lf 10805813389)) (lf 12685107357) (lf 105784551419033653416149022) (lf 3293455)) (node (node (lf 11611185315) (lf 16913129596) (lf 11611185315) (lf 11611185315)) (lf 1597507) (lf 1071983720075411622) (lf 3178833))) (node (node (node (lf 22541666164741) (lf 15301640199) (lf 22541666164741) (lf 22541666164741)) (lf 6936768500368374268044) (lf 1958095) (lf 9298226494919463764140)) (node (node (lf 1253523) (lf 131952670539816) (lf 1253523) (lf 1253523)) (lf 12617924772) (lf 136903762026649) (lf 16980598971)) (node (node (lf 12819095703) (lf 13422362691) (lf 12819095703) (lf 12819095703)) (lf 35738356244535) (lf 12986944728738600452128) (lf 3178785)) (node (node (lf 30239724216359) (lf 138552827412566) (lf 30239724216359) (lf 30239724216359)) (lf 117111747322053) (lf 66527500738601) (lf 3440993))) (node (node (node (lf 42334217707533) (lf 105563317338136) (lf 42334217707533) (lf 42334217707533)) (lf 12819226791) (lf 8265082710607389065360) (lf 140203907735727)) (node (node (lf 47832447000599) (lf 126455380754476) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558553) (lf 14967070931) (lf 2089087)) (node (node (lf 106113677893785) (lf 16643981379) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405471) (lf 15504023779) (lf 3473719)) (node (node (lf 26940786663433) (lf 139653412798566) (lf 26940786663433) (lf 26940786663433)) (lf 44535120437257) (lf 136905372803301) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 1679555) (lf 16040943787)) (node (node (lf 1695903) (lf 1278019) (lf 1695903) (lf 1695903)) (lf 91882494649641645491191824) (lf 188022797295686) (lf 8892402629997261095088)) (node (node (lf 972865490711134344) (lf 139650191573046) (lf 972865490711134344) (lf 972865490711134344)) (lf 9224218816401005428890) (lf 139103053717709) (lf 3424517)) (node (node (lf 15235080355) (lf 14362992726) (lf 15235080355) (lf 15235080355)) (lf 35738356260897) (lf 1612349146718330950) (lf 3408201))) (node (node (node (lf 1613957) (lf 12886007872) (lf 1613957) (lf 1613957)) (lf 59927477755949) (lf 14832738501) (lf 139104127639725)) (node (node (lf 11879587985) (lf 102265856147496) (lf 11879587985) (lf 11879587985)) (lf 8855301943827497320592) (lf 136903762043093) (lf 827477)) (node (node (lf 8117414157133615939724) (lf 109964048269376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021021) (lf 140202833862871) (lf 3227927)) (node (node (lf 125905692598437) (lf 123159530176596) (lf 125905692598437) (lf 125905692598437)) (lf 1630403) (lf 57731273498697) (lf 3473749))) (node (node (node (lf 40133852274697) (lf 16107233392) (lf 40133852274697) (lf 40133852274697)) (lf 8707709974640019669132) (lf 62128917192777) (lf 69826572574823)) (node (node (lf 14295474329) (lf 100067101294636) (lf 14295474329) (lf 14295474329)) (lf 34638307581975) (lf 136903761928345) (lf 16846250171)) (node (node (lf 35736342749209) (lf 14227767363) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956087) (lf 123710025212121) (lf 3408169)) (node (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (lf 125908377182341) (lf 62129453998121) (lf 3539297))) (node (node (node (lf 112710479126669) (lf 10201194520) (lf 112710479126669) (lf 112710479126669)) (lf 26941189365801) (lf 14295916691) (lf 9372026984762365821102)) (node (node (lf 118209782145171) (lf 139649520484396) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136281) (lf 9224371956933029675162) (lf 210015244501054)) (node (node (lf 123708011454621) (lf 17046683715) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 15504007331) (lf 3391803)) (node (node (lf 89462576903014139050622984) (lf 138555109113976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12101532530700077023240) (lf 136904835899561) (lf 3506545)))) (node (node (node (node (lf 1597603) (lf 10200743943) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 1925327) (lf 1941613)) (node (node (lf 1140957193) (lf 1695900) (lf 1140957193) (lf 1140957193)) (lf 132503030849705) (lf 122610110882003) (lf 2056419)) (node (node (lf 102815008792731) (lf 12482895930) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311931) (lf 8265136760400524181660) (lf 3383707)) (node (node (lf 1351717) (lf 15302516836) (lf 1351717) (lf 1351717)) (lf 11806208975238779502624) (lf 131407277777123) (lf 3539273))) (node (node (node (lf 188423) (lf 13422878792) (lf 188423) (lf 188423)) (lf 90673421238059478307602444) (lf 8707854109071898083468) (lf 139104396091597)) (node (node (lf 1812127763) (lf 109962437656616) (lf 1812127763) (lf 1812127763)) (lf 1466531) (lf 123709622509721) (lf 16712007896)) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (lf 139101174472877) (lf 140202699579551) (lf 3424537)) (node (node (lf 11611185285) (lf 136353669906516) (lf 11611185285) (lf 11611185285)) (lf 46734412161093) (lf 62129454243881) (lf 3473751))) (node (node (node (lf 110512261111941) (lf 16912539772) (lf 110512261111941) (lf 110512261111941)) (lf 7449468971) (lf 101553901283135817486237712) (lf 69826438324271)) (node (node (lf 1745053) (lf 13087637548) (lf 1745053) (lf 1745053)) (lf 11437260579666835849238) (lf 1794139) (lf 1711436585126035516)) (node (node (lf 53328528744465) (lf 15033172035) (lf 53328528744465) (lf 53328528744465)) (lf 34638576148511) (lf 123710025113761) (lf 3522857)) (node (node (lf 127005875314855) (lf 126459138850916) (lf 127005875314855) (lf 127005875314855)) (lf 56630687899719) (lf 128108608659657) (lf 3424615))) (node (node (node (lf 918828891648401540) (lf 123155503644696) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446959) (lf 8043744303020015894674) (lf 13577312605488510992464)) (node (node (lf 7896026202252887867526) (lf 13087719478) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279021593) (lf 53332555767885) (lf 140204578693311)) (node (node (lf 7084274890716363292816) (lf 116561655005256) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309471) (lf 59930162274341) (lf 3350935)) (node (lf 89464347826477860678582280) (lf 119310502125705) (lf 132506789159081) (lf 3424633))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (lf 128104984289445) (lf 8560262142083443769480) (lf 7449960491)) (node (node (lf 1187975) (lf 138548666662936) (lf 1187975) (lf 1187975)) (lf 62126769446957) (lf 14295916741) (lf 132507192107241)) (node (node (lf 1261038683667218440) (lf 117659958689846) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 1414164371814563866) (lf 121510733455517) (lf 1148555359906676926)) (node (node (lf 1335331) (lf 131954818023496) (lf 1335331) (lf 1335331)) (lf 140200551833759) (lf 1062977070778040484) (lf 3506497))) (node (node (node (lf 4630814725) (lf 11275395112) (lf 4630814725) (lf 4630814725)) (lf 129205167022243) (lf 1679437) (lf 62129722466349)) (node (node (lf 5436219409) (lf 15436316774) (lf 5436219409) (lf 5436219409)) (lf 132504104607917) (lf 999917878962176198) (lf 1728691)) (node (node (lf 981886983952621714) (lf 125356808634426) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187741) (lf 69825498701911) (lf 3211535)) (node (node (lf 55528357437477) (lf 16643981391) (lf 55528357437477) (lf 55528357437477)) (lf 106115624304800) (lf 1071984270166999206) (lf 3391821))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (lf 103915728511117) (lf 1712335) (lf 130307497500845)) (node (node (lf 12013723795) (lf 123156577386536) (lf 12013723795) (lf 12013723795)) (lf 12550824099) (lf 123709622493337) (lf 17114833147)) (node (node (lf 10671579287) (lf 136352327729216) (lf 10671579287) (lf 10671579287)) (lf 139100905906333) (lf 53332690051105) (lf 3244315)) (node (node (lf 1368103) (lf 126458199326806) (lf 1368103) (lf 1368103)) (lf 55531042086981) (lf 62129454227529) (lf 3318163))) (node (node (node (lf 7379454317793297612932) (lf 94568200896536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11745452199) (lf 132505178546321) (lf 140203907735787)) (node (node (lf 47830433718291) (lf 117659287601196) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 14832853203) (lf 139104999932092)) (node (node (lf 123705863954589) (lf 15436636262) (lf 123705863954589) (lf 123705863954589)) (lf 69823216672799) (lf 1013431976714698912) (lf 3359031)) (node (node (lf 8486322024707295297670) (lf 131956831289446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8486430125394151096454) (lf 136904835915977) (lf 3260783)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 1044931881915957384) (lf 876635) (lf 15906726059)) (node (node (lf 1302663) (lf 12215091254) (lf 1302663) (lf 1302663)) (lf 62125695639569) (lf 14832804037) (lf 132506789224625)) (node (node (lf 14563877015) (lf 131953610063926) (lf 14563877015) (lf 14563877015)) (lf 9224227824150620029098) (lf 139103322218701) (lf 3227907)) (node (node (lf 11476967587) (lf 14227767375) (lf 11476967587) (lf 11476967587)) (lf 9371806279240076607646) (lf 1892455) (lf 3227975))) (node (node (node (lf 1155205) (lf 12214919222) (lf 1155205) (lf 1155205)) (lf 1417261) (lf 100344827939109294114897932) (lf 132507057873069)) (node (node (lf 14026940557) (lf 17046929534) (lf 14026940557) (lf 14026940557)) (lf 132504104607889) (lf 999917328870719638) (lf 991317)) (node (node (lf 12684894365) (lf 139650460008506) (lf 12684894365) (lf 12684894365)) (lf 16980091067) (lf 105785658223678075989245982) (lf 3326223)) (node (node (lf 125905692565667) (lf 17046683727) (lf 125905692565667) (lf 125905692565667)) (lf 565315) (lf 1908841) (lf 3211601))) (node (node (node (lf 40133852209157) (lf 15301927012) (lf 40133852209157) (lf 40133852209157)) (lf 8707709976289488486564) (lf 1712209) (lf 1957999)) (node (node (lf 1286291) (lf 136350717116456) (lf 1286291) (lf 1286291)) (lf 1499191) (lf 136904298930377) (lf 17114816747)) (node (node (lf 14966579351) (lf 13423370312) (lf 14966579351) (lf 14966579351)) (lf 69823350956091) (lf 1585320401457348640) (lf 3391779)) (node (node (lf 56628003282983) (lf 139652339056726) (lf 56628003282983) (lf 56628003282983)) (lf 125907840344261) (lf 57731139051561) (lf 3473761))) (node (node (node (lf 42334217674757) (lf 10201096216) (lf 42334217674757) (lf 42334217674757)) (lf 16040452263) (lf 8855446076609906966672) (lf 140203773485287)) (node (node (lf 47832446984211) (lf 131952938975276) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023607) (lf 16846151899) (lf 69826438225983)) (node (node (lf 123705863938201) (lf 16644595832) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117051) (lf 15772459235) (lf 3506487)) (node (node (lf 57727649128487) (lf 136355548954736) (lf 57727649128487) (lf 57727649128487)) (lf 12101532530700077023300) (lf 132506789388489) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 1794253) (lf 15772442795)) (node (node (lf 1695919) (lf 1597596) (lf 1695919) (lf 1695919)) (lf 97318524526761) (lf 188022797295638) (lf 1085498367919390896)) (node (node (lf 1269787) (lf 105565599039546) (lf 1269787) (lf 1269787)) (lf 9224227823600260169882) (lf 121510330736797) (lf 3449251)) (node (node (lf 12013887651) (lf 15033172047) (lf 12013887651) (lf 12013887651)) (lf 96716463925156082222497824) (lf 1612349146718330918) (lf 3424585))) (node (node (node (lf 13221798021) (lf 1597447) (lf 13221798021) (lf 13221798021)) (lf 59926403915789) (lf 15906480325) (lf 139104396091621)) (node (node (lf 14027071633) (lf 105564391079976) (lf 14027071633) (lf 14027071633)) (lf 8855301943827497287824) (lf 119311441764505) (lf 2039929)) (node (node (lf 1302559) (lf 12885549120) (lf 1302559) (lf 1302559)) (lf 12953559213) (lf 140202833862815) (lf 3277079)) (node (node (lf 11342749829) (lf 125358553464916) (lf 11342749829) (lf 11342749829)) (lf 1728707) (lf 57731273498665) (lf 3539285))) (node (node (node (lf 40134926016521) (lf 16643981319) (lf 40134926016521) (lf 40134926016521)) (lf 8707709976289488437388) (lf 53331750363153) (lf 62129856897071)) (node (node (lf 1253509) (lf 102266124582956) (lf 1253509) (lf 1253509)) (lf 1396149973103861798) (lf 8265118743802991411352) (lf 16846119099)) (node (node (lf 53328528793625) (lf 14228676692) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956079) (lf 123710025212113) (lf 3424553)) (node (node (lf 88859811084653856798556166) (lf 136354475212896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7822338331541218279556) (lf 66527500509225) (lf 3391845))) (node (node (node (lf 112711552868493) (lf 13892780056) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622125) (lf 14698602707) (lf 1974385)) (node (node (lf 118209782210711) (lf 102266795671606) (lf 118209782210711) (lf 118209782210711)) (lf 35737953443865) (lf 1810525) (lf 1720444884026638398)) (node (node (lf 106113677861009) (lf 17047249022) (lf 106113677861009) (lf 106113677861009)) (lf 140200686117039) (lf 15772442787) (lf 3522875)) (node (node (lf 89464347826477860678582308) (lf 139654620758136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12101532530700077006856) (lf 128108474212521) (lf 3539313)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218878664867) (lf 1794243) (lf 62129722712109)) (node (node (lf 2214731785) (lf 14228357204) (lf 2214731785) (lf 2214731785)) (lf 132504104607919) (lf 119311441748119) (lf 2056403)) (node (node (lf 102814874558611) (lf 13893058618) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311917) (lf 9298154428528259072156) (lf 3178761)) (node (node (lf 24741763391523) (lf 15435874383) (lf 24741763391523) (lf 24741763391523)) (lf 11806208975238511067168) (lf 128108608643239) (lf 3162443))) (node (node (node (lf 319495) (lf 1105999) (lf 319495) (lf 319495)) (lf 130304007577771) (lf 663631) (lf 139104396091565)) (node (node (lf 1237139) (lf 11274936360) (lf 1237139) (lf 1237139)) (lf 1466515) (lf 136903762043081) (lf 2040040)) (node (node (lf 4228112407) (lf 123158187999296) (lf 4228112407) (lf 4228112407)) (lf 139101174472861) (lf 8265145767599913156766) (lf 3473689)) (node (node (lf 15369347237) (lf 138552693194836) (lf 15369347237) (lf 15369347237)) (lf 55530505183301) (lf 66527500755017) (lf 3490135))) (node (node (node (lf 110512261243017) (lf 17046683655) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 123709085556937) (lf 69826438291503)) (node (node (lf 1745029) (lf 109962706092076) (lf 1745029) (lf 1745029)) (lf 1396149973036613654) (lf 6376104027) (lf 139105067180253)) (node (node (lf 53330676293657) (lf 15033983072) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705591) (lf 123709890961569) (lf 3309867)) (node (node (lf 127005875298467) (lf 131956697071716) (lf 127005875298467) (lf 127005875298467)) (lf 98530627489893313900199942) (lf 128108608659625) (lf 3457383))) (node (node (node (lf 647185) (lf 125354526933016) (lf 647185) (lf 647185)) (lf 35737416605737) (lf 1744981) (lf 13577312605488510992432)) (node (node (lf 1253401) (lf 109963377180726) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 68725987057749) (lf 140204511707358)) (node (node (lf 8264866511433774596240) (lf 117661166649416) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866551) (lf 13134568226422339960868) (lf 3375425)) (node (lf 89464347826477860678565896) (lf 8560262142083443769540) (lf 136904835670185) (lf 3449251))))) (node (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (lf 792726454291169416) (lf 647245) (lf 1630363545496281130)) (node (node (lf 1302673) (lf 139648178307096) (lf 1302673) (lf 1302673)) (lf 62125695672337) (lf 121510599237829) (lf 132507192074417)) (node (node (lf 10330428900450345598984) (lf 123157516910646) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105016045559979) (lf 139103053766813) (lf 3162371)) (node (node (lf 2886000675) (lf 136352864600136) (lf 2886000675) (lf 2886000675)) (lf 7084410014100092207262) (lf 1044961022799544484) (lf 3522881))) (node (node (node (lf 9592613182895642705925) (lf 11543085063) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 1053937981860438178) (lf 5436448837) (lf 59930162339885)) (node (node (lf 82209907429036952849055752) (lf 16107405424) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751733905) (lf 999917878962176150) (lf 137454121795762)) (node (node (lf 10805813403) (lf 131953878499386) (lf 10805813403) (lf 10805813403)) (lf 139101174472891) (lf 53332690001951) (lf 3244303)) (node (node (lf 11342749859) (lf 16644694136) (lf 11342749859) (lf 11342749859)) (lf 106115624206496) (lf 1044962122311188646) (lf 3440973))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (lf 130304007577741) (lf 1695943) (lf 139104127393965)) (node (node (lf 14161207443) (lf 125355600674856) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 136903762026697) (lf 16980599019)) (node (node (lf 12819095707) (lf 138551351017536) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401632412) (lf 53332689952801) (lf 3277083)) (node (node (lf 25841275035683) (lf 131955757547606) (lf 25841275035683) (lf 25841275035683)) (lf 46734412128261) (lf 62129454227497) (lf 3375457))) (node (node (node (lf 1155085) (lf 100065759117336) (lf 1155085) (lf 1155085)) (lf 12819226795) (lf 132506252353681) (lf 140203907735783)) (node (node (lf 30238650343447) (lf 123156845821996) (lf 30238650343447) (lf 30238650343447)) (lf 855784546461073558) (lf 16846135515) (lf 1139548160517701820)) (node (node (lf 106113677910169) (lf 16107044931) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405495) (lf 1013431976446263456) (lf 3408183)) (node (node (lf 1384489) (lf 136354877866086) (lf 1384489) (lf 1384489)) (lf 8486466157489704943750) (lf 136904835915945) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 1044931881915941000) (lf 12175328519692063703106) (lf 16040943843)) (node (node (lf 1433735) (lf 12483526714) (lf 1433735) (lf 1433735)) (lf 62126769446929) (lf 990910679573217476) (lf 1085498367919587536)) (node (node (lf 10805780617) (lf 136351656640566) (lf 10805780617) (lf 10805780617)) (lf 9224227824150620029082) (lf 123709890863261) (lf 3252619)) (node (node (lf 15235063971) (lf 14228774996) (lf 15235063971) (lf 15235063971)) (lf 1581121) (lf 61029942616103) (lf 3342663))) (node (node (node (lf 13221601413) (lf 12483354682) (lf 13221601413) (lf 13221601413)) (lf 33538393350181) (lf 14832771277) (lf 139104127639781)) (node (node (lf 10805715081) (lf 94569274638376) (lf 10805715081) (lf 10805715081)) (lf 7084346957107568115856) (lf 123709622509781) (lf 1024101)) (node (node (lf 14832378013) (lf 12885450816) (lf 14832378013) (lf 14832378013)) (lf 103916399599773) (lf 123710025195735) (lf 3457297)) (node (node (lf 15369281699) (lf 17047347326) (lf 15369281699) (lf 15369281699)) (lf 581699) (lf 62129454243941) (lf 3375445))) (node (node (node (lf 40134925950981) (lf 15436144742) (lf 40134925950981) (lf 40134925950981)) (lf 8707655931444491223180) (lf 53331750395977) (lf 62129856929895)) (node (node (lf 1745043) (lf 138549740404776) (lf 1745043) (lf 1745043)) (lf 34638441930791) (lf 123709622395033) (lf 17114816731)) (node (node (lf 14966841503) (lf 1597519) (lf 14966841503) (lf 14966841503)) (lf 35738356211759) (lf 1585320401457250336) (lf 3260711)) (node (node (lf 56628540153895) (lf 125359358771296) (lf 56628540153895) (lf 56628540153895)) (lf 125908377215173) (lf 66528037642313) (lf 3490145))) (node (node (node (lf 1207006482650996740) (lf 13087473688) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 16040583343) (lf 14430150867) (lf 140203773452463)) (node (node (lf 84023517546408279781031942) (lf 136350985551916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339772715033) (lf 14967070875) (lf 210015244632158)) (node (node (lf 106113677893777) (lf 16912449603) (lf 106113677893777) (lf 106113677893777)) (lf 106115691372719) (lf 15369789603) (lf 3522871)) (node (node (lf 26940786647049) (lf 138554572243056) (lf 26940786647049) (lf 26940786647049)) (lf 12101424440460528091144) (lf 132506789388457) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 1925325) (lf 16846250155)) (node (node (lf 927837191354318982) (lf 13423050824) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783085) (lf 188022327394326) (lf 1085498367650955440)) (node (node (lf 50029859659795) (lf 13087752250) (lf 50029859659795) (lf 50029859659795)) (lf 1548349) (lf 139103053717661) (lf 3482023)) (node (node (lf 15235113123) (lf 15034081376) (lf 15235113123) (lf 15235113123)) (lf 11806208975238779568176) (lf 1612345848116068390) (lf 3457353))) (node (node (node (lf 1105927) (lf 1105987) (lf 1105927) (lf 1105927)) (lf 90673421238059478307651620) (lf 15906611405) (lf 132507057823949)) (node (node (lf 7674638256168252833928) (lf 11274838056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499315) (lf 123709622509769) (lf 8121032761)) (node (node (lf 2214846487) (lf 13893107776) (lf 2214846487) (lf 2214846487)) (lf 12953559197) (lf 140202699612375) (lf 3375385)) (node (node (lf 15369314469) (lf 126458065109076) (lf 15369314469) (lf 15369314469)) (lf 1859779) (lf 66528037642343) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 16644104312) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 62127843385361) (lf 69826572574767)) (node (node (lf 1745049) (lf 105564659515436) (lf 1745049) (lf 1745049)) (lf 1396149973103861782) (lf 9150562459341049888920) (lf 9372081034554964132026)) (node (node (lf 53330676293663) (lf 14362001475) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956063) (lf 123710025179345) (lf 3457321)) (node (node (lf 100616656707747) (lf 138553498501216) (lf 100616656707747) (lf 100616656707747)) (lf 8412634141899923931268) (lf 132506789404901) (lf 3359079))) (node (node (node (lf 95118293049477) (lf 116558433779736) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622121) (lf 14430134419) (lf 62129856716849)) (node (node (lf 6715326495144419672198) (lf 105565330604086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023593) (lf 53332555817045) (lf 1720444884026638398)) (node (node (lf 123708011454617) (lf 13422420040) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117023) (lf 8634112179769926238370) (lf 3178813)) (node (node (lf 89464347790445215167578120) (lf 139654889193596) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 128107132035271) (lf 136905372803273) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 1277959) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 1925315) (lf 68727060930661)) (node (node (lf 3288473609) (lf 14362574934) (lf 3288473609) (lf 3288473609)) (lf 106114751766697) (lf 122610110881991) (lf 2056371)) (node (node (lf 120409073885339) (lf 116560715481146) (lf 120409073885339) (lf 120409073885339)) (lf 1423205656064114732) (lf 1826911) (lf 3227913)) (node (node (lf 55528088969251) (lf 15436734566) (lf 55528088969251) (lf 55528088969251)) (lf 11806208974138999439392) (lf 131407277777095) (lf 3195211))) (node (node (node (lf 581639) (lf 1695879) (lf 581639) (lf 581639)) (lf 130303739125925) (lf 647239) (lf 132507057627309)) (node (node (lf 1269907) (lf 13892911144) (lf 1269907) (lf 1269907)) (lf 12550856883) (lf 136903762043033) (lf 2040024)) (node (node (lf 10805829783) (lf 125357211287616) (lf 10805829783) (lf 10805829783)) (lf 12684992669) (lf 9371954918371161129118) (lf 3490073)) (node (node (lf 125905692565637) (lf 139652204838996) (lf 125905692565637) (lf 125905692565637)) (lf 55531042054213) (lf 66527500754985) (lf 3539287))) (node (node (node (lf 6198790635083801870468) (lf 17046757502) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 132506252353741) (lf 110620845065368920025317422)) (node (node (lf 954848893111255172) (lf 11543371820) (lf 954848893111255172) (lf 954848893111255172)) (lf 104465887019174) (lf 6241869851) (lf 139105067180221)) (node (node (lf 53330676293649) (lf 15301640259) (lf 53330676293649) (lf 53330676293649)) (lf 69823216705583) (lf 1013431976714764496) (lf 3391789)) (node (node (lf 127005875364007) (lf 136354743648356) (lf 127005875364007) (lf 127005875364007)) (lf 98531217821735768159698950) (lf 136905372803303) (lf 3506535))) (node (node (node (lf 647199) (lf 126454038577176) (lf 647199) (lf 647199)) (lf 26941055115281) (lf 186923151433796) (lf 13577312605488510795824)) (node (node (lf 18143619768329) (lf 12214460470) (lf 18143619768329) (lf 18143619768329)) (lf 1414164371881812010) (lf 123709890978005) (lf 140204511707326)) (node (node (lf 8265006124671624773784) (lf 123158724870216) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 140200551866543) (lf 130307766132963) (lf 3408193)) (node (lf 128104447402149) (lf 7969930299079227113608) (lf 8855486620552901755048) (lf 3473785))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957412) (lf 745551) (lf 16040960235)) (node (node (lf 1433745) (lf 11275567144) (lf 1433745) (lf 1433745)) (lf 35737416572945) (lf 14832836821) (lf 132507057856721)) (node (node (lf 1261038684137005064) (lf 125356540198966) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 105016045559963) (lf 123709890928845) (lf 3187075)) (node (node (lf 1306066984232058915) (lf 138551887888456) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9371810785588751483038) (lf 1062975421309026468) (lf 3547567))) (node (node (node (lf 1122437) (lf 11543830572) (lf 1122437) (lf 1122437)) (lf 1053944579064430763) (lf 6241787981) (lf 132507057873125)) (node (node (lf 10805715085) (lf 16644276344) (lf 10805715085) (lf 10805715085)) (lf 132504104607913) (lf 972895731106496662) (lf 1024121)) (node (node (lf 14832345243) (lf 136351925076026) (lf 14832345243) (lf 14832345243)) (lf 12685107373) (lf 69825498701855) (lf 3260687)) (node (node (lf 125905424130211) (lf 16912449615) (lf 125905424130211) (lf 125905424130211)) (lf 106115489988768) (lf 1071984270166769830) (lf 3457357))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (lf 130303739076749) (lf 1827023) (lf 8855504637150434525356)) (node (node (lf 14161240211) (lf 126455112319016) (lf 14161240211) (lf 14161240211)) (lf 1548453) (lf 119311307448473) (lf 16980599003)) (node (node (lf 14966579355) (lf 139650862661696) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 1585320401457348688) (lf 3326235)) (node (node (lf 30239321546787) (lf 136353804124246) (lf 30239321546787) (lf 30239321546787)) (lf 97926090784102505085681668) (lf 66527500738633) (lf 3408225))) (node (node (node (lf 24740152582149) (lf 102264782405656) (lf 24740152582149) (lf 24740152582149)) (lf 16040452267) (lf 8855446076609906966728) (lf 132507192058031)) (node (node (lf 47830836387863) (lf 125355869110316) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558569) (lf 14832853147) (lf 139104060407996)) (node (node (lf 123708011454623) (lf 16107724912) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405487) (lf 1013430876934635680) (lf 3424567)) (node (node (lf 57727112241189) (lf 138553901154406) (lf 57727112241189) (lf 57727112241189)) (lf 1646665) (lf 128108608430249) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 1695949) (lf 16846282987)) (node (node (lf 1433759) (lf 12886179904) (lf 1433759) (lf 1433759)) (lf 91882494582086001678942224) (lf 1761367) (lf 1085498367919587504)) (node (node (lf 14563942553) (lf 138550679928886) (lf 14563942553) (lf 14563942553)) (lf 9224227824150619963546) (lf 139103322218653) (lf 3350935)) (node (node (lf 11476983971) (lf 14362001487) (lf 11476983971) (lf 11476983971)) (lf 35738356260913) (lf 57731273252903) (lf 3375433))) (node (node (node (lf 1351813) (lf 12885426183) (lf 1351813) (lf 1351813)) (lf 33538393350157) (lf 15906513101) (lf 130307900350637)) (node (node (lf 11879456905) (lf 100066832859176) (lf 11879456905) (lf 11879456905)) (lf 8855234388183685070992) (lf 119311441764553) (lf 1024085)) (node (node (lf 14832345229) (lf 13087801408) (lf 14832345229) (lf 14832345229)) (lf 139100906021037) (lf 140202833862875) (lf 3211543)) (node (node (lf 11611218085) (lf 117661971955796) (lf 11611218085) (lf 11611218085)) (lf 1614019) (lf 66527500755045) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 16107044871) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488486540) (lf 62128917192781) (lf 69826572574827)) (node (node (lf 1286297) (lf 139649252048936) (lf 1286297) (lf 1286297)) (lf 31339772698647) (lf 136904298930329) (lf 17114816699)) (node (node (lf 1318945) (lf 1695939) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 1585320401323032608) (lf 3375401)) (node (node (lf 56628540137507) (lf 126458870415456) (lf 56628540137507) (lf 56628540137507)) (lf 125908377247941) (lf 66528037642281) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 109961363914776) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 14698586323) (lf 8855513644349823500462)) (node (node (lf 100615582834835) (lf 138550008840236) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136297) (lf 14698569883) (lf 210015244632126)) (node (node (lf 123705863938193) (lf 16913031292) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372703) (lf 15772475619) (lf 3359035)) (node (node (lf 57727112224777) (lf 139654083887216) (lf 57727112224777) (lf 57727112224777)) (lf 12101532526851584983048) (lf 136904835899593) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 58827831861283) (lf 1794255) (lf 9224444023324234498218)) (node (node (lf 1187857) (lf 1278031) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 1540282755446259734) (lf 1085497268139327664)) (node (node (lf 1270064574955216914) (lf 109963645616186) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 35738222026797) (lf 139103053652125) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 15301640271) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11806208975238779568160) (lf 13208364209916567142438) (lf 3490121))) (node (node (node (lf 73735) (lf 1597575) (lf 73735) (lf 73735)) (lf 90673421184014633310388236) (lf 15906480269) (lf 132507057823917)) (node (node (lf 1204243) (lf 13087604776) (lf 1204243) (lf 1204243)) (lf 1532083) (lf 136904298930391) (lf 206716307046456)) (node (node (lf 4228128799) (lf 116561118134336) (lf 4228128799) (lf 4228128799)) (lf 16980123837) (lf 140202699612319) (lf 3408153)) (node (node (lf 125905424130181) (lf 131955623329876) (lf 125905424130181) (lf 125905424130181)) (lf 1613893) (lf 62129454243913) (lf 3424599))) (node (node (node (lf 79791760605864921497911300) (lf 16912449543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 62128917192721) (lf 69826438324327)) (node (node (lf 1286277) (lf 11543273516) (lf 1286277) (lf 1286277)) (lf 1396146674501730326) (lf 9150593986187708924056) (lf 2072701)) (node (node (lf 35736342700049) (lf 14362894422) (lf 35736342700049) (lf 35736342700049)) (lf 34638576148527) (lf 123710025179297) (lf 3506473)) (node (node (lf 100617059377319) (lf 139653010145376) (lf 100617059377319) (lf 100617059377319)) (lf 1630279) (lf 136904835916005) (lf 3408231))) (node (node (node (lf 112711552966797) (lf 117657945423896) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688745) (lf 14698569875) (lf 62129722499121)) (node (node (lf 7895918115861830975622) (lf 12214362166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023577) (lf 68725987057755) (lf 140204578824415)) (node (node (lf 123708011454609) (lf 13893173320) (lf 123708011454609) (lf 123708011454609)) (lf 105015911309487) (lf 1876069) (lf 3195197)) (node (lf 89464347826474012186542088) (lf 128107668906183) (lf 136905372803241) (lf 3375481)))) (node (node (node (node (lf 2483101701) (lf 1278087) (lf 2483101701) (lf 2483101701)) (lf 102815948431523) (lf 1925339) (lf 62129722662957)) (node (node (lf 5435957257) (lf 15033663584) (lf 5435957257) (lf 5435957257)) (lf 97318390276241) (lf 122610110881943) (lf 1859795)) (node (node (lf 120409073868947) (lf 117660227125306) (lf 120409073868947) (lf 120409073868947)) (lf 1423205656265465900) (lf 53332690034775) (lf 3178765)) (node (node (lf 55528357404707) (lf 16107044943) (lf 55528357404707) (lf 55528357404707)) (lf 106115691421873) (lf 131407277777063) (lf 3244363))) (node (node (node (lf 1122439) (lf 14227767303) (lf 1122439) (lf 1122439)) (lf 130303739125901) (lf 778319) (lf 139104127590605)) (node (node (lf 1728659) (lf 116559507521576) (lf 1728659) (lf 1728659)) (lf 12282388643) (lf 123709622493385) (lf 16712007896)) (node (node (lf 12819112095) (lf 126456722931776) (lf 12819112095) (lf 12819112095)) (lf 16980091053) (lf 9371950412022486253726) (lf 3522841)) (node (node (lf 15369281669) (lf 123159664394326) (lf 15369281669) (lf 15369281669)) (lf 46734143692805) (lf 57731273269289) (lf 3211615))) (node (node (node (lf 7379382255801213173892) (lf 10470227992) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 132505178579089) (lf 110621361578709332567638062)) (node (node (lf 1237015) (lf 13892943916) (lf 1237015) (lf 1237015)) (lf 104465887019158) (lf 6376087579) (lf 139105000063196)) (node (node (lf 10625756950164884619280) (lf 15302418532) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 69823216705567) (lf 8302034753247350751392) (lf 3178801)) (node (node (lf 6715398561535624495238) (lf 138553766936676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023060679) (lf 132506789404873) (lf 3539303))) (node (node (node (lf 647215) (lf 131951596797976) (lf 647215) (lf 647215)) (lf 62125695672361) (lf 119311307530437) (lf 13577312605488242360368)) (node (node (lf 31338296188937) (lf 13893025846) (lf 31338296188937) (lf 31338296188937)) (lf 1414164371881811994) (lf 139103322218715) (lf 140204511576254)) (node (node (lf 8265006124671624741008) (lf 125357748158536) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866527) (lf 130307766132901) (lf 3440961)) (node (lf 128104984289447) (lf 8560226109437932765320) (lf 9150666052579047833768) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5438a87fd0d6d2e2650981fa8ea71fec3a94b878d3a2e160da82c893f71b0c5b489fa95b717542c149fb8d8625cc4d68adb0d62278431f86c513f52e0e538854e97030d240e68b3f151207e25bfc1fb16fb0e6c509ca130ea52dee228815b07e60e6c5bcca130f252dde228854e96eb03c41704b73910a2dc606788aa96df056c5b6c28905e601540fd810716d71d543f7873a96d30d0445549fb8dce27ec4554b6782b604025a5c0c116952d961de847c96c70edc23e4b6189962d7e2f786b896bb01540834b5b899e1af25acc5db0b052d5e0ea82dc96ab0f3c2c34b53834207ea5a8c31707292d3e03b825286af07241ab82d2969b098c0c782289697050c091473d8f9e1cf2503c6990ad6281c36f4b4985c20b7406f834702020e4c5a3ca130e712d1659281b70412160c2c2843300520f4a5a1c5d108a20fc25a0c56907be17642d24b0d8bc62c3259fc1cd05a52cf62ed8206967700e401d82d6967316cc0e681f295b307342df81f688632b64370843115b52cde2f486ba8f6b20343da4b35817a2cce273812096630c84597c2b705912c9e0db820894a70504058809494a3224c40f86a90d56228444d8a5314a21aac44d86a911422c9c45183cd112a16ec35b4b2d81aa217a528c6ab11361aa44508893103e2cb45288586965b2c9c45186a911421a9c4548633114a16d435b4b278d522284355889b1126207c52986a9114215a459386b696570cdc53b4b298ad20f342ec8584964f1aac44d86a911421a9c45485ab0b0a160c1e68633112a17344524b25836e0f442c24b238cc215bc2d04b218a5a11cc2514b1f81aa226a58ec35107290a6614c8094963715ac2c04b198d321bf258bc2ab0536025258ac46301291e6e058826101291c1e383879b08192c4e32885230de52c4614684570d012c3e303867104da099c1854ad98dce1b8c314863915b12c361ef8abf0d3e16920c0c6510b7227f20bec17d010a060204dc09d01360e6a585c14709da14f2584c35b05a92be657c809502320de41864af9843a2be2583c3cd0b012c16328867896071a643724b0187be12aa57fc87515fb036442f479d8f3a103257dc32706192be61bb830a95ef0c5c4944af586fa0dfc04a4af3927a18cc4a04af18386065a577c5310dfd2bb61ad894695d7087c1884ae98d921b3c4fa4ab586ce2ad2573c5230de12b9619886e295c70dec16f4ae18bf62b5256fc887019e218256ec5f50d71116e22d856695b71b1456cc6c708412b5e28a833b0dc52a0e1b9837501291f5654187d495ab13443604ad38ad21602568c1bb159f19042c14acd83522b12565c5690b092b263198582958f0e0c16f4ac5867e0b22561c6c30dbd2b0638a87fc86271b3c1894abf87be129a55eca1507392aee1e685849573075415f82e0956f0dc437e4ab586d20252559c1d715630db41714aaf8f5e1522556c25f155704fc04a4aa9852e02523e9c8090fa52a9e0d282c8954b0dac1864aa385720b22536c63b0dc11c4e38987c88e8320143a0475d90121d723d7ca6d0f5d2a8614e81af04092a7e06a8936953b19043704a9b8d920adc1884a99898a2a5e2fd86c092a7254c00d4a9589a2131c4dc4a939082263404a4915922a20b400d474d8fca1d32513c5d70d71282e51489790d5e261c5138a0a948b202c1cc4a238692288a505ca29129620e44bc86b112fe282c34e8a4505912a463768a8f94ca1f12505c94b12f21ac44bf86af130e25dc5054a8d8afe0b22505c6e10dc618b45054a8b88621b9a544ca1f0e9d2a1e0a38120950b12c435e4a83901a1fa2540c35b0de11d8e3b1880d0e6929fe040840d0e4620143ce4a7d85ba0b840a480f688ff1a7c23f858494f717a435c4a798a2a1b8a53bc6c30dc129d62eb86ba94e7152c538c7830f9b1f3c3e64a6f89921afa536c8090f8d29ae23684a694d319ec3768a6794ca1fa2529c0cd14a5293e14186510732292e40586ee9473148c525480b9472202a3c2c785149e1bc23ecc7fb0fb11db638b876c94cb20344054a6385e60e6a521ca430ddd29863ec87fb1021297e15a82de94bb1b2435247f98ff61fe252dc7d50b2529662b485db0b45295e51287f694ab050c06080f494a706b40df801a94a315b406680db0035293e38b8816949b14543724a4b85d20d4407486f105aa292640887678ff61d9a523c2b503b20b742d285a70ade09b43384a45805e06b400d80cb1129290e2498a41902228fe3fd87b6947b11bc3524a3b82b60e6a51cc80d0ef528de23684a28e37020402b872110061c6a51ac1c30b251cae3c6870f81021c3c3954a33831e078a517c5e9145d28c631b81bb0b0528be31b8582945b094c127818b0451201e40488069457132435e4a2981b22252513c3411129289640687d494470b9c13d81cd07260b4c510c77b143f20343b14a1d8036078405d82e09437002c00a81c0943317dc35d4a17872e28563fc8a138ff61dfa508c00701021c2440287228e1b001c385c70d0e15283e23984aa941b1c5c3c24a0b93f62252504c8090f5d281e27f850b08412816042808707091e7e003840d0e161fd43cf4a038c66280619b86e08ebf1d8c16a416f81020a3c39088030ebd058e0b78163012927fe2f081d90415107620e801a93fb07342c949fb8a0a145c21041d183a2194c2c949f9879a12324fbc2830729) (ReplayFast.packedGroup 6 0x24f2610c6bd114d307e0818763161130763b58c1b8f4612525dac7391769306613f8680982f1a0460ac7530fd5304e0e3819b03ed2f5e21e872b07b92be62f188a2954b0a0c3404a338a3a14c437889f2943b0b9c174886092e722244b7c317111925ae2eb85690b0a160c21983d292c7258c1a488d3122e09ec02a839d12cf2d1c0834963872e1dec3bf8a1f0e720404083804900aa013c4a4897512bf252c5d481c705a5256e2ee86b892af0cdc37386e30d760e8c1d386c30d12254e12f838b129f0214157494d834607ea4a5c1c905a524be45d88b5142123e610f8c050031236636984f0916f15ac3524313857a0dec1894893858a0b0c20d483d8da620f4186486d8d9e2a92420c4e70da62104423c2c306212106369841b107a0b14188483d823e106a41dc0170fd920de00b87ee906b004450e481f865a2be200dc851003520264238808900b216440248039036200a3fdc8550ff51fd641587f48fdf20c43f747ed9082254a3f2c8430fd91f8e42687e48fc3207c3f147db90961f823e7c85d0fb51f0e41187ce8f77209c3e147a590721eea210c83d08411de641d87a4806b00d43bc43b1808a0ec21d4c835075120ce0218a3287cb11141f243e1888a0f821f1c44507c51e9e41e87a687bb10f41ee43db887a0f6a1eec3ad07b90f6e1d683da884320dc210401980321082007c00f0841005e00b84208037259c00d480992b6006a402c96f0035200e436801a8ff725ac00d47f591f2006a3f7c92f00351fb64ab801a8fcb258c00d47e39126006a3f0c95f00351f6e4b9801a8f9f22dc00d47c391b2006a3ddc94b00351e9e4a7801a8f4b253400d47799066006a20dc41b00350ec61d8801a87530ea400d43b38766006a208c41100350ebe1d7801a876b0ed400d47478ef21d1a040c7c301011e763f287e28e631fd4398478b8fea1e2a3c3c8050f39001e40280068eef20143bb472190061c823acc7870eb100963fd80248f271fec3c9460590121812392c8090e49061e40481868ee320243b847a38f9e1eea3cbc7cf0f2d1ca63f78728814b1fbc05247958fde1fb23a5c7ef0fb51cb63f787948c0b1f84302442b8f4a10aa394c7a708551c963d1842a830f1d2c0c340a58e5a0292040c72901011c8639080808e231c9404040258e22009234bcbd70d2d2dbe2e88b6e943b005c50e4ba980722ea25b6c5d116d92d160078b4495f30af457c4b8185ce2e02218c3af08612c3e2248b0e94470c5c511471b806e1c6a503c3b5140d2c3625d8b0c83a700ec0e9465f8882197a22cc43b08b11976220865c8a5710fc2954529887e14a21e3c3ab078d015e01b805687bb00f41ee43db807a0f6a076c03901d92c662218b188f3711243cd4a53888e294a566c2b915990f4e1d783d280c300fc030405d807e017202fc03f00bd11a6221846888d7110c23544678886119a07bc04101ed03d602080f49467098c51941e180860782337c4490cdd077e02181de83c7010c0f1453d888e14f223cc3b308f10f561d783d48ce311243384575876a15d229fc4470a7d14ee223853a87cb0ec41f243e187620f821f1c3b107c503e602080f880c700fc0314bcb84ce2f2a086c03f02192cd60938b349617111c5854a5580822952604c44708863022608c4ab1321303e1b883a4981b14c42b04c0b87be1682393c0e909251c263938080800f1c240034c098abe2652406c1cd03ed1dce3c387728edf20343b74aad81622ab2603c21f06153016368830a8e17045c003870b0e85000608b80010431300e07982de98031a7437f4bff89ca138437f4bfd8082010c1724bcf92362f3a216c42d086a1a4a5fdc12106191d263a4808097f315a42d447498e42200c3a44bf7810e02141c54bf58cd61bf25f9c64b0cfd2fc622384430ac92fbe0e182d297db0f7c254451b881e105c28d47278fca1c9a58cc42d08d50c3e3328b1917890c26187869d06112fae27284e706192f7e490892b0a46247a34bcbdf0d2d2fa62ef86650d29296e4068a5a97cf198c315869297cb112422285a68d2f1a5434b84350c0e10825f1c36f06da02525f0c69b0df52f7e1d783b107f52f7641185d310712aa61528aa88c1f1c0437f84490d3a183c16e81d90cdd2f6e1c0838301292f663da87f697af1124221869497ab0a9404a4bd388a21a025e8c5690b412c9e2f5858080b301645934bcf905a02525e6c0df0a3a12925e5c61104492f2628f84908e0b200c3828006978f0384081471d8fea1c725e2c6650b411ede1f584910f6a1e3a389c54b0e261eda086c0ad004e043402f47a1896e1292360c5f70d8110363d0840c97872e8c5e0ca21072d2efe0828b4707392ef630c86e49777114c1f84aab85c20b7c1348aaa977318443484bb784f62af25dac7c90a9d2ece174834917630e4c5d7ca2117452eb62fa8bab89961b025d4c0e501c228425d3c4b70d7918762fb85f10c3a27ba5d2c1d514f92e8e07482d48c3b18744f04ba187b216525cfc2a1052a02525cec4c10d792e6e19982c88e731fec39c473f820e1c5e38b873e8e471c8c0404b998d8627ec5cbc9bd0ebf036445547198e3203a43af4b958efe1d9c59f4ac18bc61ae23aacac10ea91c5638a87549727076416e4abd957a1ada5c8c18914f9287634e801501762874170826905bd2e3e217842d0dcd2e3635889e09717)) (q (ReplayFast.packedGroup 6 0x201439d85710e5a28c45e289df07ae172c1f7424580de01dc2348695048a1a325bdc055051217445bd4acb876e0ef44ef85d703762b2a0f5c15b00aa0d240f5872792ce0e6a385c8830ed61cf438589d5096e132c4e4898701d2197602a810284b31bbc18182590c0602043f3865c8e171dac39e888302b61c2c0748b668e171cf44e484bb186d14a61158349110626a44d3896d10ae28743858ba3167e272461c89e700aa1ae451385dd0b56277c4f683bd05122dec4ea85610a3a14a429889f48a530d2459f8ba316120b4c0e485290f0a0e6a385c34911061dac50f873d0f461dec38589f50d7230f44ea85610a3a14c439389c8987b056c1cd828913da17d461bcb5d130d1c2e3b3881106921c2c37889d50a3a1582435c2b903520b22294c05501ca0d2429441eb80aa0d2416981c91612039459f8ba3050e07ac4af8bd710d5258e396873a8e171d9c40883490de21bbc50f877b0ed61cf43b287711106269c42b815b0a4e14841cd828704ea0204384875b0e8a258c18186030432060c1fec0cb100901e603c83fd06861c2c610c91b02723102385c70b068621cc608c13918891c2e1a1870a98132b3406587a497bf2b3451d4b6f959a032c4044af981961fb251dc0cb0035258e08b80e1020121ae08383bf0e761cb41f7452982ae257c3848bd7077e1f041f7878f0f22299450486f108fa136c29447bf889e29fa385ca1d0dc61b9c34c869b0d861b143638b990c32191431d864110d604e43df870a90d70d242238443088a26842b18289132a056c1cd877b143e2c245d180df18211efe1a480170032006c3ed82890b8a1efc1d88b0917462cfc16980df0fca1f8c0e184b7095616a429e808f0ce11c2e1a48a1d0d7216ac3858447088a30244d084a302b60a244c88baf07351c2e1a480170032006c144870b0f7f1da450f87670f2a1dec408868107361bc4225815b0a3a158c404470b974630da1fec079113230f419f81398dc61b9c36286c70c8a003a03cc07901ae04e2032c34916a21dec532876f143e1e043718065173104e64468079003a287442f888912c604e45cc86df06922d443bd8a1f167e2e8c3c0879504f61ae41fe8af906922d443bf8739113e056c5ae889487fb16ac30c85670ac2112c343868113de14c44e2413986922d443bd8a650ede287c4b98b091676038407288910e1501e66108139081e0224048841700f20d0409880cb024504e650e83fd0272234c48e886706821efc1a8881993f61b8a3dfc34104f61b8c37386c30d8a1b1c5cc8c3f0c7218fc2178437124a248c09881a30196048c0a385631242056c5b7839b122e1dec25d8a6517be1bc209cca1d0f7e218c435881906820d245a8877b14ca1dbc50f83170dc61b9c5cc861914762c2462680b90272068438547bf87fa28741a087be98af177435d494b82b62d72032c34912962cfc5d18b0916761bbc37880e101ca01923dfc3490dc61b9c34c86c50d8e2e643df8a1f0ece1dec4088b510de2147462a8639085e158c6274c55802e00643dd47bf86922e8c59f8b0916760b4c07080e5038607243df88e311d212dc472815b108612ec627882711b5210e2ee86390b4a005c00c83b0904f1dfc39c8b5c8f7f2d443bd87810ede299437780650de10ff650e87bf07fa01040228827105a09ec18b834906820e543bd8a1f1746210c253869b0dc5314e0cc82c88f7f218c433827b062e0d241a083950ef6287c59f887d0dce289c30c887b034631323cec5a102271a7c2514065888209ec18b8a3b05fa044c26f82150262045c03287450e821e7438487bf0cba013c0ab80a508ae14a2628c5d10c321a02627cb5111ca23ac0ad82890735313613d831714760e54089877d02621d740328238947709ec18b839505fe1dc43be445b943e2cfa1feca1d05960d0437186e70d321a6c36186c50d8e2e6435c835107fa28ec48b805508b6247c0748ba314971dac39e810288b70d046268c4f0296032c07a43fd96be17d42f18647086610bc22d84370262032c5a581231616129404283e500ba0ff251dc3510596292c50f87670ef62044378851d0ac2313c51d852311ca2d4613d8b509477238c4df827b1475313e37384a5094629541f1813112b6289c21b864694970d445d18b3f16120b4c06f81c3189a238c1f089c304f60c5c2d483950c96292a626c6e7094e12941f1895b144e191c21784370ace2c2c0984c2185963082625c6e30dce1b1436386451851312659f8a8903e5257e1ad82ed12be2c22623c4bb1129311637186e70d8a1b1c3228c438032005c4014c418dc61b9c36286c70c8a30fe00c8017122930f6454833f0dc61b9c36286c70c8a30ee00c80170fc130e650e86b9186e279c2f18986986f0cfc37186e70d361b143638b990c8a2c2400c801701be1f941d884a6986b01545a14c2b8dc61b9c36286c70c8a20ee00c883a9843221c444888b1842217c6158c33114d309e0e48c2694670bb426a898509ae01542b185d1146607ec3ac8816986722a4618c957111d30be4898957125130b602a8c1e9857229c4b1c27b12e6258c26584bb111a227c44e815b1765258e13d897305da22341a483950ef6287c5d1889d096e227c0ad89628e170bf417f86f10426137c38547438e86045a614c019002e1fea613c1c717513096358893c9847186430f86e7066e) (ReplayFast.packedGroup 6 0x310617080df16cd30fe15a82c898731ac44834c338b421694135867096830f7c2b48b410b4209ac33881df0c0e06242c14c2f94821242616c2610cdd30a627a84f908192e4630c864b0cf52b2e1a58775872a202c012454390ca206c43382b50d76150c3ba886904820cdc546c6e7059200bc2bf81c1002a2e423bac6bb151a1af415a8acb10f2132c43788770d7616ac40d87750d6221ec53a887d07b230a444289fb0dc61b7c1a0857d0d4a02fc06e8a7d08f2003429781e10df609b437f4c2986961944012881510261e8c3ca84910cfe304628e844b0ac52b2e35d86bd0a82134c2f7831e8a871aec2a18a8d90fe17a418f495388a6113403445438d760ad4358887b0a8621a419b8a8d0dcd150e35e84b70d6221ec53a887d0ce6150c4fd892d80ca1b8a2a1c38d0dd20d2c2a1477584fe0a2412088628eb70cfc431454390d221fc144888510f20ad42c586510b72009440987950cfe19ec228861910de12ec35f85ef10f6187c431833f158a06a437281b9106a200a18fc6b110f501961a0885e804b1944377400180ca00944dd8883000227c2091c7930fd502a60e6859480f312ec5af4001928a0b2c0008333066a30ca000c945000227d442c89a905960e9c1d18a8306ea0a840548c330262035c065880502460ae436684ef05920634352400192520d6c17689a712da215c03c89d5000227b418f87650ed61d9c504873d1022019c37886ef0d762cdc2ee85f513be279c4c3865b0cae2d9427c8068863f0bb459f8c5713cd01e635e82ed096e132c4e4898701d230b2000c67312521ba44a282cb000208ac4548335074e254c1d1400186b60bb44d3885711de00045d18b3f0d7a27244f384bb14ea1aec4c389df0b560154565845107e61e3c3c8872d14ca282449686f10a862d92000c2ed06b630443b587670e7a204403386f10a4e1c8404087090eea1d6c3a2831f0001009603282cb004a244c4938079185d28ce0078c3e8a8b178c2d1407986723082012c06500f2250c4dc802506b627ec2154025928600945cc842b866e1b8a012c02513d60cdc10cc9a50dce18a431c81ef0d8e1b8a0a9c63b0dcd00964dc888102a623b413f802513a60bb44d283370dc61b9c36286c703de18fc21789dd0ac6159c0d1851d14661bc425a8811138e1d9c5d141ef801e30a20a9c339014b2694052402582a6229c19d80250c321b9a0a9c9a511da0ce4052c139189501ae04087090eb61d1410c8117060501a6290852714fd019e0278159020d00961768c111346214c4b48153143e299416986f10dde071c290864f05da2c24070806712be0684012406784fe013c0ac8457020e1cec052806900ce1e7a012c2ed161203944af870f0092103422784f900d60f14012842a82a71fa439a827f05da30444d18969187206840cd815302b2257c5d48767183e20440f786f10a8a1a0261cc74f05da304435889dd1872205c3b68ba3167e0b4c4e389e503862d044c28c3d80aa17440fd4c398fd21d3c39a82ed134625a437886ef0a46192c32889c713ca15a461c81f303f61a040e380490a8a054a61cc5ab0ba216841ef898498631ac44ee415385da041c080804f175101e6032815300f130ae09c8c2a9847237c47586391087003c62a482f8dc61b1c4cc8139003208ce00b87da82a709040a9835b17321b8c165823282a70904165895704820b2c49b815313f61b8c1a08c3282a7054c49d8937105e25041658c3306821b9c3198c24905f2354176827f10862e8c59f8939105e24fc25b85d1144e159c2b08c23089614743408a670de1210e46a827f05961da43b3879510221bc428e85610ac630cc265844b068224c462886e682a724dc165815313f61b8c119c3411861054e46a8153126a0bb41658233128230e459f82d3127e070c61983410dce1b8c31486390d321b1c007884298730bb43b587670e7a2044378852316ba20be49c86bd097624c2119c82f05da09fc608823282a724d444783410dce1b8c36286c71732054c4a086390f3b006400b800f0fdd08ce3ce8ba3167e2c241698939127e037c0e18b0d126201542e88451187224b438a8795014a07ec1198680925b1cec5ae479d8ed61d9c39e881116ba1bc437789310a3a148c3258651127224fc25d83df0bc61e720a9c2ed182209fc499892d105e054c0ac870f187a2e8c59f8b0905a6257c49c8bd7127e037c07e81c303422c3449885d1168607ec3ac8798987b09fc499892d0ed21d9c3ca88110de21bbc29085230a8a192c328864f127224fc20686230d0216ac2e885c5126224f41ef8bd084830cfc37386e30d3a20dc1d38241158920de37186c70dce191431889350272006441b4c3980aa0bb458480e517ae30e2000c7650ece1dc440882ff05fa1bc437784df0c06000261cc10712c62d0a608c1c90caa0b4c52486ee80f30b2c434895710e60ce4608406580f2249c44089f1143a30e447688a70682019261cc07913e2229c56681eb81ae032c3fd4079943a01e449481eb11de220c1a48b510ef6287c5d189c90efe1ce461c84bb096e261c4a589d498730d245a8877b143e2cfc4f389bb144e30de35889de83d707ac454470b8bc614a625d86b883d7035c4dd83491106269c4b68857143a14a43858ba3167e27244f384bb096e261c4ea805502b607ac4fa8acb16f627b42ee80cb16ba))) (q (q (ReplayFast.packedGroup 6 0x18e400c800f0465329e31d8ca6998723ac31988e6906f20dc46a4cc1868e1bf21b1c27f051223521b0c36306c21c8a65fc0cb197b035c48a4cbb809e055c0834c4390e61b143638c42803f07cc00f81f89973032c06b8802996f0d2c5a84cb584ae1bba659c4f50a9532c601c8037020932be3558000995b10ec220867e9957109c212847c99530cfc1a08888994f19044ed4ca58ff21ada651c3b3076a1a92650c43b087e1532397c049004607ea05cc0b901da1cbc3a0811698232cfc12c4b8f805e28ea5a0c5d916812c0e39e8106922f1904372453f888210fc376435f8a4e0d7a1aec35d0caa1bba09ccb030b0d000600088b1117e23344658139122e14fc4fd8c110dc514fe4578a1d10c21ba429f888706821b9c37186c50d8e2d2431c8645119222b418b81848a7f056c461888706821b9c37186c50d8e2d245c784370ace158c09884b7028e14fa5a4c8bd1691245e09c89171165327e32585a2993b204c3a58590951b2c243a6c76316cd074e06b87c2830b0d241cb877b143e1dbc5328b0905a60bf417f82410de21bbc07080e504b6061426f811703a61d343a24139917a04e44648a8d18230d044434a8d8d7617a43738c3f0dc618ec31486390d8e00bc00c81c0827319cc44388bd06822a3456681391821326e18a8317187e22b4443802f01962b343e14c918d622312608c0cb0f852d260078019002e1f0a120c34b004900060008241137627c45a48c1113d9209e0ad8827072d304659b8c3686df0dbc58b4b49921e24a444189bb0d761af42d58c91128a0bcc1448c951692261c02a8b4b0f321ef435889df14ea279c62289d5096e27241ec8c10988b0a24179815b188a0e725a4c4cb0bde27545a489de9933015463b4c91992226ea64bc1e1002a03da5a4c94505123254179815b073a1dfc3a985c5056a2d240e181f30332068c61f88ef067a22a264ac315062e30fc47788a907fb06e40d483fc99231ac44ef8c911151324e0c4802f07f9324619a8c3f037e06b41fe4c8b81be0d1c52f42418482322a647c6510dd9323606f810086bf0d7c3784b2787962c9a645cc811372322c36289a50d8e07bc373863f1861322e64086e299130f2c2ec8580990f148c534c5b90ca229a2159c1ad03d50216047808505653216533867a99071b1431686e499030d044534c6583d6229a2a1c40d01ce1c3a120c0010a860904480483b801e20ea615c64b0df9090643a891d0d7616ac61588e118ca26dc2fa85e912f226cc02a81a3190224dc19b8240990330ac47082f304f60c5c0fd87150f020e541a5889b18fb2e6463ac3410dc531966158673151a318e1a0889a9857263419f8c2a98b70e9c1d1836f173d1e7649a879c987716a44ce4bdf801e30ea4abcc5b094d20be3bd8a650de520b61a983550e21150e000882f0a86255c62c82418d76090437386e3187e2a3434486290c721b1c2bf802f074e070449a80188a87150c63a86bb105a0d0445285e918f520b663286bb0b561af437386e3187e20b436286c7173206642bf802f069631f42658c63190209ec611863b17be19144d0801701b9320615a82f3072a1dfc3a981fb03e601540e188951072032c53e4c63862e308c31d8c6298fb134c2fa8c6698cb1af435d84b70976319418a833f0682310463e827b111131fe5048b6498fb16ac179839d0efe1ce43a98c7718f3015444a4c658d7a12dc35d82b50dce1b8c61f86c30d8a1b1c2bf802f18ca246c492863914653196179838d18ca18ec31c8c23038209ec18b818900322d240ad899498eb242c63786e70dc618a431c86c718d520be000882f12ae19cc1208a8d18b30cdc62c4c11892230441f84c6d8ca20f643ef859096971d6438b8c76951b1aec15a86e70dc630fc36286c70afe00bc32381c1086e00540c480dd05c22d2c098495791ea245e1208956905f150c14482f3105e23cc35e86bb0b5631b43bf87390ea631dc02a891709762a32636cc6d151b3184416c6bb056a20b46108a8c98db1aec35e82b505e60a2425b84bb1242245c0ad8c69073a0d1c18a82dd18421b9c61f857f031200bc0e0482f8a8620bc6364b6f86962b9a417cb6f105e0c5417982890ce60ad41a086bd0d7616ac63a877f0e721d4c63b805518f2134c2f78c7b8d62228263cc4cb112931de15a81f903860b8406f810298eb0e541a3834b05ba27ec45586df0dfa167c1358c738c0e19ba417c6e30d3a1b9c1798289187e1aec0cc857f0b5620bc3bf875303e6070c638c2dd05c20524627c0bb01ed20be3718b9906961b1437382f316a21ac44738645105d302646d8c0911292dbe5b7831505e60a241a086bd096e12ec620839d113e311444a4c4182b6227a5b7c2890ce61b8c34e8b9906960bcc61f86bd0d76066425b84bb0b5600bc5b7877f0e721d4c0fd81f300aa070c620897c96df0bcc1cd8c4f02b62dbc44f4c6d98da31be1a0888a98db1b9c37186c50d8e31ac31f8c3898d723fc00c800f002e1fd2634c2f30512056c622839a98cb25044f7834b18ca260c03c8c678d62276a632cc6506822292632c9d102b60bcc61f802f16ba1cf43c18c4f18c72f7c4524c618682223262fca0908f93176228867f0fe61c5c5ae4c5b81e614f42514c598682223a62ac26903c131462b485d70b0531360f080151897003406e4c458efe1ce44a5c2f31295) (ReplayFast.packedGroup 6 0x1e6a6d4c4e117fe36a437d4e1d8cca1bec0a686fc9c371aec2fd8db9053a34640d7833305920e8415c810d06e6078c1024e1989621afa529c2a5052e0a9c54183a314a61bfc38086cb1b7219ba70bc02700bd38560b883a69c0b38143de4d3b8cae29fa60ec80b1999071e0e481c714211a5e0a580f4880703a460e43fb8bba0c3a056c531094612a434d847501ea052437f405d85720aec48a4029899611841fd84030052017405680af1a76159427086969c271db45d14e118e961652707c15b15ce041438b8816861f19941878bc50b4e15c4706c26903bd382e3788a8f0a95382623684b11ba1381e07483d90929381638b81029adf35bc3a74c85990a1bba168c2ed0e2e1d6416881049c0700943288c849c03178c56a4dff94ca00926fec5f10d7d37ee2f286be9bf312f435e4df78ca22982292c5250a3e29fa6a6c51d1a9937d62628adc9be70dc458b8685158f2adc380869d02962b1a6f8c7010d9a14ea6f7c69d0d961b3416f82dd0a7603dc38080150b3e07842fb866e980304f40a08c00976b2ed40834ded8be21aea6f5c49f05bd37a626286be8cab19543278a7e9bcf2d1c0824de5804e00bc1044de388a216dc5824de18bca169a697cd2f07e5377e25d8a9694c3009453085969bbb16dc1ec83f094831bc452084969bb70ccc61f4c0198020b7a6ecc31b0729375e15f81db05c937566c684969ba71b9434c85829ba3129c251814b1b9f02ec07a4dcd8cea1bba562c1af1589290e16e82e1068e037c5214dbd8ad21054316871f98a236f42c0406d8e421c7c0364dcb88a215326e4c39b1ae219f26e3c4a10b4937161a982790735370e0fc804702211dde236848c863b1c8c3bb831c985f0f646174d9d9b3a219a6e0c56f0d491efe22b87be9b7f17d42944dbd80660f4a6ddc5fb0d75365e3038d969b73179435d4db78df61bf428e83470a9a36d6538839a9b67147437d4db188a2174433f4daf8c3e19ea6d6c6c70a021b8a560c4c51581308661088d29b5716ac35d4a6382b6298a3eac7d50b2136a61b9866e9b4f16446d2c7dd0f4612426d1c16d054a0e9a6d0c6c50dc1292e52582d69b2f09b43374d9585ce0a241a88b95163932fe6ca8cbf111936566ca8d969b3f35c433d4c5385e6314a6cacd95123a1ac46cf4cc1943e28946604d9f92460ae40d68c610591367606a891c98a7056c144805508a21744083873b0e721e543bf87c90cfe0e6c375854c96db314c5b64d9b866e2e125d2c2b91749366636186a49b2f24a4357891d1b2b03644464d9394ca2b9a6aac3d91aa910c631986e108621a642c04d91967e363e510839a9b1b1e8c3ee4d8b98aa297a6c4c77f0725361e28586e69b0b14243714d838c0e1b826c0c5cb00aa07ec5b581049aff1cb43e54d7d85e60a2461e4d4d9a9a1bea6bdc91b0c5a18fc5194c1d87b230726bcca1303f135de2b485a497132e241ce4d758bda2b2265ec319197935ce1cc86811ae31e543c04d6f943e0b4a51bc4b1146d35b6134826b0df90aa613182a89ad7046c4028c078586301a08dc2c502360c32154c18f04490a6615482989ad31ae42ee85f507c5359e0d782b7064e0b226b2c02f01b91cae15a8a5f05c20d1c0e1839b0b261d2c3c041cb8b2616440e5872b07b5358e135866e9ac304f407a43d580620f526afc2b505c1357615f82c1075d356e0d18b399672116c3a74d598ed6355e3d184929aab16fc0e682e71aa716543ef876d167d35463768a670cf1330617681cd0b26192c66082d29a9f1ce43e44cbd862a0c6c469888d197a06a465f4d4d8c9616426a5c33d187e06a457c4d498a461bb26a3c2ed1a5535160dd833d187d350e2d285a11a8309ac0ef4d3f896e1ae269ec56d146134ee23084cb0acd303625b8c0c9a7312ac07a8149074534661998d18983b307416b4a919522151a69bcd0119f1347645180d71a3934d644580d70fe934ce06b87a49a6310ec21e8cad02460fc2697c72d0f6134b617682f311e934ae1ad8d2995ce29245d14d2786e20e8a51dcc3f037206a451d4d2586b6348e59f8a490049348623b82bb0d49347e06587ce9a3b228c06587e29a3715a45184d1987460e9c1508a829a2f0cd444d4af981ae2be266ac0e519a9345633186cb0df5344e06580d70ef1344640e889114fd0b4616881f89a1f234c19e888c9a1b09ec685c15b073932f616482bb057232f25cdc1bb1735342635380008cb319643774d07850e055c1ce4d05867a22aa681c37105bd340619a8333111133fe44f8cfd8196035c4044cfb80aa0fc267cc2b5059233de0df81bb035a33d63dd80cb111133ce21d843f0a8d33c615d87f499df2cec4144849932e25744248a7e99db320c363863f169133ae50a839499d30a0c4564ce788e61a92672c33708561b9c31c862919c71b1c5a44ce180a2041a66fc7b509290dbe1d3836f0745066e0cd870d16a701245a94cdd822e0bfa0cdc19b038e07ca613c2d3184e0b5266dc78b07b61652657c0d7100900060008caf19b31aac4dd4cd7866a22a266ac35905a9334e4d48019001e005c4024caf800232bc63186e70dc61b14363883b0c7e334635489b2999f192c6054ccd82b60e5a41dc98d1075310e36386c510e6003c6214ccb8c661b7a119ccc70465332631d86451989331e319863f198b268400c800f002e006a119c9db1332)) (q (ReplayFast.packedGroup 6 0x9b4337860718b21b82615c51d0a7637540a68c2a9a5f0ba474a4cd78826107c2808ec90dc52abe49c82e9120503fe36186bd0d7616ac33984b70962080428e860d19ae03fc74882e91d1d03fe2288aa101fe2abc5b24cd7920a0ba449d4aa1877a11446978b648c1b2404174893684031b0c37f86fb04da08022aac6c31b721af43398dbb056a00ac0eb84b7096207fc37d82018cde105420f86070dbe1b841a0851883ff1af425884b7056a1b0c6dc86bb1bda127c29a849905c21a940ea81fd0aea30fc20a86090682146436f402b856a075c3618e511b721af435d8ded14fe0e0c62782e10086075410081ff17b62a8465180db0056134c2aa86fb0cde107c3068ab388f21a922aac5570aaa02d2550c6c3019a02fc26986a50aea183430486fb0aa21b7a53fc2b503ae297c30785498296313a26ec0870d761af4339875b1b76261c4a28eb5056a075c2a48a5f0c1e127c26e45498b560d1c1bd8cbf192a15244e484b713aa22a453f8c3f067a23bc141861f059929fe15a81fd034a06cc17080f11009152624784dd90b21ac44dd80cd01b63a12166c15b08a235ca043c08706e60dd4166885913522a0c45483351b450b3635e86731bda1b0c72883371d7e1b8c370803f0086020c21a8aa10c8e107c30386fb0aa214ec25882a58d622a4a14bc64b1b65021e3398ab30d7a1d6c6dd82a5052e0e841d282cd0d860cec37f8557010d0b3614b8cd707410a963398db91b061aec2d586e91bde2e6457486cb0d9a215c4d3896d130e279c4878cbf0cde334c38084230a3a0a944e483d901d2375424b864d0ca61ef43dc87b50ee61cb43a587c50d6216544dd82cd173a275429d8451026605041f883a300a203fc18a8a7f0a92137417f42a593520a926f7c6731b72360c35d85ab1ca21bfc37e851d0c9637bc4c389e7121e37544e482a58a72025415288a91c3a0e926eac3d901d237542c84def9ca23b026c1c08d10b21b0c37e83371b0619ba559c371156637ae0208bd580860b8a559c3710d7a2acc30784470d762f546f54ab386e2023c55981d70d3a0b0437f849f01ed2f5635e8ba717aa023c55981d7058203da5eac3710c1e111c2ab853317aa303a043c087011e0a5c7254deb9bd60a940ff809502960b8a6f5c3710c1e1af435d83a518023ac434e8deb1bdd3ac61b883a51802183c6dc86bd156e19bc20f8eb10a752f165e2866507c2365e24e86fa8fab033406d88028eb736e443e86bd143221fc35d85ab1bda21ec6dd886f1d76220c361875b0dc61b8430c87d510f2154437f8d970df51f56361854108a21ac443a8a850a0221dc1ec87d50c963af23adc87b10fe3b1c765861f0eb53b2e437887f10f21144361887b0d7616ac3588875150a21dc1ec87d50c961bf437d814d0a76104c20f85011d931b7c19f86468fab1f5433c4ec78d7a3b162608ec38d6221d2760c3371d7f1b0c35e8a191bda294c53b86e3074e0e8421a855b027e2a0c1b88da31d7e386c3234ebf886a107c30385190df62a1429d4ebd8dfa1bec0a6853a9d7737b47344eb98082010c1704eb781b2228275ac90f05d22512759c93105d223ea189c0c106250ac63578804840f081c05782b083af075c1c082dc9d63127c52f4eaf81b222925abc2bf16ad390e0ec82e0818303047214ead86a6196c377446b885e11aa755caf911352a9e15c8aa69d530aec15c8ea7995e22a2752c6b113993a8e06687f49d432f2c3814e9f9a96226a74ecddf1d0d291618a832b197e2dbc1a58a449d371f6c06588a09d331b2415b832b06193a56445834101963a5474bc2b91a693a5644580cb0592069469a4e939972217a564c1b515913a462798c7511153a3e62c8e8d89e61b8a745c6ad13b53a2635789b69d0f22a442c80cb01ae3a165d288049d071ac44e04e818d5e277a521c6b1136116b629185ad0ca2070c5214e7f926e0a0c4704d578d5a2c4e35789b28fb324f414188e68b5b19442d68d570fb2037c40882df068e2c4a73ec35b004939ee24680cd075d39e63098e7784ca089273ac03f0086082a1b2c365074139ce357889a9ce3182c1124e6f8dc604b41d34e6d86e639ae33486fc9cd31ab443d4e678d5e220a732c6410b11398e35789f49cc31fb472fc0cb1135397600d8e5b8196229272cc6af1289395e357890e9cab2634729c6af1351394622484470df5393e49b8e4d81b2223a725c17b0749355e29186510b5a355c3ee4e49866a228216dc35b05b5391e35689448b5b16b42c94e4581b2222a493c32b066e249c1a589429c87050c07b4e418b460fdc2d44111857e076c170406180c2044271fc027022138f615f83b0815f081c057820896eb0b045ba4e3b83b217946f085a309421a841704e398ad206dc0d383b10b490fe61fc83e095f70adc57d4bdf91322f7a6d3c3d90a46369a71bc2e9163938d64d2862d0c7e07ba719c9a50c7218a40f74e318d921b4c6694e2f84ca09a40cb4e2d8122024c1c54ce78d9a339a5f0c445088e11245f084aa954706b45514a0f88361f941d88041141d38ae210801700320ecc1d887e50a6212ac25184b901e938a61b883a08e0b1c143c483c68cdb19b4713c3730df92b4e2ea8ad29a37175468d4e258a2e18e43724e1d82da3872711c2a7040d3886330856f0b4538760b08094962b2fa470e8b149c3f0dc41d183a11802) (ReplayFast.packedGroup 6 0x10641198a191df53c163618e508d2b0d045ef42279ca238b20c9c4170126106434a8cc7044e08940c9818b06560b22781c32b165d3bee35489a49df30cac55346959342106420789a91df63be43248eff0832024c1128f030112110c22485e91bda0ab434a4f0386422a8a77cc9a11df226a2780c0e105ad3bfe35389a49dfb03645ef4efb9352024c20c82271df318dc77bc6ad13313bd64398ef3819e2f7a778c5170a0a0062777c1710a1e158a3d7c7af16c93bae28786e29c97276472589cc9c33112422386fb135937a670c8de907c138be26584b707c1379e09d810096fb1ab44d94b558806260a47ccde70735224e0ad805516f9154635788be865b1ab446241ab8aa21bea03bc2470d5a091c06c832d00260034449821f00ee06ac589467184c219c2123c1a901b20cb4009800d1126087c03b81ab04a23bb461b89ba80ef004c0068893065a01dc12388f8908f1b2453c41ab835615cc128481f8356190c5aa461791860a244e845738c5e3baa123c21f00260034449832d058601dc0378019156a2bd42b988470da2051440f83891c5e09b412386169ddb191431880189483230c45c88c1115e231c430852307b203a45204eeb8c86006276fc8c31172230476f88c69dd33ba42e285d112fd3ba64ed85cb13053b9e25e84d107c13b963618ee38dc210d437147e788821c8c04080070fce007c144865e9dc3014c5dd4edf919208344674edd86b60b4a76dc5010a2231aa575c3430c821b1c3724893865a0474369889315d53b663648c830dca18fc63547558b9e1adc3aa8c3c9d2f3a5c7624ed78c96321274bc0cb1a6a2a8c61c48198a1e2062347ce97059110be34a842f0d1d009e05a802700c53b5611188469da718e46354131823a04c2678c2b919e13b4604087e69d9f0e9c1d182ab1505211e36888469d9b1b4c08e830c980b182c6024ecb8a0a1b8a764c6e11c4a14143148c6a9d8f18a43704ec581b22402760c09f020d1cce384873301d93afe4f08351120d1e163c28ccc95bb2b744db4ebb85ea1ada3a4c75b05ba065c13283868dab328c20e841b0da919b65eb8aca8c6b169c2d086990ae22adc33681de8c4f18d43138cd282bf1d240af4d898ea6362275ac0cb154e32ba71cc329115136a61a383490dfe1b3c65f4d53839a16cc6a9494d8b9625323b1c1050ec60b625becb7d03f1327e0e18c9e9b2318f43158cd28d83133c36048d9823a2362636c5b718d9061617481849ad71b346b54b7b85e62dea697c5e51a5d047e008811e98bb174462e419b85da066a613c2ed184d2a862e18aa092a710fc4a94d6b883e36a232ac4410ca91efe21d87be8a4b10fc29241c78076071a6b4c2e71b212a361748a8c80d310fc034470587561c12688c32d1ad5341e44b8d10993707940004b4599362f5a497c821125d23e616188f895573ae4555405980b22d12664c5db1c712e960098ba498030e0c60040298bea00a265dc0451ad128ee19e8a3a992b0bcc683483585e632ea005c00b1069100e1768402823f1b4c08f4adb8ad22b6a644c56919112c9e31a8b2697af0c6464a403d807a2f5a611ccc718452b4e3198ad295f3036457c4cb9819e32e2663c6311991330e3168cc6994f329c661484391be210a519c91b146507be4d281ee87f301141fc4e318da238c202ec2b700b90f9602283e487c701141f14e77935a003c73b4eb3831e0782758c33708613a3e35889bc92c7258c0824e858c621b82508cb470201100e0e68402809b01345084e77935a006400b87ce9c9725fc10689c09c771dfc1cd4e1781962a9c06b87ce9bdf0d0c31886e6907b0534274853c86cf0d9c188818b0449047e08f82c5002a002c20f883d1cee0c426f2c3250d920c3459986e4894b13cc2a343f789560fdc25240598be6016258dc5f3163504e61e88587027215ac2808511001d35de2ed8d7699db1b9c67686e29bab18b43704a7d9d7229f238fc5690b4230cc20a86070e3d0f8602283e098072f8c6018094946b289451a82dc9b470d1c6ff4d838676145c373460d9bda18343568eb51d2a360c1748341154e032c6d187ee841b16dc3288da683c700340138de5006208342c2825d0ad2078a6d1c0d71b07222c174888e974b00545d247d78f6a1242057c0af0fad35ce23a80f1095534be71d86be99af114c0ae854e974316c45d04c2b9d8a21e253fc52309211f5e70b82088eb70b840a482dc8c1b24f4174890688d30c7c43a40878d1e1a5421780b308d100ae50c860d010e21444d089ed1d82021c30689ed1b721af43ad8dbb12820ba4015890a8c1b021c6f686ad01ff28644ed40878eb637b46dd86730d7a021c07f860d127a0ba448387d7174e37b415a8a7f0706313c17081d5155f2284529c0d71d351f5e3eb84d31096033406d8ba50fb51f5e2588b128c1b1ab4043455581b61f820e7c6cf06f61bf207fc0ff010d067e358898c81ff1ab407f4187839e084c0cf8595030e1f5a26ec98d01b222620ffc3a707420dcc70e40ff9bda212c4cc8e4914a60e9c1d083731c3a2282043cded010e212c4cc89df1d8237b404389df1b721af4339875b1b7624f41748907005700ac25b84b103fe0802043c6bd0d7616ac6dc875b1bda36ec04384dd0aaa3acc07f8aaf1a5e23d4615893b09821ac43064c2b927e1b0c339854109a6335c61586ff0df6)))) (q (q (q (ReplayFast.packedGroup 6 0x24c44c8193133a1bac47f8089088a11246f081c3083225dc04882db123525de2918d588327064c44c8419041a25dc6dd8088926b37fc3f444198832264245ec9a1073510662228447146e2634207c40f0111024e0448445088e024c4c88a371179103e6f68efc812713744d480891b72267444c81930886111c35d85fb12ee083449a409189ba103c71888990dd226a4049809107120cac20c8f170dc926b619286e0913313744d489ad0d86386228dc51b11312db6010871a883313744d4832b056e064c33980890832103c6b382c9036a191a525c2eb06920e5249ac9951dde226245ecded1dfa263226ec6af09b9022604488bc80bf017c10248df87b21242375c089117a07642f28be48d2b035c5ef441785120e521b3c3670619022620b8419081e2f7c04489a50a37036428d45ad8c3208da28dc6ab1319089e2e786b681eb032c5ef4089882e10642078bdf0d7a03d44ca82271322064c04489350512146c2d688ff0d2a0d4437588730f4f2ebc53146eb844e26440c984d1099225dc4c6820d1df626722d6c0cf056a1aec07a8995032619cc22386eb098a16b42f185ef135a26641008ef48dd703d44ca822701b2134a113c193011224d4144851b088e112435e84bb097a25dc43985d100aa31a40ad834718ba1c044d683510dd623fc7168dca81eb022449a8443088e2e9c4c8822702d621cc07a8977099604b42ae40f5832603d40a7812b16d9089e221844717e2158c260850f1ca903d60f284450126112435082b5057223fc0ef8403187502260f281930ce6105c04980890832103c46f80f517be0cd40b88e1501960e8c1578f0d05922cc434e822681eb3bcc43988df11fe07940c98673012602440448995149603d44c88e6f1a8e263465f83211662033406c8f0d02f60abc1d340f59de6237c222841701221064223840f146e26345ef8335019603d425586a3059200bc3d38aa31df9292e77988731ca625dc02a88df11fe146c04889ad1ca23c4c52589911b9e2f82525c0e91495394e779887311be23fc35e84c5097626344c88e6f135a39443618e529cdf07940c98673082e024c0448419081e351c65f8bdf06422cc406586af1e1a26a471882af1cdd237e78586bd0d76079420b8419081e03ec46f8bde8b5b064c25d85e3132226742d685ef133138b65a587d091bf0ad40c98673088a112419a80cb187e035c3d381891546063453e85a9097617f228dc8df132a3bfc43982f3126a0bb447f8b9d131a38b40f2851b1df7224c77e451b973a0ad435d81930ce6024c04485fd17360abc77d8443088e158c1d38337066a146a77dc4170832103c77d4eff91be2d6c4ca4e2d91be26546b9c4cb0d79237e46f88ff05da3c2a46fc445088e1af47168991146e35cc25e898d10e60bcc49a88df1dfb1ac44cc48df882e10642078bdf066a30fc55188de9c5b38b44d68f051ca224d436182f313523c244394e2d856a1aec0c98efd12ee17bc2f18e2c9dfb123c35e8ef307ce150420b8419081e3bf42694ef7831e077a716c9990b5a26726b8c14f000126866b8867e9127175c77f46959e3a26b2346c47501e9064e34a8193132a3c6c4cc8b9d033d064e34a8f1b1332111422381931c5a26420c9cf1b13321ab44d4848f1dee268434a84490886064c44989350d1a17d42a086bd09a60cdc24386e69def1a5478d89991456067a449c695032626842218449112617dc3464ef58d5a26a2449c38d0d2a064c4d0844308923bdc4d4868d0bba224c78888fe9127268434a84490886064c34685dd133a17d44bb88bd112626545d3899108062d6c4394893917a1a544d084490886064c34685dd133a073478385f512ee1a4c13785ab1dea3c6c4cc8f1f13221af425e889310e53c7e1ec8d529e3b024c048844708921c0472886cf07093c460c989a10126022422184490d260ab419f8f110dc13bd620c8417081e268434a8f1d0bee22f41798ef49e1328ac7844f1d9342112422181930d193bde77b8f1b8326268422184490d2a17a43464695934a3c6c207841708321a9c34a89a89aeb06d46ba4f1b934a1a9c4d486ab131a064c20b8419081e1b9c28a8bde9e330cac3704f07888e11247834f17856e024459a830c8227044c2d44f15839a0b62789c699088a11240e181cd18753c3e3fb86b69e1b06a40dc87a69acb0cdc6b28c3e9e1721cc779c4170832103c779419383263c2a782c44708923c3a77dc17117bd2a6e284855c91bf00bc3d341939342064c59b899883273bec0f281931342105c04980910832103c2bb8f0d0c921aec34485dd1e0a237c15a86bd15363c4c19b86dd070e297c16e81e1002a0644352849b090211e2789c6bd056a15dc0f284450122111c61f802f03820624170810b189e38b651b819e95371b241958f1291bf17744ce8e2d11be2a6c13d8935066e0e82716cf05012602441c48e2d066e1b2415b8f138dc62cd41884a9b91fe237c2238449153624d41738d5b1e0f0d1c1a88f06953723fc46f841701220cdc1d383a1068e356c1768873019205a40908f05153638b2786cf0d13413c4661f81b90352002c3d34f0f86e21c02786c417198e1ab46c84efb9df622f2785c9a5082e106435386a9046626a2784c6af13193bfe222844917a13bee4d08efb1352286477f4e238bda06d47114f078e0226b277dc9a1082e) (ReplayFast.packedGroup 6 0x2fa27cdc9d1086317a42184f998bb215a45684f97819e223c0678887019e3c5c7ab8ee709a212f4359888b1e7a227444a83511aaa228c7b18c7a9f2b2fbc2d14f638bae3d8a7c9cc570e3d376613d8dd89a8316942d081891a813e460df88089f1f15fc3704f8d856e29727c5c6e31dc61b84282862916913e2631880f50d2a1e927b1c5691a861694006818912d50cbe320832e814302847b14f879b261fda7c2c1bf035a1f0a479c351069623ca759cc311371087610e8eb28f231e441f74f839d4a26c27c0c72d0ff93dfe35589b68e933dfc35886a913710c1635589b0832f07545ab856d0e920c140cb4f7f93ba1aac4d94f7d824e0c4202dc05b079a17cc2004f7b86621b8c3708c051c793de60208043011602346f58193070d3db67b688e89e971a541e94f179e963c5c35e4f7798f6226a7bac315062e33e27b9c9c31ede27127b8c8a3114a083444a4f6f85122b2a7b6c8e311b608344754baf8a022eba7b5c4ef08f13da629189c2907b20f41864f679e8e26e27b2c0cf1e553d5e7ab8f209ec7028c2a64f61833e226a659c521196529fe5b783d9102a1e8c53f4f5f8192034c4044f5d834a06cc3f64927924e27c27adc0c901a61fb27acc6a70d52277a7abc0cf1eab1aac44d4ead8dde3ab432b80689e2f2dc478b8f53819e223a62acc551abd3c5e78b8f51819e227a796c0d5117d3c5e78b8f4b09923d347968f4f819e3c6a796c4d1019e3cb465f8f4f16de20543d18f379e6e29fa7a7c0cf097a22727a6c0cf11353d2e7a28f49819e2c7a7a3c6af13e13d160678f438d56229a796c2b506560b240858d5f03123cb27a0c34314da18ec36286c70dce145c7094f3f8a0a384a737c6291cdd0cbe364832e9e7b229c264889a9e770af418582dd04c63aca79cc5171ced3cde4518f3587b22252799c6330bd6160a798c0c901a61fba66cc6a719b13cbe06480d30fc13cb615a8eb90d9203240698ca29e571a9c4544f29913a2dbc446482d8e2220b413a839a9e4f27245b789289e4b238c5b788d282ab05542a54f238216357a790c0cf114d3c7e06480d30ff53c7606c89b89e371abc4544f17819e0324069810b1abe076c3f0471f8bae1c7a783caa71e0e0b22789c6c51b813b3e2b88ece9e232a8c18f4de1802a3782786c0cd01b6328a6bbc93905e6230202cc6a103b201646bb4f0b8a223bd219cc33915393bd634a80191de93c2636586cd00313aee317858697d3174c75d446388c62fa25fac6cb17e93c1e01787fa8e071b3429a870287a31b3c08d41bd87a206f42c34f0582e6059404a4eff88960fca77ec6cd0a6a1bea77dce3d114d2b3e0d88ace9deb03d44014ef3869a09e41ca4ef18d2a03d400c87da865f0cbc3704b158d2a2c525f8c88717e222b2777c8e50c62384a776c6c30df927fe14c89fe9d9f076c2d245258c021492538ca7107393ac629d87029d0b0a246d84e6f8a0a39da02cc5db00b139562f285fb07c5005e3718ee30dc222ac00b88f09a4f1b0c6934e538c8a0892728c5050a2e31aa71ec5050a2e07ba718c62d0b0d38b636588b684930c0c1078248964b176c2b48b251aee1a9270ec5111c2535de0ec8e1d1aed103e23d819f081d38ae28885011ced387e23a86a49c3b0b0471e4e1b895a0f3c3bb4e1988e613c270ac69501ea00643f24e1381ea1a5400c8808879f0f441e78e07884203d400c83ae9bff144431f8ac29be715b43524ae3857a2b8a6f0c1db14f92af61448abc9b9f00643d24dc78686245a55ec5cf1579367e0208045094d35661f184a29a4f387c55b4bd586e21bfc24f82df05c60afc6b681e095eb0dc469383a101622f5434e8eb905ba097457a4bd586e22adc37f8e1f093e2f5253ccb9914f1351e4d8850f113534664eb850f1155316e37186310a0a20ea5f2c4f317c930ee33986e10dc61a0c3148c2309c21bea601c987153a236a5f8c5050c622d2209dc13b02092f9630c8ac297c71b0c37d4be18506342a5edc34315392ebe288879c95e32bc40fc45b1975e22e42d888c6975f172c2d989808d2f1b0c1a18a788a571a5c25144db8a9e136c29546eb88da1baa044c0891de101de0448076955302245544b9f81123ac259ec0891dd915ce044857283ff02240ff4b1781123b3a123c089048d04e60448138962b02247154af58112300a55ac0891c352ab60448b14955702246f94a9b81123872541c08918b529be0448d1888630224218429981120a621b7c08906dd291e0448b9e8033022400c4a0781122f8a4d4c089155926960448bda9343022457a499d81122a0a4ccc089155526560448b1693230224503498d81122ad248dc089148d0256044809482c702240b140178a0a18c473b400f81122fac00b800f0842328a47fccc91679211e198884691b300c424648998ad2320c61948938bca175c462487389d61a92375c4af13f1146e36286c703dd144e23988d88a07371c17044dd8d8a3a12224c5e91a7d111e3258d9e888b27c44ea84b71391110e3a28116884f152c213854c883312ec5f6440f937622a4289850319a5067e28a85010a222f7a0c9c2bd05c10226044851b1349024e15a8d9a811313744d48443088e02244ca840f131a130454d40919c0e384c3de40898112064c4ce8893133202444398093033d02460c9899d0dd623fc20c80e90121024e2f28a6e8123)) (q (ReplayFast.packedGroup 6 0x13cc3558ff91d6508be11c8099020d01a6788815b200610943398069102e203c40a8a0d14121f34666839b02ba32840aa854b0a9e1aac137822f146223b413987210f5232ac22c422f8a46271c4b4851d12a61eac47640699e22056c21287290f961f443e38a0d199a0e6c355826f130a17e451888ed05020c5c117823104e632fc3648e2500d21bc428e8523138e144c71981ef0dde192c348844b0e4a0edc1e18b1b13b901a64b4815b2006382c573851d00d2271c300851303dd28c60d7863b04a604bc10c47cb82b619cc65981550a9e1f2c3be877f14121ce43558cab12d23f040ad90031d8219623e5c15b0a9e112c2a585230a3a05546598fc1200619cc666839b02ba09bc3558969130a271c32c85f908461f2c18b8cbf0d920adc2898e3303de1b945dc8f7c8f9705547e081e51f951ca6788815b2006109460587d10f8e1f2c5068a09199a0e6c355895311da08bc11882811c1628c422683b90e51302e788815b200610942a5854f19ae11343558a3192d23ab44f28ac91d65254e7e18b6513b91eae18b8273197e254c36485130c0238940f74425884a1aac4654791996a05ba39fc1551f951096788815b05e6400c21287c50fa21f1c5328a0d14120e6c355827b04ea0a1c3c889850e7e13cc27c8c0a8e7f2614788815b200612cc3d586f10a3a148c39f8fe113b91eae476863b12d2382c51880690dca180471e47919e2210943c887d0884b3c441799003084a1dec3bf8a650e721aac4a587ab09e613e4033898518171bc43718a318a46271c4b486990dde3ab43258c0b13c91eae78882f3084a1dfc355815b0a9e05543bd8a650e72252c4b4877d141232cc65090030ce632ac033865988b21eac3d487870cb21c8239fc9850bd623b439f8a310ad638f262fc27b1299302e2ef8c0a8e7f1b8c64186990d361b1c39f85eb164e28c4421473f89ae236c4bd8d1b1ab11096788842509e61cfc62f47918e2e252a39fc6330dcd10960ad82f307360a1c13a8ca1200619cc0aa854b0a9e1c8422587a90e7e1164212879118bf1aac759479184de18cc3c885eb0d22192c3778c5f101d1e4635589848e7f056c179839b0896015422690050e7e1e444b486a912b91e46377864b089a0154801828704ea112c291827b04de3ab401e90070c761a442d586ab13ba0ef463f8790a00f1aac476500582b60bcc1cd828704de18cc80282f302b61cfe39f8816a00b400c377864b0d22175435589691d5a2792801c6ab10a52ee63148bb88a2714142894d8b8176362c5ba500196ea03727ffc85f1ffb0d047ed8c430a2e3fee31c86e69ff318cc0da85ed1ba53c46259885f06823c4465c4ff780ca30fa7facd2310f93fce4308fef9fde217a7f8c3b91f593fbe1a08aa719713fb636480110dc21b8c771823d0c62210407a4feb868e0d441a5886510ce0af4364832b1d321b843718ee309ce301477a4fe98d5622027f3c6450f393f9631f86e49ccb17c47324fd1822e180c7e84ae58d922b927efc6ef1fbe1bc27d4c049020d3e8e36483311f4520be41785b91f513f8e3718ee31fc53cfe3648f3e826314140984fe397d614627f0c3c308f9113e27c844f0a9d3f7e29386549fbb145c2828ef49fb7389437186e10a0a18a477a4fd98a2e19143724fcb9f961bba259c4b316e13f5e73b850511553d461a0889e9e7f0cc43718f511dc63cfa7b8c283159538c62b58e309ea33b1c4e844b389663d427a7cf7111392c7e45382eb142f285c52844b3896611ec58f80d109652b262f08ac89e6324244858903041a23ea1eacf311bbe28dc5358dfd029614f4209850107aa1dda259cf4d09663d3a7eac1171fa31d1c6144fc981a603244024f37819e2222259c4b31f913cc672a86be896712cc79b8c5889673cdc79884b29f27187c6424f458c3e380a79bc4b31e8a3f4479b8dfd068231ea79bc4bd09a23b9c1a0832b1952225444e8f29102a204c3d187951e6e3e4c62b88a1114a2a962e1861f08a22a927e9c8951bbe22727e8c4b3154e03240698fcf819e1f827e4cfc909652b262b48ac89f9b0d047a141558a4e05527e5c39b0a9e095c147415d82ba0e6c051854e9e8b12cc7a28fc998c63f1e5538f5a9e632a9c7984fc585d63c827e1c64106861b9c71e86c517b53f06220843f0de53efe3ca867e9f7b222c1a080cb0d1d348e17383511a453eee5668cfe9f731e8c46f4fab86163eac1884fb79086320c4734fb594da242a7d9c4330c8d2f365e686f09e673ccc55f48d391de0c6446944b381aa12ca7d8c5d70ad23504619862d18a13ebe3288a5a9f5b19543774fab828a04827d4c6510512148c293839b117a1dec2288457144a072a7abc30b05920324069818b0fe920be1448651105e0e6a259cf5709661af27d3c1a90fc13e9676e8a490de13e8e3718ee30dc21414314883a9f43276c53688e69f3f0f847b14f9d8c361efa764cec90dc53e5e0e685bd0b2537360e68edc851f028c0408dcd0ec20a3a140c15d05020e6a7c3c1ad037e1fea5f6ca1f17da3cce06f82d4961706b40df87e2907b2fb455f8b0b0d4620f278bc0cf1115027e04f854e96830f7c2ec85691682350479944b3819e12cc44f4e1d8a023872259c0cf0966223a5d0c1cd174112ce7cb84c7096611ec0678f171f0d36d61448db51b953e1e4458f3d110e227444a83511f0e) (ReplayFast.packedGroup 6 0x3a3401d417f9f82309a0b7c8c91f16221a0a1c90b1d92222a010c021068e0d441a58cbf056e1b241858e99017a02744688c071a69027661f8f79005e062c6514037824e2cd4445814314bd00860348f110966008401b823100d6029404e8e8d0d3a2b1450c88ea814b056c03382870e7238ea035c15b051a0e6c3bd877f14ca1ce457382410de21474083810100ce014406f828f1172231c20c88c0806f12cc7888069004213d427c84f302b608c4002806b03ca2a9c0e3831d1d2a2a3401b80e501c202943bd8a1f0ede299476e8fc10dde1bc412d8ead0e12110c12c40a582b600dc1cd80a5102e20543b687cd1dba328412a816e814b3f043c8406b85f6056c36b84b3000205f4092806b0ef61dfc532873915ce32c412480b102fe023c0428153055901ae259809d05f6056c666839b04de01ac0528d2b006e092440b87170eda041c0f48edc84931bc428e824904f21b1c66386e684f31b945368cc71c322712124c6ef0c961bc446b88eb1e4a3ab44748dbf0bba021a035cf751ef209e436386c518461b9a002c15b04921dec3bf876f14ca1ce47e0835f0dde0d74658864f0caa000c002806a8493056c36b8ccd073637141378289060609245538e95006e0c747ef88170e2e1db40838edd008e070c102802f035e33d218ec8910196035c1d4424985f6000441088af110e22b445a88bb02522a3407280e10196035c7ef87090f86205c3a281a90ee6045c1244303838e2d12118c4f30461095e06580d70035057625d883c82ab035c65140ed910e22b403b809b8196074a010c15b0042027c04d831d02b9027e3bf87830e721f3404f8106814b0c0c1ee409d910e22b44648a6d0c761b9c36386c50a2e2d2202bc28d08ae2e0c1cd40218042209440e8acd0196035c01a4021813a32fc0ad80a50736333470585230a4e148421f81550f8a1f443e38a1f14ca1c5c50486ef020e040423e825700420eac388871d0e6203b402b816f12be16b4181c6c70d8a308c05140578756008414486550772015a076c0df05960ad461f8f7501da0b8401780b70312085e35887da82ab027465f815b014a0e6c70585230a4e10fc28e854f02aa07940e38e95151a037c1478451042d0a3e5538fd301ae032c1d88c090fca12ec25441c7954e30fc117802f19e905560ad854f013a32fc052839b1c16149c21f828f02aa071c457821782de095c12a86ef14923b720e3c15b014a0e6c70585270a4210fc13a87090e8a071c34e86c70d8a308c0518a8d01c2045c2118303042d108e34882c8842f056c70582170d6225720e3c527087e056c1cd82750e121d1429085f9151a038408b81c7060701240838735143e1dbc5328c1082ab056c1cd8e0b087e0a24457873f151a205c40780e10e2e28240aa8107004211f2147c15b014a0e6c6668e0b0a46149c21f82cb168a3de47ba8275051220b438487310e8a09e436386c518460c0c0768b670e6e282423e83ab051d0c0e61f802f016e037418181a907db1ac474d430383820224373428f8e62148c2938521087e03b408b8b670e6a1cdc3b78a65141209646558eac84f330fc15a8279002a06240c68a7d05c21a9424d86bc84f300bc0e08ca314da396a10bc527087e257c3b287670ee2204412c8ead08461ac477841c787da085c0ad839b0bf209bc2938521087e09d441687090e8a045c0e3421791ae29b44b241c78f16148c293843f084a071c3b287690ece1dc43a5881104b20c0c756820f089a0f6c2ca85b31f42329c2188691049623aa0aac54f0736382c2938521087e09e4144844f0cea19dc387892f116a1cfc206880f042e1812052ce0b0a4e1e0c3e6803a8147222c72886e6813b056c0aa8659051e0294051809d17690c766a78106851f1b244128d6714da2084144884e814b055415b86c905f60c740528aa71ace0b2401787bb017a02fc74c83111cf23e32052c15b0bf202943e287d10f8e287c532871714123f04083847d07561372052c15b1942153c01d8ccd014a22b453688c904f22ddc1478817101e1c5c504810716da11f226ec0211c161bbc290825709ba1c441dc871d184e015a348c431037623aa18ec155056e1b2461f8f79005e0c745538ac5194602ec05e80bf03260c447c6861305510c760ad86910f8a1f443e38a65141a1c5c5048fc1199a041c23e83ab0042382c3778521063a095c38d8ff102dd1a4661f815b194200ec666831d115a06ec648431d85f6029636b8275063900ee2a78cb30ef61df43bf8a6514121ce40524037807200dc01d87628cb3149c70545f9915e16b614483dc82ab056c1cd877b0efa1dfc3c18a6514121ce43e681550a9e3b042a78cb3014913767e08fad084902966588fc1020e11f465583ab014910961ee8c2707db22b453688c887bb3ed446843c38d920adc18586e5041e16b2034c06906960d441a386ab121a32fc15a86c91ef6229a140c3ed07e616ec1ee42318dc61b24610422f856a2b12034c0691e8502961f48fdf0cb101a678880690d5625a442989eb014a23b411782e905e6032c4868231119508be141815b07361dec3be877f0f0629943ae87390f9a32cc227828109e62b943738cbf0c323f7c18b822e8503056c3c187cd089e32cc3bd8a650a9e115c7ef40a5814a137471e40699e22109403482e905ee032c4868231856a3c1a034c42500d2))) (q (q (ReplayFast.packedGroup 6 0x32c47d48cb300d20c54666877b14ca0d7c3bf87530ede287c4b688a9121e05fc19e8b091dba23bc17f80e103ce066c3a140a587fa1094221803b197e056c20686af02ba0664164869d0d460aec15c868f063a2a3451c825501be3a9c05280d707621f94255851d1d1a152a052c15b04aa328405286af02ba0e3437484b308f605f406e8c9b003a13cc4af83ab16061daa01dc40d0d5e05740cc838d0dd212cc23d8c3f062a3334052803b09e6326c095817c88871abc0ae8199071a1ba4259888300ca0b2415c8e92884b1abc0ae8199071a1ba425982f305ce220c7fb886487fb1abc1fe815c881b0574357840c88471f34650441991060bdc4f8440d869632fc1fec2b703320b241958e3887bb220c17983d394322332016c6370bd216245a78253005a0f4a1d5c0a503da00ec53141939a26225a0aec6e9071a11ec00186af1d521ba41c6847b00061abc0c988cd096605741d5888302b6269c4b683dd197e0d2c45483c511de0c5c666877b0efe1e0c50f876f14ca1ce43e68f2706be32cc147898707da13e41fe8b0905fa0bfc07082151fa90ff6377864b0de2056c4b68857121e34bc4f38ce11d590fb61a58ccd0f061f3466b803a87bb1ba41c6847b00061abc0c988cd078722a411bc3291d69064e374838d096611ec001815d0d5e0eac441819311520f0c477823707890f0e65f83c302b62d443bd877f14ca1ce47938107051e01544c343c5867a0ff4164423781960ae465741938dd20e3423d800302ba1abc259888307560f0c0ad89a712da0adc45483290772032c164802f100a029412388ef04f6298c0a2823701be064c48743c3868e0d2c1a88929121e0adc16e88a907730adc1948c9305910eae44182f3071323346f68c3686070c9c0dd82c8807300e4399428f89761af213cc077155d096e4c3870b13cd09560ad87c50fa2287c5328a0d0e2e298c7d4817e84933354524835e846f1dec3bf82370e723ea20bfc28702fd08de50f8c2684630bdc7a3420f80ee07c60658cae838f1abc04e415d800633647a340b98d4e229a04ec6ab13e1011e65f82b50d920cac74c80470615000e0018f11113e0d0404e814311860bcc05c4143954e33f204ec341068e0d441a58905197e0ad4364811b013a0c2a05cc00301723c44259814302ba2414461827b113e0d04422895913261b5c0e3814f02ae05440f8892100020c5c5a884f30a0a145c3bd877d1c26287c3b78a65141218041ab895f05fe1bc423e870f09be0f1420641f1918609ec482889f0682071c0ab8f3f1a46273c7528f3f0ce61b2448288c3068225644c98fb10ad20f5c7c6820b041e26fc07481f1092a01243de876d184d083e2eb8b4108e636f4709420b8a2e3f920f8c0e91c0a12520e3c95913260e6c3bd877f143e1ce43a981c7009e012461341c7820a07ec0f880df01d2070c0e689bf139e2c344be8c3d0b963e6c4e6415d913e0d0461f8cff035a3a920a2ca110735050e7dd88e48173000c01bc6ab13a5000e7888003006e026e1958cbf06960d0418a815b195201a41798887143236e44528a4f114501a61a0832b197e0d2c18a815b072e1dec5328f29065632fc1a58315072e1dfc39c8ca9068201a450c8db9114a3dc445140698682221c0838055188e1af201bcfcd00073c44034800305d20bcc04f8c3f005e008404d8cbf006e0964443816f1192032c36386c50f8602247fd8018806f0c5c1a582e905e6027c61f815b05060e643bd8a65048200dc5538db91a39028e0658a7c806f0bcc01b409f8c1a22ba04dc2b7059200bc01b8aa7036a0fb201bc88701963e146484021804222b44438acd013500860e38e94800701a4788802100060d1c1a8834b006e32fa023c0bd013900de15b86c906163a6405e8037013a222c08e8ed91871000e0ad8047197e0c5c1cb877b0efe1e0c3b78a650e721f341af8ae71966000c165810101720bfa001c15b062e0e5c3c187cd19661dfc39c8cb10ef629943778ae706be3f043b78a1f0006015c5848edd05fa0bfc12d821501c2045c08387450e8e1c2404f80a500a230a445a89551bbe252202bc14312161b1c3628ed30145000e0ad8317072e1e0c3e68cb30efe1ce4658877b14ca1bbc1af8fc10ede0d742278003014a061474a88ae8007195438480030e8a3372023c6c9056e011c0a2816f014a015a0a2c2c9005e096202bc15b0d9209ec1cd8e8d0075011e1248a3905960adc364815b05060e6c3be877f0f021d7439c8795020e040402380df0462015c22b80a500a2026427983c30dca18645888dc9046e16ac328820f062205141c4826904be082c46088b902ba231a124c6c904aa050c61f802f04b205bc052824884b32a9c50c8e5c84931b24115815b02de09ec1cd877f00761ce427981010dca037c1244255856e1b24115815b05060e6c3be877f0eba1ce4083810101be095402b8457014a026427986e50c32372411b8651041e0c4405e8259154e347469a81d90325096612488ae84ab056c3bf87390202037c3c187cd089e32cc658877b14ca0adc01d8255154e3a5401282e103b2347212ac6c909e61b9406f8fc102b6092447b88af105e3eb4634890901ce23ec0ae890284930adc3648c3f05c23de401781890382328c316863f023e03d201dc7830f9a056c32c803a8463056c3bf8739020203943c187cd0d92) (ReplayFast.packedGroup 6 0x1aec2f4832c805b06ec19e802c8bf3228c2fc88e88e3b1a3c3bf471b819634ca36ac0d70fc9087615e82dd1e760c24368821d05511a462678a7a832f1abc0cb800308f61ac4374866d13bd07c60f888a8841f083c477468f8e721d4c63b467798a22e442d1466d944e2d8432cce2f0e3d181602a81f883a714fc5338cac832f065c35788cd13da279c691890e80d7221c456833d019601ac16482b903a50ee615b832907720b222fcc0771a39065e30281970d5e279a13ccc3f1a3a06b435689d8832f065c002800304f227b42fc8cbf0696229451d88eb04f62d44745877f16c21ce43a989830b7e32622fcce8b114a0ca461f83b995462e3a13cc197000a000c144866d197e1abc2dc86b113be2d844c38055169631b44e488a907720ca45ba8aa31d4d096615e8259060622241948cf884b3228413c88e684630a243ba419780062d6c7334005832e0014118847b05ee0bcc46582e9121a0ad412c8eb287fb27ac64083ec84b306d464082c884630014118819784b228646f68c6700061af42658a0b071a001417982e9013e03ec0018197174e09645d28ded1b721aec2d582b518e2070c0fe8f03197e34741a58df707b23a0a12cc00505e617e4464800505e6000c1c682e9013e1af42658ba71aee1aec07d82590d62224a12cc8b90b560ad446383d904b231c41a381c31bed065e002864f1b76282c002864f14320e3417982e9013e0ad43748f79092a06d461f819707fa229419480cb01ae1b521fec00501f6000c3278dbb092a06d42f8838d05e60ba404f80af038637f43748a1907fa0bdc2a086af13ce11142db83d904b20d1c6fb4259856a297c16e80df03860962327c2f30c0b1abc46645f9966e32422d9cd45110d165e28586de89f33c8444043ed8432142c27f81ef1c663682002c3ed000a13e42fc800307da001427c84cf1bf6165a27cc86509f20bac6dc8880800b0fb400285b30bf33f1478b45b3800a16b65ad8002800b165c1f680050006219443e82eb11021af46dd886f143221fc2db84b710ee0f640128df7102a0b3c60d459787da13e4067888b05ce221a27cca1d10c913d61418dae89df1b247c68fab09de0c4226fc1b903521fea221cf03019205721f6c6ab08863c841f644dd819e228224ac6af186d110e0018b5b07d910961d68590881b033c45243ed87da3fa21fec5e51bf638bc48d43ed800a0e261c4887d14ea0c7a1d5cf8d1e0602fc01783b287130eac1c4887e8757000c5d388770d7a132c43783d90d7616ac15a83ab05c2037c24a87b90e960c721d5c65107b2070c5304389966e0c7a18ec3d90ca216dc2c842598ca216dc12c4249883e1b445fd400586a20d1c357800511e6219448782b706561b247ab40058d5e0014115834b068e000c15a8249063a2d6c1638cbf019237ac15a802f019e0eac17a8389034a201420e841b0d923a641858121011e08921c4c8cd07121f0a1d5c9f11e3e0e26364818b06150c76433888306561b2474c802f061602f40c5880284930ad4357834b000609245ad82c9068e0d2c49382f5063a22c406980c916ae245218ec32b119a034c0648b57100909661ec84951b1a165a124c8671e06220a123c8b10652221a0f3c88703661f820aec1b51f090016002834b1a1e04be1938329111101ae03581af034a06cc3dd406b915a06e40d487c2800b0d1c1a58351197e0adc164802f000a032403587f503522342035c0c9056e033c164802f05ba00de0c487e0800b00bc432886314be06a405d88028007001401b80050006230c5538cfe8007001400180378d5e3d444ea4003800a00dc0028003025e068c4e686e9071a066461f890500d612cc43c82f303ca1abc4ea8f9b0862348c4e78c510bae15a4316863f1c26057465f818596a21dec0bfca1f14ca3b7464f86ee82bb1b1c15b8f8d161e13bc2d18e99062209a477b412f825e001435789d511ca1ba41c6847b0006066461f890500d612cc43c82f303ca32fc44f8f4119fe274430b8d23139e00ec64d814f07361dec3bf8a1f0e722c2476e8ba316ba037c0e189bf161a25f2097c0050d5e2394097824719fd04be002889e80d700141a58921025e00141a58921056e0d44482834700d504be194889e80070014374838d08f6000c35789d480d730fc52f82dd005e02ec0c48808800b1abc002809d0d563f34002806b014b232c453809b954e07aa035c0050d5e02747e680a480d31b24371403b825e14140448b3d04420942002c40d0d5e05740cc838d0dd212cc1fe8cbf0076026c0bf815b03ce01a41648c3f0d460aec15c8fbd1a522a3406f800501ae1f0c1d887e504b212ac6ef851d0f4a1bc4018ca8f1b95001604d838d0dd212cc357840d07fa32fc01d817f02ba06640f38069187e3ef469482c905720aec0ad847b110e3f4c06e8a19006222940c2831712e63994557824909e601ac27a84f9000909263d78b7680d31abc20683fd197e00ec04d838d0dd212cc0bf806903cf25b44d388cd03ce243c69482491392377c4c38255062a33341f6877b09ea287c3b78a6516120bf417f86ef01c23f4212aceb51151079e45480cb17ae3a9c6668ab90efe037c0cdc73916cd026e01d86af02ba06641c6844305d2027c61f809b071105fe7f9888280770ff465f840d0d5e0574212844302b600ec0528315199a1dfc3c187390f9a)) (q (ReplayFast.packedGroup 6 0xa606c80cd01b600a227bcbc909ee1c4a1f8c54d1afe0fc201bc315187e03640668a7d01b600da2aac0cd0aa92a3606c888694cf03644514a618982256a527c0d9113d1e1629187849493036444e4a3b835e0cf451a4a398d5a26ea51ac2c905722be2518c35101d2383a508c89b00ee2be24fbc00513232df44dd495980660eba4aac28913861ebc48149538d361b4436987cb879e12323d7c3510ad2175c58e877b143e2994377864b1f290fa630f81a30efa1dfc3c087d30ea61e542bd81fb07d21a022bac57501aa1ebc7a685748de70cfc536461381aa26ea2bac7af15fd144e13d85b909ab1944310867b190a1fa41a38a34896b2e5465b4495862a27dc654409b8d56026a1bcc2df05922a9c6f580f106ef00bc65141318c2606542ba40ab97da3ccc28e869f199e1bca04dc4950156001445383410136232a089c8a70682032c78340478dd20e341a3834b008d02ae35580030156254c1798289092a1b5c07d847b000a24341a88d2313ca04c44e388a70a1e0ddc65f8c9b029e0e6c3bd877f143e299439c8edd0de21bbc0e1811286ef0adc3648f0312aa30c2098c0ab000a24341a8895305e60a2424a86d701f611ec07488a70a1e04c465f8c9b1612053c6c74131892a001445380cb08f63c0c7c38eb281571aac4ac8003000a254c1798289092a1b5c07d847b10aa28440558131114e143c64d814f02c60e6c0ee877b0efe299439c86f10dde044e28e864b02262d744c2411387be12d4089413190aa000c4a982f30512125436b80fb08f6229c2878c9b029e058c1cd81dd0ef62994377864b186215a42d487cb0b4502ae0028003092a1b2419580ab114e143c37286b10a262772055c49506561b24508800510aa000c15a895301f619cc374847b13220de41bb8095114e143c0b186e5161e30c42b48e351f1a04c427481eb0156157c0ed8e4109a926464a98005092a284407d899094232564001800512a60bcc14484950dae03ec23d89e5142232fc1208817141a229c1cd850f029e326a289ce350a5a144a508c49506561b2400289e50b7225640018289114e143c37286191c0526464c888a6935b031c7b549919d3203046eb81ea92b30d2c4ac8cbe92bf1a5400c8ca292b30d1c24a832b056a000c00289590d56125445386c90a1e3b341058c8303dd256600286ab186125562b48e1f1f0d1f1e2ed87c692a71aac3d744ef865613ba4a4c6c3187524be17a8abc86070adc18149278d862b5a3d3c2e90f4d13be15b84ee804332a4010475586b63e921eac4b107a9078e17c8754836f06dc0f1491583ca342201dc3430075211e4238fa291af0afc6f048b1886a2fc2449c3431fb104c61988130813f34b404f484f8d861b8a422c50515d520be19a8e96903f15b440f482d8a123872412c337154d203e36489ac8ff718ec6c846278c66189a131c2631ded1f6615a8cf08f9717641f047c78ad22b3a079c04101e602523d7c00511020014790471b86323dba24ac6af000a02720fec8c11a46240a014cfa7111100160148ded000903fe38d8894815f17c40da80ae800b00a435881fd13b2001407f41fd9b7200a2002c6b10006125401480050dd22e9c32c89c112fe137443d81fd120e3afc04841fd871a1aec11781fd11ce1f6465f8317159507f615a8f0303fa31c23d5c3411dd51d1e30485748cb317ec5d541979cd2220a014c7ab166e1eac0cb8029000a000c23d8b610f5e32fc46486e90e7e19643a388c68f5f1b241958ced0dc23b8c27f862d16911d1e5658283115a0cfc3a347ab9922065e0018d73032d1e464758f6f11d11dd63ba863101ea3eac11e8f028eeb191c30582b7062202f47d54197800600a400281970ee311ec39f8b370ee11cce36487328e7f0c543a3873f197e25cc18b850f1dd6320c37386c70ee718fc421473f862a1cfa3b8c47b0dd219643b8873f197e1cc42878eeb19061b9c363863f198603d434a801905122b2c3f147478c8206ec3a38a9d1322161c36286c71e951cfe36483890e7d1dc61a0832b197e1cc64528f6f1145065e39881968e8b03d434a8dce8e63000c01486730d621d1439886c50d8e08cc6c38ef08ecf2e8c44e4745868222822d6c8db167a3e220cbc197000616b43a2800300521ac44ed8767062a1dc465f83171142239c2878eeb0e8e37bc3638ef08ee30e24450476785120d4400180051c6e22843bd850f06822b947758a1f14ca32fc34d8b090de2037c074851d0f4227023b2c31512e61d1c3b284458dc6111437047658d8a1b1c5ef47478a161914373474581f61ac448389d9056a2e9c6f08aae8e870d1c47986c9056e3a6418586e30dc23b8c273860b18d51cde38e83948b5b162c2fe86ba832f16b40cb47318dc21b8c771862909fe3bc20cbc0291ffe065a32cc659144d11163188736832f000c23d8197088a1a442d687308e7f1b843718ee30c5a1cde27f8bde8e673c0c1958f8e8e6321fc7fa88648d233e7c25b8a26888b000c5ad831e8713143c5724197800600a45ad8feb071100a600181970d5e1114247869111062334002847b0052261c394890f0806279c7cf8c368e531aec39485e913bd11163598541088a1af2394c3bd0b960154359854118ae0ad44f386bd115211141e283d911de0fbc13d872596961e62348c6af0006065c3488c368053132c65d8028865b) (ReplayFast.packedGroup 6 0x205c40a84f3141a1e8c3e681530a9a109c4568453062e0e641398c57118e16c41ec8da71792125c32b85428e27036402a8713151e2272389cc410d7616ac389827b11121af42438152806319dc38e88c11192230c2918b6f02b600c238ec6770a261c6e06c805505e63104393828911491c4e179871d0735054e19f81528cef2e7428945f9913a222c20188a28a2703ec2d9851309a617e230bc005136117e626a895b000a26bc4d88a7f1369135629f8005117e26bc4d882f309a916ce00289788b4309ec6c4894c8a7f00144db45138a26001444d87ab0682143c36286c70dce18e441d45138a82015c36b80fb000a22fc4d989b705e63ba4144889b1a8e1eac1a08c9b0dce1b14363814f10760e6c32283e911c11356291815b1b69015e26a847b0d9203ec374838d06560adc6c284eb0c9e015c2898673108e3b8c37086e3188218a428080f50d2a2d2400c8e1518461e9402a80e904f623e2289c6c9065613546c2838d0dd203ec15b84eb00ae144c45c897b130625f414487a68a271b2419584d51b0a0e3437480fb056e13ac02b864f0a26230c30b89bf00aa03a447c80d91881144e28988c90e262712289cc531a52230227bc6e91dbe0d4c691815b1ed236d202bc64f115e23ec481890502b6148c6da805689d730fc7bc8c7103123c3226ac0fb0dd20e3426a864f000a22fc4d7890112f2100c4da84eb09a626c44ad815b0a4636d44db44eb8d921eac44d44d5856e0cac3648c3f1ef231c4017818919463fb40e0423187c638220fec46d09621b2415e8a5d0ad20f8c0fe85090461115601b834b08aa32fa23fcf6d11c911561a8804706561d0a01bc03713e21abc211444d83462b92211c9b9077303644534355800a26ea16cc1c3015d00de01b8005158a26ea01bcabd1bda00dc35e4279944e0f8a0c2c34b120a230c0c288e4843b11b46cf8a6b146e255c07884e109d61ddc46c83af1aba37ca0fec46d1b3e0af41f18a6b146e255c05d84e10da61ddc46c86a50ada0eba01bc1fd043a2af42ba84b1006e32fc546831905e60d2c527815b199a1dec3bf8a650e722dbc5ae897a806f12c41f0803706aa03ec13c82d914810d562eb85690b4235046a185830b0a11fc16183b885b300dc16c84b114910d4e4be89bf120a100c4e742798962108c1f0835106aa0d4c45788fb11ee20a44818905056e01540ad82791212175c2b485a11a82314423f85850773181c352831d8da60f3a13cc52307b216fc27b83f11b4e11342298d3a806f0af425880370a7e036407d831c806f0d1c06c82bd096203ec44380370606297c44480df04f10c76443889d006e0bcc3c2427984f60bcc6208c79177d08c62368b21116e386a0fecabd1bda087455e857503fa32fc1188a8d06320d2c13c8a611d5e193c14483950efe1e043a9879504b21ebc47d4259851215a42eb80550ba209646be42798c9e0c641a584c107c60c7413c890913c60a2458e877b143e2c245d180df14d6255213cc64f06321c6c13c431d898229ea13cc3e30c9e242c4c181cd08061d541dc8f72846307f410e84c1157a29ec118425983f206640e1867684632af435f82b5144e16ac11885b304f108c655e8a270d7e16ac65f83190aea0bcc11887911a8a1cc2118c2f306320d2c13d8cb70a261dfc26a898283fb087455e857504b207f418d8e45145208c42fc831d01d908c626085d70ad208c4224c0d911110c7669184031492112475741fd898229ec0fe84c1144d08c615b81bb0b0a120c24589530d4907f632781fd1192231c457865106a21bbc40b8a0d163a0a0c07641fd9d5e0adc327828903fa08c44c088e9121201542e881bb163a036c066877f0fc61d4c10f856d15e108c6691823111a20d1c19380db019a1fd4603881f0da21b4c63541fd8512193c31081fd1302266c4b089090ba20d4458e877b0efe1e0450f87530f2a2d4c3408455184d07f6310828907c6348c2dc865114d223ec33d851d0fd228dc512831d03f9193e1c682e9013d096610e8abd098229ec15e86bf144e0c0c2d5825904f1144e1448231072a26043bf84d580aa1a3a1dcc51d146d09e626a88c884b315dc1dc82bd04b2144c13c83291145135646388ad0506135210ecabd1bda0872196c3291135087610e8abd0aea0cb465f834b063200144bc89b1104e22fa196c32d000a25e44d888bf00aa056c327482785e6209a327c2f3060623844b38dd88a7f227c19480cb187e2a8c7c8432d868e0d440028979136222fc480805514be056c179830301be238418d827b177d087655e8575043a32fc1a583191bda14fc59b8005065a22fa10ecded043a14fc3274993800a22fa336c005120226dc336831b14222382336c2891b2a1ebc4da464f966e193c45f864f065a0c6c18188e08c9f026c1dc432d8dd226dc118866d136908761a38351043a0014480421d9bda087445f809b065a232210ec0fb057a15dc374821d14f60ee404d889b065219b412c851304f10ee61dc88a4843b12dc7178b370dd21c7c002889b14be0ca4060821c8a7f0bcc32788be884714fc4c9881502b6108a575ca65143e2f345844ae584f62e22567c0cd01b6201255ecabd13ee2b1606c88a8957b1ab475b89f69463236473d4977851230d45bc8a6285b3036454741e9946225dc3d381e905b12a3e179888b112a227c389c0551461))))) (q (q (q (q (ReplayFast.packedGroup 6 0x394428c4579868e071c29cce9906561bfc3718539166915d629a8663001e022604485188aa3275419586ff0dfa3b8c29a86631c2514fe22e8aef1392271448f832b1dc61b84427862908bf13fc70a445d8d861b3c494412b826e379a079cb37171902b625b80ac80e3075c2a1400d94be03c435d86bd0976127c380826b0b3e0784079866f001a062400c845f0d0a018c61f80dd025601c20b1c45d0a1a14fc38085630cd2058a2a1c60f0a7f14cc627407180e202d2289c2b505ba297c37f86fd0d761af46b6814b0b3e134c29d85f5083e19ba23fc2b516ae11fa27bca5f0dfe127c35e44eb85e6343226ac4ed150d12d603b849781ae347a23fc0d71a6a2ff465142a98d9e3b3408d86fd061611e45e581950d49091e15b8bfd08fe091c186830b05ba02f40c782a9083a00bc61f424785f60ca412388ab0056229a24ac2f705d2193c486447f8d9e1b4436988cf10ba24444558e7701962d5c06b841081db03b40978d67154e33d406b888888ab20d45a38c9487db18cc37040578da2015a1eec8d306362bda1e4c14f16b90ee6159822e859b1b1477842b38d56000a117cf4d10e907a635389ba830b06246384003800a0ee4001415385120a0c465822f11d9011e364832b0dc9000e00289b9013627ac02388a706820fb40014047800a0ee4023414386520adc15982c8808f00144dc8f47000b00dc00284c5152e011a002c005008e050c055caa71d55028e15a80a2808f11540238185006e054c6df84bb0aea264c1798005059a26c44808add0bc60d441448a630ef6287c53280aa808f00dc0a984bb03d2264c0a1857501f630fc02386bf00f21c2c01785ab079203740028add136626d46a582890ca23e4c47043c9802a362a0a9c57503d2264c17981850286185c0a98005135e24041a88d2b0f4e32fc144827b0d9214fc53688e08733236424683c91c0d0d561ef8dd083d300dc147803707aa07a21a9c69f0ae228c20f4c57506aa0d4c3278005135e22fc480835101d20e640f486168733001448088bf0aea193c01b8bad0a7e0a2469189b51aae1ebc3368cbc86a7050c2ba815381f630fc15a8c710312054a12cc2b518e2023c1348c4f14bd050e01b814309762a5c12c42cd800a0d4a12cc399065632fc2ba8341006e050c25d83150d7e17d42f1888705e61cc20a1c0371b76050c23f803707ba0e640c283150aea0cac19f8341197e23cc44f8259110e238c48184b51582270a0a1c47f006e0f742628399030a0c542ba832b067e1afc0238cbf0bea178c75782cd028609644e7447f87ba0e640c280370aea0e341798d7711860cfc0ad8df5115a291414188c887bb264c0c286170aea0bcc1cc831506560d0465f825911390e6601b8dbb073211fc01b84c516bd0e661cc847f006e01e40c283150aea00144d789b104b20cb465f4399873200dc2ba82f30d7a232426283dc88ff27dc22ac3d5006d0f762ba80fb05e615441ee4399806e0e641fec5ef0d750e6601b839907ab131435e439981362642166cf6f19d22b2a13cc6ad115106166b98037830a00c401b8003137109ce02a84f684b30d2c139421d9196044e15a8112806f061401b80311372026c1fe418580620ee20a1c9bf1386333440582408063061401880370dd22e741ea80311bda00c450c814283fb0cac0f3c4870dc5050e0c28eaf006e00c40c28b9d08aa15d41c681e7197e050c4bd897d16de056c40b8a0d03fa08bc46d831705060e620fec60d1a5623ea0a1cb9d03fa050c1c6860d1d2a34ac5244143871a18344df89050e321dec44f8495028507f61f086e9045e07f42f2891a83fb392c23f85c3062e187c1418f45059a273a0f3c1e51df2036478180cd03cd06160188037000a226c0bfc34101ae032c55387ec82a7001475540578c160c42018c4970062054c01b8057096229ec2ba82f308aa03ec37480d9174e07f465f821d1c120f8c2eb856915a206144b98ccd0ef61dfc3c0817f0ea61e5447d8259121508762588279043907f623681fd1f1a38242b483e280af054c59b85750062054c5d382f308aa1ba402b8005136e26c414485d108a225dc0ad88bd07ae194438f89b487772a8c12b4353936a26dc691890082a7125c0188a8506a60eec22a80370aea135465f85b300aa0bcc00289b31362172c0ad84eb09ee23840a98a6d09cb1394362883b0a2e226a27bc3170b4113ae18a833f089a238226ac6c906561b8431486e3000a211c7b043bb8aea11541a983bb01b21c6c44a43bb9dd2015c29f805505e6026c14489b3107e25444d88a6302b611445bd878116fe36d445e83bb0af21e542938521162219521a9cba70061015e4bc809b130500c622a80370aea00c402b8cbf06a6125e0028453951a22fa218c69b0d8a1b1c3e54353966e0d4c2188a2906a61c6c218c4d50b650d4e59b82f30ee22e741f086e90a7e1c7c39f8f6f1369015e07d86e9071a015c00288bf0d920f8419582b7086236142758fb11dbd015e36480fb0dd20e3419582b70862015c1a9897b0b66260c4be84eb05121e9c47d43538862015c17983e101f61ba41c684d509d63ec41a98f3109ee271420189e280af0bcc6c287710dc63b8c37084ff0c5a20ea018c455006e15d402b8031197d09ce60e8b6e8063144c51485130cee00c438988c51176208445a88c11186056c2918b6f1c16) (ReplayFast.packedGroup 6 0x244415a81190d49054e159800d0d5e27d4078848f13f621741a3847b01f60d04372851702a614144958e770692244415a8c3f0146032c01780a908390b961a086e084cf1aa44f0415393ea049c74c40f1801a0acc4e5815305961abc4fa89fb068e0ad413382f305be233c078847f1155099e159800d0d5e27d44fd847b068e099c08e892b002e054c15a89cb069e27cc35e86bb14be126c16e86a50b360644172857d0e8d005e18a8317002d0d3e159800d04ce275c1a386af13ea27ec0ad8153056a272c172834f119e2da41bc434f925e27bc319863b13c223c42e48bb685cb0acc00686af13ea27ec5b486e084cf003411bc2b30d5e27d40f788aa82a70acc0068911069224ac35789f513f60d1c23d8237023b0adc74c832b0a26047477181530dc108de159800d12220d2449586af13ea0e244554153980a39da006c2b301f61abc00682f3043227ec24a82f7068e0ad429f88a709ee054a10cc41900562332105c9210692241208cc0cb08f1027674c81191d9a02720cdc9171d650226279834f08ae153a038c2190dc21414719400d8112003415b82b508a900360068071068e0acc4fd83150a8503062dc85c513ca3e644ee408980e202241a480c105720aec15a8d3481830d1c060412583d606a401d86e50002049459e40c1856627ec29f409d8a4a3ac2044ccbf05660d1c03889fb056e14fa038c00d0d5e066c357809d00e2123c357800d062a0d1c23d80c1011224a4454800f856e0c2c1e8830d1d9a003c23c81190d4a14ec0ca8ea08183123c357834701f61504060890f04160b92038c6ab001a1abc038819b88ba02265eb8349121d01c635789f113920d1c04486af11521abc1a384f7121e1bf40068315069224a415b830b04ce18443258aef07220e3c11b88cd0aa227b43378c5d0e16261a006c00d033601c22bac6bb0a931af42fd84d28a871bf43718bff0a733b8c29c86e08a7f0d0437e8c751dc61b8428285398c0e044a292c341056e3a641858ecd135a18441338f8d032a089444981128a270cac7f1445f8c22099c337445591160d24446434f90a625a42798e3d0a4a152a0cdc34f01f60d1c247819a87b70d0463a86e10c0e38f21a7c2b313f60d1c37f86fd07b632fc1a4834e87b70adc74c832b061613b4771861102271084089434f869e222a1e1c33f15390d3e1a08c750dc2181c728434d802a064435284e908f107be1a0881880e31aac03841639d0e2332054c191002a2aca038c6af001a123c1a389f103de0d3436786cd0d96334c0b189ed00e222a41a38a5f01be0ad435780a880e31abc1a3848f02c627b415a82dd0386297c06f847b01f6275435e86bb099616ac4c388a9078a1434477828300e2233402a81f90eae1cf46b8810480e3297c15a807082c703ec52f885908f61aec35e85f51152058c269434d8d5e22a435789f1068e0ad452f80df01f6082c4f682e501530f1447780a917c10b9615a82dd14be275437f86fd0d7635b4299859f0a86325a105c6af068e11ec07d8a190d76233428985f50e52261a0f7c6af121e0306357834912520adc22e848f068e11ec45483290552003e06b8d10801b003c1a48347001a030448180fb03370acc4fd815394be152437f40c1801a003c1a383490d560302092c53508e60494278411381ea257a060c2b313f603040cd84f7114e0acc4fd84f715de274c0a98d0b0efe1ce408988cb188a26140ad877d1412323427b82b50ce60b940f7841f0a6a1c0c2398b011ac507be23d8eb30682082c71a81ef0dca15ac27986a508ea3e1c5b18e3083370acc4fd8aef120a056c77686ff1d22147429a854b0fa228345f088d1067e3b94370860718d5030615989fb018213dc4f586ff0a6a38cc64086e081830acc4fd890b1dda1bfc331853518d631bc772400d801e1abc4e480c10d5e0d2448786af013a1b2c36682b50d5e0d1c23d80fb05ba066c00640c18d5603020cdcb5703e10306357800f0692243c4e4834709ee27c2054c19b0efd02264e48aef13a9003e65f86af068e03ec007808913923a640608a5e81130adc357845d068e02a435783471c720adc1858a5f187e03c4017818b1009003e15b86af08ba0d1c00789c906560c2c7768ee50dc618445f58e14801f003c15b86af08ba0d1c04480a9865615d2044c0890d5e117471c86af13aa243c1a7834d134e215c15b834701f60c2c1868a55013a0f0c13188cd188a0a2422a89871a161c44586877b0f16279c51283db0b7202a2044c6af08ba0d1c04482b713920cac77186e10dc60c2c305845e81131abc1a3845d15dd003e1a386af0a7e1174007808913da271429c89248aeb0c2c37f86fd1dc61b8c29a86110c1d0226357845d068e16cc2ba84f7011115d622e89290dfe1bf429a8663146631847714089857a1abc22e834708f615d40e3400f868e1abc29f845d08f615e44f6890b138a249419582b706163bb47728da90dc618440078535011115e61a386af0a7e117423d85b30af232fc2d885518dfa198c332864b0dfe14d415b85511432056c306832b1dca1b8c307c019001d18366df898713ce23345ae81cd0b7e296c39a4579868e1abc2bc85b28aeb0cac37f86fd0dc63b8c2ba45b388ba272448f832b056e213c77186e117d618a470a45798d5e11742bc8cbe8b63243c19586ff0dfa213c77185350cc6)) (q (ReplayFast.packedGroup 6 0x2960c580a5001e11ec07d8237048a06ac35d87650a9106ae6dd82b313f6003c23d80fb1ace0c5437086e31dca28646f686bd0c8e134c30381aa848b0acc4fd800f062a1b84772847b048a25cc53686311b721d945ef85350401091615989fb001e0c5437086e31dca11ec5538db91bda0adc5d3874719ce146211bc00f062a02943588244814b079400783150149062e007831508f603ec0c58bd7187e32fc571802f0176046c06e418b8d5e27c411b89ed001e0c54006890f11520954466828904b627240748ba30ed6287c39e877b0cba261c0c58a6313a9096e4f688cd0512243c006837913aa056c6348d6904b50c1e1448d68846f1ac43578236828b03a40ad8144846f27c4016cb3713bd003e159800f005a0bcc467834f0566003c731402d8d5600b2079c4b511e100b600782b3046e275c07989ef060e233c622898913e6217407d86af13ea27ec016838311560dde15a8341019630fc051818906ed0e0e03c8b8c805b0acc00786af13ea08dc4eb80f313de0c1c4678c451312056c00683970ef6287c488802d174627a44e58b4117190c1e159800f046e275c0ad800d072e1df440389f3060e27d41a7c8ab061f0d0470b43078566003c4eb84fb0db2187435d4237801e08da079c2b3001e27cc00782b301e50bf604a89a11cd5087615a8a5f05c20e0462640ad8a6202b469f859d17c5083e29884b7015a34fc5778be307c609b463983f50dc21594195820e83df12ac1fb83e282ab05542988d1515de123c1bf8b1509fe11cc27883070dc5055631c8596801f003c24a82f705e60acc07d86af043227ec10e802b0d7a221c15a81ef18ea14fc1a085170a0a0e0c37081130a72182437d86a5093214ea073c0110012004c5078420801f039c0aa82b3001a227c6208a17114e0e3407d817d001e27ec36b847b05fa1aec45283970f021e0c3ca87cd069e0cac654830f110e000462284f3112a152c2f1851d04010c3e44f8575091e0c3a1a7c8a5113e1b8c77184f30a322ddc27088950bc60802187cfd31bda2a9445042fd94321aec4438b3703be228444a80550b4232a44a441558d560552156ce130c52274213accc3046618a44ed4155801e039c13a8154838b07143cf41eb807607aa13ac2b506820acc4fd8c750dc23b8c2a184f30a0a0e0c08985390c5218c430486fb0d4a147429d84990d7a274c4f588ed02b629cc5f0415581ce0552107c13f07090556007820f0d620acc4fd8c750a0a13cc1a08ee30dc200341228275139a3bc40ad860702a909d615989fb18ea14141a08ee30dc22f6c661862d1ca2044c709801910861a5407a8b4900ba056c1418c4517661e9403c8e14848b37b45538a52841f0acc4fd8c7509e600344e983db02b605561cb87830f9a36cc2a540e78566003c4fd800d03de1aac45380e7114a071c0b182830d7a1aec26585ab112a055444380550e6d058e15981ef08f605540b18c7a838f32a44448ee50889058e44380fb16c20d3c3488895015a17e20aacded18f5039e15981ef166e31ea071c5370dfd003e00680fb038e1abc454800f056a046c1e2892911de055413d816313aa056c1c9877f0e72041c02a898703be27b4071870b11ae07c2071c00d04f6056c1c9877f0ea61ce40838055130e013c3bd876f056a25b442b82b313ce16e435889df00f2272410780df01ce038c17081c305fa1cac10a821304221f9a107c15b04f60516006814483bf17d435d416384f6003435e86bb099616ac4c380550d1e1dfc5a841558d5e22a400782b5038e0f1447780fb119a28644f6815513aa2f843c087951d3a261c55289df015e07540f841558d5e003c0e380fb174e058a007c6af1152071c006890f02aa27540ad838f001e27b46348397130e1dec50f802d13ce178c5d18529139100b60068b3e801f0e3c35781c7115205544ea890f001a003c0168dbf139203a43a68ba2805b24a40f289d502b611ec1c680fb005a256c2ee866507f6134c77e849d061e1c0434c86cb140a168c5a68cd304d210bc0ef82ad03120cf412287fb04a100b64c38055121e25b44d38857001a11ec4f381cd0b7e288c59f8763170223bc3b4876b01ca0384137828704ea00b438a873d0e46277c56c8fa9033a001a007c1c7071e1abc454815513aa056c48788590566003423d8ae90652083c6df89c9001e0df41c88aad04de2ec21c8c9c901d2056c00689e717823c52107c2b30d5e2ba40e3838f03ca22a40aa89d502b6003423d80fb130e083c4ad830f09a5083e02a88a9121e279c0e685bf072209ec10743919af20e4a1c7c6af038e22a40aa89d502b6243c00688cd072e1dec50f8c37174627246ef80fb17de02ba0aac90f001a05544668379139203a45d1876b0e7a19740c5898686f32334487847b01f634fc29880ad0b560f5c1a789df1aa6279c385859d130e3bf437d8055077a1a6c36587a119a6037c2868379029e30320c5cb61186d05565d386591b7227244c3809113cd046e15a8eb90d9e0dec194830b023630fc0c5815487131b3c1bd84f684b309640f0430f92b617743328d97061d0de64b183ee869f2d8434883e284af0dec16e40ed845603b20a9c2b5035e0b2208ec2b51d710466553825681e3032c36a400d801a0acc455815301e2123c35789f513f611ec1a383410f5631d4771811d0a0a24ac73b83490c12) (ReplayFast.packedGroup 6 0x13662b89b5009a1af40878310809b0c3c155829b15260594099808b0546238413788bf060e26f4174897906de0e8c480898d029224740268e3f00c101360e681a30b9620fc4a8898b099e12f44d889af054e148c1ec8ba105b60b640c387df0fba03ac32d87590f2e07d4770804c860f1af45ad86bb097a0c1c18882ab05361a143568a9313760dd4776430782ca05cc5498373060d0c461d3830f866e28e2183ce6d0cd237c217ec5dd0cca18d2174c5f515a9034606889b6854f148c7dc876a810f021c06a82a681a3034445242a7937637b46ab408795c203544db82a70bee1b0473a8337010d0b6664e86f4810f0e841d38f0504da021a07cc0bb01f1042608480bb1ac1096e354887a84b31aa445042558842006434a80f5075e0ecc24642478c4a08e4214857a848b0a2c0fc423f86b62baa11dc665039d08de3188fe684631aac4a142198b7e18120a3c9a105fa1bfc0a3830c841f083c49e8b371281083e3588e4e84131b4418e41fd8d9e0c2c22f86fc816f056c05b41eb880626ba0f3cafd0771075e2808f0a83ab0ad412c8c70838f000c4de800d1109071637386e30d8e2cf20d5cb990dc5066e209841f0c8d06562588776830328940c0418b86922cfa0bfc5bd02b9058e59481ad037e0ec20aac13d01ed050e3658dc082770ad416e4137826e04ea013c4411da2197a007c027015e003c0a181458d860cfc0f386bc82871b0c00680e791360d0c4498c5b0dc102be0578a8d01cd047607489c8815f009c073800f001a03ec0578a85174a28ec2aa40af801e02bc08e412581d2227208ec00d147622a2057c02701ce003c006811d197e02bc5ce8a3b188232f44458349072e1dec50f8766815f03ec057411d9ace003a073c00d137622fc073802681e73a7c48040e7801a37b45be40ad879e161a013c00d0845003e0078027110d022615a801514fa06442408d98804f009c073808901f62e9405686c301db0ad408e8f0c804f009c54280e7801e003444d4089801e022444340c18d860cac15b8d850dc6150c280837f0a7614e437d40b788a22fcc6db40a59bea12c44ad8230811302240568027001e003407d889b1112222c052828302b602bc44e80b70d8607f435e40b7997e25cc5d940af89621ae472a8e08815b003c0138089015a003444d88a911120c6c310828317c21e043ca8a99112a114455286810cfa22842d585b70c9637a45e888a2815b0034052c89b173a227a044c027001e28644524027914e003e00680a5001e0034013400f81b200344dd8089001e355c006838d143217c415a81b503ae081c0ea8af88113003404480a58d8631d428a817f117d0226044800d1d89022600780a5001a022406c88e08113003404480d913750226006808902b60c6c1cb877b143e036407d88bf0d5a2e8c4d989af05a6377c16c4089869232fc0448026814b00340078027001a029465f83dd015a24045ce8904815b003407d80ad13aa26c4472834914322a644e882830d5a0e544e6877b015e287c5f740ad801a02b45ce89ba815b1aec2f88b9d1aad029600680898652032c51a80d91eb9009e06c88be804317b4104400f9e3a0036159800f062a008400682f3119e2a9c00bc497115500361598021001e0034495831913ea27ec00b400d80420acc45586ab0566008442e800f062a003407d89f3004e27ec18787ab119e275c04489ef18d22624052838306ed0296159802113ae056c46789ef051200341cd877b143e31a44c4800f062a03ec4888307174627a44e585e307be12ec1aa883d0d3e29546a18ed5186502267128c751cde1b82013c0210566003c4fa831b01e5008600782b301f6009c17482f305ee12540448cbf06320c5c010821881130dec0768246804f1aac01340718ae6161a013c02701120acc0c589fb001e0c5437086190dc63b94052800d197e25cc18b8a6d153a18c40e38887114a22845ef8c4105121714270839b088e1bea013c0890566062c4fd800f062a01c43718ee508f60e3407d82b70a860df41bd8027015a02dc28c841f09c6139c7c68311032a0894536889f01120294443888b114a22741448144816f0adc37086e31dca2eb45b084ff0ee902b638580ad1b7e14642708200804f003c18a82b3031627ec03882b70a86022437086e31dca029423d838d01f6009c05b851909a6138427186b90df63e342be86830b3217f205bc00f062a062c15989fb00e20adc2a1837b02c5009e1bd837d056e1b843718ee5091e02b40be8519083e13842738ce70622039c0ca89a1044a29b411f823b08ce009a056c155015a083a044c18b056627ec00783150dc6141477586e10c3213cc77280a5001a11ec0448cbf062e22c4777815b013a19cc63482890b5a0e6c3c087830f2a1f342a5851d0df6192c29c86070cf6080415c82bb10861a542e28f990fb502766638c230c5223aa044c18b056627ec00783150dc614143708ee5056e044c093805680e3229c05288cb12d2268c42982b3031627ec0078315001a11ec40c807113a627ac0ad828918d20e6c4c2877b0efe1e0c50f87390ea61f347d4844f024a271c5d1890d013a32fc18b88ed0182066c27981eb1c7a02242a5819909be180428f81f3016e071204ec2b506f60272092c2b30316003c18a86d713f6029423d80fb028632fc18b812511d9050e23d81431d65))) (q (q (ReplayFast.packedGroup 6 0x2652046c0090129022e1e884550b090116004838d0086200c37484b30822106c20e8045077101e603c87e081070cac03440799006003406c87ec8083010440140458a82130c41682548083010c3f7401380261ada01fc27f0cf5008629584a6802700242d583af08360ed435386a9100a1f6c2c285811986173c0ae40118cd20dcc380400980f200840098011001200fc10b880906aa0d9c2fd87a50be21f6c1588343059602340458083008a010410687e51c120a92020c3670042004c008800900f2079401f880307061fbc2fd87a505621f3c18680410fca0df440289270fc10c36009800900220de403c42b180f20084222836684930d246b440418042011402084b114d501e61868013002200241248009002600443e183770fca00841b480790f4a01541c785bf0686073407d8b370036020c046808b152600343f782ed05621eec157827f03f21d5c39e87e1066a0f241d342b1802600240088083011a022c5498b9b0d3a03745ed82b086ef004c004801106ee1e9401083fd06d3004c004801106d10dde24780fb042e00841f384d30d79085e010808d0116020c009800900220ddc25b84c10996133c3f28a930f4a200c1bd87c3070a085a010c02110a90d561aa885085b3162c616423b8b160b62077c58b01dd04c62c58130826708ec09945a99c0204ca043c0870265050e0a1813283ab162c0ea41fd8b1607f20b1c16302650bf617e81328b4f162c63941ef8b1607ba10ec58b043916962c585f886a70d4c09945a3964604ca2d0ce430265167e5c981328b3b1f1c099459b9f6204ca2ccc58b1e9d165e56481328af33e7c09945758e3e04ca2b9cb410265044608881328ae33c4c099456f91ae04ca2b4ca590265016602c813288c7118c099456593fe04ca2a8cbf50265153e2c58bd48a972c94099454998ae04ca2a2cecf026514fe47f81328a6f15140994535913204ca281c503026514a666481328a4b25ac09942018b16080228fcbc50265144e68d81328a1b162c6b544f7986604ca278ce210265139e56d813289c72b0409944df95a604ca26acdb902650fee1fd8132898f322409944bb98a204ca25ac70b0265002e2c5800a893b2afc0994483944e04ca0eec1dd0265076e0ed813287bf0f7c099447f8cce04ca239c59f026511ae335813288cf1984099445f8ae204ca0ecc1d9026511762c585fc88ab175c099444f8bc204ca223c5db026511162f281328853179c09944238bc604ca210c5d9026510662ef81328827162c41941e18b160782200c58b0cdd0ffe2d4813287ef169c09943f58b4604ca1f2c5a502650f8e332813287bb166c09943db8ade04ca1e8c56902650f162c583e48767162c1f143958baa04ca1c9c5dd02650e462c585fe871f29d4099436986d21fb21bec34308060df4411438587ce008442a8343059601140f284031ec621321c1c0130012004401080030f9e21541a182cb0c9e003a1bec02110aa37b4356884a86f7008442a8b9d0026002400883798fda008442a8ded06d1010e006804286ef008435e885486d31ac4425436780421aec42a43558042286442a434f856e0c844364309868229e2124c7e1002632e2112c055101905fe0dd856b1d7501762e0867e80872be43f0403f802600440048fce8043010c010805d0d6e020c046808b0d562a4c35388590d52212c022803f002216ac11283cd07fe100425f817f10a22c6423585cf02ba374a0bfc5ab0c662b4c2c4817f0265089635388590d52212c41c8bdd0b9a16ec4288ac910990176009801100121a9c02e885880431a9c42c801300120044010805d86821f82010c013002200243538859008600843e7884f0106023404586ab15261a9c42c80130012004428a87e08087020c046808b0d562a4c1a182f101aa206a010c7f714ca020c046808b0d562a4c35388590d52212c0108831066e010c426805d0dde192c1a7405d86860234045808300260024008834706b62f3c02e86c91d320c24124830b1666245c112404394ca289450f8083011a022c3558a930d4e2164354884b06860024008804310462cfc0e685bd068e0d6c2c98bcf00ba1944364830910a218cc6f240438686010c0048d9b1c46017473e885080431fdc5328a1f0d52212c1a18043007e00441a886ef0c960d3c0998b3f004a208c0ae802110a10d3e022804317f10d0e41580090fb23ae2194c00d07710c3606c8013001200443f04309811a004c1988a4d06163b346028e53084108a600c8228858b21fc46489c516aa242a161c6cf0dfa1bfc1618bcb06160c2416284d48587005416184d50619019e66a806706ae00f461a432394e22dda02dc4c700b50a861d383a30542263218ec6c9064a1b8a14dc323062205b454d898d05350c461d183a705562632187c5eb160d061e0da85888267228c0c38132854f188460c4187854e061a183cb5d16d630f202bc2b71e060da459a805706cd0b6635e86bb09a217f20c3c2d9030d0b6e15b8b8485b3299c35889b485370a6c1d0418793b2228c0c380cb161501c6237848300e103be15a801501de315416f42a7866a228a0c3c2c905723472099c133019e21f2099c93f001a03644da40eb8056003a038c69f08e201c41d940d18d4e251201cc03d039a00e2043c56916b101861d383a102e62632026c08701a203540268b371365) (ReplayFast.packedGroup 6 0x1744ba84e7133e174409c861903a610a449941d38d8e0cdc30786e4806f021c45d8003006d021e02e8975036a165c043899f0c3204e426a89a2827310fc220843b0b9a3542019c40900f601fc202840700fa21241e880331176111c0da8585010e10cc31685f88067102403d807f080a101c03e8849006600de09c893280670174204807b00fe1014203807d10920da41f08975006e174c214899f09be139c01981ad008a0acc15d84750ae104e602e8975087e110421d83370bbe2a8c4cf85d1071e268c6a881d30c3209fc46e86ab173606ec4c582bb02721de21b4c6e900ba25d420c89330bbe267c04988bb0ba20cdc1e88aa306d20eac48c43698dd2024c45d85df133e0da415a8b9b11ba09fc0e9436991761ba421f88fd0b362a044d1881105de3292049c5df066e0f445c28447104a024c15d81b706d213da20cc05d12ea00dc20c899f0b9a10a60e98289050622ec2ce88dc8833137c1ca85a305670f3c2fd405d8bfa24cc2ec844108760acc2d58419085210844cf88bb132e0bd402e8ca50fd50ace30882b3131617642fe893301b2036c06680d5008a21c417b845f02c6182222fc45f087e15141f288fd0386063c3aa84ef12310ace2fe82b3126518462fe89330c22262c006861d90e21024203840500fe01f403d8617819e341a308c409080e101403f807d00f60c2468345d98bfa24cc4d1842315aa1ae443884c50bb117f62fe89a308461aea306c6c70bf2142c7fd45fd866e17f43718ee30c1a17e4307c5010c09183619b85fd0dc2182e31686088bfb1b1436385f90bfa182635489968c0b1aac4c545e78dc63b8c2e1c4ff0bf1132628486e28587035443842a985520b0a01cc43d00710226264808884e70bcc13943e98b860fa2112c5bf04490e6625f839889d70c6c27540eb81f603aa2afc4bf0bcd15062848d4689af150426b417b8a8205ea28cc5410a31134e2a084d282fb15040be453d8a8214f229dc5410a7503b62af80ec8ac7158c07645618ac203b22aec55d01d9159e2b380ec82ef05dc076416782ce03b2296c52d01d913fe27f80ec89fb13f4076455b8ab603b20bac17501d9155e2ab80ec895b12b407644b9897203b2266c4cd01d9119623280ec8ab31564076446188c203b22a9c55301d914ce29980ec8a5f14bc07645318a6203b2283c50701d9142e28580ec82d705ac076450f8a1e03b2284c50901d9133e26780ec896f12dc07644c1898203b20b8c17101d912fe25f80ec80bb0a2402e46018c5a2c1a2ffc43f08821b0c37689aa8bfb18fc26345fb8652262a2fcc01901ea1a543bc45e78d361b14363839887bf0f7c1f245e58bb221c22f1cf8107d5132e26580ec88e711cc16e45dd9b4a16422ecc00d131516de0ad8ca08b2310f42208590853f39fc4db4293853e0a4c04645b3853a0ccc1d040e38d9a038a182c3df1ba10af60f082dc855b17ac55d417388360e840b9825480c30c840304257857a095a10fcce7079d082e173841681db293c4d886af01d9080622f8a3d043d03b62d9893b13aa0c1400180ed10f200344d88309113d03b6076830513a616cc49d85d91bf237b435e838f137e230c268897d040224141058d5484030c144e985b31276000c4ea80ed166e275c515838f04021af46f68df917320ad406980ef10120d3479140ed860a274c4e680ed10f228ac52140ed860a274c2d9893b000627545cc85dd0de6239433989cd13ae03ec00689b1055a0cac2db86bd150a022407645dd939a0c144e985b31276000c4eb89d513a2177447282831f0628ac43c80eb1186068c17983091882178c1958cbf0b6e1af4262897d04e6322c6c045b7860a274c65f85b31276000c515887913aa0c2462089d701d6230c17989050416288c13985b68bc70c144e985b31276000c7c189d513ae2e6442786e1105a14043038a851d7903ae0f280ea8bbb0c142d9893b000627545cc89d704560cfc4278ee50dc23bbc28089b1001a177443c45b38b66227a2f0c337059200bc50d81c11aca06245428a7c8b670c144e989d5066e16cc2f086e70d7603642bf8f828bc3275419b85150a2e14144d88e130d8a1b843168ea48b9317240b280948bbf0e545cf45dd959a3d7a182ca4f0609176e2e986b689cf18cc27345d993aa0cac5518f5e893b12bc24e42ad93aa275c42786e11dc6140415645d78ada35d2071c25501c602321ccc82d073114fe0ec854b08e214fa2eac45f057e1a92198c331149917261b783a106da12ca2e0c62d15850f2e1e585ef0b0116de271897c8b670b2415c8cfe8b632ddc6bf8c348b1701445dd410594be037c0828cdf0e6915961d1825d027a02c4046452b81a6032400d422d83ee08b40fc421f802a087c03b8faa854314442808cc480130024150429b80120a6a188c009062101c60048070828f00240a3451f80122562030c00900c10d4e0048352875700241d544c38012349a259c0091e09129e0048564888b0024786441d80122aa20ffc00903fd106e0048b168823002428f43c980122ad21dac00915550ebe0048a9a870b00245414383801229ba14cc00905310dbe004836e86fb0024523437b80120eba1bcc00907690dde004841a86d3002420e4367801221021aac00908210d0e0048a06861b00244d442b180122692152c00913410956004899c842f00243cd40958012)) (q (ReplayFast.packedGroup 6 0x6a60c481e0832707642b44087810e1aac04d81ad18c905ae1ad81cd05da3122043c193013606b40df81b5008a2e64364891d117e26e43f680c910ea0be40438979084217ac4db8d2500162402043c09b036a011445f81bf035a1fb4064887505f206ec47086c9123a1b14363883b02f206645cc8129136e0e546c18087120205ac544822483270cdc04d81ad02f21b1c36286990b02147c54580f482f31b14363809b0afe18fc07a804510761aac35d8f86807b1eb43d88a650e5a2b9c01e4053866e30fa01ec35d06be11441f583f300a600f20b5c2ef1b9904e6047894e81372e64022869d05920d0444d832918b1011636386c50d3a1a641e780450b0e1b741644045805e01140d6816a808b1b14363802f013615fc5cc80f5003201143f78337033e1b9a094c27f03c5026e094809b0d8a1b1c1e786990aee16042c2863f0dba08cc32086db03322d247db827f01aa1aec62181e31c6904a604d86c50d8e0f3c361869b0d3215dc09485810b0a18fc36e863304661b6c01781ad01ea2d2421883b10f4a14d426283990b7204e2094c6c50d8e0f3c34c81290b0e00bc0bc8193019a1e920c9c1290d321b1436383cf035a161a0bcc6c50d8e0f3c34c8587005e06b4363869b0d8a0e642f785eb08421a641e785870b5604e40b5c0cd06a904e65cc809b0d8e1b1436480f514662d24662851b006a0ea432880d50376310c42182f904fe004c3fb87fd14ca1e54647835d06be19ec33f85211f3904a604d8b990d8e1b1434d85770c3218fc11986410db603d400c86951692210c21887a504fe10841cc84af190e1f92068c79d01ea006434a804481371b1436383cf0d3206d42c386dd170d021e0058d64810b17241b740778d5e23ba01dc0cf00fe026c09c80cb01ae1fbc0d480cf08f600ec0b580cb01ae1fbc0d4833d025201dc339820f1286034459e808704a101de04282371cb100ee72c807700761b5c000416b984a211472c414389d221ca042c12904a6021412840878ce6083c4a18077067a086c1108229010e071406840878a2e0342042c0850162021a09cc09b019e01fc06580d70fde0cf455341238bda34f204dc0cf00fe032c06b847b001a0ee4401888503521abc44186c30076371c18f40878436023203fc863001a235202ec82f111500ce01989a700ba1abc4c5407d85f2176a03dc46d02860f4410f405d81b2225a01bc2f916b900ce0c980330d7a268a019c05d1266048c09c8087133e00cc284809b0bf626ac2988d148067048c02e8933027201ec29889ab0bf601744998123027201ec2968087133e064c019846d0eee00dc1db807f12ea16ec03e407f8732157c31486de80fb10f421d85e30d6d01ee0918087133e064c02e8139006615842ae80b308c20ecc254813d00f6036406a817880f7048c0c9856100ba24cc2048407080a01fc03e807b13160034438816b1a0d064e02e8933024604e425c84ad0bc9026e091850b0b85021e0198123027219cc04389ab0d8614c437f86fb04da169c56185090c09021e02e89330812101c202807f00fa01ec04d808680bb00cc09181d3133e064c09c836913460acc21f805d191d0da625b86bc83a7048c19b81d30d8a1832161c50b0dcd074e09183371d8e179a0c9c123066e04e44d58b99165614c42f386070df5061e3418efc8247048c0c38933104a064a0c3c123030e04e44d18003135603ac6fc8870830f1024203840500fe01f403d818705ee185c4384187830e1ffc3e685b70c39061e0c3803302721024203840500fe01f403d86b70d561aa42dd898b10921bac4ba418780661024203840500fe01f403d84f319e61aac3e4898b0ff2144428086b70d5217e42d585bb109215ac3008974824722ec091818705ea00cc16186b70fee28942c841879266061c4cf8123066e22ec161805d0bfe0fb43044187926622ec161843f087601740c385ff0fe210ac3e684a480bb00cc02e8812824722ec1618139087a268c0e9899f024624cc6fc828f10e225d461a878f0f2629943f58187806610fc220843b191e19e44d586191655048e16189a303a6267c220843b051219fc091818683a7268c09c8b37150a074a161c139006616f42df85b9134625d46df899e830f04e421e843b051e37e44ba8cfb10e104e64c78033027216443ee87a3087e10f424841398b5604e435d89a2827300cc2048407080a01fc03e807b0d56262c09c85ab0b7a16ec2da85af117625d44cf8849079a18cc0c34139858624cc4c7813905ee1872161c98f006610fc21e85dd056700cc2da899f00661024203840500fe01f403d85ab0b5e2e7c42441d3932e1ac44c541399e1e10fc21e87d680bb1d2c2c84033881201ec03f807d080a101c01983411a0d00ce019805d1345021e4c580d91a0d00ce01989ab0812101c202807f00fa01ec427808713161ac41c78848810f1024203840500fe01f403d85151a0d017601989ab0d86181477186e10dc6140430585f8806f0bdc1614033806601744ba843f087a10ec01b89a3000624cc19b84d50d7a1aec2a488bb0b56267c04386b1131628ac43880551a620fc4137814f074d021e21f843d0876130425b898b131e0ef43db40378d5200ce2048407080a01fc03e807b10920f4401986c7006e06fc0d68d2106ed00de204807b00fe1014203807d109200dc04388bb0066) (ReplayFast.packedGroup 6 0x181c6d94099865a000c4de86cf056e26e44db803111c20a0c09088bf1e9a21d4179889b0236240404c831b1376213c1af85430a0a056c1a3837f0a720e6c1f48d5b0df625e425a853a813300c44db889b0236240417986cf056e23841418099068e0aa40fe84b506c6342c1f4897881330bcc1418951041617140d1861f0ef61df43bf8a1f0eba1d4c11c8b5303f602641284121800626f44dc80eb1f8e21d2079c03113761b2440780570855039e1d083a302ce1072022c9bd006226ec5cc804516563b8c05fc647083e146205dc47f07c60e1a053c16702ee0df412a83a0812f14c4251403181ce025c0188937014e22fc17380f2814f000c4de89b91e9a00aa018c0310666029c45f81af0b660a740a183a6814f039c4dc833310d63d6c43a8031142207941768901056a1aec1c28ddb03721fb405f80bb14be0b844cc830d06da06a41ee80a70242093c30a8a2c812f039c04b89bd000624dc1998398812f025c49b83330706051c0ff889a828f0a540a3422f86e230041be83a082a70ccc0a983c8812f00c407381bb13763a7c4808265136e025c057822e812f039c4dc80971aad099601880e7137206ec4dd8b371aad06ee19f8a7681cf039c0f4414384a6092c053813f04c9039e19f80310dc213943734031806226ec322863101ce20ea018c0310d4e26e2018cd570c6e26dc0188901012e37b445f40318d66190c317883b0c6e06ec15a86bb1bb617bc22a857d126e00c40a189bd0d9a1bfc37d83810801025e1178a11123a1acc0dd895105da0ca449b8319012e0d2420b877b143e094459f82d3174600741e88455038626bc1ef8524865306ec1998328873321ac72f87ed03720ca651a889a864f0bb4080810701d201544d7828f12f10a9620086fa81cf1b1c07342879eb621d2124c16702ee02320a3c3af1135025e0dd8003137a26e404b8249123a0c9c15b82a5050e1b3c0a381fd06510a1e3668afb09da1bfa124c003137a26e407588bf050e013c0ab82f3062226ec0dd8319073a1dfc1b28901069209245d985130906022c4d789b7076e12d425b8b7b12f10d9635d85ab0d1d0ca62a884bb0c8620ea188cb9907850b8e4db86e10dc63b8c3148328857f26ec19b8fc6810f0cdc04383ec83d7073402a82250432304c0d0827104fa07120c3c0c901a62a8c3f6413d899612dc0f540b385c60afc0f040619a2e018435d85f512f217dc45f80b30a9219cc09e83a1074e0d1c09f804d10ea0a6c4808bf70806061c4d7819906d228d40bd429b86da0d0c61f86bd075e05dc01781a92002134a0c3c1cd05da35bc112413d80c2247435d85e9136617dc45f85ab0a9202cc4de867304de0a8c04a88e1034604f41d1836f068e2404026816b10e904f6137830d02ca04f443a8a5f02d62402030c6bb0bea25e42fb88bf0bd215241908b2f05360c440cc802f00c20a8c04a8a1b02ca0372030c14f064201841b2887512020bb45ae8b6b044902ce35d85e90ce6061c05984b3009a0d1c1d286851dda2642059c5f5073e21d405984d30d7902ce1c985f7117e17d44bc85e9136602cc470839900aa068c2d583a912020bb456c8cc10e9d0ea61c985f70bd226cc1cc854f0d790e663618a38830f17a44d9866906e63bb451c40b38bea25e42fb88bf07260ccc1518173074e38a41d0887512020dac12a8373080602cc05389af17ce28b40c38398873f0e7c35d41eb83d625e21cfc3a913761b0c1cf86830c7218a437d852f10750ea62f48b7c873f1b0c3708ac30a1613fc41d86631a2a1bf42a9839f0d250e6631e862b10750996132808c86c714c437f436198c61b821afc5410dc50d761958bbc81a313fc28580d0865313fc41d42c388de13f44fc42b38a0e13f473b41f5800a280a0bcc17901b226f20bcc9ef001a251c4fd833708561b8477186291fad057e002862d0d4a11dc0894121856a1a9204dc1211f56023c73840458d8610aa005c4cf0d79001604d81b5010e1acc5cc800502f2026c02286c30d8e1b1434d81bf035a06ec0af800b11662d2435e838f166e0ecc159400b813606b40af81bb010e1acc5cc800502f2066402286c30d3a1a64161820f1ea624c433983630ba221a402a800b08aa15d42c083d707c20edc1f787990eb230f40fa8d2d0386140c35f400b810e1acc5cc8005013606b40af82c312623d4c434820f0ba206ec1b181bf0fde1b2465f819902d6002c47a42c3813606b40af81bb037e021c0bc804517321b0c36386c50d360cdc1c78b370d7a1b9c1d982b301ea331442187a504fe0b0c28c84cf01b90b0e328850f025a36c41d18da30fd10ace19b83550586032405d84d3095614f40a68139028305041d2423185da34920afc08702f2026c36386c50d3217bc0af858101ea147a0afc08702f21a641e5408782be021c0228231126d057e36286c71732021c068809b03320114364869900060acc17a815f0b7a06ec194891d11c209ec18b8cb715961dfc4db8753164e07ec4bc805507710ace0da8329117d057e36286c71732021c068809b03762e6400182f502f2131c02286c9065224744bc88e117d2285465b40338066057a036c03300d9072e01981ca84a300cc613423780660d82119c0330e0d08a60198786844300cc387421f80661c2210dc0330e450206019808083c700cc39041d380661c420e2c0331751)))) (q (q (q (ReplayFast.packedGroup 6 0x24e049817e8303148c6948d930fee1aac35b85ab15ce205c40a876d0f460b4c24881c307ae163c0c041938c26220a0c0c18107a20f920c0c6a902ff21ec0bbc0d51365059e0fc822d0521054606680db06a90396435855481c30bdc59640498b4a221a011c16711e1007e48880e90046262402a85cf12e209dc145801f038a2e2c0fb819d13c205dc01cc6a713e9007e4c4801f04cd008e4c480550b9e216c0e68403044e1fdc40087ff144a1c5c3ac8797044a08640a382770206039401c822100461e3414086750b2500e64b88277038a060c00b401f81d2272c2e7804901c2039411388010ffe1d643cb801f039200e41f78b43076e1cbc1df827f137a23c423684ad02fe0acc246401f8b9e007c13f88f10d4e1aac4fa8151137905ee07480e519b6074a0bbc9cb01de233c2b9898900aa07e413f831111e105a6551849682cf1acc0b3875f038d059e68281578192034c43587ce82a30014320833f0dca38ac245817e828f013c12240218d460aec010413d973204f431482e4828703bc467413d98fa141479c41118be62aea02cc1d90a96064c223853f00b21d6c238826105320a4c2948206821f0d245e1410b8d421112077cb9716e2221400680ef128d03ce5fb817a81df22ac19a8e16817b0ad40ec875b094d02de22781d909e102ae28486de80db14c425b84a2803b00c400e806d113607a4002854118e901b601881e9015600740028c631dc601b2055c01d082a107c05589bb000a18b436f86e106821462055c6a7006101b641d889b0a0a31d2018c0ab126e01b4480801d1372000c6f688bf05ce26f40518031053e26dc1c786bd0d7607342dc85ef12f202f45518f5b10ea04f402a821917021d4c48e87eb0d9e02da05ec1cd05ce0c547a68875027a08645098d0a81630b9c1a4818b14422d42055c0ab050e028c4db801d13720e3c05888bf0b7201b448081cd0062238413f80ab05da03bc48e8b31033206fc0f987ed0e9e02f41a78181137903be0368901016222fc17680a3136e00744dc838f0b72073401888e104fe03bc4bc8403043226bc3a7875306d2287c3f58dcd05a626f41a3845104fe36c4153864b1dda26ea077c9b907fa0072058c9b91bda0072055c01d1a2e2a8a036c06d015324dc00e889b066a2a8c57c406d9372007435d85ef12f200c447080a3136e37b445f827f0d7a11542d5838d000626f4054887505e601541b2877f00da22fc13f887505e601545a587df056a30fc18a8be1096e26bc63883d903861652054c01d0d76115435e8ded056a028c01880d301de37e43f68aa3019e042c5718a5f1abe0d141c0800501520d3420f82a48147028c4dc8b370039028e00e86a7137618cc002836080db06fc0d68e6080cf001478c401d803a33444dc40458a161b7a00ecf4d0062238400e8061126e1acc0018a19117e26cc339887505e601144bc805518be1d5c39e86ad13762e6445f88751296318c171404583be00764d98031136e33444dc806d126e355c4dd8337015622fc079891d01620d1c00e82c9143600bc0e08189031a1af435d804510ea0374051842312f2019c48084c30ade04441a184a1093605b41ff85710ce20e9a033c03111c209fc0d182ed187a1d3c3ab8a1f0e7a1e5c5d189af00ce0da2051c0ab006201b449b8d5713760cdc66889b9003a0b2450d802f008a037443a80b10d7607040c4834711c226dc45f827f1366117414780a312020bb46ad404599a226e4055823b19a226e403689371bf2355c4dd801d019e0cdc1648031015600bc0e0818d031202c41a389b3136e22fc2e288e104fe187c2d486bd07c2133c1ff8ed7008900760588347015622fc03689371aae26ec19b8cd1137226dc4d980310d421a7415d82b505721af43708ee312021fb4323801d0c0e043c43a823b1dce38341ff410f8d76171401888e104fe068c4a882ed1672108c4bc8c3d0e9e1d5c50f8797174626bc12882d306d2162c0e183d707fd02c6079891d136626dc05588bf0b8a00c4470827f00da24dc6ab89bb066e33444dc861f07420e8c09c814f0162085c1578eed04ba26f408786a10d3a0ad435e842b0dc23b8c48084f30ab6191c1ad841f1c0614641ff853702d20f5c4bc85b110e9043e6ab89bb19a226e40368937066e0e8401880ab02720e8c10b8eed137a02c4157825d029e03cc48e89b3136e22fc2e288e104fe068c1648a1b005e07040c686bd0276043c480887501ba05ac193817107fe14dc39d83d712f21cb461a40f380da24dc6ab89bb066e00c415b880f0d9203cc7718c050c8d046e49a8b04815701b449b8d5713760cdc0554099866a07fa036c991023621d46688003137a26e407588bf136626dc2e2803111c2068c04c891d062e0a0c30f883f12a2045409089791afa1d443ae87d3046a08e4123857b04220f040a1827302ae05440364143936600c447089b719a226e404c891d000626f408d887501d622fc4a8883f022a04841a383491dda240415a86bb08ba11ca090c4cb0d79045617985c503460c5c141861f02b6342c226877b0efa1e041f4804f00921dbc3ae87d30f2a08d4123857b09ea084c10a82110e0a0f1c32587891dda08cc0f18347022a0bfa08dc9b319a226e400189bd136e00c447086bd099e2a544bc8aa508a21fc43e68d5713762e64631884f0dc23b8c27986470a8e) (ReplayFast.packedGroup 6 0x19406283371dc610ac03686bd0d76015c01e846908aa03dc2868ef4807b031419b86e1085621d401e8fdd0c5a0c7a01ec0f310de019435e86bb00ae0cdc0368875007a1ccc05f40f38d7617bc234403d80ca2194442886706b601b443f86bb0b56031419b86e10c320a54228811b09aa0e3c430887b077a00f423e4057818a0cdc370842b00da29b47fe86890bea1a0c0cb83a1074e134c09f80571dfa03ca0cbc42b1dc6146205fcb2f017e203c18e81b90c8a08f41b38518818b217c1c680a9000a0c7a032c2111102019435d845510f6217c06c8ec280cb01940628869032e310c31c8d8310bd065e03280c510d2217c19d8fda818b01947f78211110201b40f3888517321aec35e80c50bea0224542821d093e1bec34181968113134c04481d480cb0a4c43d8065052d060612b81cf030209ac0c781e0852f06a411682988527084444086bd0d763fbc2bb845d098a3b0a0c2c2c9030a0752108c85f01b2057e3558874818b1b0c1a0829280db01940368b99042101b6036888103ce21a419b829f04b501b6036823910e901b6036886f09962d7c18f406d88f60a8c43481e7173222141f3831f053e37b4195886110ce0e3c1d980c510ca0d246aa8877096e14c41b1806d0952052434640c5871e0a7c1a082a310d2079c5cc88850d761af415a821d096e057c36f84ff052e38b4062847882bf0ad42be863f02be312c0ea42a3854621ec19b829e854730ac35e429f835208b414b41978cc617a40cb8ac305333f7442f429789fe142c77a429589e624b2108c21110bd0a4e4278ec71fb90a4656680768517277c2f888cc839719445128a650dda16e4328845108ae148c29381ca850f2a8c295413d827a22aa140c061136d09e60e380030ebd09de4f78003041d09ce4f080031279099e0748c1e84cb003427c4223801a21ea0cec84f1dda067426441a38346172c13f84510445098e0028a9c836306c403b425d85e6056c12e4261920e25fc1a48b7a801f003c430425d85120c8a020c0d5019a01020c9c1750749052e36187e902962f945e9414b88a21f143f48547052e3a1207bc415083e08b42e0833b0a31030e6a688de811f0dc40c986f7011e14ec20f84011ada2ac416e80c301ed023e1b8808f029602ce0598d0284a328944fe41778e0205dc37e414186ea0504380424f854601da123cef303a21dea122c33702ea0e8a018c8a104b200c413c423b954e1552018c8a1104a155435880308473130435e423586561322119c5210dd9069e0d3807e81530364054422d8d8a3752111c61f182e30f2110c6c9000a248a10ac6fb0dfa0dd429d4213897e0b0a0e8ca2503a1084628786e2829b1bec37e814d0a75082e26486e70d361b147d9848c83530014371407780ee1aac0d442078aca0e820fec0110492158a0f9c6f70a66025434941ed895a1dda0c3c2b50d4a111415a8015032229f203fc56d022101de0d48077030e07b446a800301f601fc4708309111107b644481f311ce03640f641f39112001419d86e10dc614140f94053800a0cdc7c7805283f70ad42f041f38c5a1dca0f6c6b111c107a60f2848f07ce100c24184c10af1072660783b50d7506a622488e0833b1bec0a68092817f0c744078435017d064e1b886ff0e021a74365840104d60b720c3cf3710c506061898ae282ff0dc455b870102ef1b3429d416384920e92098c52f09fe158a063cca91151026e0018b70812f1664455409389c214ea043c4ad08da025a034c26d0b4d016e795805b10be03a41788a510fee287c584888d008e0cac36486e30d56150202dc0d51ea9011e023805b06b60d4429186a70d5632fc7ac894513760adc1908b85119a0bbc7b2888301d2024c24983d10f7a1ed451f876d0fee204416b86b700fa35240e185ab0b9e261c32583f7160e27b40b18637023e189a023c05b06b632fc1a383510d56021c35480c702620c943648523056e0c2c04d80d500d20cc4023817703ae088c3ea417785e203a424987b50fee294204dc9b3030e366c43a88bf05e203a42e7849317b21ada034c05b06b632fc1a383510d561aa4098832500d20c9415b8c051d321b245f5843501ea20ec00c8ef115ae0cbc04d41318d9224dc0d482b700d21b846028bae818f1b2424782cb018e250449e8af3126e0f441ca830f008e06a415b83e1175e0c2c23383f70b2e098a063c2b7064a01a44078beb04e9001e0f682910342304c0034087810e0bc407480938a46124c3de87b5147e1db43fb881105ae1adc2c68d48810f016c1ad8351010e0bbc0e685bd0d6e1fdc7d786ab197e05fc04980c70d5205da063c32501aa061a043c6ab010d024e192887510fe203c034862903ad021e02d835106b6123c1a380870aee367436481a9056e3a6418581310d4a031c0c989ac810f3674043886108862312043c1a9056e1b247818aa7036a11144d9405b8a46123c359818105d60bbc1788093078a1aac35386a90d6a2b9c40a8813185e1e8c3a58493059e164c328805b010e07240ce8936810f22cc46480871189072606a886910f621bc43f85f3173d016e3538f5913762334441805b130d06a619583371225024e0c082eb05de0bc4049419d857e21d20c9c0d501b6200c434882510c1024e29186a70d521aac57388150f4612441eb81930dd2024c0bfca9f10d1024e0498f2d10c1)) (q (ReplayFast.packedGroup 6 0x217a057c0af0d963c2407a869500f102be352811308da181c0a6408b8d9a28f2015c6990d6611140c880d9145601041c686bd150a0a442628c71015e00ac04540af90be01ec057409f813e003e03d800e814f243c0748882813f0e34045ca1d013d01ee44a85a510bd010602080d501b6033403c8a850add010603d804119ee022c242848280833adc356804080f7002402086d70d66042415c80d91116035442f815b092a02bc0538cbf021a2274052846d096206544528305076e01ec3568260814f0ae409780a6821b0c640874109821203543ea410981b6033402140418082042418a8ac508f606ec0f3884f03263d82020ccbf025e0e3406d82b7014e0102084c6b301aa051444180eb01aa243c466888305da0794359800300121af425884c507c20fec084810d19522e643718ee30dc2140427981930b5a09740eb410d921e220c4e4815b021d04264f68ca917321b8c3708193054103c6006801c81d327242018986814f1b3c10040098d7a133c11c8009003a00ec053885e81cf088c49e40a7801a223a004c0091a02029c0e7400980121af2068c6b10039002626084cf09960024680821706d203440748a0a81a303c444e400981f200244a380d11c8d002607c80090d6609cc7a986bb0d7a17bc25b84c1126203a449c400982420da408480e7021a2704462897f001608e400486bc821b039c0848369004e0e3c67b81c103ee07743508cbf03e608e435e80f7099e0434074886f11f608c445c410d90ee2304118890281d3007407c81e10212002403580e79a02046c0738179074e092408682690409002668082171d2612dc0f280e900aa002415b8cbf03360172004cd010382015400e8117001232fc61c819b85da099a08bc1c1003a05c463d40e99a02085c074410981f203bc4a388cf131208e435e83691a0226f426789cb042e221408480e9856a074c0ea80e918e1042648881e9171903e635982390d7a133c0e340d1995220dc06886c503261b8204fc09f10c9008e001802280d310cc21a848c803f11ec7bf89eb13da04244f789fb081a21fc0068941066e007c07c8068803f003400f894080d3213c77286e10a32066c2708bff071e01a437d410988f63dfc4f586e904ee229407cc11718cd01de07c81090942126c24f8d38804f009c03b420b8456082a0cdc22b0335029e0538076843b08bc03b41bb837601da0a9c15300ed086e188807681cb039403b415782ae01da0dec1bd00ed04e611581388247048c03b4201840201da0fdc22b03f501c60388076842f21ac03b4009801201da108c22b143505160a2807683ef0c0c03b41f3945e01da0f3c69700ed078e40f8076823f08ac08f41dd9bb601da0e9c38500ed073e1c1807683832e6c03b41b995a201da0d7c37d00ed06861158bca80df01bc03b4197848601da0c9c63100ed062e115864882f708ac323407580ea01da0bcc29d00ed05d611581c082cf093403b407380e601da0b2c64300ed05661258076828f094c03b413f84560d1209bc63d00ed04763208076823706bc03b4119867a01da08bc335077503de74489ec803f007c45240e983ba092205fc1cd00aa08940f582191826068478a827d04e21c3409b81d2814309b4200409d88560cdc286819681032294067887f01b226dc0068941066a046200fc33b009e027400f404f8d8e3b2a01cc26300ed009e0028338803f0cec6c186e10d8a1b1c66240078b7a0bbc35b82ef0fee287c59f8347000e007c01380f71ec9009e0e78006803f0bbc3fb8a1f0372001e0e687f705de287c76e8007007204740e682ef0fee287c76e8007110a0b5c07488ab0b7a289459f8359059633bc1ab87ff0f9a20043ac8179028e087c3e08027023603f40fc801f07ce05ea013c1cd028e11440bd4007800e057c57e80078b7a07343fb8a25014204741778a1f167e0d641a382cb19de0b5c76e835703161ffc3e688010eb21dbc17d80bf0c963c04380851d004e056407e8081043607e40fb8761000e19cc7768164804f07341ac87590a9a109c027813f0102078c10d80270ec21ea43a0840b0c06116408b805502ce0c02050c3ad0b29013e02780a105a1059605f81cd0b7a0bbc0a7815901fa020410d81f903ee1d840b28965000d059633a854709e6245406c8f2a827f07340a38dcb02f5047617787f7143e2cfc1a381cd05ae3b740c582fb017e192c0f286a7027e04741a3886902ca251407486c306c624e208ec1750e0214c40928193023a220a0c9c1710a1e249c000417593ea22ac5cc8d1902e22b5c000413f8d4e073417787f7143e2cfc1a38edd031605d409f824513e904fe17787f7143e062c59f86a7027e05d60b2888f128a143c3618c74827f0bbc3fb8a1f167e0d1c05f864b039a1a9c380853105ae037c28e88010eb21ed42de8175027e272446f8987032613341378dc2827f0bbc3fb8a1f027e2cfa0f0c03b111d0496092885e839f0bbc3fb8a1f03163d4a0dcc1cd1dba2dc20b2c34915d904fe1a382448237136c2a6403f8c32190401f40f78d860cdc1d183a10966059410b8e26818b1aac00e40bf8b7a0bbc35b82510fed015e1248e6d002215640f9403f807e01da01ec337018a3b8c05f8057007a0cdc1168ef4817f031405f842a81e719441778f9714ae089a05fc50510bd015e062842a807b096c44086bd090e) (ReplayFast.packedGroup 6 0xc45580eb10be03546f68f7680531ac444d40179bda00c200ac4ad03da159c1db8efe8023029c466400f80221ab4339800f041e2cdc00888a101b20052008c6bd002219cc007820f09820a043588b370ce6003c107802913bd0046339800f041e004400b8b370053228419d804f04ea1b846c182cc802f00b4008c017002200a4339800f041e018450c802b0a223392015c02b0d8a338a015cad7110d00a600b83d28023005c1e98a190ce6003c1078017066e11ec2bb801119ca05bc19b80090d3a1b1436386db05922d24108802f1b06037200bc673001e083c00b802b001e11ec0548df51129005e0f285770ce6003c107801107ce00242a48017005200ec06c81fb00f500ee339800f0056083a014c8a90d7a036426940178ce6003c00b820e801f003c3598003028600a400786b3000600444428041007613ac0044041801e03e201dc00f0d66000c09e89f48053003c359838d166e09cc0018011038e37d44c488850efe1d4c01488cf05e6015462f80088053003c359800301dd004659b8010802b1abc140401194320ba406a80110a9237e4005800f002a27844bf88c5138216fc0e6852307b2237c70887b8802b00ac00786b30ce6083c1398003027a19cc107800f0d66000c35689f4802328ac00e8673001e010410786b1120e021419b8e80801f003c59b84dd0d62003c515801c801f00a4007803b002a004450c85490012036415a8a85027e061201dc00f143204cc1c48180801f036405281df0ce6004410786b315fa03ac24a800f0a9100563398011041e00ec032800d003a00ec50c81df002a152454280890d7900ee374803b014a077c3398011041e1acc50c85490612027a01dc6730022083c051800d1ffd00e6441800d137500a60088b3700521ac40514015802a2cdc11c8d56802b00e400586730022083c00a88828073002c3398011041e01b400ac00d04720072008c1df141600443668e6d01c60aac01c86fb1dfa14bc03580148073004436686bb0d0601da008c6bd0a9228640088039099e0da402b841b03920cd4024403980721b0c01d8063150a0132031c063002b1af42a48a1907ce005426980d90091018e01c86c3007628ac026c6af00c100ee59b89df00762864466854907ce013400a80a6809b2cdc4ef8017950a00aa008c0390d861aec344809900222a1478d806080231af401c86bb0d121a1c3418009166e1b0c365818b085a022c0a080990a76004400b84b300e5005e35d86830d12050435e868700122cdc36186cb031610b4045817704aa0d1c21b801714320f9c33980b50d620a0402680db00c5022e0fe86f90aae0e9201cc6bb0a921af450c808b0d061a2455b809900720854267804880732cdc35d808b0d121a0c55b803900b9022e59b8b2b00ee2adc37e837504aa02543498465042a2a1401c808a80ef2cac73686bb0a921af459b8a190d0a01ac03b8a850072153c045ce5700c101de04c8549143201cc0b183710093012442f40738a9228641f3801500f6221a035cb37002e00ee515802a807337e400b82cb014a00ae3588060802f005c72483a0802f005c50c88c4802f095401c81e5002e0f8c1c98463005610bc77e8ef10d960f6c20886bc802f0dc4483834710f60bb459f876b0e7a1da438a895d0dd2005c0ef86bb12fe16ac02a81eb020500e6724817280570bf423183e0802b077c1b883e100460bf43348015005605540e4402b86e202ca00ac01505820af2011c371158e05fa004c03b1a02085c0048cb91e5e00ec68082171d26002601180090076340410b808b0d75008e01180d08013008c00e86b10076340410b8aaf001203ec011803b0d7a134c35d8017003a340410b8cf7166e070401c838f03ba1a8c15d81f101ee194403b84fb03de147454884511415005e01d8d01042e005c035803b0d76340410b802b08aa2aba015c0230076007468082170d7601cc03581cf043a022c0a7809d043600aa04ec97f118a241c22e805505da093c08383a10e6a026e1a3845a811717bc557406b81160024011801d0076340410b809b00e601aa04dc4f309f606ac0f8408b8076340410b80230012005c0e7808b03fe05840d7408b803a03ec35e84d3002e1aec21185f5005601e65cc809c80e700ec0a980ee80d700ec1478d01042e03fc0358023003a00245b287b30e2e00ec14786bd01f6340402a8aa100e60bb403c8af500b901e601d8d01004627bc488836f0a92093c14d83a080e700ec680821716ba053c0e780168077008c00e803b111e008c00e800d0076217c359800300f201cc45440799952055c06480d30046002465482911dca213c1bb851880e7008c357801c80d323d4480800d10c90106359809a80571abc0f8402981ce26ca011c02908f6008c6808a3501c9008e726802b0d66008a015c02b05720aec06a80db00f100ae07a80690d6628ac015808b00821a9436580af023202b406d80cd00f21af45428f09098a121c244807301d21acc04f40738d760b1c08c8c71174a063c22e8073032e1a2c21c40738012059c03982b1110e0414179885e820b225442f889d00aa0f640ad8104815b33dc05640af9456036c066821700f101a6515802b011600240578069042e0542034c0090056022c51580af026e0594020811900d203d624086bc80d31acc5158069098a1aec22e80e981d6))) (q (q (ReplayFast.packedGroup 6 0x1de03c80770119025601783a68123003401c406f9c9e01bc612407f8046028403f406f9cb2001462c81a91dc608b4024879c801701bc005407580ea002a047c1270015022e096800a811305b400540878676002a042c51700150206374838a80471bec011407f8dfe008a03dc6fd004501e61ba802280ef0dcc011407386d6008a038c371004501ae367802280c706a4105406181020b12028c4ff00a1016e19082da80b32204007887e80af0ad409d820705bd0146363842a809f0e34005804f019e039a027c0d91365013658989de8097058400540498a0a002a021c0db1d4500e6014801c806f00e44a240338a1e002a00bc029117e00cc01b8043002e00ec0ae40178086005c004404380660b2415d87c30083035c005403b8196002a01bcaa3192100ce229802f1166003456f4031930e08344e4402f866a002a016c3410015008e5cb86ab004500ae0b8800a80472dcc07d802304f2251a014c0d90015008e005833502d2278406c8e8e802b033c005c00b114e005412c4017805e05d200ac015071a008c4548c59004622a400b889b0052067c0d44029804622a4002862d1402005600588a704b2002c4538029002a04747954015805200540fb888c802b00c400588a7111e00b44458029002a001c44381b1002e226c06d810900e20ae42b6802a8063002c453888f005a222c1758a510fee00a400b889b115600cc02d889d19ee04242368587057200ec244823f111900b6014888f002e226c00588a7002a00b44558033037a33dc01880d502120ad42c3858300e2294442f83b7079a122c24485ab0fee20043ff889514ca1c5c3cb803b111a09041a588a502461bc428e888700aa252c01b83f3029e112c076403b84121a92019c88f002e00cc44d402d8052223c00b889b005a00ce2b68108805b005c44d81bd19ee042415a80710057078c78486a4805300b4445800b114e223c0188a5110021c5c3fb8029002a005c44d889101aa0424015885f030606b4443815b0d4e01fc0838101115222542eb85bb0096014445281d1038900b600588a7111e00c452888010e2e00a400b889b01aa042442f815b0202037c0158ab9110d00ae00588a70052005c44d80d510be223c08481ad0ada05f40188a510ffa1e544008717141a005413d84eb14c6252c454812b112a0f341568587005a2292014c02b111e005400b800b114e00142a08ccb114a16d41418029115619440188a510fee1ff45328795048219ec1ae888c8063005c44d800b01c2229a014c00b114e005400280170a82332c45285b5111e226c0558dff06be18b45ef8235062a11bc109888d112a0ecc043889d0062222c1758349048e024401440318766021c00280d5030d00b600588a70b6a224440e86190c5a18fc33d868117be1944329864d0896136445587bf0261005600b889b0016229c00a803101c9005600a8887111e00b4446896f00760d1c1a4888b056a00cc16e403b84f6002c45382f519d62942019c88f002e226c0ed8108805b002c4538017113600b406a80cd10be036c0218aa304b100b6005802d114d005600b889b0016229c11d8015005b0cac7954015911e005c44d823b005a00cc452844f111a04fc36b801511160ad42cf81d90b4202dc05e81490176103c1fa83f706a612841fc40158b2e228400b889b0016229c175834914a21fdc50f82d501be00542e3889501aa0494236849c802b005c44d86d7089e002c45382eb069229443fb8a1f05a6070c278840f04760c5406a800b114e0bac1a48a510fee287c16a80df0ffe1e5c4008a0d002e226c42f812508da127444a8397029e03f40ad80148067002c45380318d4e031a016c00b114e0964447800b114e005c44d823b062a06d401188a9018e3c0c0028283111a016444582eb14962854528402b804622a2014c00b114e0bac5288801141a1fdc50f881d0692292c16a8b1f051a04d40194023801602e200bcf43001700b444d8c7b005622a435e86bb001e229401188ab00161acc001888f0052194400b88870b72224440e85ef004e225404b827f1b6212f43f487f310be287c38b87590062014c445403180aa0bb45e380be805b003c011800b00522a141ea80968017002c01588a90d66008c4558003111e0da40148017110e003c35d86bd09961174029807a804700a401588a9002e221c00786bb0d7a008c11c84cb099e12dc44d845d10be01ec0068053111d008e01588a90d7a1ba4014800f0046225426884c510be226c006803080471af400788a5002e221c01485b90d660f9c228802d11363cf4542885f113a008c03d8055111e377414482f30e4900b6007802b115200a4374847b005a00c603c888e805b003c45283e7005622a43618017110e00a42dc8289029600343da8a2510be37e444e8f35018500a61c788a100522a1411c847b071e228401588a9002e221c00788a5112220740048a2b10be00b44558b99018232fc08a888f18b22cac772819d08d605ea016ca2b10be002411c84e3112a0e3c450802b1152005c443800f114a1acc00181a3111e0bb40fd805c80571ab4450838f0d661af4015885f0d5e3cf2015c00f114a005c443800904fe188401585b90d5a228435d85ef112a2f4c3f5879308a201546ee889d150a39ca015c2391ce5008e42f8017110e003c2d2808f0045005e00b888f0d66) (ReplayFast.packedGroup 5 0x29c7e74019815a107c02f4013800a021c37186e100920262003c0a30066028c0168013018a02b40518337016a001477180230856009c0388dad1db62d2400c8007005628ca009c02902be02b405180b3066e00a47bf85b50ca201ac0558097014e00ec02082f904fe00d400987f70ffa072c7df406b814602cc0148f7f00f21aac05688bf01e62402015c2b7064201ac039830b034200aa038c0b700e201fc05740a3814601de03b86ba815700bc0558c3e80f300bc03c40c39cfa02b2047c0a703e101e603c807f01260254350808e810300ec040804106f102b605680c2811700bc0458c3e8113001402880a5140101160028089008900ce00280328197029c7e440c78f4a04a440140ab807602aa061c0a3009e00a44dc80c3005b00b4002842b016a3bea061c2651285028e014804f1ecd022e0458c64812700bc04a80a70576028c1bd405b800a022404981128003016c000407580ea0a2a01fc03f000103060dc8000817f047400040bd99ee0002013c027000102ee0e0800081730a1c000405380a6000205bc1a7000102d61168000800b001400040b383ea0002057c1110001019e0338000815b0e3c00040ab82ba0002054cc030001029e5518000814b38d400040a3836e0002050cded0001027e6bd8000813b366c00040999986000204bcd37000102565c28000812718b4000408f8b0a0002046c1bf0001022e0d68000811318fc00040858b120002040c56d000101fe0da800080f317cc00040778bde000203ac5770001010e02188ae8007000c03740599a020162021c82500862402038c699021501b64c38825019a036c3d240018052000400e4063845208da02fc4e100fd00063588000801f27c400789ec80af00bc1d083a7011201da027c6ab007100de00e86af006d002e0a38159001601d4209805e809b002427c4017802e232a025c06d110500ce019842a800300040148748805701ac03d402380e2015a000c029009a025c000804f127a0cdc00789db00120b2400a803b155e02540c4818d118a09fc0158049010a023c0458ef107460e9c3628ed50272097c37086190c0e008c6d5804a8047008c35e86a50932024a025c3470102380c35e8c7105c2126c2ea402b801e276c004804f127a0cdc164803b012a231413f8029002a21ec0cc86d70dc6020c0d582210d76326c0a7804b01120234015890706da015a015c5ab001e276c0b582ed08460c1c4bf4001809e24f419b86d7001200540318079005600cc37180830d3a1aec00082030591025e15c8aae80c7003c28484c100c502560d981a50fb501665538ace801b003c3398059001a250a03cc02b0129)) (q (ReplayFast.packedGroup 4 0x7e460a8db0804302b4003898710de001419b80a9016a3b8c11880a70e8a32fc08f8377011a2cc2000c00b006a005c00080a1011227c2000c0ad0016005c0108001197e007c06188130f2a378c30c8023000a2802011c0ad003e00d400580170042378c30c807f13e201d404980848043001c0508984801702b400f8651006a001c2da800b11f621944878005004201f43fe8795007e2802010c035121e1aac021400b815a007c2da803501e6002c02582f10d6e1fdc53280c30042001419b804500a2280405a8b490002027a005c0ad003e03cc3598035008e00e40058021015a16d4328803d05e21adc3fb87fd143e28945328795167610940114021815a03cc2da88cd1106000417886b712521fdc53280c2801702b4359801f01e619cc003802100160e4404080c0801702b405f8d01017a001c0bc800a804302b4680801f006a001c1d988cd00b200c40108094807302b400383b3130e22e44bd809d00da008626b8020803f00d400f8039066e003c3558f488073032c05980b8803f02b401a80070766013c00780b300c227ac1b4801f1c12007201ac6af007100ae01780a700521abc7554025800e261c0028007010e1b8c05a8ee300921d12011c0ad0ca208cc2288de30cfe188c30d828500c60092003c077000e028c19b80c901a6) (q (ReplayFast.packedGroup 3 0x20c00c805a8013013c0268091000f000403740038052007400086ab0005000600a8001000e00ac35d8053005e023a003c00101161a9c00082b50176001c055802f007630fc04780a70332023405980c70035000600a805d006a02b4004804f0016005c0e68001005e003c339802504fe015c0478005007a02d4176821905b21d3c04d807a8013013c004802713e1003e009800e8017013c00080a113e200140598a01085600640524001802a0174005801f006a00040f28021006602b400389f106d20042010c0ad0b7207343288021004600b4004827f1b623ebc3f44023815a16e40e689f111060024176805504fe) (ReplayFast.packedGroup 1 0x540008029006e00040568007009e00a40788003110200740068009000a0194050806910c202c465f82b700ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h44 h58 h64 h74 h90 h92 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1006,Z1868,Z2700⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3957,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1196,(R u74 Z2147 74),(R Z2885 u64 64)⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z4041,(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,(R (R Z1472 u25 25) u61 61),Z2361,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z810,Z4109,Z810,Z810⟩,Z1597,(R Z2588 u122 122),Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3899,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1056,(R u101 (R Z1904 u69 69) 101),Z2768⟩,⟨⟨(R u7 Z342 7),(R Z3974 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1222,Z2205,(R u121 Z2943 121)⟩,⟨⟨(R Z647 u69 69),Z4058,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u90 Z1527 90),Z2385,Z3382⟩,⟨⟨Z876,Z4125,Z876,Z876⟩,(R (R Z1654 u92 92) u128 128),(R Z2641 u123 123),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3922,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1115,(R u37 (R u7 Z1974 7) 37),Z2797⟩,⟨⟨(R u65 Z424 65),Z3991,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1277 121),Z2261,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4075,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u90 Z1545 90),Z2435,Z3443⟩,⟨⟨Z913,Z4141,Z913,Z913⟩,Z1728,Z2658,Z3754⟩⟩,⟨⟨⟨Z190,Z3940,Z190,Z190⟩,(R u71 Z1165 71),Z2054,Z2833⟩,⟨⟨Z496,Z4008,Z496,Z496⟩,(R (R Z1391 u92 92) u123 123),(R u101 Z2304 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z787,Z4093,Z787,Z787⟩,Z1571,(R Z2484 u128 128),Z3550⟩,⟨⟨Z966,Z4157,Z966,Z966⟩,Z1813,Z2680,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1020 u92 92),(R u37 Z1880 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z322 71),(R Z3961 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1200,(R u74 Z2158 74),Z2898⟩,⟨⟨(R u74 Z573 74),Z4045,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1494,Z2367,Z3319⟩,⟨⟨(R u65 Z840 65),Z4113,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1604,(R Z2593 u122 122),Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1075 u69 69),(R u37 Z1912 37),Z2781⟩,⟨⟨(R u71 Z363 71),(R Z3978 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1227,(R Z2221 u123 123),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u74 Z689 74),Z4063,(R u74 Z689 74),(R u74 Z689 74)⟩,(R u90 Z1532 90),Z2404,Z3388⟩,⟨⟨(R u90 Z895 90),Z4129,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1659,(R Z2646 u123 123),Z3689⟩⟩,⟨⟨⟨Z155,Z3927,Z155,Z155⟩,Z1123,(R u101 (R u71 Z2000 71) 101),Z2804⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3995,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),Z2265,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z748 71),Z4079,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1554,(R Z2457 u44 44),Z3469⟩,⟨⟨Z922,Z4145,Z922,Z922⟩,Z1749,Z2662,Z3760⟩⟩,⟨⟨⟨Z263,Z3945,Z263,Z263⟩,(R u71 Z1172 71),Z2059,Z2841⟩,⟨⟨Z503,Z4012,Z503,Z503⟩,Z1400,(R u101 Z2313 101),Z3211⟩,⟨⟨Z796,Z4097,Z796,Z796⟩,Z1582,(R u121 Z2516 121),Z3577⟩,⟨⟨Z976,Z4161,Z976,Z976⟩,Z1831,Z2684,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u101 Z1890 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z331 71),(R Z3966 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1206,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2908⟩,⟨⟨(R Z597 u92 92),Z4049,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1498,Z2372,Z3332⟩,⟨⟨(R u65 Z853 65),Z4117,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1609,(R (R Z2615 u49 49) u59 59),Z3653⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3910,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1091,(R u101 Z1936 101),Z2788⟩,⟨⟨(R u71 Z368 71),Z3983,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1232,Z2252,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z702,Z4067,Z702,Z702⟩,Z1536,Z2414,Z3425⟩,⟨⟨Z903,Z4133,Z903,Z903⟩,(R u101 (R u65 Z1698 65) 101),Z2650,Z3712⟩⟩,⟨⟨⟨Z159,Z3932,Z159,Z159⟩,Z1127,Z2028,Z2811⟩,⟨⟨(R u74 Z479 74),Z4000,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1358,Z2269,(R u121 Z3149 121)⟩,⟨⟨Z764,Z4085,Z764,Z764⟩,Z1560,Z2462,Z3509⟩,⟨⟨Z935,Z4149,Z935,Z935⟩,Z1758,Z2666,Z3764⟩⟩,⟨⟨⟨Z288,Z3949,Z288,Z288⟩,Z1183,(R u121 Z2100 121),Z2856⟩,⟨⟨Z535,Z4016,Z535,Z535⟩,Z1404,Z2325,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z800,Z4101,Z800,Z800⟩,Z1586,(R u121 Z2529 121),Z3591⟩,⟨⟨Z991,Z4165,Z991,Z991⟩,(R Z1843 u44 44),Z2688,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3895,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1046 u5 5),(R u101 Z1896 101),Z2753⟩,⟨⟨(R u7 Z335 7),(R Z3970 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1215,Z2197,(R u121 Z2939 121)⟩,⟨⟨Z628,Z4054,Z628,Z628⟩,Z1504,Z2377,Z3341⟩,⟨⟨Z864,Z4121,Z864,Z864⟩,(R Z1630 u64 64),Z2621,Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1102,Z1957,Z2793⟩,⟨⟨(R u1 Z398 1),Z3987,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 (R u90 Z1270 90) 121),Z2256,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z716 7),Z4071,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1541,Z2427,Z3434⟩,⟨⟨(R u90 Z907 90),Z4137,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1723,Z2654,Z3721⟩⟩,⟨⟨⟨Z183,Z3936,Z183,Z183⟩,(R u7 Z1145 7),Z2034,Z2821⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4004,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R Z1366 u59 59),Z2276,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z776,Z4089,Z776,Z776⟩,Z1565,Z2470,Z3515⟩,⟨⟨Z952,Z4153,Z952,Z952⟩,Z1773,Z2676,Z3787⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3953,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1191,Z2112,(R Z2880 u64 64)⟩,⟨⟨Z543,Z4037,Z543,Z543⟩,Z1414,Z2340,Z3253⟩,⟨⟨Z805,Z4105,Z805,Z805⟩,Z1591,Z2560,Z3613⟩,⟨Z995,Z1853,Z2692,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1009,Z1869,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z319 71),Z3958,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1197,(R u74 Z2152 74),Z2886⟩,⟨⟨(R (R Z570 u10 10) u44 44),Z4042,(R (R Z570 u10 10) u44 44),(R (R Z570 u10 10) u44 44)⟩,(R (R Z1473 u25 25) u61 61),Z2362,(R Z3263 u123 123)⟩,⟨⟨Z811,Z4110,Z811,Z811⟩,Z1598,(R Z2589 u122 122),Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3900,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1067,Z1905,Z2769⟩,⟨⟨(R u7 Z344 7),(R Z3975 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1223,(R Z2217 u123 123),(R u121 Z2944 121)⟩,⟨⟨(R Z651 u69 69),Z4059,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1529,Z2388,Z3384⟩,⟨⟨Z877,Z4126,Z877,Z877⟩,(R (R Z1655 u92 92) u128 128),(R Z2642 u123 123),Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3924,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1116,(R u101 (R u71 Z1988 71) 101),Z2798⟩,⟨⟨(R u65 Z427 65),Z3992,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1279 121),Z2262,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z742 71),Z4076,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1546,Z2439,Z3445⟩,⟨⟨Z917,Z4142,Z917,Z917⟩,Z1729,Z2659,Z3756⟩⟩,⟨⟨⟨Z191,Z3941,Z191,Z191⟩,(R u71 Z1167 71),Z2056,Z2834⟩,⟨⟨Z497,Z4009,Z497,Z497⟩,(R (R Z1392 u92 92) u123 123),(R u101 Z2307 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z788,Z4094,Z788,Z788⟩,Z1572,(R Z2485 u128 128),Z3572⟩,⟨⟨Z969,Z4158,Z969,Z969⟩,Z1814,Z2681,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1021 u92 92),(R u37 Z1885 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z327 71),(R Z3963 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1201,(R u74 Z2161 74),Z2904⟩,⟨⟨(R u74 Z576 74),Z4046,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1495,Z2369,Z3321⟩,⟨⟨(R u65 Z843 65),Z4114,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1605,Z2594,Z3645⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3906,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1076,Z1931,Z2783⟩,⟨⟨(R u71 Z364 71),(R Z3979 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1228,(R Z2222 u123 123),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u74 Z690 74),Z4064,(R u74 Z690 74),(R u74 Z690 74)⟩,(R u90 Z1533 90),Z2408,Z3390⟩,⟨⟨Z897,Z4130,Z897,Z897⟩,(R u37 (R u1 Z1666 1) 37),Z2647,Z3690⟩⟩,⟨⟨⟨Z156,Z3928,Z156,Z156⟩,Z1124,Z2011,Z2806⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3996,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1341,Z2266,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z749 71),Z4080,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1557,(R (R Z2458 u44 44) u64 64),Z3479⟩,⟨⟨Z924,Z4146,Z924,Z924⟩,Z1750,Z2663,Z3761⟩⟩,⟨⟨⟨Z266,Z3946,Z266,Z266⟩,(R u71 Z1174 71),Z2061,Z2843⟩,⟨⟨Z509,Z4013,Z509,Z509⟩,Z1401,(R u101 Z2316 101),Z3231⟩,⟨⟨Z797,Z4098,Z797,Z797⟩,Z1583,(R u121 Z2519 121),Z3578⟩,⟨⟨Z977,Z4162,Z977,Z977⟩,(R Z1839 u44 44),Z2685,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,(R u101 Z1891 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z332 71),(R Z3967 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1209,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z2909 u128 128)⟩,⟨⟨Z599,Z4050,Z599,Z599⟩,Z1499,Z2373,Z3333⟩,⟨⟨(R u65 Z854 65),Z4118,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1627,(R (R Z2616 u49 49) u59 59),Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3912,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1095,(R u101 Z1937 101),Z2790⟩,⟨⟨(R u71 Z369 71),Z3984,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1233,Z2253,Z3052⟩,⟨⟨Z705,Z4068,Z705,Z705⟩,(R u90 Z1537 90),Z2418,Z3427⟩,⟨⟨(R u90 Z904 90),Z4134,(R u90 Z904 90),(R u90 Z904 90)⟩,(R u101 (R u65 Z1703 65) 101),Z2651,Z3715⟩⟩,⟨⟨⟨Z160,Z3933,Z160,Z160⟩,Z1128,Z2029,Z2813⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4001,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R (R Z1363 u25 25) u59 59),Z2271,(R u121 Z3150 121)⟩,⟨⟨Z765,Z4086,Z765,Z765⟩,Z1562,Z2463,Z3510⟩,⟨⟨Z940,Z4150,Z940,Z940⟩,Z1760,Z2667,Z3776⟩⟩,⟨⟨⟨Z289,Z3950,Z289,Z289⟩,Z1184,(R u121 Z2102 121),Z2859⟩,⟨⟨Z538,Z4034,Z538,Z538⟩,Z1411,Z2329,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z801,Z4102,Z801,Z801⟩,Z1588,(R u121 Z2532 121),Z3596⟩,⟨⟨Z992,Z4166,Z992,Z992⟩,(R Z1844 u44 44),Z2689,Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1050,(R u101 Z1898 101),Z2757⟩,⟨⟨(R u7 Z339 7),(R Z3971 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1217,Z2200,(R u121 Z2940 121)⟩,⟨⟨Z631,Z4055,Z631,Z631⟩,Z1515,Z2380,Z3351⟩,⟨⟨Z865,Z4122,Z865,Z865⟩,(R Z1631 u64 64),Z2624,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3919,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1106,(R u37 (R u7 Z1962 7) 37),Z2794⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3988,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u121 (R u90 Z1271 90) 121),Z2257,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4072,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1542,Z2430,Z3436⟩,⟨⟨(R u90 Z908 90),Z4138,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1724,Z2655,Z3722⟩⟩,⟨⟨⟨Z187,Z3937,Z187,Z187⟩,(R u7 Z1148 7),Z2048,Z2824⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4005,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R (R Z1367 u25 25) u59 59),(R u37 Z2278 37),Z3192⟩,⟨⟨Z777,Z4090,Z777,Z777⟩,Z1566,Z2474,Z3524⟩,⟨⟨Z958,Z4154,Z958,Z958⟩,Z1787,Z2677,Z3789⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3954,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1193,Z2117,(R Z2881 u64 64)⟩,⟨⟨Z546,Z4038,Z546,Z546⟩,Z1447,Z2341,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z806,Z4106,Z806,Z806⟩,Z1592,(R Z2564 u49 49),Z3614⟩,⟨Z996,Z1865,Z2693,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1017 u92 92),(R u37 Z1873 37),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 Z320 71),Z3959,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1198,Z2154,Z2892⟩,⟨⟨(R Z571 u44 44),Z4043,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1475,Z2365,Z3317⟩,⟨⟨(R u1 Z823 1),Z4111,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1600,(R Z2591 u122 122),Z3619⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3901,(R Z61 u10 10),(R Z61 u10 10)⟩,(R Z1072 u69 69),(R u37 Z1906 37),Z2772⟩,⟨⟨Z360,(R Z3976 u14 14),Z360,Z360⟩,Z1225,(R Z2219 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u74 Z679 74),Z4061,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1530,Z2389,Z3385⟩,⟨⟨(R u90 Z892 90),Z4127,(R u90 Z892 90),(R u90 Z892 90)⟩,(R (R Z1657 u92 92) u128 128),(R Z2644 u123 123),Z3674⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3925,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1118,(R u101 (R u71 Z1997 71) 101),Z2799⟩,⟨⟨(R u65 Z428 65),Z3993,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1280 121),Z2263,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z745 71),Z4077,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1550,Z2444,Z3446⟩,⟨⟨Z918,Z4143,Z918,Z918⟩,Z1730,Z2660,Z3758⟩⟩,⟨⟨⟨Z247,Z3943,Z247,Z247⟩,(R u71 Z1169 71),Z2057,Z2837⟩,⟨⟨Z499,Z4010,Z499,Z499⟩,(R Z1393 u123 123),(R u101 Z2310 101),(R Z3209 u122 122)⟩,⟨⟨Z790,Z4095,Z790,Z790⟩,Z1580,(R Z2486 u128 128),Z3574⟩,⟨⟨Z970,Z4159,Z970,Z970⟩,Z1817,Z2682,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1022 u92 92),(R u37 (R Z1888 u5 5) 37),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z328 71),(R Z3964 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1202,(R Z2164 u122 122),(R Z2906 u128 128)⟩,⟨⟨(R u74 Z583 74),Z4047,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1496,Z2370,Z3322⟩,⟨⟨(R u65 Z847 65),Z4115,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1606,Z2601,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1087,(R u101 Z1933 101),Z2784⟩,⟨⟨(R u71 Z365 71),Z3980,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1229,Z2250,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u74 Z691 74),Z4065,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1534,Z2409,Z3395⟩,⟨⟨(R u90 Z899 90),Z4131,(R u90 Z899 90),(R u90 Z899 90)⟩,(R u37 (R u1 Z1672 1) 37),Z2648,Z3707⟩⟩,⟨⟨⟨Z157,Z3930,Z157,Z157⟩,Z1125,Z2022,Z2807⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3997,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1346,Z2267,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z751 71),Z4083,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1558,(R (R Z2460 u44 44) u64 64),Z3503⟩,⟨⟨Z926,Z4147,Z926,Z926⟩,Z1752,Z2664,Z3762⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3947,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u71 Z1175 71),(R u121 Z2093 121),Z2850⟩,⟨⟨Z519,Z4014,Z519,Z519⟩,Z1402,(R u101 Z2317 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z798,Z4099,Z798,Z798⟩,Z1584,(R u121 Z2523 121),Z3579⟩,⟨⟨Z982,Z4163,Z982,Z982⟩,(R Z1840 u44 44),Z2686,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u101 Z1892 101),(R u101 Z2746 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3968 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1210,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z2910 u128 128)⟩,⟨⟨Z612,Z4052,Z612,Z612⟩,Z1500,Z2374,Z3335⟩,⟨⟨(R u65 Z856 65),Z4119,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1628 u64 64),(R (R Z2618 u49 49) u59 59),Z3656⟩⟩,⟨⟨⟨Z88,Z3913,Z88,Z88⟩,Z1098,(R u101 Z1939 101),Z2791⟩,⟨⟨Z386,Z3985,Z386,Z386⟩,(R u121 (R u90 Z1265 90) 121),Z2254,(R u58 Z3067 58)⟩,⟨⟨(R u7 Z710 7),Z4069,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u90 Z1538 90),Z2420,Z3432⟩,⟨⟨(R u90 Z905 90),Z4135,(R u90 Z905 90),(R u90 Z905 90)⟩,(R u101 (R u65 Z1704 65) 101),Z2652,Z3716⟩⟩,⟨⟨⟨Z161,Z3934,Z161,Z161⟩,(R u7 Z1135 7),Z2030,Z2815⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4002,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R (R Z1364 u25 25) u59 59),Z2273,Z3155⟩,⟨⟨Z768,Z4087,Z768,Z768⟩,Z1563,Z2466,Z3512⟩,⟨⟨Z945,Z4151,Z945,Z945⟩,Z1761,Z2674,Z3784⟩⟩,⟨⟨⟨Z290,Z3951,Z290,Z290⟩,Z1187,(R u121 Z2106 121),Z2869⟩,⟨⟨Z540,Z4035,Z540,Z540⟩,Z1412,Z2330,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z803,Z4103,Z803,Z803⟩,Z1589,Z2537,Z3598⟩,⟨⟨Z993,Z4167,Z993,Z993⟩,Z1850,Z2690,Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3897 u14 14),Z35,Z35⟩,Z1051,(R u101 Z1899 101),Z2764⟩,⟨⟨(R u7 Z340 7),(R Z3972 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1219,Z2201,(R u121 Z2941 121)⟩,⟨⟨Z635,Z4056,Z635,Z635⟩,(R (R Z1525 u14 14) u26 26),Z2382,Z3353⟩,⟨⟨Z868,Z4123,Z868,Z868⟩,(R Z1632 u64 64),Z2626,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3920,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1109,(R u37 (R u7 Z1971 7) 37),Z2795⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3989,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u121 Z1274 121),Z2259,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4073,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u90 Z1543 90),Z2432,Z3437⟩,⟨⟨Z909,Z4139,Z909,Z909⟩,Z1726,Z2656,Z3724⟩⟩,⟨⟨⟨Z188,Z3938,Z188,Z188⟩,(R u71 Z1161 71),Z2051,Z2829⟩,⟨⟨(R u74 Z488 74),Z4006,(R u74 Z488 74),(R u74 Z488 74)⟩,(R (R Z1389 u92 92) u123 123),(R u37 Z2285 37),Z3193⟩,⟨⟨Z778,Z4091,Z778,Z778⟩,Z1568,(R Z2482 u128 128),Z3528⟩,⟨⟨Z961,Z4155,Z961,Z961⟩,Z1791,Z2678,Z3791⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3955,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1194,(R (R (R Z2139 u10 10) u41 41) u44 44),(R Z2883 u64 64)⟩,⟨⟨Z551,Z4039,Z551,Z551⟩,(R (R Z1469 u25 25) u61 61),Z2356,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z807,Z4107,Z807,Z807⟩,Z1594,Z2568,Z3615⟩,⟨Z1000,Z1866,Z2696,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1018 u92 92),(R u37 Z1879 37),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z321 71),(R Z3960 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1199,(R u74 Z2156 74),Z2897⟩,⟨⟨(R (R Z572 u10 10) u44 44),Z4044,(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,Z1476,Z2366,Z3318⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4112,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1603,(R Z2592 u122 122),Z3620⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3902,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1073 u69 69),(R u37 Z1907 37),Z2780⟩,⟨⟨(R u71 Z362 71),(R Z3977 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1226,(R Z2220 u123 123),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u74 Z685 74),Z4062,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u90 Z1531 90),Z2392,Z3386⟩,⟨⟨Z894,Z4128,Z894,Z894⟩,(R (R Z1658 u92 92) u128 128),(R Z2645 u123 123),Z3675⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,Z1121,(R u101 (R u71 Z1999 71) 101),Z2802⟩,⟨⟨(R u65 Z431 65),Z3994,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u90 (R u74 Z1331 74) 90),Z2264,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z746 71),Z4078,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1553,(R (R Z2456 u44 44) u64 64),Z3449⟩,⟨⟨Z919,Z4144,Z919,Z919⟩,Z1734,Z2661,Z3759⟩⟩,⟨⟨⟨Z259,Z3944,Z259,Z259⟩,(R u71 Z1171 71),Z2058,Z2839⟩,⟨⟨Z500,Z4011,Z500,Z500⟩,Z1399,(R u101 Z2311 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z794,Z4096,Z794,Z794⟩,Z1581,(R Z2487 u128 128),Z3575⟩,⟨⟨Z974,Z4160,Z974,Z974⟩,Z1818,Z2683,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,(R u101 Z1889 101),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z330 71),(R Z3965 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1205,Z2170,(R Z2907 u128 128)⟩,⟨⟨(R u74 Z585 74),Z4048,(R u74 Z585 74),(R u74 Z585 74)⟩,Z1497,Z2371,Z3328⟩,⟨⟨(R u65 Z849 65),Z4116,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1608,Z2604,Z3652⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3909,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1090,(R u101 Z1934 101),Z2786⟩,⟨⟨(R u71 Z366 71),Z3982,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1231,Z2251,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u74 Z696 74),Z4066,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1535,Z2411,Z3424⟩,⟨⟨(R u90 Z901 90),Z4132,(R u90 Z901 90),(R u90 Z901 90)⟩,(R u101 (R u65 Z1692 65) 101),Z2649,Z3708⟩⟩,⟨⟨⟨Z158,Z3931,Z158,Z158⟩,Z1126,Z2025,Z2808⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z3998,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1349,Z2268,(R u121 Z3144 121)⟩,⟨⟨Z758,Z4084,Z758,Z758⟩,Z1559,(R (R Z2461 u44 44) u64 64),Z3508⟩,⟨⟨Z932,Z4148,Z932,Z932⟩,Z1755,Z2665,Z3763⟩⟩,⟨⟨⟨Z287,Z3948,Z287,Z287⟩,Z1182,(R u121 Z2096 121),Z2855⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,Z1403,(R u101 Z2320 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z799,Z4100,Z799,Z799⟩,Z1585,(R u121 Z2525 121),Z3589⟩,⟨⟨Z986,Z4164,Z986,Z986⟩,(R Z1842 u44 44),Z2687,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u101 Z1895 101),Z2748⟩,⟨⟨Z334,(R Z3969 u14 14),Z334,Z334⟩,Z1213,(R (R Z2195 u44 44) u59 59),(R Z2911 u128 128)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4053,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1502,Z2375,Z3339⟩,⟨⟨Z859,Z4120,Z859,Z859⟩,(R Z1629 u64 64),(R Z2619 u59 59),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3914,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1099,(R u101 Z1941 101),Z2792⟩,⟨⟨Z387,Z3986,Z387,Z387⟩,(R u121 (R u90 Z1268 90) 121),Z2255,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u7 Z713 7),Z4070,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u90 Z1539 90),Z2424,Z3433⟩,⟨⟨Z906,Z4136,Z906,Z906⟩,Z1712,Z2653,Z3719⟩⟩,⟨⟨⟨Z164,Z3935,Z164,Z164⟩,(R u7 Z1139 7),Z2031,Z2817⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4003,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R (R Z1365 u25 25) u59 59),Z2275,Z3158⟩,⟨⟨Z775,Z4088,Z775,Z775⟩,Z1564,Z2468,Z3514⟩,⟨⟨Z948,Z4152,Z948,Z948⟩,Z1765,Z2675,Z3786⟩⟩,⟨⟨⟨Z293,Z3952,Z293,Z293⟩,Z1189,(R u121 Z2109 121),Z2875⟩,⟨⟨Z541,Z4036,Z541,Z541⟩,Z1413,Z2332,Z3251⟩,⟨⟨Z804,Z4104,Z804,Z804⟩,Z1590,Z2541,Z3599⟩,⟨Z994,Z1852,Z2691,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3898 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1054,(R u101 Z1901 101),Z2766⟩,⟨⟨(R u7 Z341 7),(R Z3973 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1220,Z2203,(R u121 Z2942 121)⟩,⟨⟨Z644,Z4057,Z644,Z644⟩,(R (R Z1526 u14 14) u26 26),Z2383,Z3372⟩,⟨⟨Z871,Z4124,Z871,Z871⟩,Z1634,Z2627,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3921,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1112,(R u37 (R u7 Z1973 7) 37),Z2796⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3990,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u121 Z1276 121),Z2260,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z739 71),Z4074,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u90 Z1544 90),Z2434,Z3439⟩,⟨⟨(R u90 Z910 90),Z4140,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1727,Z2657,Z3752⟩⟩,⟨⟨⟨Z189,(R Z3939 u14 14),Z189,Z189⟩,(R u71 Z1163 71),Z2053,Z2830⟩,⟨⟨Z493,Z4007,Z493,Z493⟩,(R (R Z1390 u92 92) u123 123),(R u37 Z2291 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z780 u14 14),Z4092,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1569,Z2483,Z3545⟩,⟨⟨Z964,Z4156,Z964,Z964⟩,Z1799,Z2679,Z3792⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3956,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1195,Z2145,(R Z2884 u64 64)⟩,⟨⟨Z563,Z4040,Z563,Z563⟩,(R (R Z1470 u25 25) u61 61),Z2358,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z809,Z4108,Z809,Z809⟩,Z1595,Z2580,Z3616⟩,⟨Z1003,Z1867,Z2698,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
