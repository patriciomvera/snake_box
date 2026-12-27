import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2295017 : Store4 := (node (node (node (node (node (lf 17314365444) (lf 11215908654132681342992) (lf 123709890977949) (lf 3522881)) (node (lf 1286293) (lf 4094124077) (lf 127558852591782) (lf 3506547)) (node (lf 2080595991) (lf 141300197744801) (lf 141303419363561) (lf 2080595991)) (node (lf 1324114368627269666) (lf 62128917192781) (lf 3514795) (lf 1324114368627269666))) (node (node (lf 13490069641) (lf 3691405347) (lf 140202833862875) (lf 3244369)) (node (lf 118209782210711) (lf 35738356244535) (lf 7449960491) (lf 3441023)) (node (lf 18144022470681) (lf 1671365) (lf 679987) (lf 18144022470681)) (node (lf 32438747504683) (lf 6241804309) (lf 3211543) (lf 32438747504683))) (node (node (lf 1302673) (lf 104465954168998) (lf 123710025179345) (lf 3318163)) (node (lf 7969822190145161576596) (lf 106115691405495) (lf 892973) (lf 1966192)) (node (lf 106113677910173) (lf 12101532530700077023300) (lf 69826438225983) (lf 106113677910173)) (node (lf 59927477723173) (lf 999917878962077846) (lf 3359011) (lf 59927477723173))) (node (node (lf 11879587985) (lf 1531963) (lf 1603340847951921220) (lf 3457383)) (node (lf 85837127663780156267462668) (lf 7084410014100092207262) (lf 132507192090855) (lf 85837127663780156267462668)) (node (lf 2617548835) (lf 15705260236) (lf 141304358772929) (lf 2617548835)) (node (lf 11879702695) (lf 6376087579) (lf 3408183) (lf 11879702695)))) (node (node (node (lf 4630618117) (lf 16174686383) (lf 1826911) (lf 3342663)) (node (lf 47832447000599) (lf 4362575901) (lf 7584161895) (lf 3187075)) (node (lf 6375596055) (lf 9445602264933595480224) (lf 132507057660081) (lf 6375596055)) (node (lf 126456052433063) (lf 62128917192721) (lf 3178761) (lf 126456052433063))) (node (node (lf 24740152582149) (lf 1548453) (lf 140202699612375) (lf 3424597)) (node (lf 31337759301653) (lf 35738356211759) (lf 15906726059) (lf 117657945423896)) (node (lf 18143888220177) (lf 179227241021511) (lf 1007707) (lf 18143888220177)) (node (lf 10994520702001000833058) (lf 186922480205844) (lf 3408153) (lf 10994520702001000833058))) (node (node (lf 1187857) (lf 1515577) (lf 141302345474265) (lf 3490145)) (node (lf 1269787) (lf 106115691372719) (lf 132507057627309) (lf 1269787)) (node (lf 123708011454623) (lf 119310502125705) (lf 14093884496544365527102) (lf 123708011454623)) (node (lf 6936768500368374268044) (lf 122060220711062) (lf 3227943) (lf 6936768500368374268044))) (node (node (lf 1237141) (lf 94905178124557991190806554) (lf 1603340847951675428) (lf 3457387)) (node (lf 121506572181645) (lf 35738356260921) (lf 140203907735727) (lf 121506572181645)) (node (lf 6644129827) (lf 6241755205) (lf 141304291655872) (lf 6644129827)) (node (lf 12819226795) (lf 122060556427418) (lf 3309881) (lf 12819226795)))) (node (node (node (lf 78582687194285503361908741) (lf 16174686381) (lf 53332690001951) (lf 3490121)) (node (lf 12282175639) (lf 12685107373) (lf 16175145191) (lf 3416479)) (node (lf 12819112095) (lf 5167980613) (lf 9445818464107209818288) (lf 12819112095)) (node (lf 11879620745) (lf 132506252353737) (lf 3244301) (lf 11879620745))) (node (node (lf 9887797112474236461060) (lf 34638441930775) (lf 1843297) (lf 3359063)) (node (lf 31337759285257) (lf 34638576148527) (lf 893035) (lf 1409068)) (node (lf 53328528777233) (lf 15436677319) (lf 8523833403) (lf 53328528777233)) (node (lf 128654538801323) (lf 1540282755446358086) (lf 3195163) (lf 128654538801323))) (node (node (lf 3288604689) (lf 1515703) (lf 9445746397716005191840) (lf 3391845)) (node (lf 1270064576834289691) (lf 140200686117023) (lf 62129856929895) (lf 1270064576834289691)) (node (lf 106113677893777) (lf 8560262138234951729288) (lf 140203773386943) (lf 106113677893777)) (node (lf 3288719399) (lf 123709622395033) (lf 3309867) (lf 3288719399))) (node (node (lf 1220629) (lf 104466222637210) (lf 13208364209916567371846) (lf 3342703)) (node (lf 8117414157133615939724) (lf 35738222010401) (lf 1974385) (lf 8117414157133615939724)) (node (lf 3020201989) (lf 15906513101) (lf 3227907) (lf 3020201989)) (node (lf 16040583343) (lf 761947) (lf 3522875) (lf 16040583343)))) (node (node (node (lf 40133852274697) (lf 16174817457) (lf 12913153249393756520478) (lf 3260747)) (node (lf 118209782161559) (lf 12953559197) (lf 1925227) (lf 3539325)) (node (lf 12819095703) (lf 630853) (lf 1007699) (lf 12819095703)) (node (lf 1044936279761125512) (lf 1008921229187940496) (lf 3260687) (lf 1044936279761125512))) (node (node (lf 112711552966797) (lf 11437260579666835849238) (lf 1585320401323032608) (lf 3539287)) (node (lf 10330428900450345598984) (lf 69823216705567) (lf 7584194605) (lf 1638472)) (node (lf 53330676293657) (lf 44535120453641) (lf 208915397312572) (lf 53330676293657)) (node (lf 26941055131661) (lf 12617996332616565440534) (lf 3391773) (lf 26941055131661))) (node (node (lf 10805715085) (lf 1581241) (lf 843875) (lf 3539301)) (node (lf 14698373275) (lf 140200551866543) (lf 69826572574767) (lf 14698373275)) (node (lf 123705863905425) (lf 181426532859980) (lf 1153061708313116862) (lf 123705863905425)) (node (lf 4228243499) (lf 123159866572952) (lf 3178801) (lf 4228243499))) (node (node (lf 1946329093) (lf 35738222026797) (lf 13208364209366475784230) (lf 3482023)) (node (lf 2214846491) (lf 11806208975238779568160) (lf 13577312605488510992432) (lf 2214846491)) (node (lf 30239724199971) (lf 15906480269) (lf 3326211) (lf 30239724199971)) (node (lf 35737416605713) (lf 6510321693) (lf 3408193) (lf 35737416605713))))) (node (node (node (node (lf 872488965) (lf 11216124826914795126800) (lf 123709890863261) (lf 3547567)) (node (lf 10537345173) (lf 4094124061) (lf 1071984270166769830) (lf 3539315)) (node (lf 4228112411) (lf 7121298999747529801888) (lf 141303419363537) (lf 4228112411)) (node (lf 12282355879) (lf 62128917192777) (lf 3522821) (lf 12282355879))) (node (node (lf 13490135177) (lf 3959840803) (lf 140202833862871) (lf 3342673)) (node (lf 963870386419859607) (lf 35738356244527) (lf 7181459499) (lf 3539327)) (node (lf 35736342749213) (lf 1630279) (lf 1666398938913718322) (lf 35736342749213)) (node (lf 32438613270563) (lf 6241689621) (lf 3227927) (lf 32438613270563))) (node (node (lf 1433745) (lf 104465954168982) (lf 123710025113761) (lf 3375457)) (node (lf 7969822186296669536392) (lf 106115691405487) (lf 7315497005) (lf 2080894)) (node (lf 123705863954589) (lf 12101532526851584983048) (lf 1720444884832075870) (lf 123705863954589)) (node (lf 90673421238059478307651620) (lf 122060287959190) (lf 3457315) (lf 90673421238059478307651620))) (node (node (lf 14027071633) (lf 94905178124558541550665770) (lf 1603340847951921188) (lf 3506535)) (node (lf 85837127663781805736230924) (lf 9371810785588483047582) (lf 140203907735787) (lf 85837127663781805736230924)) (node (lf 2885984291) (lf 5436448837) (lf 141303419248833) (lf 2885984291)) (node (lf 12819243183) (lf 6107586587) (lf 3424567) (lf 12819243183)))) (node (node (node (lf 2483200005) (lf 132504104607919) (lf 53332690034775) (lf 3375433)) (node (lf 47832447049751) (lf 4094009373) (lf 7047274569) (lf 3219847)) (node (lf 6375858207) (lf 9445602264933327044768) (lf 141303419117745) (lf 6375858207)) (node (lf 11879637157) (lf 12396644407632368042000) (lf 3326217) (lf 11879637157))) (node (node (lf 24740957921293) (lf 1351829) (lf 140202699579551) (lf 3473749)) (node (lf 31338296188951) (lf 69823350956087) (lf 16040943787) (lf 1245208)) (node (lf 35736342732825) (lf 179227241136199) (lf 1007675) (lf 35736342732825)) (node (lf 10994736874783114616866) (lf 1531274456344330260) (lf 3424537) (lf 10994736874783114616866))) (node (node (lf 2214731785) (lf 35737953558553) (lf 123709890896033) (lf 3514795)) (node (lf 32437673631771) (lf 106115691372703) (lf 131957302051020) (lf 32437673631771)) (node (lf 88521223381137) (lf 8560262142083443769540) (lf 141304358887647) (lf 88521223381137)) (node (lf 8707709976289488486564) (lf 123709622509769) (lf 3260711) (lf 8707709976289488486564))) (node (node (lf 1269909) (lf 105015911211163) (lf 1892455) (lf 3211631)) (node (lf 6936696433977169445004) (lf 35738356228145) (lf 140203773452463) (lf 6936696433977169445004)) (node (lf 87650737709102135901454371) (lf 7315497029) (lf 141303352131776) (lf 87650737709102135901454371)) (node (lf 16040452267) (lf 1810525) (lf 3359035) (lf 16040452267)))) (node (node (node (lf 1122313) (lf 132504104607917) (lf 69825498701855) (lf 3162443)) (node (lf 14429659287) (lf 12685107357) (lf 15638257865) (lf 3441021)) (node (lf 14966595743) (lf 598085) (lf 9445818464106941382832) (lf 14966595743)) (node (lf 828759099600830600) (lf 123709085524113) (lf 3162383) (lf 828759099600830600))) (node (node (lf 9887797121270329483268) (lf 11437260579666835947558) (lf 1585320401457348688) (lf 3408215)) (node (lf 10330320810210796666888) (lf 34638576148511) (lf 7315742765) (lf 1490998)) (node (lf 53330676293661) (lf 15436792007) (lf 8255266875) (lf 53330676293661)) (node (lf 128655344124075) (lf 1540282755446358038) (lf 3244315) (lf 128655344124075))) (node (node (lf 5436088337) (lf 12416639129) (lf 9445746397716005126304) (lf 3424613)) (node (lf 10671595675) (lf 105015911309487) (lf 69826572574827) (lf 10671595675)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 140754603065566) (lf 123705863938193)) (node (lf 4228259887) (lf 123159866687688) (lf 3391789) (lf 4228259887))) (node (node (lf 15944596496389) (lf 103366643761306) (lf 13208364209916567371814) (lf 3375473)) (node (lf 8117414155484147122316) (lf 35738221944865) (lf 62129856716849) (lf 8117414155484147122316)) (node (lf 1315075282931302404) (lf 14832738501) (lf 3252619) (lf 1315075282931302404)) (node (lf 1450033) (lf 6510321741) (lf 3277119) (lf 1450033)))) (node (node (node (lf 1188989885118226436) (lf 16174686353) (lf 12913288357932669026334) (lf 3293515)) (node (lf 12282224791) (lf 12684992669) (lf 7449976939) (lf 3359103)) (node (lf 14966579351) (lf 5167947781) (lf 1007667) (lf 14966579351)) (node (lf 1044936280432230536) (lf 712787) (lf 3293455) (lf 1044936280432230536))) (node (node (lf 112160656195725) (lf 11437260579116744491030) (lf 123710025212121) (lf 3162463)) (node (lf 10330428900450345582600) (lf 69823216672815) (lf 7584194637) (lf 1753174)) (node (lf 53330676293649) (lf 57729259986953) (lf 1711434935858593852) (lf 53330676293649)) (node (lf 59926672416811) (lf 122610110881943) (lf 3440925) (lf 59926672416811))) (node (node (lf 14026940557) (lf 12953526425) (lf 876643) (lf 3359079)) (node (lf 981886983952629915) (lf 140200551866527) (lf 69826438324327) (lf 981886983952629915)) (node (lf 123708011454617) (lf 1794253) (lf 140203706269886) (lf 123708011454617)) (node (lf 7449468971) (lf 6376104027) (lf 3211569) (lf 7449468971))) (node (node (lf 1243008891927830532) (lf 35738222026781) (lf 130857454854342) (lf 3359091)) (node (lf 2214846487) (lf 11806208975238779502624) (lf 13577312604388730732592) (lf 2214846487)) (node (lf 56628540137507) (lf 1712209) (lf 3350935) (lf 56628540137507)) (node (lf 62126769446957) (lf 761933) (lf 3440961) (lf 62126769446957))))) (node (node (node (node (lf 2483101701) (lf 11879702701) (lf 123160135155916) (lf 3211591)) (node (lf 1237015) (lf 35738221912093) (lf 130857387475110) (lf 3252619)) (node (lf 6375596059) (lf 9445602264933595545776) (lf 141303419347177) (lf 6375596059)) (node (lf 15503581351) (lf 53331750363153) (lf 3547567) (lf 15503581351))) (node (node (lf 109961364504713) (lf 1548473) (lf 123710025162911) (lf 3375445)) (node (lf 1253401) (lf 35738356244511) (lf 109412288176133265261609002) (lf 100065759117336)) (node (lf 35736342749209) (lf 56630687899719) (lf 1040507) (lf 35736342749209)) (node (lf 58826892337187) (lf 186923151409220) (lf 3277079) (lf 58826892337187))) (node (node (lf 1433759) (lf 101167352037526) (lf 141302345490593) (lf 3408225)) (node (lf 7969822190145161576584) (lf 106115691405471) (lf 7315497005) (lf 7969822190145161576584)) (node (lf 106113677910169) (lf 12101532530700077006856) (lf 1720444884832075838) (lf 106113677910169)) (node (lf 90673421238059478307651596) (lf 118761685827734) (lf 3309861) (lf 90673421238059478307651596))) (node (node (lf 14027202705) (lf 94905178124558541550665754) (lf 1603338648525766692) (lf 3359083)) (node (lf 86322065875085) (lf 9371806279240076607646) (lf 140203907735783) (lf 86322065875085)) (node (lf 2886000675) (lf 6241787981) (lf 141304291786976) (lf 2886000675)) (node (lf 16040468655) (lf 14967087323) (lf 3506487) (lf 16040468655)))) (node (node (node (lf 4630683653) (lf 12953460909) (lf 69825498701915) (lf 3408201)) (node (lf 1252047977422454807) (lf 12953559227) (lf 7584161865) (lf 3375485)) (node (lf 10805829787) (lf 9445602263833815416992) (lf 9445818464107210014896) (lf 10805829787)) (node (lf 11208532105) (lf 12396716465226405969936) (lf 3178765) (lf 11208532105))) (node (node (lf 24740957888517) (lf 103366442385556) (lf 1008928926708973726) (lf 3490133)) (node (lf 18143619751945) (lf 69823350956079) (lf 1941613) (lf 94568469331996)) (node (lf 53328528777241) (lf 127008023060679) (lf 8523833451) (lf 53328528777241)) (node (lf 102816082665643) (lf 186923151294484) (lf 3490073) (lf 102816082665643))) (node (node (lf 3288473609) (lf 171527639580696) (lf 141302345474209) (lf 3539297)) (node (lf 50031738724379) (lf 140200686117047) (lf 130307833036972) (lf 50031738724379)) (node (lf 106113677893785) (lf 7969930299079227113608) (lf 141304358887615) (lf 106113677893785)) (node (lf 8707709976289488437388) (lf 123709622509721) (lf 3326247) (lf 8707709976289488437388))) (node (node (lf 1269911) (lf 855787295844155546) (lf 61029942616135) (lf 3285391)) (node (lf 8117288054694580748428) (lf 35738356228129) (lf 1080995317913796782) (lf 8117288054694580748428)) (node (lf 1351717) (lf 5167947789) (lf 3187075) (lf 1351717)) (node (lf 12819226791) (lf 6510321755) (lf 3391803) (lf 12819226791)))) (node (node (node (lf 13745036271621) (lf 132503030833297) (lf 69825364451415) (lf 3195211)) (node (lf 100615985504407) (lf 103916399599773) (lf 16175145161) (lf 3473789)) (node (lf 12819095707) (lf 4899512325) (lf 9445818463007429755056) (lf 12819095707)) (node (lf 1044936280432230564) (lf 132505178546321) (lf 3211535) (lf 1044936280432230564))) (node (node (lf 95118293082253) (lf 11437260579666835947542) (lf 12986944728738600452128) (lf 3424599)) (node (lf 10330428900450345598996) (lf 69823216705591) (lf 7315742765) (lf 1523770)) (node (lf 35736342700049) (lf 1646665) (lf 208915397443676) (lf 35736342700049)) (node (lf 1417261) (lf 1540278906820018198) (lf 3277083) (lf 1417261))) (node (node (lf 5436219409) (lf 12953526455) (lf 9445746397715736690848) (lf 3457381)) (node (lf 102815008792731) (lf 105015911309471) (lf 69826572574823) (lf 102815008792731)) (node (lf 123708011454621) (lf 8560262142083443753096) (lf 140754603065534) (lf 123708011454621)) (node (lf 7449485359) (lf 123159866687640) (lf 3457325) (lf 7449485359))) (node (node (lf 1946361877) (lf 104466155389082) (lf 13208337187768711561254) (lf 3408241)) (node (lf 8117414157133615890572) (lf 96716463925156082222497824) (lf 62129722499121) (lf 8117414157133615890572)) (node (lf 1417381) (lf 15906480325) (lf 3285391) (lf 1417381)) (node (lf 35737416622125) (lf 794717) (lf 3350935) (lf 35737416622125)))) (node (node (node (lf 10268844169) (lf 132504104607889) (lf 12913288357382577635358) (lf 3342667)) (node (lf 14429708439) (lf 864795044787617948) (lf 7315742763) (lf 3383707)) (node (lf 14966841503) (lf 5167947781) (lf 811091) (lf 14966841503)) (node (lf 1044936280432214152) (lf 745555) (lf 3326223) (lf 1044936280432214152))) (node (node (lf 112161730035853) (lf 105015777091735) (lf 123710025212113) (lf 3211615)) (node (lf 88520954912905) (lf 69823216672799) (lf 7584194605) (lf 1835104)) (node (lf 87046200935750735069642768) (lf 44535120437257) (lf 208914457788476) (lf 87046200935750735069642768)) (node (lf 33538393350181) (lf 122609976533143) (lf 3522845) (lf 33538393350181))) (node (node (lf 10805715081) (lf 1515673) (lf 811043) (lf 3408231)) (node (lf 1286173) (lf 140200551833775) (lf 69826438291503) (lf 1286173)) (node (lf 123708011454609) (lf 1925325) (lf 141304358904033) (lf 123708011454609)) (node (lf 7449468967) (lf 6241869907) (lf 3309873) (lf 7449468967))) (node (node (lf 10537345173) (lf 4362575931) (lf 130857454854310) (lf 3391859)) (node (lf 4228128799) (lf 11806208975238511067168) (lf 132507192107241) (lf 4228128799)) (node (lf 56628540203047) (lf 53331750395977) (lf 3424517) (lf 56628540203047)) (node (lf 62125695672337) (lf 6241755165) (lf 3473729) (lf 62125695672337))))) (node (node (node (node (lf 2483134469) (lf 12953460911) (lf 121510666272924) (lf 3227975)) (node (lf 30238650343447) (lf 4362575917) (lf 1908841) (lf 3449251)) (node (lf 4228112407) (lf 9445602264933595545760) (lf 132507057856721) (lf 4228112407)) (node (lf 15503646887) (lf 62127843385361) (lf 3383707) (lf 15503646887))) (node (node (lf 1155085) (lf 12684927125) (lf 140202833862815) (lf 3391829)) (node (lf 18143619768341) (lf 69823350956091) (lf 16040960235) (lf 105563317338136)) (node (lf 53330676293663) (lf 179226167279687) (lf 1007723) (lf 53330676293663)) (node (lf 58827831877675) (lf 186923151409172) (lf 3375385) (lf 58827831877675))) (node (node (lf 11678236816) (lf 104465886920854) (lf 123709890961617) (lf 3440993)) (node (lf 7969822190145161560200) (lf 140200686117051) (lf 132507057873069) (lf 7969822190145161560200)) (node (lf 123705863954585) (lf 119311039013063) (lf 1720444884831944766) (lf 123705863954585)) (node (lf 90673421238059478307602444) (lf 999917878962077846) (lf 3211559) (lf 90673421238059478307602444))) (node (node (lf 7674638256168252833928) (lf 94905178124558541550600218) (lf 1603340847549022244) (lf 3391851)) (node (lf 88521223348365) (lf 1581121) (lf 132507192058031) (lf 88521223348365)) (node (lf 6644097059) (lf 7315529805) (lf 141304291786944) (lf 6644097059)) (node (lf 11745452199) (lf 14967070875) (lf 3522871) (lf 11745452199)))) (node (node (node (lf 4630814725) (lf 11879686289) (lf 69825498701911) (lf 3424585)) (node (lf 10671562903) (lf 106115557187757) (lf 132506789404873) (lf 3391869)) (node (lf 10805829783) (lf 1613893) (lf 8892402629997261095088) (lf 10805829783)) (node (lf 15637733541) (lf 132506252353741) (lf 3195149) (lf 15637733541))) (node (node (lf 42334217805837) (lf 1499191) (lf 1144037465621479582) (lf 3539285)) (node (lf 31338296188949) (lf 69823350956063) (lf 7584194667) (lf 1277980)) (node (lf 35736342732817) (lf 14362935495) (lf 8523833435) (lf 35736342732817)) (node (lf 129205167038635) (lf 1761367) (lf 3522841) (lf 129205167038635))) (node (node (lf 5435957257) (lf 12953526455) (lf 9445746397716005191888) (lf 3375461)) (node (lf 1270064574955225115) (lf 140200686117039) (lf 1957999) (lf 1270064574955225115)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 141304358756543) (lf 123705863938201)) (node (lf 3288719403) (lf 119311441666201) (lf 3244331) (lf 3288719403))) (node (node (lf 10335994004) (lf 104466222637226) (lf 61029808136231) (lf 3309935)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 1144045712696983726) (lf 8117414157133615939732)) (node (lf 3020202019) (lf 14027432133) (lf 3195139) (lf 3020202019)) (node (lf 16040452263) (lf 53332555816989) (lf 3440955) (lf 16040452263)))) (node (node (node (lf 40133852209157) (lf 12953460881) (lf 69825364418591) (lf 3244363)) (node (lf 118208171548823) (lf 12953559213) (lf 131957033582792) (lf 3506557)) (node (lf 14966579355) (lf 4899512325) (lf 1007715) (lf 14966579355)) (node (lf 1044931881714614408) (lf 132506252353681) (lf 3244303) (lf 1044931881714614408))) (node (node (lf 112710479126669) (lf 11437233557518980268054) (lf 1585320401457348640) (lf 3490135)) (node (lf 10330428896601853558792) (lf 69823216705583) (lf 925805) (lf 1572928)) (node (lf 53328528744465) (lf 44535120453701) (lf 208915397443644) (lf 53328528744465)) (node (lf 26941055131685) (lf 1540282755446259734) (lf 3326235) (lf 26941055131685))) (node (node (lf 9731940489) (lf 12416639129) (lf 9445746396616225063072) (lf 3506533)) (node (lf 12550643867) (lf 140200551866551) (lf 62129856897071) (lf 12550643867)) (node (lf 106113677861009) (lf 876635) (lf 140754602934462) (lf 106113677861009)) (node (lf 3154468903) (lf 119311374549144) (lf 3522861) (lf 3154468903))) (node (node (lf 1677893637) (lf 1548349) (lf 13208364209916567142438) (lf 3457393)) (node (lf 1302559) (lf 11806208975238779568176) (lf 13577312605488510992464) (lf 1302559)) (node (lf 1368103) (lf 15906611405) (lf 3293443) (lf 1368103)) (node (lf 62126769446959) (lf 6510321693) (lf 3375425) (lf 62126769446959)))) (node (node (node (lf 110511187435657) (lf 3959873587) (lf 123710025195735) (lf 3178833)) (node (lf 14429905047) (lf 1564735) (lf 7449960547) (lf 3408255)) (node (lf 1318945) (lf 565253) (lf 811059) (lf 1318945)) (node (lf 1400875) (lf 6107619411) (lf 3195157) (lf 1400875))) (node (node (lf 148437157003280) (lf 105015642742935) (lf 123710025212065) (lf 3277151)) (node (lf 6789122479188201341064) (lf 96114251522628260181950494) (lf 893005) (lf 1884262)) (node (lf 88521357631641) (lf 57729796874249) (lf 2089087) (lf 88521357631641)) (node (lf 59926672416781) (lf 122060287959238) (lf 3178785) (lf 59926672416781))) (node (node (lf 14026940553) (lf 12953526425) (lf 6913024035) (lf 3424615)) (node (lf 85837127663781805736280084) (lf 140200551833759) (lf 13503521126143666995246) (lf 85837127663781805736280084)) (node (lf 8265006124671624773776) (lf 1925339) (lf 141304358904001) (lf 8265006124671624773776)) (node (lf 7449600047) (lf 6241869851) (lf 3359031) (lf 7449600047))) (node (node (lf 1253525) (lf 33539064438813) (lf 1071984270166769830) (lf 3424627)) (node (lf 6375612447) (lf 11806208974138999439392) (lf 132507192107185) (lf 6375612447)) (node (lf 1324087980348203042) (lf 62127843418185) (lf 3449251) (lf 1324087980348203042)) (node (lf 62126769446929) (lf 761885) (lf 3506497) (lf 62126769446929))))))
set_option maxRecDepth 524288 in
private def p2295017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160e34485828c071a2431d40118c0600422ebc6030bad170e34385c28aef1a1c2bb460f8d0e183a2e0c6910b81165e34885968bdb1a442f646378c9618da308c64b0c21166e33c859a8b2719e42c946658cf219da330c6790cc1129634e84a482d71a740b545238d02148a30dc6830a45170e33f85228b8319f429144a58cca12922cdc6690949165e33384a486b3186c1ac416b8b8205aa2c9c5c302d500fe2cd803e8b07164c01f457d8b2e00fa008c583002115de2be8010800315dc00046e384fe1b8a3abc2570ead1df613e877c8fef04fc3fb47e5892a1f923bcc21f0ef11f9e24887e690230b5c2ad480f83ce06223f5c1eb0fd51e0e26a8782901b0cb423d4723873602241d945998b3200fa2f8c3590e4618f22b7c56f000117ae30185f083c71a742f5406180c2078a405c09f04851c0e34e87028b6702140bb82368ae3033c00085710b6518561ac84df0c2a1a2c33548098142090a403c4230ab520163e18538878302641e048038046031a400c417082a1c923ffc5450a6a133c25685108b7f16fc01f433788660cdc1d845bf8b261a242df46d18d3a1b42336c5250a710f1e19683c68b3319b42cc47fd86ee1012203c0dd080d1fee12f830c8ff30cb41df47f780fa023c06047f58a3214d23f9c39b074d1d5e1218241012a1d5a39cc18304810b2616582c9008d1cd610b873485bf0b7416f80468c5b18b439c853c8fe314e43f7c51907491fb61cd83b48fd712ac0d847e981ae03ba3f3c18509ce11f23f2c21b0fc700840cd47e189ca123c23e439f873e102c1d847df8d2614d23eec5250a8d1f6e011819a8fb302141da463589ca11ea2bfc4370afe18d205ec05d017a00923ebc52b0fab0fe429c47d384b208b230ec61d06b11cde122824303da1cda1a4c3c306920f223e8c7cd0ef614e23e7c29904591f361fa83a68dd71bac3dd47cb8a320e9a3e4c0870dc11f1e0bb82448f4f0c4c3d347c58a761f0e3bd83a68f83194c23047bf8a6e1ef633a84fa8f77022411a45d9864a11d2100c2010bb200fa3dcc65508c11cfe09684388cab1cfc32a45ad8e7216b22d7c4b70a6d16ae34385aa8b0b16142d745958b2a00fa3dbc38d0f6b00fc30f86890b251ece0c382408f631c7c21c47af870610e23d6c177064612023d5c09f0489185e30b83588e1704ac17c46278e16189a3d4c39b07491e9e22c84608f4b0c4c24684688f4704e405a461987ee18623d0c40908691e7e18987328c330c4c1d6457586b215d430c479d807207320d9c1e703651c160a387048f3714ac15a87998eba14da318c69d0c6117ce1608270857f00fc15f85990cda17ca3cbc061008d1e56270847a883f107c1df479385560bda384c7090bd51e4610480468f1f125428a420b843a082c023461381260f0a2b6c56d0c260d623c6c23302fa05ec370478b8666124c197404d8a4a14da025c04d00960bf23c4c11707ce10ba3c3c39b07651e160bb81870d7e1e0e22c84728f0314c4131477f8a36151a0f2c1ef03ca066a3bec52b054214e437b82fa8ef71a4c314c6870c511de615a82348ed31da4023877781aa0b541384769835a1da23bac1ed03351cee12c873a8ee70e741f883aa8ee30cb41e4476f8c2a0d623b6c21f054209923b5c29104e11da6169826e8ecf0b6416d80468ecb108c2ab45878b0e17ac13242c585860b123b1c40f0a8d1d86086827104e61d4e08887528ebf0b5c121475d8a8e1d6e34d868c8eb30fd421c47578306011a3aac20903351d4e0f480468b731a442dc4751895a143a3a7c175042206723a6c2df04851d2e19683c48e93149426085368e8f01fc05f47458dda11d23a1c52b0a711d0628c85388bab071c2ea85368e7f19e434a42c5858a011a39ec6550cf218aa39dc20d02ea067239cc64b0d2d078e0f187378222011a2dec5850b79175634a86790ba91cd610380468ca31a443284647858e09c21b7c07f04590d461a9835106de0c822bfc57f0c8d1cce1cd83a88e630cb424045b18d1616c22e9c6910ba51cbe106817504b2064a396c39106a5194e34386528e570f3c35d47298432144a2e5c66d0b951c9e34d86428bbf177c34e85a68e4b00fc1ac85950e471a2c30a47218dee0bfa38fc5ff0c93192c324471d886e1a3e34786910c8919d637a86748e371a6c339471980d609c238bc0910485179e2c285e68e2b0fdc09984368d371a7434d465f8cbe1a1c35047138d42178e34385e28e23061c240470f8d421c3634386348e171a442d4467b8a4614e433d87098d3a1a32383c3ff0a711c160ac80468e0719ec2914589807e006c2c986890b111c0601a81cc8b3b18242bdc03f0af6167237fc3f9086d1bf610d801d033516062c0862c8df304e437c46fb8dee0be237cc2f90a721bde2fc86f58d221a3a379c39708a51bc612986e48ddf096418246ed8c9e196e34e865a8dd717dc374c69d0bbd1b9e03482448dcb024412246e381c6037c01680cb0dc3000401f856f0d16165236fc0e3006616442b9c0010ae315cc2b846dd8cf21952300c5850c011b6e34886268db305c418c86d28daf14ac29b46d5872e086c28946d386b218742bcc0010af615e2368c5df04691b3e108850c8d9b00fc10185d98b261a242ec414382a6050c02346cb8922061c0cd46c98a3e08ca363c08907691b160be84d708e50fbe1f7840b086d) (ReplayFast.packedGroup 6 0x902054c65d0cc61b6c31b873301521fb248dc48b08b20d02291c6370a4524661cd83ff00ea1f1248bc6370cad217e29d86930c52194c42f491587ea24543d3491187f204cc48847f18db61bd43f849158caa14f2489c383025a0fe4488c4390d1e14f2334c06d0cd1243e0c182dd0481243625b886511d9242e25e804c9213116432d85250e4a15f425884db094a172423c816502fd241e15684dd0a89219e2448866920b103c0554867896e219a481c29f00d2090a47dc18d06660d3a316c07507fe18b41d348f780ea0ffc40240ab873623ec05780ab11ee1f32480c2ed0e3923fe09c88fa91fb0a1c3a448fb87ea10dc32186450c621b6c3c380a90fe50dd61a7832186ea0c8247cc4cf08fd22b625b88ad11d923de43f878691eb07a40d848f38c8618c43c348f189d21552477c29510e523b625b88e891d720b42ca84130a8d23a622c848908c5239e25b852511c614d246ec2c911b9239614d822c91bb237402348e389aa1a3432d88de91c3087c15a823a91bf1164244847291bb026c12148db893a013246cc0230339235e010819c8d0f1a1c27984a48d0b10842ab42eb8a4a135402688670d1a0bac34248d587fe1fca3eac3f90e390e1e29287d486ff149425b848d0e36134c26c85370f7e1a341bf83870d3620042a34797821a1e5a241c493065a120a1f4c51910660fa2469c27f04c901ae03583e891a31f2c29a48cf8a4e12c429b48cd8752147423048cb82ee064a30bc45b0c2d232628d8536821f031c08780c2918f07540e8847289c3138440648c184322302462c2110f39230e12e822c918309640ca48bf810208b245ec4230aba154a45dc37b0a2522e624a8512916f00841a748b583e6066a459c527096a14da458c13905fd22be2ba863f083922b632a804c8e831bd436d83f50e821f32455c13911530fd421b48a78a420ed2393c5470e4e10da452c5450e2608e2451c089064a1fb238dc71b0a89228603b856e913f0fc439248178dc2135438d434188c2205c1a0489d823e0c0a44dc41108161c92330c6610c5511c620484708f7b0fe43de853c8777155c1dd8242895f12bc44d467d83ee19f4392889b8a4e14da44cc4d909a61c923e8c39b07ea1f4238ec71d0a71225e09686fe912b027c1e447bf896e12343df48938dea013223bc65f08ed1e0e24487829123013415586fa911f0c3c2304885850e0bda43dc4e509090ede43d83b68bcb01a41e2437386e60c82296c4f30d0e14b42a245e38bca178c31b86a1110922360c382449117031403480c68a5f14b429787248a8714bc2a1468787121a1a444c0890f7614841d948878a3a119a442c3b30a321d8a441c4b909f1220610b830c90ff1b6c319473d88c21cf41d2487d82560e9c31380b48b4f0ecc2d380b490f718dc331447188e2154a43cc5c30d2521de08f80c68f8701d41ff87c3109121d60fd84bd05f61bdc29b41e783ce06c2439c0d704e121663dd88590e451e4610d879090e3102422a486f87220d52436c51b0a8921ae129824490d308842b7457f8afe1c8a390c7210a79219e02686758cea13e2238c4cf08e1219636e86950a6d218e207854290c301d41ff88511091084e10982970619217e230851d074912761318265093a033c42ec5b70c39216e1ce83f1109e14e242cc6370bc91d2e04f874a90af0e2409b87588243032c09080de814f0fd41cd840f0f9a0ecc053843690ab18a4329846908c205b428e822d00e20ea237cc3f50df1214e37a853890a31a4c31483ac909f1a4c31483a4909b0cb431a410981f6042421b40f9854a03e417c466b8cd6137a425c22308ba1702424c52b05061c1a07cc0f904c9211e0ea8614908b116c23042b3843e021c159484389c6154a30bc61708ba15ca420c2b50a8920fe2d880ce907b0b3412141018202099241dc3fb097614d241cc4d108e120de1118572906b04d42be47b586d218720d5c4a103550ace1598234849f093c1668240871713e427d81dd0f6a0e2a419c4090a8d20c61c78452905f0e44229482d857a0aec2ca4131826210e21f6c3ed086d0d961b283630759190630e857904461902415c63b06d30e9c1b483a89053049415282f8904f049408480b4904b0e741ed83a681fb03f407f8546857314c420982b8904714c415b84d90a8920861d4831f0add172e29882a1043e0be42fb86e903c61a6c3bc82330f02099441085470a8a021c0ee816507c2033c0c085cb0b692086153876e903f13542a1481d873a0fb41d342b98572151a38dc71b09f1206e15682af0af915b61c6856d0c3d20662bc8622902f194430648158cb211922d3c6310b4d204e03a83f7074d1dbe29886e08ed30dec22947018c9210e2370c4d50a891a762be860706511a4622c84748d1700fc2cc85d10b6a06ac067826888bf1034209872482d7068c22f816a8d13128401f866f09bd1a1e1c087248d0b1a6c2a2459d83421b8218ac31507590cae2ce832a8d070fe409980de8d030a5401a81c88cff0e5c2ae84568cfb07dc25787248cf30e5c2ae85148cef0a54380466985ae09d2333c0d904e1192e22d87028c83117438145f5852a1da22e6c5f50b9916de2fa85b68b1717d42c543598c820d6201fc641007d000632080008b931a142e445a38d0a168a303c6850c0d18ee345876e8adf1a2c2b7459f8d16167a2c7c68b0b1d)) (q (ReplayFast.packedGroup 6 0xfa61f483a6893b16942a2400d801a1b0a1bec08311c90ca63f6860506510c6e2608890801b003435e408d863601e41d5407b90d21e32006c08d093a15a435b827700a6168403d86b30d7609dc1fa866d0d1a1a6c15587dd081a14942a280230d2e192438f86990c020034099896905f610e412481d50fde25bc296400d8556008c13b83f50cda1a643008053014a00341be82490fde1ac4357896f010621dc17d45a184ee014c395807b87ea09dc33686970c921c7c292868d0d361a6430086b305561f742a2840d00f606d41be813308bf168417d437d85361aba03dc27707ea19b4346869b0a4a0aac2a284cf0fba1a5c32486990c0201ec09982fb08721ae435881f300aa07ec1bd837d0d82117c443c513107f124435f407b84ee0fd4336868d0d360aac3ee840d0d2e192438f852503c61ae435886af070a0a4c35a821f0f0209940d0807a8fab0e1c349458782de15ba03dc83f11d500361fa866d0d2e192438f86930c520aac292868d0d36151434c86010dd21e4c2cf81d500f6165429088690f9a00341d243878ca618a444383a4811b12742b486b7011a1acc2c382ab0a4a0a243ea838708121a3434d87630c33184c35d408d930a1acc35b808d079e257c35d408d811a097435c828902ea0e1c116869300e218a430c408d855604cc1fb825d0d721ac42928289011a0e1c360868d0d321a4c18984c10d36180442a886f0a8a0bec24388ba930b1adc2c3c6b30b0e260449ac25d1269260e0ba822c93031ac435d828700a5161e2c3825d130124d63578175126926060ba836e8b0f1abc15580830d621494143894d012623f435a806f0d1a087c2c3496f83e607ec0ce84950d811fbe12e822712c9120e24181990d7e125437086c080f708cc03d82348e3f104c4b745a585fa168621c81d50a59167e09d82fd00aa10e2046c1fb0f5e1c7c17d407b80f60e9c28c88f50a8a16940ee859880f702342d085a50b3e166403d81dd001a1fba4bfc52d087125f6099828905f125a609983f90df5240644c852f0a8923d61cd808c90a718941d247138a62244438985468bbb035c47a836085e3149417882e912010bc629287dd0e4e1a7c17888528a5b015401f852d0bba080a4a6c07d12991bee14486fb0cd91fbe3f78544929b024c4b447378c56145c4a6449d92fa007412b849d00fe024439b80c092fb095c24e894092f7095c4a0497989161ae24a0c07f128125de24a8976876f176419283b692ef0e541a9497580fe030e04c80c30182017439b43ed881a0fb224ec49d0d851e263c8819c893b1af435b896d093a1cac3c4895f0d5d1e263c48052893b0cc41e9807f093925ce00e814b017d257e1448052827f04fc4af48338a3220cc1e4445f8a8a241c26d845e8fab04cc14487d49177133c0f988ba92e3048c097857c92df049c21b4789810609dc143827d0d621e2435a496d84ae25ae0c386e48f1317d40a5803501ae03aa24ec09f00de1e2444a4101820212724b4c0d700dd259e04a874c86e30dc41b0414582ae051402346cf89221b3a263c4c70d61259604980c292c703040638097003a011a4b0c2a903ee0bda4afc14b008d25760a5807d017d121627584848eaf011c16f88088c070b7c3ab458d8c0616324adc01f008d19d633a853691f30c8c47c478b909e19b2242c4850f1611f24acc3cb08a902de03880b692af139445e47f987961fe2426c48f1099252e1fa894a92ab0b7c2ab85550856254e274804692a30cc41df494f87961d2a4a6c6dd08c1252e4a187cc80cb017c032819a8bc7103c2f1481b8b92206a098c3890261171612a824082e714ac4864001800217140b94949864a0ec225dc4bb0a79251e25e8536928b0c4c25b83a512871dec29a49418122030a49fc1750fa5244610f89108e8b116419287450f4d06262358188927b07e4392493b8f261bdc0264939923a249c0234937850e221437b8748926b020c1164933896e1b02498c32f090924be25b8468922b1b0c35e855d0d81244615a823286e3144c1b8850c898f1324263836091a30fd41d648c584320c0a2c3c0c90b0d21d626088638626217a330c6db0dea23421ccc495073116fe1ff839b100904f62df813c8bbf177c11a460784be007405f45cb8496172a219c0750cc10cde143887480a70fd429285390d1a1a6c43186310736103c1d886930c520e9434b8649066e1d8c0ef8787020e10dc21980530afa181c19483630b06187c26a838c8cfb07fc33e487d89162452437c289122109a611182688faf0a0c3eb485b8992231241cc52910b505ae111816a8d070a2434147a789161e9a3b0c0410ec1138624784e084d314ac0d182688fd30a543f4460987a221ba2bcc39d0af2182430e83271071186e3dd85e70c3519861ff887c8c2306b413743a988b20e6c192831308ea19841d44465864a0e6c22c848b0626119432786570c6218442c083b506860ea4042801300e2030a47ac1af04e51c0608c80a28d0f0dec38044f589ea1a1a333c4590916118a06cc0d906be199c47a8272925b085c46b492180422482495c2c104811cc6249873092530b244048046924f060c16982408be717cc0368242924b1d6c3b7469189161a42491c4090e4d24861988894870b0e1409d84388bb3122c22c85d8923f0c4c23240a9864a0c4c2458459015211d248ec2450232) (ReplayFast.packedGroup 6 0x16fc35782ad045a09dc14d82150d6202bc19b437d89e21494499851105d2165a117c48d0c99085625b83130a6e1a4c31486531199025e10a822f012e1aac12480050a4a0df435c83d10926008c17786af0a5a0a2434c86011116047c38282fb030a22d21bec6b308d60924002831306fe1824357814f0106116c0608093000a0924359831306fe1b0430486af08d6116c177801d09220cd419786bb07360df40c687f708fe139c023445b8a4a092400283cd0d760e6c1be816d02ea1ac447e828709821a3434c869310721a6c2eb8653070e151423383fb08b6185442381db03850df6041852506fa08b43588277052623f441c86b50d1a1a4c10f81e30d3618a438187810a8a0e9422d81db07f61852304c5250c3200121bfc52505ce0924002853f09e212dc246856703c21364241837f0b7e1abc0a7808306fa08b43588277052607ec35a87bf0f360dec43845bf891a12dc189852d07fe0a24349864d0c52194c230851d08ba0eac03c80010ae625c419b437f8a4a120c1898249079a1b3c35d86af0b7e0dfa241c48d02da05d432682870d610dfe1be822d0d6209dc0fd837e85df053c04180c683c314942a2871b0d3e0bbc4494097842a1aac35f870f0d72008c00283d10a22092429286c108b212541ac874f0c120ccc358830f11fa130434686930d36194c2a28467099e05b4241819d03c21e44382809701891c3e12480050a4a0c4c35486b102ea0df435786198a5a1a3434d854708121b3c30c870787361a1a367c3cd0d0e0e6c35d46a991fa13042c346a583f6220a348c65b0f8e1a42347c3fb100108be355822f0d1d02561e887050182031c04a895a8d1f0924345c96b0d7d16fe03880830b7e1aba343c3ff109e14b2326c313096e219449745bf851216fa1fec3fd06320e92321c285025e07e417d45e9879a25d2117c6ab04920014117824c86b31254396424d8d720f440118940845f1494355822f042a001412685e906b214b447e86238d5e1ac42cfc29b12690d6623583350662149434686930d36194c3ee85450f4e102426d84bf07820d6420a86ba87830f341e045978a6e161e34986530f4d144624484b70a2115a60ba837c8a830a1c485452d85121c1a288c52505d60bbc40b445f873625221d4c2870e921a34318869b0fda23e42a2438987e214e21a3c48b07510cfe26a8866842b085415586b2842b1aac14f821485e30f8c06842af85221ac210ac2490e2d06ee29285ed0dea1e040dd8536800b001435e41ad826a1652080c5f70dd2078c0808778809712841f0868a801b087c35a400587ea1494173853f000a092422f81390ad206b438f87270812103c12886b30d621aec15786c1001a084410a859f0096190c32686450d36161437a8545017214d42678085095a1b3c28883c907860d1c19842af87ea14941c4883b0d1e0e02006c5250e4e103c35d86b10826102429f82e70ad200343608211042a0bf43668677010a0f241e183d9092a0d1c31142158bfe1a1c2cb41ad800a0aac12886b2800b14940d6816d042a117c00289690df209dc11682ad81021aba002c16d07ea0a7c0028277045a1c6415386b4800b0abc15682ab053e04e4292866d0e3a1acc34686990d2e150412082430cb618042c28649010a22c421c80b900aa00142c4833f0f0908561fa81ad02da117c125890505e21acc35d8413081a1a94296828704fa085435a452d82720fd4292866d0d1a1a6434b869b0c0219242a282fb0872075402a852d0b2a05c42c346a588120a7c1748541048220243368177030e060c34686bf008e196c22c847311ce248424387890d81117e173853f08bd06b629f82e7035919de0e881d51149188e29285130a2a133c256875b0a891436387877e893b027c1e143638a4a17dc2fc869b0dea151429a84cf0ea106b600681ad04920d8c14f82ab05d21274359890509df202c35d449d84921a94029880b0d510d8e1b1845f027214941fa82870e4e0cdc33684130d321a5c300864905f607d40fc862286c7092422f813904961acc29283f50e4e1034209821506c61ad210ac3f5027214943938413081a1ac40ba8291045a01c410a85f90d3e151404086af05120bec0ea864512fd08561fa87410cc20a242568933042a1aba22fc00d0d550d8e13e866d0d1a1a6434b869b0c02192422f8544835b00342b481ad053e0aac1b181b50d6626041ccc25110150d8e15382ab053e1aac35886b50d6605d41488251045a01c4121876b010a020406487a30d5e1a0c2dc85a8835b06b438f86aa835b1aac09c852507ea1be437d827704fa1ac435a86af02ea06b4321864d0c8a1a6c30086f50a8a0bf429a84cf03e612b4499879d0a22143433b8398835b1ac41fa85250e4e103421c837b06c60e2436082110b2e127434f86f50a6a12b428881cb0a2a06bc0d6849109dd165e29285f70bf21a6c37a87fe87131494393840d071212dc2cb875b8eb614d2311c57b0c460fd429283ed08720d8c392838d09621f7e18987d58faa14d21b1c4bf06c61f7a38fc525050e1be224ec71f09391ec60cf81c28f1b24743c88192871307fc1c487b105f91b4628d86d086cf01b4139436386c60d9c1c345978a8a165c2a345f5916624f22d2c3ff0df508562fa82150ced168618c83ac87030fcc1c084388b2f104c44c452f8a5e1c9444c845b0b2d))) (q (q (ReplayFast.packedGroup 6 0x1ba434d886d0f75120e1e58330868b12dc4a283fb0b8d0c5e278804a85fb1afc179c18704a21eaa07dc0fb01fa146c11a42ef843e14c4241891085db0e6c2bc409783ea0bb2039c073012d0bb614385f4812f0c5c04b42e984a617a214ac2b50e250816245874483ff0a5417641e1852a07820f8c02112ed06a60ab860682cb0a5c49f416190d208d205ac12b00ea02d207fc3d105dd012e02586c081ef0814023409b826a07fc17e404b805e03fc2cf80a90c9a1ac435781750536026c35a827d01ee1acc10f85cb024a04d40b086e903c6012c48881650f0105862fb868d05d1012e10f852503c61a6c13287810fba1514411804a81ef094445f409b805e167c32686b101fe02a4357829b0a7e0b9c2b3800504c20ab42d1893310e6078404d848709121afc3f48143030a07c423e409b84a21acc04d81610a4a14d41f8883b0d6600bc32682e709a607fc0fb82f309f603dc351869f0b0a179c32881a909b2126a07bc6bf0a4a14d41f8883b0d6614fc3ee85451202105c1a280f70d76178417186db0ca206142e387310d7113ee1f885250dc21164351869f0b0a179c32881a908c2136604383a3874602d2269c3f10a4a00bc40b871b09a6136431d81ad05fa17dc2fc85fb0bfa1ba432885ab0cca126c1a284fb0746013c05d4161805e193429280050d1a1a6434986950dd218c434d86010c1e194c33287dd0dc2151420486bf099e144427981610a5d144617e851109f5026e292802f0a6e026c49d88910d1a1a4c35f86e90c621a6c3078545099e13cc2e7852f8d72124c406852f0d75167e2cf80fe8d170944320c29b0c81167e15582a7053e149401786b50d6609442cf87b30d7e168c143809a8b471abc14986b1055a260a2cfc12b00ea0a241ff852d0d3218042de82ff01be07ec2b4c0c90ed61ac207fc02f000a10c430c85a301fd150612e856881ff1aac34586b504fa03fc2cf85410d61167e2cf86ae8d171abc14989350d6219360fd89368b471494017828907fe14b437d868d0d3204bc09186e90d361804370854505ee13640fd86ab0d6215f42d185c90c9a1acc33b86b50ef2244410f88f50302059c33d467782ea0974148836e8c9b097434542ef80460bba320c175117d1866155829f0d561acc30ac2510e2d18261fd84bf0a6917761cd879f0ba21892257c2ab0a4a00bc2d685f70bf21ba434d86f50fe208e42a288cf07f612ba2d6c2ab0a4a1e4c17c86770b59139e26084e7024a22422e8c3250c621f6434845c786261234466846100ee185a297c39b011208e43d683b4835300fc29785d1035208840b2823289371184422845d0d9218ec2e38180868b134c44c863b010e171c24d8234835b04940d6416186261e941a28461002e1174000409b89aa12dc292804d115a0cfc34681ff03ee196c34d87830a8a0584155809a8b9f0c4c10a80ad068916fe0b6822e8b5b04d43664511823e1da2273c0890556149449b88fd0cee07e4346857d0dd217243dd849b847208840c040518556149401788a30c7218cc38686010dea1a8417b82f9009a19b43ee8545120e014424d868e835715cc2b885cf04ce076c0d544af83ba18520bfc12b00ea05fc296449d824a20d2241c263075305940c040ff8a4a1a3434c869b0c0215143ee82f705f2136407f81ff02790bb606b81e101dd0ba6292883b05561e4c4b082f90a7212bc0ff8125113d078620084030bb905fe2d680b4815304ac2d240a18dee14b204dc81b02fd025e0168171002e004440a402f812e0784360852504961acc124802f0922061c1208245123a0a7c0428791032a05d43d586b107521aea017c09703c21b0412586b304921afc05486b9005e02840ba846d013601bc08a82428143025c35f802f000a078436086b90722125422c852504961acc12486b1098223f434686990d261a6c2de86290ca6241c1768547081202840b6846706320c7c17440a188da120c35d83cb01420f0a241c287073623dc06986ae88db12543c8837d03060652069c09b01a601ba1bec4950f22235c02342ed8d620a1c12586b304920a7c15382ed04821ad41be84638d5e116e149887286fb01d41ff80df0fe6032435d82751012079c3f587910952143a174c30f0d361ae435f852505d20a7c2a2854709b610241be837f879612721bec30f0d72149435d833307361054400834f0c8201240c689390d690ba6120880b11f500be04b81e10d821ae424a852504961acc1248071045600bc108874f032a00840c18081008e1abc034852d07fe090c349811d0c520d243f986ba805f1ac414386b1012e149447e868d0d361a4c329862900e2092c17485450a8e136c412837d08da0ab429288fd0d1a1a6c48386990b7a180409583ff0c86038c06f802f020a24221bec4c108b2118c230816f0db10ba6125837d0d6502a604b86bf04920cd418986a906621ac40ba80a9045a0a4417440a981520a2415640a9812e092c35980a906fa149404b80810d5e01a429688f70d1a1a6c41940a984921aec373817701510df6124890285d30a6c35a88610d5d078604b81e10d7213c412586b30492001449982e90d7e061c249894f048a1c4435d86e7010a0c8c3f686330dea23f402682eb8d6209dc4c142e98912144417482ea83c3025c12586b306fa1afc124818704820a7c27885251266120c24681e109b2) (ReplayFast.packedGroup 6 0x786262853c82cf059c11b41dd8fd61b0c0e8c9150aa906ae14f81ab00ea0ffc35881d107fe01d4296876b0192037c2dd86290f9507561ff85b90ad2037a0e8c6990b7a037c064876a83770bfc2fc86db0dea1f2c296417f82fe146421941ab853e03820bdc7410c8a22a209ec095119e1c941fd84bf0a7904be01283690e49038607080ff90e61aba062c6f5012a14e429e87f10a4e0dac2ba40a987f612ea04ac5290711014611181a30f01012e010806680730944236402f84ba1254011874e803f08cc11a817d02f61f22004c3cb09a6022435d4005800a0c5c360801f0722002406283af079603fc01786b3049602a435780510d6200e40ba829b0d6a216c02586bf065a138420f83608097087c13e83170d821ac4108801f092a002412580a90a4a012c2fb85f906c61ba40f186f507e20fec15988da8097087c13e8009049614943c982f9105204d402586cd0d46073c2f5826280a3002412583170a4a0a1c04a8749126e07d40928135035a1a3434c86930af61a6c30086290ce21514028835707e20e7426f84590cf6088443488a1027900be07f801f07960ebc18b86c100121d2c35f8459005e02a43578251025e1ad40d586410d6106ae13e802f0a4a00243a4893703ea1a6430082f900a206b41f8839d01f504f618f8772825f09441498777027a08ac23640ff853e0aac1cc86b2818b0c5c00486bb005e03fc35982ab0112031401c86b504fa087c3bc88590dd2105c2fb85ac818b002404482ab050e1d24273868d0dd2126c062846f047103fe01783170d82007c0048251025e02a43578081027a03fc358829b130503fe35a827d005e002405486bb0a4a03fa09ec251124e0a4c3bb80470fca035c439823f00dd04be01780090a4a0a7c15382430d6a0214036817f04e2048e14986ae8203054c0ff40ff8e9224dc0fa868d0d321a4c0fc81e30d36180431487dd05f220a420a81ad0af616c4067839b04ce09a40d388a10f6903ee402867b0446228203dc089081e01ea078c5250b5d038614982910d5901ee2f187bb0a1a2222028c5250df20be417b8125026a07d42cc857b0c7e00fc20c879880971b8448386cc807f131425a861c804b0fc41ce8804803f0014218803f0d6a09f415385250d72002418b831310c220e401286b30496012c0288125026a01ec49d8793097e12c42fb87250d36241c00f407b862e09f4153852501c2007c34687490c12233c366857503a218fc20c829480a3087c13e82a70a4a224417c84bf0201012e125827d062620e44308317054e0224028804b09ce20a42574025804a0ebc128802f0d72002418988610d5e09f441c82a700f620a417c82f7026a0bf4070c3170a4a116424586a90d9a241c32f88c680f7149400485f70bf217ec34d86f50b561f743a48609119e1ac42ba8175053618fc116841900e2209a012c251005e1ae4004831310c21abc13e8839062e1b0415380a50d760e6c3c583eb009620a417c82f7023e04d40f9807b0d7e13ec0c386cb00da1b9c012805701d901ee18b852509161aa419286cd09ba074403d404b873614942fb85f903c61a6c36d86f510961f742a287330e92105c03b81aa807f1ae402586b3086200fc01cc6b105221acc1558009049614fc17380a900721aba01fc2ab0012092c292828711fa025432689370d1a049409a81f50d3600fc2cc87dd0a8a19bc31f86a909ce137c1ab841880971ae407880e1009503e622c888e81c3094400482f30d7e1aa401780a90b45012e35c86bb065e094402580e10d7e124438840f184a21ae414f84ef053e144435f825101c3149418986a90e0e168a01cc1e10071031604486e90c62229c3dd4095850e0c6a03dc4770a8901ae03f80c0803f087c37481e30d3624443c0854503ba128417784df0b9a19c2004c6ab04ba002435a827d003e1acc10f85250d560014218802f0c3201ac03d8623098224dc47e889103f207d40dd868d027a17e40f180f880f709f410f8525005e0c5c2d2852d024604bc34686990dd2078c34d860112221e042a2879303a21a22035c01f0d661aac002861900d61abc31180ff00f5002600f86b30c320022046c40106c1002613086ab000a10c4017808d08d600243578083029e07fc3588287098224dc47e889103f207d4346813d0dd21a6c07d40098a4a0014218802f062e0a242d283ff0a5a048c097868d0d321a4c34d86010b7a18a42a285470f2607542cc803f0b2a18fc2da866f09be0d5c24f8419073619ec43480d100f20eac00480e0811b1aac18b86c1000a1afc03586af0106053c4a6833303fe1ac435486b900460f441ac406b8a4a1aac002802f0b4a0ffc2968123025e1a3434986e90d3618a42a28547120e136c204806b0d760f34309407b8d521ae2035c595073601ec0468800803f1aac4b686ab000a007c17486ba803f1afc00f86b50a621aac1298005012a01ac126409581e21aaa00fc6ab04a625ac35580050c32185416982530d7e007c3578083012a1ae4035c6a90c45007e355861505a60b5402380050e0a007c35d852500d5007e2928253000a02641e680c50186007c04183310d5e0f0429684090eb903c6002806b8736094c12683130d0d00e606b887304e607a40d7814305c603c40ff811d007201ac1b0451184a21eca27dc25111191366128824289a7092c2ef80b48937)) (q (ReplayFast.packedGroup 6 0x1bd43328095071611d2054c17f0d5e006c17b81fb03ee02542c486b10d32094414d8585016e08b2050c01b05f217e42fd86f50b560e8c29e409b8036196432986010d2608ca04bc0970012006c35e86f90a561ad416b8398812f00242ae8423108622f42748955011a1abc1ff89570eca025c1e580a0812f01d419886b907920c4c04280b5075902360a181c5011a1bca004c0190d7a108c00483af012e11ac3fc89330d661b0435c801b0626123441c80a90bf2183417c896101360494195813d06861a4c34a80ad0dba18a446640a98db6194437a80a90b8d025e0048423003624cc35986bf0d82122422c809707960f0c04280c505f20bdc4b08125035a025434686930dd2194c0b0831f08c103162fb85f90dd21bd411a851b0b5d025e35f83310d720f243d38597010a1b443274009818a255c04b855d09e20ebc35981d30011031635e801980321aca04bc55d117a1d942748097018a050c357409789d2108c2ae83310792046402380970d5d021e03a88d4809f1af41fb808703aa01d4095801b05ce15ac0f4817b09e217e431985a90c8a102417d843906f601540dc86b505ae20442888501009d06e603a88490a561f0c34686990a42078c2de826301c604840e781b90d99013e35e8075025605ec1fb8249014a090c0df8399010a18a435d80b30d261044009804f047b1d3c358416382c6098a0eac075003604ac17c85f9047a1b0437a808707fe212429e86b5097a0b5c0ea408780ea04ac00d810705f217e411e80870d8108f62ae81e880cb1394248879100ca144a115c3950f1d070e3d586ba816b189c05a40df8d7a01d400d81e90bf225f2068c2df038502861e1823d047e1f9200bc0170791000e00186de810f04ac00d86b307fe0be405085f70bf2146c29385290a561ba42dc86f5046a037c054808710ba034200bc4830785002635d86b30d6a087c1ff86c1086201d4095801b000a0b9c11588bd12ae13a435f800905c20e9c08886250c5e031437485850d72005c05d41d383a61aec11bc39b011210ca0e9c3ff0d8201d4095801b075e1d9445e89570ece133c35f8049001210cc1d380870c4a18bc374865b0c0216142de82f50176038c11b86cd000605f400f86c903a621a4302423787fe01d41d386250dd2012426087c50a3600b400f40098846006c290823709a60cc40428009078508de00d85210792021426940a181420be2097c2370842109c0238791072e19fc1eb824b092a04bc271867906f20d820ffc3f30b4103162ae83910846256200cc1ff0189005e00c8017003d098616b845a820b14ac1cd8089043e08d442c861b0bc217b436d8263020a0992126c1fb097a0bdc2fb85f90dd21bd446487ba8207228441040fb8a56006c29b868d0d321a4c0f186010c520be417b8829026a07d40d685b10206098c133851f019e0fc407d41dd82861bcc20081dc82d3121c36a410587c204142518169083618f4450882a8497125436a4237905e0f5c228423385f20bdc092809483ff006c09c86f905f2146c37541eb803617dc34682f710520252062c01b000a03120eec55309c60d842018830818b04e41fa86f905f2146c29485f70bf217fc37480c50c9208d431f88ab010e107204bc1430de610040e281dc812b02a404a867c809f013c04a809683d31d0435e40df825601d406f41e7836a1faa0f0c4ab03d613b20efc39d074d0776271836083b31e7c43f845e83a711e4239833b064d059e450886902ce17020e2c14308061bca0e1c55d0aae155421389528037006c00286c283770d8426c80ed808e0214036806908661abc0a18403006e03b200dc01b0d6a0a8415282a3053e1ad435981bb0d5e01d442483ff0d2618a43f983990d7506ee35986b50a5609f417380a503761af409c83f50e3a14e4204868d0d26155c2ad86310c5215ac281850109ca06fe35f82510732090c35d83d5066602141cd83b5074a0c94187834b0d7106ee35986b50d1606ae06e852b04fa001405286b107321aec1cd81ab097a07ec29b80310d1a1a64318865b0c020bfc1248241048605dc04285110d7e1e1c204855b099e237a0d5c431122a1b042ab85550d0a13a4271842702860d84023838f080600dc22b83d7025f1e4402540318a5609f429b86930c521a642eb8135035a163c08181c50062001a081c52b034e068c450812e80370a7c00d828705120382027c3fb03c100c61fd836d0749001e0e281c3000e00c200dc29f003604ac231401b84c20a7c00281ab02060924125810708c601d41ff81bb0e8205ec2d48645021610e412180850166013c15f81df03b20ffc03a87410c8a10e42d480b3009e18cc0bd81bf07361fcc205862d0c5e00fc2de87ed0b16038c19c802d003506fe03a8005037e131425a81d3012a22ba0e9c6990d2616f431486830f9a207417885b7007d06fe1ff80750a7a18b434986950a3214741ce86290b3610741b285f08377001414f81ab0206041c231824907fe01d40da829f03760e6c3f9862d0c5e12f42de80df0192077413a41bb836a0a7c361875f048208cc0dd806d04e906ee25581e6820f092c359410383fe0ffc03a81bb035607e40ff83ff04c2040c0f4810702fd040e0e983ff00ea1a642de80df01c6040c0df85950b620bc431642338d7a201c35d422b922a1d9435d41ff853e118a0f4c095012e) (ReplayFast.packedGroup 6 0x191a09bc3f103bd04d62af8556825f19542d741058a560412095c3f50e850096294802482531ba411d4125860e0c3410e82c4820b0a044a341038252038a080c0cb04c903ee1fb873e81eb0c3418382cb0e6903ce0c188dc81db051405f40e181221d7a06fc6530175034612b809112e6180a062c2650e1214da05dc4b7091a118205bc0930789025e1fc8096816b0c341828157058902c629882650f02032c2ce40af8bb21bb433340ad8986071c1b68468815314c442040a38a561c0a050c077062901ee1fa8525081e0e6c03d80890afe1c8c15e82bb026e18e431985950bce1b6c3e6807702cd027e43c853a81371ee429a4097897a0a2c29e4095872a144a046c2c30c21022e26087de810309043f282de80cb0adc13181db0a89013e1ad835f0999012e0478746806f0ecc1d8808b0d3900d6248863480630614242401b80da02fa00cc2a903ea2212003c18710f5000e00286c30006001c0838289003209f435a401985ae118a00bc18305ba091a004c4e5092211f2003c00304ee0a24143827d0d5e1ad400480070d5e1ac404080a502ea038416d87670146083c340826b00dd002616b8872800f000c14486af04fa1ad414386b1010209dc00d80a502ea038416b82d90ece1acc01a820f0d0207340d7826b095a03ac079814300ba0fac3fe83770852132c0038495032e213440740078d720f64025831307861394248808508fa05dc11c85e10db61bd43fa83a480070014361801b05ce000c1248107001224cc36080070d7a15ac09c83f50a7a1a3434c86970cb6180432482fb11561d643d781f303f6102427986b90d62155c0ba82df0042064c0bb818711be1afa003c00300121b0449981070036005c1cd862d0d5e1a2c35881fb00320b5c16f86b5009214ac2d783370d1a1a643498125015e078c2eb862900621ccc1b481a1063e001c13188370b21006600180090d82005c0838933073618b4357868b0d6207ec00d851108c61afc35a84890a5619d419b84d7024a06aa00bc00300121b04499810704921aec21184ef05ae1ad4295801706fe1ae200bc48d062616bc34986530c52085441c885f07420d12004c003020e006c27880090d7a04e41fa80170d760e6c00c804f0d5e1a2c35884c10a7a1a6434986970c0218a432482fb074a22ac21c81f503f20c6418984110f6d006600180170d76002435e83f50272041c01b82d705be1ad4295871d0a72102434b85530c92139421c86bf06f6006201bc557081223fa00bc00300121af41fa813909e2041c124890f014a1d5c17980490082086c35f801707320b5c2a7854d0d6a012c295833506fa1f9424a83950a7205b40ba81770a1e1a3434986970d6212b4324816b070e10e418c831f10320e3200bc003020e092448782f30d7e11643ab80090d7a0fd409c80a5006e0b5c35a852b0e3a14e4204868d0d2e154c32d8649099e10e41bd804b0fca005c0bb832308f1012e1ec8950806f000c0838249121e1d5c00486bd07ea13642ab83bb077a10240f888ab0d72191418987f08013041c124855d01a201041cb800900321afc0c3806480330e6c1d7824908d60ccc00b86b9064a122c18985dd0ba202c43058342802f086c010822b092a0dd2004c6bb0846255c04f80168007000c04a80030012006c36086bb12660e6c31686af003200dc28882d70d6a14ac2d786990c020bdc0fd868b0d6100de35780090d7610c400d80050d66093408286b10d6a020447781010ecd0066001893300121aec1cd862d0d5e1b0404d86bf08b212244748461063e006401b862d0a5607ac381822301f6000200cc09b0f4e1ae4244845908c2002435d839b0c5a1abc218801b000a1acc126810501121ac435a80a111de1d9c08f8393041e00d402540038006006c35e80df0df20064357852b006f098435a40038006124404b86b30aba000c27286d501a1000e04b86b301a2010c2ae800300ea1abc0ee800300ea1abc00480970d6603442ae80a5084200dc2a882d70d6a14ac0b481530086157434586b1025e092c26083eb10c61ae201bc0d100ea1abc0a980710082010c35d839b086213c400281d109c60d8407680370806090c11280f480071afc22c8009012e1acc068804300921aec1cd855d0152210c2ab808d05ae1abc35a812b07fe021c29587c50c4a18bc26084bf0e0616142de82230176000c07140a98012025c35980d10082010c35d839b084202a42718551037502a600486bb0d7e10240ec86b9012e1acc068855d0495025e00486bb0862006c0028237020a022435786b5015a102439186390bce08e40bb80970d7e13943f08930812f002435d801b046e1abc0028431020a1ad4056840910b208841cd87230c661b6c08185db011218e42f382390dea18042ae8427012e054c02180490a3613c405280a900ee15cc0be849d025e0bd41f58203098214ea056c55d1086154c2ab84e9011a1d9a054c0890736006c39188590b4e18e431982210bce1b6c081823902fa06b204bc0470ece23c2004c0970012025600d89330d7a04e41fa82f90dee14f2004c423012e24cc360809b00121afc3fc86b90626123441c84610a2e14742d7877b0689002604b86c1013624cc211843100121e9c35c83cb077e0f0c19180850912116404d8461063e0c64474816d0f4e02840928135015217dc2fc85fd0cb6)))) (q (q (q (ReplayFast.packedGroup 6 0x14ac14082550b5e2434349816d0c521f3c04386ae827f19a43af40f184660bfc18540e191c603c206dc30305821ad2069c9250209034614f82cd0ede1b0a040c233046e020436140918982246203ec07904aa01f43d586bb02ea1ac40b68007049e1b0c49585c5048a1ad4164808505020da435c87e5010322b4360407d80f2093c3618255002e06540c984870a4a01f40b2822d0f9e1ac413b86af0b8a07ac16480210d7101f612a86e6802f002c355801704aa085c10388dc80f3002c02dc0170d55001e00586ab000e005e00186b6800f005c00386b8802f061c0d585c504aa0b2c16487350fc5001e00586ab000e005c358805b0d6a09540c381d3059a1b0c298828100f201c403a86af0b7e1f3a03cc25500f2195c2c0879f038501e6189848d09722334314869301e1005e12a81870dce0592003c6c1030e09443d580170d6e0014361800701020cba00bc83f03a20cbc0dc400b80f21b040058187107e0342005c0790d82002c35c849501a2060c03e83af02ae06a435b80050d86095c4b38791008e0e540ef809106420bdc121400b802e01e400586c100fa0ebc35881a90d6e00143618257066a0c9437881770306176432e86630ca218dc1cf89670f22011c00e82e303aa0814069836480171b0403e83af02ae06a435b80050d86095c05686b90016180c122801d010a1e340b6836881a306a435b80050d86095c37e8602815b125406d400b82ee01f435885d90cba198c36d86510c6e0e6c10283130f3e0d9422f84c309660e94005816f07b61b4a03cc1a90d6e0014361825701c2005c0d486b70d6a01e400286c304ae01f4301801d01221b941218187053e02444ae86af0dca05dc358827902da07ec25c848900fe02fc08f815905f617dc2fc85ff0cb605ac2e986510c92237c0e380ad07de134401686d280f3005c03c81a90d6e0014361825700fe034414e822c80f306a435b800504061b0a00bc01700fa0ebc0d486b7000a0db4361401782ea06a435b80050d86080c30182d50122005c09f86af02b2095c1fb807d07361ad413d83af0dca061c3a681b506fa1b0422c83590a5601e4486867b0446000216ac1a90d6e001436182570122180c00e874683ab11941a3816d1195036e01182a305f9030e2b980790dc5026606680cb0e4901f635d82570132075443584d900fe060c06183cf028a095c06182a9013201f40378895022a0f9c16a875f01b504be2448459096e14ac097846086db180c00e8257012225ec03f80bf05c605621b5c1db0ab50da619287ed122e0d9622c848b123d0d8e39586b886b708dc36043598d6a1aec29587d086af05640a3804684d7056413582c2869707e40fa857c868b0a8c401431b84be2312069c00b01a5019e12a821900ce08dc1824067846e0c6a02dc255030e24aa01ec0670a2a0de401e405780b6015c1a7434385921ce4494433b898214f219cc23704250cde24a826906a90cce0c2875481a7130c259816f0da501f6048807d12e6034c02341e9848e07a20f9c79103e6011a198c14904a60b0a196c2810dad007e024801e8657096418283070ec21cd2193c02300fe259218dc2c902ba03d218bc259060a0c1c0a48734839b07340e580590ea50c56144870a85ff05240ae804685fb09a41a942f985220b0a177c49505dd0bde28a854d0a1d0bd63c8851285ab0f9c16a42f384820aa41df42f18552184a15ec2bd00c60aea177c2690a290ade151815b056d0ba613f80b080f7241403d40c58a560312032c53100c903d612a80f485cf10c42b242e388620f4a170c43107b10b7e21883d482bf10c40af42dd8862101216bc4310ad50b56218842e85a710c421642c388aa1af215fc4530d790af622886bc8577113c35e42b788ae1af20acc1590d7905760ae86bc828f051c35e414982921af2159c4010d790aae22686bc82b7056c35e42a9879a1af2153c3cb0d790a8e1e886bc8537110435e429588961af2149c4470d790a461cb86bc84fb110c35e426b87261af2134c3910d79099e21f86bc84c310f435e4253884a1af2126c4450d79092e21386bc848f108435e424188461af211fc55d0d79053e0a786bc847310ec35e42378ac61af211ac4490d7908ce2b086bc82ab055435e4225835e05a2107c439086e015444d40f7841e03da05dc62b0a2e1b7405d422186260eac28e80ba843b083414b86ee842b06bc2f2420384ae03820fbc49511b1028e10f80a2816b086405a40b7879e02da0f9c01d033906a6048807f04a606a4164824283a3061c12a87e5059207420f8c3ff1286021a0f5c3ff10e902de0d780b683d305842a940b180a202c20e0c2c504e106f60e081bd09f1078619287ed122e1e9a058c27f016103f620980fd086d077e24a8395116d050e28d85210f89026e1fa848d062612dc0a185190a3a026a0eec28d0d69076e23581e0806b00d435f403180621afa004c0090d7d001e00386be83b31e5435f41d589f61afa0e9c5110d7d07463d986be839f0f1c35f41c58ee21afa0dfc80d0d7d06ee3f386be83731c4435f4185830a1afa0d7c32d0d7d06b627586be830f061c35f41ab89261afa0cbc48f0d7d05fe235880e82fb11fc35f417b88fa1afa0b4c4810d7d059e23d86be82c3139435f415788d60cca0a9c46b092d0516235833082870c4c1fa8945027b1cdc1d24139851a) (ReplayFast.packedGroup 6 0x2462032c2b503c61a6c032814900a202a40d3856f0cd50ace12f814d06190abe1e7815680ab135434686950cb61a6c33286c5103e015437041b987360b0422e81b881a70ad406942a58f2222e20afc1cd048d037606e815e8077037401d40eb81d61aba077c0ef0d5d0a6615986ae8283050435740e981d21aba073c0e70d5d05460a886ae8297052c357414d829a1aba13fc2990d5d020e04186ae81cb039435740d581aa1aba06bc0d70d5d09ee29f82e684d714fc17242658ab61b0a127c5530d85092e2ab86c2848f155436142438ab21b0a120c24b0d8508ce11986c2847f0b64361423d85b61b0a115c2d10d85086e16786c283d710ac36141ad835a1b0a0ebc2c70d85073627486c282c3058436141c98a9a1b0a0c9c54b0d85061e2af86c2813309fc04c403f850200fa00bc529002d00f613f803c82d70a2c0f5410184f60402065c3f70195058e151816a801f05d400740958436025203cc21900f104e6151826a825f20fc199406180c20732095c1d70751041e08386b6822b1ae4355832504860002081c25d03561f6a080c2a5020103de12386c2819f0adc0c340cb80ea04b407140b7847e1b0a04fc8790a6d00d612086c28063086411b828e805f01940678264803b087c01e810305d1003e10082070391002e1968000801302dc35d400184ba0024360801d049e09dc10086b7055e1ad400586b30542087c295812f121a16bc007868d03c6058c000401d80fe0bac03f816500fe0024360800b0d66033435b86c3126608ac0ba81930d5e1ad41ff821f05420314064806f0126023c35d803101ee011c05d801d0d7206ac0ce4009805e01fc00481650d6d002600286c300fe002c359822b02ea1abc11682af0d6a032c0048035107e0614197823d003a011c049842b00de045404f40cb87fe001436186b9028a122c06582b705e604e435d40cb89161164295831307fe0a24099812b10fa20e43be868d0d2e12c425f81e30cb6192430e876d118e0e14065857a85931ad4295839b0582002c35942c1843e170a05ac25b01690ae614086b480fb0a3403e41b38422081c0d981c8856f13c411b80cd122909e635d86b9064a09e214ec1a3034e1b4a14bc3570552258a147c15b0ff5026613188d30342026213cc45909160c4c1a040cd800a1ada01fc52b0bde1a4c13182650a76068406680cb007d095e1fa853c83d307a4361408b87ea022a0a7c14f0d5d09560db841309e9042e00e888a80ab042c02a41558bae1ec2092c1550d5d025624a809480fb08dc092807c84a30a1c19d424f82ea0dba122c5330c9505e60bc8592819f033c2d88594807f15ec01f42438626130448d4125858a057409240918516024205ac28d016908760c4819a81eb0c7c07a413987361164189813910a5063e0c786b0839b073435840f781ee1ac20dac21d0d61023604686b0809f06d4027422b8a821ac2017c02f0d6105960b286b081b306d406c421384261ac2111c73b0d61084639786b0841b06d42664207841a1ac20d8c1b50361072e0e586b0840b1324358420384221ac20bac1750d61080614b86b0803f0a7c00f82c483ab214429d41938cee1ac20a9c193032a008c0a941c983921ac20e9c15b04b6074619c86b0838f001435341c38a460ec20b5c26902d506e604488a10651064615a8548831f0a7c15a8305051e1ad20c3c269056d060e145862c82d70d5c1614149843e0ad43c0413f87ea14d206fc3130a4a12dc4a285350a3a037c3494139864a18c432d847108bd04d614786b081770e6c18983a501762512046c28f0119045e2b7882c81eb1164189831905d903ce206854281e3001c35940e182b6036e03f834481a30a3419540b187ce045c1694037913600da057c0930181027e0b0855a81031cd40c8804a80ab13e402a84f680fb08dc18383050292082a03cc23705dd015602a8200807b00b4015821f016100e614f82b503ba0c0a00bc01704ca0f7c1f1809e802f17bc0f185c30d1a0f7429d4007800e005c03c807d030603c436180af05fe00e40b68175031a063c01e803902ea1ac403c807d030602bc17f8255002e09dc14080da807b095404088ad061603d436082c905320a4401e403980f201f405780f10d8605dc003800b0d56034435d81350d6a03cc01c806701c21b0201cc0f304aa034435d834300821b0c14b82990d621abc42486930ca6038426086c10f4e00e435c40d18d8614941cd80d104ee0a6447b86ae81a31b0c29280670fa624cc0f882ac815f03c4361807d00f20954003800b01a21aec057805304ee03cc35a82c10be502be35d815702ee05b40ba818d031e1ac426080af0d720b7c1a840d181e21b0c09a86b50a6201e412a83430092001c03e817701a205b40ba86b107320a043a4845909820a7c34686930d3605ac32982b90fba1514233840d09ba136c2be8725063a15ca068c2550686010407983f50cda1a3434d880b053e03443ee86c1081200e40a28894826b01e4160839881e301e4166839901e103ce13b8283055a1f4a078c0f3026a1024020807904aa20f4042801700fa060c16680f1000e05dc35d806d00d20b4c09c816506be06cc09f86c10abe013c1db822b0d7103ce03c825501e601f209ac079059a04d403c8007059a1b041b58399027f01e40038255107a002c35586bb00d204fc0b286b50d62)) (q (ReplayFast.packedGroup 6 0x1df205dc3f504a21a3437480f10106097414384c10d8208b40b6800b0d6a0a8410f852b018a022c06486b900de008c24a8085011e1e440cd81770475002e04180d901ae09c4139823d047e06c4023835d02960b74027400381e21adc00186ab0d6e04540fd84b9006a097404182870176048c35a82a1043e002c1fa809b0a561a34349877d0d721ba40f1811f0276049c0118263018e02fc0d081a306c602142be82c90476172422c81808177045435b825d01060a1c0fd84b9006a08b40b680bb0d6a0a8410f83f50a5603143be85d50192047c01380ea817708b40b6825701ae1a640aa8272816f04242088786813f0fe4144853c812714f442f86930a2e1f02024c07507fe0c4c0ea40358092027c01a82330495012604f829f03ae08ac0be8735016e012435a80f10466096408582770126080401fc4c1043e14ac03a83ff007e14ec314868d03c6098c0d385a1013102de04f81d70d6a14ac0be822b0e6a00d411986ab04be0a3c09c82770d7202ec35d839b062602dc1ff80c10982080205bc0b7013d024e11980928177027c01a817d046604e435c822b0e6a0a3c13b825f03ae1ad4295821b05520a5c0ac82bd00e21b0449983eb0a761a4c3148653044102de119822b0e6a024a01ac09f016e02ec01a80db01ee14ac35d8091013e090439a8233024a09fc18440f78466034435a40db813e02ec11981b4817702dc1208035013e1cd411981d70d6a14ac06d80bb04921aec048809281b7027c0be823301760924100810a8177027c0eb86b5053e02dc01a84090d7603c410f8858816f090404f8233017602dc0ad86aa8177027c01a824102fa075c35a852b04060a0411986ab02ba130439a825f051e036c35d86b907360c4c06083ff04fd02de39a830b04be1aaa056c28d04dd003614f81d7001a1eea04fc6b703de045410680070d6e0a1c04f86c1122a1acc12e80b707fe02ec35c826902c602b4152815702c102ee35d8335027a070c19784870916090407b816103b21e441b840b78d760e6c260814f01060d1435c832f017603e40e183eb057e0dec13c80b6838704f424580b681f31024120829b04721e4402786b5043e14ac07c8459064a070a07cc161110d0306427853a8177030404281e103d9027e35b8287098207ec12e86bb0d660e6c04f83ff04a202ec34686990d261ae431886010ca6008c07c80db023e0d5c17d829f0426121c0f282648427094434a86650d4a133c13240f980460a8c20480db023e09f439082fb04620ee41918353069a121c07c81aa813f0e6c27882870982053c04183450d720284189813d10720fac1fd804f0d6a087c295822f013e05c430b404f8246013a106c03505e105660ac82f8803f09a400f82ee8407000435541ef80061aaa0f6c83f02c2059a0f4c0831185074e0a7808304ba0d1209ec39b09820c4c09e887482c701140b141d1847a011a0afc23f02bd007e00f82ba82c709040b140d581aa1cd20e3c219012502ce0c3825b04fe0534183830d0456082a009c0130165065e0a88302832b070406a804682370de401d410b82ba2202077c16104c9019e0be8066816f058412740a18d82123435c406b82c2091a033c161030e091a027c0d701dd007e1bb82b7009e0d8425384a9003e019c035824f04ce08e4203805b0246020c1b3825d018101ae35a806b04d2013c033801f06ee0d8425382b7054a0114120816300b501ae25683eb009e131c03386b7050e14ac29d86930ca6007c1bb8361094e126415b86b9000e080c359848b08b2199c10f82a108c205bc0b8801706221b4a033c04f056e0ddc12c80b6809f013c00fc0cd0312007a027c3e5056e042c127401f803e074c12d823706ee0864049804f080d007e08d8979023608dc03584ad07d61aac35c852508b21e9c189873d0c9e195c42f85210dd2160413b80a1075a019c03a86b30532131c15c801f01a1046e41f811a8313042c0a3411b846e042c1bb82590432024c2898407052a0d7c10682128217042c12c810b04ba016a08ac00100b501ae0358249021713f427f8377094e042c0ca81ef000e083416780cd03120582085c20d02e901ae085806b06ee0834000410b80d6001c1248377020e08dc10c810b05fe0a5428982c7041a07b40da410b841a0742035c00704920ddc1af806b020e08dc05bc219080e024e092827f061901ae1bb835f05960ddc124835f000e042c049806b0a0a141c08a811b05860ddc25680cd0d7200d405b86bb018202140f0417d8456086c023406b86be0ddc0358115859a00c2035c2b7000e0294085809300d60dec13082930c26045435d40b7880e020a035c0b70a261e44035811b84720334127406b84920b0c08d806a8217051c0858106828f125413482370e51042e151802306e60cda083c1070d5502de0a3829505e9024e003883f02fa08dc05b82350556041c0e3809300460dcc0cb4093820e071c124810b012505f60f4835f107e001c124837704060b44284829505220a4c1348093059a0c32049c107038e092403f80c1011e024c023832f030a05f2168c83f0a2608640664203907e093c1238261023a0bd20f4c37703d20ddc1068203107e09240ba8195030a0334167c2ff03a107a605b81e906c10b36203827e8597101c0a7419784d2065c1aa42c7892a08340b280bd04210b0635d86ab0a4a) (ReplayFast.packedGroup 6 0x31400b8051005e15c40b8831f00ee0054014801080171b040788003000a1adc005828b07f2149429c868d001a01fc260825b00a6002435c808b062603040b681710a4208b403281dc801b130412d800300a621f435d8363064e1ae2005c003000a1adc12d827f029a020c116816d00061494260825b0352086418d80f1007204fc045868d0d721a6c24a80230ec6031c00440038032000c0058201006a05940068071030e0fd436089330cc2191442b82ad025a0e0400d86b503ae1c6200dc3f50cc2191444b82830a561f5c430802512321a6418f85bd0242032c20e858d006500660058202801b05d41038259040206d418681d702fa018402c805d001e12a40d9400b803200d400d86c10016003425c86ab0516025c48986990d261a5c35c85850c5219240d5801392261ae409683f900ea1d6404388a9075a0dec35d8409061e06bc0e28013069d0036005801b0d8203c401a80970d2618a400182590032026c00686b90d6a002401181d7051a09c41d7839b00da02c43e6826500e206b4076400d806a025c34b86490d2618a4346863103c6087c29583f90032026c35c8009073604c41fe8245006e0ac404c400b80361b040018019006a03c404d86b90356002c355800d008e06fc0b386bb06460e6c05586c7081218cc13286f503ae041435a404780961b0404d86b901e206b40e4819300be1ad415c852b020a1a34349863100b606ac13f8259035e0ab4023400d8d8203c413f83f501361ae400681ab04b2015c13282ad08121f4c0df817b0d76062c44e857e80af1b0402580f107ea026c35c800d0326017c02b40478fa60f240b4809d0316065c023405f84fe03fa02bc09b0d7203c435a82b90a56041410f868d0d261ba4318805700b71aec0dc87d080af06ac07881af079216cc0b4400d8356012c13f84b904b20a7c0eb817d06021ad415c892d0a56041410f80c502da0ab43ea868d01920c3c37480eb00ae00340d786ba8017000c00d86c1006a09fc04d86b901e2096400c814d010607a40058023017e1ad40408085020a087c08183030d1a05dc14f81288037000c12c8019030e058441f82190a26019c031805f061a08a40ce40198036000c01a805b08b21b0425c848900d61aac04b868d0d26196c314865311da11840b7801880d709fc07883f500d61ad40eb80fe80d7122425c845905020414295821f01261a3448687030cb605bc07a404b84fe096402582170e6a05f40a0830680b7000c0c3805b0d6a075c068405b806a000c0c382590432012c00d86ab01e2116414583f9025a1304295853b0d3216f434b86490d2618a43468075009204dc46880cb03fe048435c831f0056016c14e803f099e1294158872480b708640c38495012a144c0be837b0f42090a025c27f060a0c340a8817c808b09fc0f4401b806a000c00d80450d82026c35c4045830e02cc05a86b905160fe435a84c10a56161c29d401b808a1b0424484b9006a000c00d825f0352116435980970d1a1a4c32d865311d211840b6816f01ea028c35a81d7015a0a340ed817f04e2054c132873503d602c2022c0030046097c0d48219092a031c00181870432097c182822903ed006e0d4825f0046053400d86c104fe002c0f482b90d6a05b40b9401b8432061c24a80c70615004e04280128007000c35b401981ea204a001c003022a0a1401a801b003212e40fd84f101421ae41c187bc803304cc36086b901e2001c260809f07f21a6434986970c0216143298649008a1aac083831510de225c1c28019053e102407784590916199c230807302de0cf43e480b8808b03c435c86c104ba130404f86970c921a4c32986990b7a1a340f183f902660c4c3d380c30dfe0e1c41f81610d6a10240b68265047a08fc0f9401b80b6045400d81fb006a12e42788003050a04cc16b809f0d321a5c300864905f60a7c12584090e29006e01a81150982000c04f86970c921a4c31486990b7a1804346863103c60fe407886c1066a0a14099807f01861ad4025801b02c200241cd871510de02dc1fe840904ca0a7c17d864303ea1eda00dc6c1092a008c12e801b0f22142c08780bb0e560c3c3d4401b800e1b0424a802304ba066c10e80c702fe010c022827501ba006a025c115000600d409980f107f2130404f868d03c61a642de80c30d6a008c3608495000e0974035808f02be08743c88761009501ae0b0806b025e02540e8408f822a000c01a813301e20fe4260809f0d1a078c34c85bd01861ad401186c100fe001c12e80d904121e4404780db02fe09d40368797017d036600386c1092a008c12e80c701b1030e142852b0efa087c1508263020207d40fc81a301860d2a06dc119022202fa05dc355055e0d3a047c08f017503661fb84950046001c12e81f7043a089c0218045039a03741528243111602fc1bd84090e5602144798434818f1dd410e40bb84ba008c24a819b03321e44113804b021a01ba001c05b006a045400186b701e2020c12e828707ea094434686930d2e1ba40f186290c9202ec09186b50542087c29582630342069c06c86b90046031c3be80db0d760d8c4b240db8f520c6410740c78d6a087c150825d023e04ec09380c7017e15f41b182c9010a172422c812b0475036614383f504a21a340f1821f0a560a8413181a309820314189808b107205c40db8571024e))) (q (q (ReplayFast.packedGroup 5 0x2304038892d02fe003c0e584ad098e081409f866100761a4c34f80e701ca03a4314803907d100360048000801711640018525001212dc2448055027d002600580090d72000c29284f1014205ac00b800b00121ae4001809b062613c405080050d6e12e4092827f01be21541f58693009a0ae4156804e80130044001852500160a2c2d7868d0d36001435b80f1002e002400681ab01c21aac04886bb054e06bc00986b5051a005414f80190e6a094c0e781bf00da079c1364019800a1adc146829f062e00e412683be802b14942a284cf037d004e03a83ff00061494005828b0b5e1a642de868d03c61a4c15a801d007e00f40b8831f002a15da006c0030a4a002c2d7868d0d36243419f86e102de05c40fe8116801303c400185250016004414585af0d2e192434986290d32161425c8053001a06ac00980090d55005e001800504b21ada008c003000a1adc13f8011024a03c400381d304b21aac00b81ab00321ad400d82ad01ae01bc3808270803706ac15381af042a0894116818d06a10066001800b0a4a041415a868d0dd21a6c2a284cf02f606fc0bb86bb0112238200bc003000a1adc12c827f0016149406986b5002e1a6c370829f0072035413840178016122400184d50972193c339868d11da06f402640118006001435b827f001612e4292813f0d2e192434986290d1a1a6c31884f104f603c412c800d0356005c35580a70d7606bc15687d302d206fc0c584cf002202a435a40178006001435b825904fe053402280810565003600186950cca1a4c329868d0d36196c00585250972135422c848911da207c36284f909ee03cc12a400b8d82002c35c800d00061494260801905160122005c00b04d2005c11b800d014a000c29284c100320a2c1ff82c10a760a9c198868d04161a6c078801f04b2051c204807d099e064435a40198016005c11b8259038d003600b86ab0016006435c803104fe08dc05a82b904b6056c001852509820c4c1ff801b001a1aea00dc07f055202ba00cc0cf031201e200bc0cd000500361cd80c080171b040788003001a0a2c3a486970c921a4c31486990b7a1a3434d869507f2002c355812d0a4a130403a81830092032c07d83ed01fa050c0ff851d005a00ac1c6856d0c42187c2b9858302de06940bc400d8006001435b827f0a4a130400586ab01e209641fa813f00f61a3434c86930d2e1aec0f1869b0ca6192407e800d107e0ab4116816d0faa022c0dd830f0d7206fc0d784cf03be02a40ca86b4801b09fc10c800701e2130422c87a70d72125400680d704e2070401080c680230c34182815105890036001852509821ad415c821f056a) (ReplayFast.packedGroup 3 0x1ae437481e3122205240bb819f0422003c0e580210235004600180050d6e002425684b706b605d41038259040206d4030830c8017000c00286b70012081c292800d01e21aac03d86bb002213c425b809b001609ec09f86b90d1a06bc34d816504b201c40c7894b00d220ca008c003001a1aac078807b0d760fd400286b70012081c29286c1002220fc100816502ea09644608223055a0614096806900260b8405e83c30072248a009c37d0692044c08e83028023000c00686ab01e201ec35d80050d6e00240088335028a0b842f2816480231b041fa800701e2000c00286b70012081c29286b9092a08040b2817504b2)) (q (ReplayFast.packedGroup 2 0x5c35b40018012000400180050d6e004c0048017855a0592009c0f1002600561ff80030a4a001435b8009026a1aac103807504b2023403e801105fe1b040f8853500721aec34686930d3618a432986e10442006c35c40138d6a0a0c1ff80030a62001435b8009040605d410080f1040e004429d80490d1a) (q (ReplayFast.packedGroup 1 0x804008816502ea01c4009801507fe1ad4141853b0d1a1a640f185bd0292067c00781cb004e0de4071803b023e010c020826b0605004e0048003000a) (ReplayFast.packedGroup 0 0x2c00680010492000c00286b7001214940788007040e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295017 : (runProg 6 (evenMask 217) (s2295017,get4 s2295017 0) p2295017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h59 h60 h64 h73 h84 h90 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2295017 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R Z1203 u20 20),Z2359,Z3619⟩,⟨(R u90 (R u73 Z472 73) 90),(R u62 Z1509 62),(R (R Z2644 u113 113) u123 123),Z3840⟩,⟨(R u7 Z716 7),Z1642,Z2890,(R u7 Z716 7)⟩,⟨(R (R Z940 u3 3) u20 20),Z2025,Z3337,(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u84 Z186 84),(R u57 Z1250 57),Z2411,Z3691⟩,⟨Z538,Z1554,(R u37 Z2716 37),Z3883⟩,⟨Z759,(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),(R u57 Z2928 57),Z759⟩,⟨Z1025,(R u42 Z2124 42),Z3424,Z1025⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1389 u89 89) u123 123),Z2466,Z3756⟩,⟨Z595,Z1580,(R u62 (R u50 Z2771 50) 62),(R (R Z4162 u60 60) u124 124)⟩,⟨Z787,(R Z1839 u44 44),Z3231,Z787⟩,⟨Z1094,(R Z2218 u105 105),Z3477,Z1094⟩⟩,⟨⟨(R u71 Z368 71),Z1447,(R (R u50 Z2562 50) u58 58),Z3789⟩,⟨Z677,Z1600,Z2833,Z677⟩,⟨(R u1 Z814 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3300,(R u1 Z814 1)⟩,⟨(R u71 Z1161 71),(R u37 Z2291 37),Z3574,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u84 Z1215 84),Z2382,Z3651⟩,⟨Z503,(R u62 Z1516 62),(R u50 Z2648 50),Z3866⟩,⟨(R u7 Z723 7),Z1656,Z2901,(R u7 Z723 7)⟩,⟨(R (R Z969 u67 67) u81 81),Z2031,Z3351,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨Z259,(R u122 (R u90 Z1332 90) 122),Z2420,Z3710⟩,⟨Z549,Z1558,(R u101 Z2736 101),Z3952⟩,⟨Z769,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u62 (R u57 Z3111 57) 62),Z769⟩,⟨(R Z1044 u5 5),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3433,(R Z1044 u5 5)⟩⟩,⟨⟨Z334,Z1394,Z2473,Z3762⟩,⟨Z599,Z1584,Z2795,Z599⟩,⟨Z794,Z1853,(R Z3237 u59 59),Z794⟩,⟨Z1123,(R (R Z2222 u105 105) u123 123),Z3501,Z1123⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1473,(R (R u50 Z2567 50) u58 58),Z3806⟩,⟨Z696,Z1607,Z2841,Z696⟩,⟨(R u1 Z830 1),(R u37 Z1910 37),(R (R Z3313 u124 124) u126 126),(R u1 Z830 1)⟩,⟨(R u71 Z1169 71),(R (R Z2325 u105 105) u125 125),Z3586,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z61,(R u84 Z1221 84),Z2389,Z3658⟩,⟨(R u73 Z522 73),(R u90 Z1531 90),(R u84 Z2680 84),Z3875⟩,⟨(R u71 Z739 71),(R u50 Z1724 50),Z2909,(R u71 Z739 71)⟩,⟨(R u84 Z1008 84),Z2054,Z3375,(R u84 Z1008 84)⟩⟩,⟨⟨(R Z269 u5 5),Z1347,Z2435,Z3716⟩,⟨Z560,Z1564,(R u62 (R u50 Z2758 50) 62),(R (R Z4014 u60 60) u124 124)⟩,⟨Z773,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z3118 57),Z773⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2191 u44 44) u59 59),Z3443,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u7 Z342 7),(R u90 (R u84 Z1422 84) 90),Z2484,Z3776⟩,⟨(R (R Z625 u5 5) u9 9),Z1589,Z2807,(R (R Z625 u5 5) u9 9)⟩,⟨Z798,Z1868,Z3257,Z798⟩,⟨(R u7 Z1135 7),Z2267,Z3524,(R u7 Z1135 7)⟩⟩,⟨⟨Z440,(R (R Z1496 u89 89) u125 125),(R Z2615 u59 59),Z3825⟩,⟨Z702,Z1618,Z2859,Z702⟩,⟨(R u50 Z883 50),(R u101 Z1934 101),Z3321,(R u50 Z883 50)⟩,⟨(R u71 Z1175 71),(R u62 (R u42 Z2335 42) 62),Z3596,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨Z159,(R u84 Z1226 84),(R Z2404 u39 39),Z3666⟩,⟨Z529,(R u90 Z1538 90),Z2700,Z3879⟩,⟨(R u71 Z748 71),(R u50 (R u42 Z1729 42) 50),(R u57 Z2924 57),(R u71 Z748 71)⟩,⟨(R u84 Z1020 84),(R Z2059 u103 103),Z3386,(R u84 Z1020 84)⟩⟩,⟨⟨Z293,(R Z1366 u59 59),(R (R Z2461 u44 44) u64 64),Z3724⟩,⟨(R Z571 u44 44),Z1569,(R u50 Z2766 50),(R (R Z4111 u60 60) u124 124)⟩,⟨Z777,Z1825,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z777⟩,⟨Z1079,(R Z2196 u59 59),Z3452,Z1079⟩⟩,⟨⟨(R u71 Z362 71),(R u90 (R u84 Z1431 84) 90),(R u57 (R u50 Z2490 50) 57),Z3783⟩,⟨(R u73 Z644 73),Z1594,Z2815,(R u73 Z644 73)⟩,⟨Z802,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z3262 u123 123),Z802⟩,⟨(R u7 Z1143 7),(R (R Z2275 u106 106) u124 124),Z3545,(R u7 Z1143 7)⟩⟩,⟨⟨(R u42 Z458 42),Z1502,(R Z2620 u59 59),Z3830⟩,⟨(R u7 Z707 7),(R Z1629 u64 64),(R Z2881 u64 64),(R u7 Z707 7)⟩,⟨Z928,(R u101 Z1941 101),Z3327,Z928⟩,⟨Z1196,(R u62 Z2345 62),Z3615,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z1205 u20 20),Z2370,Z3620⟩,⟨(R u90 Z478 90),(R u62 Z1510 62),(R Z2645 u123 123),Z3841⟩,⟨(R u7 Z719 7),Z1653,Z2893,(R u7 Z719 7)⟩,⟨(R u84 Z948 84),Z2028,Z3338,(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u57 Z1253 57),Z2414,Z3696⟩,⟨(R Z544 u67 67),Z1555,(R u37 Z2719 37),Z3886⟩,⟨Z761,Z1765,(R (R (R u57 Z2929 57) u58 58) u59 59),Z761⟩,⟨Z1028,(R u42 Z2135 42),Z3425,Z1028⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1390 u89 89) u123 123),Z2470,Z3758⟩,⟨Z596,Z1581,(R u50 Z2772 50),(R (R Z4166 u60 60) u124 124)⟩,⟨Z788,(R Z1842 u44 44),(R (R Z3232 u59 59) u64 64),Z788⟩,⟨Z1098,(R (R Z2219 u105 105) u123 123),Z3483,Z1098⟩⟩,⟨⟨(R u71 Z369 71),Z1469,(R (R u50 Z2563 50) u58 58),Z3791⟩,⟨Z678,Z1604,Z2834,Z678⟩,⟨(R u1 Z817 1),(R u37 Z1906 37),Z3310,(R u1 Z817 1)⟩,⟨(R u71 Z1163 71),(R u37 Z2294 37),Z3575,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1217,Z2383,Z3652⟩,⟨Z512,(R u62 Z1520 62),(R u50 Z2650 50),Z3868⟩,⟨(R u7 Z725 7),Z1657,Z2905,(R u7 Z725 7)⟩,⟨(R u84 Z997 84),(R Z2033 u39 39),Z3359,(R u84 Z997 84)⟩⟩,⟨⟨Z261,(R u122 (R u90 Z1334 90) 122),Z2427,Z3712⟩,⟨Z552,Z1560,(R u101 Z2742 101),(R (R Z3957 u60 60) u124 124)⟩,⟨Z770,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u62 (R u57 Z3112 57) 62),Z770⟩,⟨(R Z1046 u5 5),(R (R u42 Z2142 42) u58 58),Z3434,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 Z339 7),Z1400,Z2476,Z3763⟩,⟨Z602,Z1585,(R (R Z2800 u114 114) u126 126),Z602⟩,⟨Z795,Z1865,Z3245,Z795⟩,⟨Z1124,Z2254,Z3503,Z1124⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1487,Z2594,Z3820⟩,⟨Z699,Z1611,Z2850,Z699⟩,⟨Z833,(R u37 Z1911 37),(R (R Z3316 u124 124) u126 126),Z833⟩,⟨(R u71 Z1171 71),Z2329,Z3589,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z141,Z1223,Z2392,Z3661⟩,⟨(R u73 Z523 73),(R u90 Z1532 90),(R u84 Z2683 84),Z3876⟩,⟨(R u71 Z740 71),(R u50 (R u42 Z1726 42) 50),Z2910,(R u71 Z740 71)⟩,⟨(R u84 Z1017 84),Z2055,Z3382,(R u84 Z1017 84)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1363 u59 59),(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨(R Z568 u44 44),Z1565,(R u50 Z2760 50),(R (R Z4047 u60 60) u124 124)⟩,⟨Z774,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3123 57),Z774⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2193 u44 44) u59 59),Z3445,(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨(R u7 Z343 7),(R u90 Z1423 90),Z2485,Z3778⟩,⟨(R u73 Z626 73),Z1590,Z2808,(R u73 Z626 73)⟩,⟨Z799,Z1869,(R (R Z3258 u123 123) u125 125),Z799⟩,⟨(R u7 Z1137 7),(R (R Z2270 u106 106) u124 124),Z3528,(R u7 Z1137 7)⟩⟩,⟨⟨Z451,(R (R Z1498 u89 89) u125 125),(R Z2616 u59 59),Z3826⟩,⟨Z703,Z1620,Z2869,Z703⟩,⟨(R (R Z885 u20 20) u26 26),(R u101 Z1936 101),Z3322,(R (R Z885 u20 20) u26 26)⟩,⟨Z1182,(R u42 Z2340 42),Z3610,Z1182⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R u84 Z1227 84),(R Z2406 u39 39),Z3668⟩,⟨(R u73 Z531 73),(R u90 Z1543 90),(R u37 Z2703 37),Z3880⟩,⟨(R u71 Z749 71),(R u42 Z1730 42),(R u57 Z2925 57),(R u71 Z749 71)⟩,⟨(R u84 Z1021 84),(R u57 (R u42 Z2067 42) 57),Z3388,(R u84 Z1021 84)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1367 u59 59),Z2462,Z3750⟩,⟨(R Z572 u44 44),Z1571,(R u62 Z2767 62),(R (R Z4144 u60 60) u124 124)⟩,⟨Z778,Z1828,(R u62 (R Z3183 u58 58) 62),Z778⟩,⟨Z1080,Z2203,Z3454,Z1080⟩⟩,⟨⟨(R u71 Z364 71),(R u90 Z1432 90),(R u57 (R u50 Z2493 50) 57),Z3784⟩,⟨(R Z649 u69 69),Z1595,Z2817,(R Z649 u69 69)⟩,⟨Z803,(R u101 Z1891 101),(R (R Z3263 u123 123) u125 125),Z803⟩,⟨(R u7 Z1145 7),(R u37 Z2278 37),Z3546,(R u7 Z1145 7)⟩⟩,⟨⟨(R (R Z461 u9 9) u26 26),Z1503,(R (R Z2641 u113 113) u123 123),Z3833⟩,⟨(R u7 Z710 7),(R Z1630 u64 64),(R Z2885 u64 64),(R u7 Z710 7)⟩,⟨Z932,Z2011,Z3328,Z932⟩,⟨Z1197,(R u62 (R u42 Z2346 42) 62),Z3616,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u84 Z1209 84),(R (R Z2376 u106 106) u126 126),Z3644⟩,⟨Z493,Z1514,(R (R Z2646 u113 113) u123 123),Z3854⟩,⟨(R u7 Z720 7),Z1654,Z2896,(R u7 Z720 7)⟩,⟨(R u84 Z950 84),Z2029,Z3339,(R u84 Z950 84)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u122 (R u90 Z1327 90) 122),Z2415,Z3707⟩,⟨Z546,Z1556,Z2722,Z3943⟩,⟨Z764,Z1773,(R u62 (R u57 Z3106 57) 62),Z764⟩,⟨Z1030,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3427,Z1030⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1391 u89 89) u123 123),Z2471,Z3759⟩,⟨Z597,Z1582,(R u62 Z2773 62),Z597⟩,⟨Z790,(R Z1844 u44 44),(R (R Z3233 u59 59) u64 64),Z790⟩,⟨Z1100,(R (R Z2220 u105 105) u123 123),Z3495,Z1100⟩⟩,⟨⟨(R u71 Z370 71),Z1470,(R (R u50 Z2565 50) u58 58),Z3801⟩,⟨Z683,Z1605,Z2837,Z683⟩,⟨(R u1 Z823 1),(R u37 Z1907 37),(R (R Z3311 u124 124) u126 126),(R u1 Z823 1)⟩,⟨(R u71 Z1165 71),(R u101 Z2304 101),Z3578,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u84 Z1219 84),Z2385,Z3653⟩,⟨(R (R Z515 u3 3) u9 9),(R u90 Z1527 90),(R u50 Z2659 50),Z3873⟩,⟨(R u71 Z733 71),Z1658,Z2907,(R u71 Z733 71)⟩,⟨(R u84 Z999 84),(R Z2034 u39 39),Z3372,(R u84 Z999 84)⟩⟩,⟨⟨Z264,(R u90 (R Z1335 u89 89) 90),(R Z2430 u103 103),Z3713⟩,⟨Z557,Z1562,Z2753,Z3961⟩,⟨Z771,Z1799,(R u57 Z3116 57),Z771⟩,⟨Z1051,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3437,Z1051⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1418 u20 20) u26 26) u60 60),Z2477,Z3764⟩,⟨Z609,Z1586,(R (R Z2804 u114 114) u126 126),Z609⟩,⟨Z796,Z1866,Z3246,Z796⟩,⟨Z1128,Z2256,Z3506,Z1128⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R Z1494 u89 89),Z2600,Z3823⟩,⟨Z700,Z1612,(R Z2855 u103 103),Z700⟩,⟨Z864,(R u37 Z1912 37),Z3318,Z864⟩,⟨(R u71 Z1172 71),(R u42 Z2330 42),Z3591,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨Z152,Z1224,Z2394,Z3663⟩,⟨Z525,Z1534,(R u84 Z2692 84),Z3877⟩,⟨(R u71 Z745 71),(R u42 Z1727 42),Z2911,(R u71 Z745 71)⟩,⟨(R u84 Z1018 84),Z2056,Z3384,(R u84 Z1018 84)⟩⟩,⟨⟨Z287,(R Z1364 u59 59),(R Z2457 u44 44),Z3719⟩,⟨(R Z569 u44 44),Z1566,(R u62 Z2762 62),(R (R Z4062 u60 60) u124 124)⟩,⟨Z775,Z1818,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z775⟩,⟨Z1076,(R (R Z2194 u44 44) u59 59),Z3446,Z1076⟩⟩,⟨⟨(R u7 Z344 7),(R u84 Z1425 84),Z2486,Z3780⟩,⟨Z628,Z1591,Z2811,Z628⟩,⟨Z800,Z1870,(R (R Z3259 u123 123) u125 125),Z800⟩,⟨(R u7 Z1139 7),(R (R Z2272 u106 106) u124 124),Z3531,(R u7 Z1139 7)⟩⟩,⟨⟨(R u42 Z453 42),(R (R Z1499 u89 89) u125 125),(R Z2618 u59 59),Z3827⟩,⟨Z704,Z1627,Z2875,Z704⟩,⟨(R u90 (R u84 Z901 84) 90),(R u101 Z1937 101),Z3324,(R u90 (R u84 Z901 84) 90)⟩,⟨Z1184,(R u62 (R u42 Z2341 42) 62),Z3613,Z1184⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z1228,(R Z2408 u39 39),Z3670⟩,⟨(R u73 Z532 73),(R Z1550 u126 126),(R u37 Z2710 37),Z3881⟩,⟨(R u71 Z751 71),(R u50 Z1731 50),(R u57 Z2926 57),(R u71 Z751 71)⟩,⟨(R u84 Z1022 84),(R u57 (R u42 Z2070 42) 57),Z3390,(R u84 Z1022 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1373,Z2463,Z3752⟩,⟨Z583,Z1572,(R u62 Z2768 62),(R (R Z4150 u60 60) u124 124)⟩,⟨Z780,Z1831,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z780⟩,⟨Z1087,Z2214,Z3458,Z1087⟩⟩,⟨⟨(R u71 Z365 71),(R u90 (R u84 Z1434 84) 90),(R u57 (R u50 Z2497 50) 57),Z3786⟩,⟨Z652,Z1597,Z2824,Z652⟩,⟨Z804,(R u101 Z1892 101),Z3298,Z804⟩,⟨(R u7 Z1148 7),(R u37 Z2281 37),Z3550,(R u7 Z1148 7)⟩⟩,⟨⟨(R u73 Z467 73),(R u62 Z1504 62),(R (R Z2642 u113 113) u123 123),Z3835⟩,⟨(R u7 Z713 7),(R Z1631 u64 64),Z2886,(R u7 Z713 7)⟩,⟨Z935,Z2022,Z3332,Z935⟩,⟨Z1198,(R u42 Z2347 42),Z3617,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u84 Z1213 84),(R (R Z2380 u106 106) u126 126),Z3645⟩,⟨Z499,(R u62 Z1515 62),Z2647,Z3861⟩,⟨(R u7 Z722 7),Z1655,Z2897,(R u7 Z722 7)⟩,⟨(R u84 Z952 84),Z2030,Z3341,(R u84 Z952 84)⟩⟩,⟨⟨Z247,(R u90 Z1331 90),Z2418,Z3708⟩,⟨Z547,Z1557,(R u101 Z2729 101),Z3945⟩,⟨Z768,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u62 (R u57 Z3110 57) 62),Z768⟩,⟨Z1032,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3432,Z1032⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1393 u89 89) u123 123),Z2472,Z3760⟩,⟨Z598,Z1583,Z2783,Z598⟩,⟨Z791,Z1849,(R (R Z3234 u59 59) u64 64),Z791⟩,⟨Z1102,(R Z2221 u123 123),Z3500,Z1102⟩⟩,⟨⟨Z386,Z1471,(R (R u50 Z2566 50) u58 58),Z3803⟩,⟨Z689,Z1606,Z2839,Z689⟩,⟨(R u1 Z827 1),(R u37 Z1908 37),(R (R Z3312 u124 124) u126 126),(R u1 Z827 1)⟩,⟨(R u71 Z1167 71),(R u101 Z2317 101),Z3579,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u84 Z1220 84),Z2388,Z3654⟩,⟨(R u73 Z520 73),Z1528,Z2679,Z3874⟩,⟨(R u71 Z736 71),Z1712,Z2908,(R u71 Z736 71)⟩,⟨(R u84 Z1000 84),Z2051,Z3373,(R u84 Z1000 84)⟩⟩,⟨⟨Z267,Z1341,(R Z2432 u103 103),Z3715⟩,⟨Z558,Z1563,(R u62 Z2755 62),(R (R Z3977 u60 60) u124 124)⟩,⟨Z772,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3117 57),Z772⟩,⟨Z1058,Z2170,Z3439,Z1058⟩⟩,⟨⟨(R u7 Z341 7),(R u90 Z1421 90),Z2482,Z3775⟩,⟨(R (R Z621 u5 5) u9 9),Z1588,Z2806,(R (R Z621 u5 5) u9 9)⟩,⟨Z797,Z1867,Z3247,Z797⟩,⟨(R u7 Z1132 7),Z2258,Z3521,(R u7 Z1132 7)⟩⟩,⟨⟨(R (R (R u73 Z436 73) u89 89) u105 105),(R (R Z1495 u89 89) u125 125),Z2613,Z3824⟩,⟨Z701,Z1617,(R Z2858 u103 103),Z701⟩,⟨(R u50 Z871 50),(R u101 Z1932 101),Z3319,(R u50 Z871 50)⟩,⟨(R u71 Z1174 71),Z2333,Z3593,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨Z156,(R u84 Z1225 84),Z2401,Z3665⟩,⟨Z526,(R u90 Z1537 90),(R (R Z2694 u114 114) u124 124),Z3878⟩,⟨(R u71 Z746 71),(R u50 Z1728 50),(R u57 Z2923 57),(R u71 Z746 71)⟩,⟨(R u84 Z1019 84),Z2057,Z3385,(R u84 Z1019 84)⟩⟩,⟨⟨Z288,(R Z1365 u59 59),(R (R Z2458 u44 44) u64 64),Z3722⟩,⟨(R Z570 u44 44),Z1568,(R u62 (R u50 Z2764 50) 62),(R (R Z4076 u60 60) u124 124)⟩,⟨Z776,Z1819,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z776⟩,⟨Z1077,(R (R Z2195 u44 44) u59 59),Z3449,Z1077⟩⟩,⟨⟨(R u71 Z361 71),(R u84 Z1428 84),Z2487,Z3782⟩,⟨(R u73 Z631 73),Z1592,Z2813,(R u73 Z631 73)⟩,⟨Z801,(R u37 Z1885 37),(R (R Z3260 u123 123) u125 125),Z801⟩,⟨(R u7 Z1141 7),(R (R Z2273 u106 106) u124 124),Z3534,(R u7 Z1141 7)⟩⟩,⟨⟨(R u42 Z455 42),Z1500,(R Z2619 u59 59),Z3829⟩,⟨Z705,(R Z1628 u64 64),(R Z2880 u64 64),Z705⟩,⟨Z917,(R u101 Z1939 101),Z3325,Z917⟩,⟨Z1191,(R u42 Z2342 42),Z3614,Z1191⟩⟩⟩,⟨⟨⟨Z185,(R u57 Z1248 57),Z2409,Z3689⟩,⟨(R u73 Z535 73),Z1553,(R u37 Z2712 37),Z3882⟩,⟨Z758,(R u50 (R u42 Z1732 42) 50),(R u57 Z2927 57),Z758⟩,⟨Z1023,(R u57 Z2076 57),Z3413,Z1023⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1384,Z2465,Z3754⟩,⟨Z593,Z1579,(R u62 (R u50 Z2770 50) 62),(R (R Z4159 u60 60) u124 124)⟩,⟨Z785,Z1837,Z3211,Z785⟩,⟨Z1092,(R (R Z2217 u105 105) u123 123),Z3469,Z1092⟩⟩,⟨⟨(R u71 Z367 71),(R u84 Z1437 84),(R u57 Z2503 57),Z3787⟩,⟨Z675,Z1598,(R Z2829 u39 39),Z675⟩,⟨Z808,(R u101 Z1901 101),Z3299,Z808⟩,⟨(R u7 Z1149 7),(R u37 Z2285 37),Z3572,(R u7 Z1149 7)⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z1508,(R Z2643 u113 113),Z3837⟩,⟨(R u7 Z714 7),(R Z1632 u64 64),Z2889,(R u7 Z714 7)⟩,⟨(R (R Z938 u3 3) u20 20),Z2023,Z3333,(R (R Z938 u3 3) u20 20)⟩,⟨Z1202,(R u62 (R u42 Z2348 42) 62),Z3618,Z1202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295017 ok2295017)
