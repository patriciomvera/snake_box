import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2467962 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10201653272) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338053) (lf 140200551833775) (lf 68726792478821)) (node (node (lf 95118293049477) (lf 126454307012636) (lf 95118293049477) (lf 95118293049477)) (lf 32438613270563) (lf 8560262142083443769480) (lf 1153058409375531192)) (node (node (lf 100066162565254) (lf 109963645616186) (lf 100066162565254) (lf 100066162565254)) (lf 4362477609) (lf 66526963769431) (lf 3162383)) (node (node (lf 12819112095) (lf 126459138850916) (lf 12819112095) (lf 12819112095)) (lf 9150449853405299277976) (lf 123710025179297) (lf 3408201))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 13221568645) (lf 13221568645)) (lf 125905424130181) (lf 141300197744817) (lf 139104127590573)) (node (node (lf 1187857) (lf 126455112319016) (lf 1187857) (lf 1187857)) (lf 11068532859376786292772) (lf 100344827939109294114897932) (lf 2089087)) (node (node (lf 119307280507017) (lf 125357211287616) (lf 119307280507017) (lf 119307280507017)) (lf 169328347742228) (lf 123709622395033) (lf 3195163)) (node (lf 35736342732817) (lf 103916399665325) (lf 1603340847750348836) (lf 3244383))) (node (node (node (lf 1122313) (lf 17046757502) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 11953940561512599404548) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 136350985551916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 1827023) (lf 141304358969569)) (node (node (lf 1286173) (lf 13422477384) (lf 1286173) (lf 1286173)) (lf 105015777091735) (lf 15101305037) (lf 3162411)) (node (lf 123705863938201) (lf 7084401006900703232156) (lf 130857454854342) (lf 3162479))) (node (node (node (lf 110512261243017) (lf 136349643374616) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824421) (lf 1646665) (lf 1040471)) (node (node (lf 12147957909) (lf 139650057355316) (lf 12147957909) (lf 12147957909)) (lf 16040452267) (lf 1777861) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 16644694136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614297257) (lf 69825364451359) (lf 3277119)) (node (lf 11476967587) (lf 69823216705567) (lf 1117020816129425608) (lf 3449251)))) (node (node (node (node (lf 10872733828) (lf 11275395112) (lf 10872733828) (lf 10872733828)) (lf 88253503491431971867082756) (lf 9371810785588483047582) (lf 7315693645)) (node (node (lf 647199) (lf 94569274638376) (lf 647199) (lf 647199)) (lf 10994736881380318601250) (lf 876623) (lf 25502392428)) (node (node (lf 48929945329673) (lf 123157785346106) (lf 48929945329673) (lf 48929945329673)) (lf 106114751783085) (lf 66526426882073) (lf 3293455)) (node (node (lf 14966579355) (lf 136354877866086) (lf 14966579355) (lf 14966579355)) (lf 172627486793754) (lf 9445746397716005191888) (lf 3539273))) (node (node (node (lf 11074183301) (lf 1106006) (lf 11074183301) (lf 11074183301)) (lf 125906229436549) (lf 7121298999747529801888) (lf 1135037413930598572)) (node (node (lf 5436219409) (lf 98967589650476) (lf 5436219409) (lf 5436219409)) (lf 103915460059301) (lf 15906480325) (lf 1720444884026638398)) (node (node (lf 7969822190145161576596) (lf 139650862661696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447573) (lf 6376104027) (lf 3440927)) (node (lf 53328528744465) (lf 139100906021037) (lf 129757943210180) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 98966247473176) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 125907571875973) (lf 7315529777)) (node (node (lf 15944596496403) (lf 102266661453876) (lf 15944596496403) (lf 15944596496403)) (lf 7449485359) (lf 6510223437) (lf 141304224751809)) (node (node (lf 10477894764999764770828) (lf 136352864600136) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 104465954168982) (lf 123709890863261) (lf 3440941)) (node (lf 106113677861009) (lf 9298010295745849426076) (lf 1071984270166769830) (lf 3375473))) (node (node (node (lf 7379454317793297612932) (lf 94568469331996) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 101716705222823) (lf 12101460473106039095304) (lf 712759)) (node (node (lf 12147925125) (lf 109963377180726) (lf 12147925125) (lf 12147925125)) (lf 1450033) (lf 1613973) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 17047347326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136902151184565) (lf 139652943691934) (lf 3440961)) (node (lf 24741763391523) (lf 106115691405471) (lf 1117020815994978472) (lf 3187075)))) (node (node (node (node (lf 4630585349) (lf 12080701492) (lf 4630585349) (lf 4630585349)) (lf 99517413499043) (lf 175926223028272) (lf 7315497005)) (node (node (lf 1302673) (lf 105564391079976) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 1925327) (lf 208915598770268)) (node (node (lf 10330573015638421454868) (lf 138550948364346) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106114751766673) (lf 66526426767385) (lf 3211543)) (node (node (lf 1318945) (lf 139654620758136) (lf 1318945) (lf 1318945)) (lf 104466222637210) (lf 9445746397715736690848) (lf 3260747))) (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (lf 1368103) (lf 9445602264933327044768) (lf 1957999)) (node (node (lf 11879456909) (lf 11543273516) (lf 11879456909) (lf 11879456909)) (lf 130304812884133) (lf 8707854109071898083468) (lf 140754603065566)) (node (node (lf 32437673631771) (lf 15033172035) (lf 32437673631771) (lf 32437673631771)) (lf 103366442524836) (lf 68725987057755) (lf 3162407)) (node (lf 88521357631641) (lf 139101174472885) (lf 1062977070777794724) (lf 3539297))) (node (node (node (lf 79791760605864921497911300) (lf 10201096216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8486285992611741450374) (lf 15369543813) (lf 1657385143260282928)) (node (node (lf 29139004497941) (lf 12080242740) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 101553310987325458780586000) (lf 1157564759124410560)) (node (node (lf 121506840682651) (lf 1695830) (lf 121506840682651) (lf 121506840682651)) (lf 106115288719541) (lf 16980353181) (lf 3375413)) (node (lf 7084274890716363292816) (lf 35738356244527) (lf 128108608659625) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 105563585773596) (lf 42334217805837) (lf 42334217805837)) (lf 6789194545579406164104) (lf 128107132035269) (lf 141303956185305)) (node (node (lf 30238247673875) (lf 123157516910646) (lf 30238247673875) (lf 30238247673875)) (lf 4362477615) (lf 14832672917) (lf 3514795)) (node (node (lf 2080595991) (lf 16643981398) (lf 2080595991) (lf 2080595991)) (lf 106115288604825) (lf 12986944728738600517712) (lf 3547567)) (node (lf 55528357404707) (lf 140200686117047) (lf 16040960235) (lf 3416479)))) (node (node (node (node (lf 4630683653) (lf 12483354682) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 175926222913568) (lf 139104127639781)) (node (node (lf 1433759) (lf 13892911144) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 6241755205) (lf 140754468831420)) (node (node (lf 84122774184073) (lf 12885549120) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 16711885001) (lf 3424537)) (node (lf 53328528793625) (lf 106115557187765) (lf 195720318328900) (lf 3244369))) (node (node (node (lf 1122439) (lf 16644104312) (lf 1122439) (lf 1122439)) (lf 56628540153895) (lf 1613893) (lf 7449927727)) (node (node (lf 14026940553) (lf 11543429164) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486564) (lf 778319) (lf 140203706269886)) (node (node (lf 10404368998033204142098) (lf 16912449603) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 53332555702301) (lf 3424553)) (node (lf 123705863954585) (lf 103915996946589) (lf 6912794663) (lf 3457381))) (node (node (node (lf 110511187370117) (lf 10201251864) (lf 110511187370117) (lf 110511187370117)) (lf 10920688686960707141640) (lf 98530627489893313900199942) (lf 991335)) (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 1008921229322191048) (lf 3187075)) (node (node (lf 103914654638229) (lf 15302516836) (lf 103914654638229) (lf 103914654638229)) (lf 106115288719529) (lf 53332690034775) (lf 3506485)) (node (lf 2617548835) (lf 35738356211743) (lf 136904835899593) (lf 3342711))) (node (node (node (lf 86321394720901) (lf 13892812828) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123400) (lf 8560262142083443769540) (lf 140754200363224)) (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605713) (lf 6376054807) (lf 3178765)) (node (node (lf 6375858207) (lf 126458870415456) (lf 6375858207) (lf 6375858207)) (lf 7084382990303170461848) (lf 12986944728738332016672) (lf 3342661)) (node (lf 55528357437477) (lf 105015911309471) (lf 1941613) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 10469212167) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 140200551833759) (lf 59930565189677)) (node (node (lf 112711552966797) (lf 136349911810076) (lf 112711552966797) (lf 112711552966797)) (lf 58826892337187) (lf 8560262142083443753096) (lf 1153058409375531192)) (node (node (lf 1253401) (lf 12482895930) (lf 1253401) (lf 1253401)) (lf 3288670225) (lf 53332287348761) (lf 3211535)) (node (node (lf 14966595743) (lf 136354743648356) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 141302345474257) (lf 3424585))) (node (node (node (lf 10000375941) (lf 1695751) (lf 10000375941) (lf 10000375941)) (lf 99517413499013) (lf 141300197744801) (lf 130307497500845)) (node (node (lf 1140957193) (lf 136350717116456) (lf 1140957193) (lf 1140957193)) (lf 11068532859376786292748) (lf 14027432133) (lf 8523735135)) (node (node (lf 119309428072601) (lf 126456722931776) (lf 119309428072601) (lf 119309428072601)) (lf 169328347742228) (lf 136904298930329) (lf 3391773)) (node (lf 53328528777233) (lf 103916399665309) (lf 130307766132933) (lf 3318163))) (node (node (node (lf 22541666164741) (lf 85772107743256) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 13758963909) (lf 1076488969238724782)) (node (node (lf 1812111379) (lf 138550008840236) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 1958095) (lf 141304358969537)) (node (node (lf 18143888236565) (lf 123158724870216) (lf 18143888236565) (lf 18143888236565)) (lf 105015642742935) (lf 16980386013) (lf 3195179)) (node (lf 106113677893777) (lf 9298023808194401697964) (lf 130857454854310) (lf 3285391))) (node (node (node (lf 6198790635083801870468) (lf 138548666662936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716168335525) (lf 44535120437257) (lf 1040439)) (node (node (lf 99516339626117) (lf 102266795671606) (lf 99516339626117) (lf 99516339626117)) (lf 12819226791) (lf 1777813) (lf 3285391)) (node (node (lf 8117414157133615939732) (lf 16912449615) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297241) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 11476983971) (lf 96114251522628260181950494) (lf 1117020816129425576) (lf 3473785)))) (node (node (node (node (lf 1089541) (lf 11543085063) (lf 1089541) (lf 1089541)) (lf 95119098552483) (lf 1581121) (lf 7315693613)) (node (node (lf 647215) (lf 98967321215016) (lf 647215) (lf 647215)) (lf 102816082665643) (lf 12175328519692063703106) (lf 25502392412)) (node (node (lf 48930482233353) (lf 125356808634426) (lf 48930482233353) (lf 48930482233353)) (lf 106114751783081) (lf 66526963769417) (lf 3326223)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 172627285327898) (lf 8302034753247350751392) (lf 3162443))) (node (node (node (lf 13221666949) (lf 15033171975) (lf 13221666949) (lf 13221666949)) (lf 8412526040113757855906) (lf 9445602264933595545776) (lf 1067481769849749676)) (node (node (lf 82209907429036952849055752) (lf 100067101294636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 95119232770189) (lf 13758931085) (lf 141304358887615)) (node (node (lf 7969822186296669536392) (lf 13422362691) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973625493) (lf 6376087579) (lf 3178785)) (node (lf 53330676293657) (lf 139100906021021) (lf 129757943210148) (lf 3473761))) (node (node (node (lf 40134926016521) (lf 100065759117336) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298467) (lf 15369609413) (lf 202317522370640)) (node (node (lf 29138736029715) (lf 105565196386356) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 6510223433) (lf 141304224555201)) (node (node (lf 10478164982626875818004) (lf 138551887888456) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 101167352037526) (lf 139103322218653) (lf 3457325)) (node (lf 123705863905425) (lf 9298023808193998979228) (lf 130857387475110) (lf 3408241))) (node (node (node (lf 7379454317793767399558) (lf 98966515908636) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 101716168335497) (lf 12101460473106039078920) (lf 13798732086665336766518)) (node (node (lf 810733705035423876) (lf 12214460470) (lf 810733705035423876) (lf 810733705035423876)) (lf 3288719405) (lf 14832836805) (lf 3416479)) (node (node (lf 1302559) (lf 15033172054) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 1843297) (lf 3473729)) (node (lf 29139809902627) (lf 140200686117051) (lf 1925227) (lf 3219847)))) (node (node (node (node (lf 1409392645) (lf 12214255623) (lf 1409392645) (lf 1409392645)) (lf 125905692565667) (lf 175926223028256) (lf 68726792429645)) (node (node (lf 1433745) (lf 11274838056) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 15705161932) (lf 141304224653501)) (node (node (lf 10330573011789929414664) (lf 139650460008506) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106114751733905) (lf 15101272265) (lf 3227927)) (node (node (lf 18144022470681) (lf 139654889193596) (lf 18144022470681) (lf 18144022470681)) (lf 855787295844155546) (lf 9445746396616225063072) (lf 3342667))) (node (node (node (lf 188423) (lf 15435874311) (lf 188423) (lf 188423)) (lf 30239321546787) (lf 9445602263833815416992) (lf 7449960551)) (node (node (lf 14026940557) (lf 109962706092076) (lf 14026940557) (lf 14026940557)) (lf 130303739076749) (lf 1695823) (lf 140754603065534)) (node (node (lf 32437539397651) (lf 15301640259) (lf 32437539397651) (lf 32437539397651)) (lf 103366442524820) (lf 53332555816989) (lf 3227943)) (node (lf 106113677910173) (lf 106115557073053) (lf 1892455) (lf 3375461))) (node (node (node (lf 84122371432581) (lf 109961363914776) (lf 84122371432581) (lf 84122371432581)) (lf 1384489) (lf 1026932878649892996) (lf 202317522141232)) (node (node (lf 29138736029701) (lf 13893009460) (lf 29138736029701) (lf 29138736029701)) (lf 91277957943850287122169894) (lf 123709085556937) (lf 1157564759124213952)) (node (node (lf 103914386186389) (lf 15033172047) (lf 103914386186389) (lf 103914386186389)) (lf 101717107974313) (lf 139103053652125) (lf 3391797)) (node (lf 8265006124671624773776) (lf 35738356244511) (lf 136904835915977) (lf 3506545))) (node (node (node (lf 9887797112474236461060) (lf 10469531676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560118009301034123428) (lf 114912455598217) (lf 141303956185273)) (node (node (lf 47830433718291) (lf 125356540198966) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605737) (lf 120960776175764) (lf 3547567)) (node (node (lf 4228112411) (lf 16912449622) (lf 4228112411) (lf 4228112411)) (lf 136902151184553) (lf 106389051217826615441096736) (lf 3178821)) (node (lf 55528894275619) (lf 140200686117039) (lf 15906726059) (lf 3441021)))) (node (node (node (node (lf 4630814725) (lf 12885426183) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 106115691421873) (lf 130307900350637)) (node (node (lf 1695903) (lf 11274993704) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 7315497029) (lf 140754468700348)) (node (node (lf 119307280507029) (lf 13893107776) (lf 119307280507029) (lf 119307280507029)) (lf 169328347742228) (lf 14564270233) (lf 3473689)) (node (lf 53330676293663) (lf 106115557187757) (lf 195720318328868) (lf 3490139))) (node (node (node (lf 1237127) (lf 16912449543) (lf 1237127) (lf 1237127)) (lf 30239724199971) (lf 55530505183301) (lf 110621361574202983892762670)) (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (lf 8707655931444491223180) (lf 909391) (lf 141304359002361)) (node (node (lf 102815008792731) (lf 17046683715) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 68725987057693) (lf 3457321)) (node (lf 123708011454623) (lf 139100905971885) (lf 1612349146650951718) (lf 3539301))) (node (node (node (lf 92919001391241) (lf 123155503644696) (lf 92919001391241) (lf 92919001391241)) (lf 1333088032240467976) (lf 98531217821735768159698950) (lf 991319)) (node (node (lf 10537345173) (lf 126455917625396) (lf 10537345173) (lf 10537345173)) (lf 16040468655) (lf 941365585509941392) (lf 3195139)) (node (node (lf 103914654638221) (lf 15435874383) (lf 103914654638221) (lf 103914654638221)) (lf 106115288719513) (lf 69825498701911) (lf 3522869)) (node (lf 2885984291) (lf 69823350956087) (lf 136904835899561) (lf 3375481))) (node (node (node (lf 95117487743109) (lf 10469687324) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034107016) (lf 7969930299079227113608) (lf 140754200363192)) (node (node (lf 84023517546408279781031942) (lf 139650191573046) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362477613) (lf 5839052823) (lf 3195149)) (node (node (lf 86441664369572614550798358) (lf 136354475212896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9150449853405433594024) (lf 12986944727638820388896) (lf 3162439)) (node (lf 29139809902597) (lf 140200551866551) (lf 7315742821) (lf 3359103))))) (node (node (node (node (node (lf 1335429) (lf 10470088732) (lf 1335429) (lf 1335429)) (lf 55528357404677) (lf 7084410014100092207262) (lf 68726792478765)) (node (node (lf 918828891648401540) (lf 138548935098396) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827831877675) (lf 647245) (lf 2072701)) (node (node (lf 18143619751945) (lf 13893058618) (lf 18143619751945) (lf 18143619751945)) (lf 4362477585) (lf 66526426882121) (lf 3244303)) (node (node (lf 10671579287) (lf 138553766936676) (lf 10671579287) (lf 10671579287)) (lf 34638576050203) (lf 141302345474209) (lf 3457353))) (node (node (node (lf 11074117765) (lf 1695879) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 141300197728433) (lf 139104127393965)) (node (node (lf 2214731785) (lf 138549740404776) (lf 2214731785) (lf 2214731785)) (lf 11068532859376786243596) (lf 15906513101) (lf 8523604031)) (node (node (lf 6789122479188201341064) (lf 136352327729216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 169328347742228) (lf 136903761928345) (lf 3490077)) (node (lf 53330676293661) (lf 139100906021045) (lf 130307766132901) (lf 3342687))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774371) (lf 15369576645) (lf 1144045712696787118)) (node (node (lf 1812127763) (lf 139649520484396) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 1712209) (lf 141304358772929)) (node (node (lf 51129505521677) (lf 125357748158536) (lf 51129505521677) (lf 51129505521677)) (lf 855785096552431766) (lf 15101304989) (lf 3309867)) (node (lf 123705863938193) (lf 9298023808194401697948) (lf 1071984270166769830) (lf 3309935))) (node (node (node (lf 7379382255801213173892) (lf 139648178307096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 92919941079177) (lf 12101460473106039095364) (lf 843863)) (node (node (lf 10537312389) (lf 105565330604086) (lf 10537312389) (lf 10537312389)) (lf 16040452263) (lf 1810629) (lf 3293443)) (node (node (lf 8117414157133615939724) (lf 16913129596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288703145) (lf 140202833862815) (lf 3375425)) (node (lf 93469629776035) (lf 106115691405495) (lf 1049465172316979368) (lf 3506553)))) (node (node (node (node (lf 872488965) (lf 11543830572) (lf 872488965) (lf 872488965)) (lf 99517145063587) (lf 35738356162593) (lf 8389501005)) (node (node (lf 9961593105864873607174) (lf 100066832859176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 1695949) (lf 208915598770268)) (node (node (lf 10330320810210796666888) (lf 126456320278586) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106114751766697) (lf 53332287234073) (lf 3490065)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 9445746397716005191840) (lf 3195211))) (node (node (node (lf 13221798021) (lf 15033491552) (lf 13221798021) (lf 13221798021)) (lf 8412490009117514285188) (lf 9445602264933595545760) (lf 1135037413930401964)) (node (node (lf 9731940489) (lf 102266124582956) (lf 9731940489) (lf 9731940489)) (lf 130304812884139) (lf 15906611405) (lf 141304358756543)) (node (node (lf 7969822190145161576584) (lf 1695811) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 1558297154291458074) (lf 3277089)) (node (lf 53330676293649) (lf 106115557138605) (lf 127558718357668) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 102264782405656) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 13758931077) (lf 202317522370608)) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 5436416017) (lf 141303956119745)) (node (node (lf 10478164982626875768844) (lf 139651399532616) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 855785096552431766) (lf 16980353229) (lf 3522861)) (node (lf 123708011454617) (lf 1564735) (lf 136904835916005) (lf 3441009))) (node (node (node (lf 24740957921293) (lf 100066027552796) (lf 24740957921293) (lf 24740957921293)) (lf 128104447402121) (lf 128107132035271) (lf 2039929)) (node (node (lf 1237015) (lf 13893025846) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 14832836757) (lf 3449251)) (node (node (lf 2214846491) (lf 15301640278) (lf 2214846491) (lf 2214846491)) (lf 136901614280873) (lf 53332690051153) (lf 3506497)) (node (lf 55528088969251) (lf 106115691372719) (lf 7449960491) (lf 3375485)))) (node (node (node (node (lf 2483134469) (lf 12214919222) (lf 2483134469) (lf 2483134469)) (lf 125906229436579) (lf 1441187619047604256) (lf 68726792429613)) (node (node (lf 1695889) (lf 109962437656616) (lf 1695889) (lf 1695889)) (lf 129205167022243) (lf 5436448837) (lf 141304224522429)) (node (node (lf 10330573015638421454856) (lf 12885450816) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 797232803100295312) (lf 16711950553) (lf 3277079)) (node (lf 35736342749213) (lf 103366643761306) (lf 1876069) (lf 3457357))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (lf 30239724216359) (lf 565315) (lf 7449960495)) (node (node (lf 10805715081) (lf 11543371820) (lf 10805715081) (lf 10805715081)) (lf 130304812884109) (lf 663631) (lf 140754602934462)) (node (node (lf 50031738724379) (lf 15435874371) (lf 50031738724379) (lf 50031738724379)) (lf 101167217803412) (lf 68725718605853) (lf 3326247)) (node (lf 123705863954589) (lf 139101174472877) (lf 7449927719) (lf 3391845))) (node (node (node (lf 92918464454789) (lf 10201194520) (lf 92918464454789) (lf 92918464454789)) (lf 10920688686960707141640) (lf 1630279) (lf 202317387923504)) (node (node (lf 10182728842672787832836) (lf 12080300084) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702699) (lf 123709085556881) (lf 1157563659344150720)) (node (node (lf 121506572230805) (lf 15034081376) (lf 121506572230805) (lf 121506572230805)) (lf 101717107974297) (lf 1135030266232406172) (lf 3424565)) (node (lf 8265006124671624741008) (lf 69823350956091) (lf 136904835915945) (lf 3539313))) (node (node (node (lf 9887797121270329483268) (lf 109961632350236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560081976655523119240) (lf 128106595131529) (lf 141303956054201)) (node (node (lf 30238650343447) (lf 126456051843126) (lf 30238650343447) (lf 30238650343447)) (lf 26941055115281) (lf 6376054855) (lf 3178761)) (node (node (lf 4228112407) (lf 17046683734) (lf 4228112407) (lf 4228112407)) (lf 136902151184537) (lf 12986944728738600517664) (lf 3195205)) (node (lf 29140078370853) (lf 140200686117023) (lf 16040943787) (lf 3473789)))) (node (node (node (node (lf 10000343173) (lf 12886007872) (lf 10000343173) (lf 10000343173)) (lf 99517145063557) (lf 141300197744829) (lf 139104127639725)) (node (node (lf 1695919) (lf 123156577386536) (lf 1695919) (lf 1695919)) (lf 1053944579064422562) (lf 5167947789) (lf 1153060608667254972)) (node (node (lf 88520954929289) (lf 12885606464) (lf 88520954929289) (lf 88520954929289)) (lf 20669964324) (lf 16711884953) (lf 3490073)) (node (lf 35736342732825) (lf 106115557187741) (lf 195719848296484) (lf 3277149))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (lf 88858040197222780681601030) (lf 55530236715013) (lf 140203773485287)) (node (node (lf 14027071633) (lf 125355869110316) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486540) (lf 1712335) (lf 141304359002337)) (node (node (lf 10604478619) (lf 13422420040) (lf 10604478619) (lf 10604478619)) (lf 1396149973036613654) (lf 68725718491165) (lf 3506473)) (node (lf 88521223381137) (lf 139100905971869) (lf 131407277777063) (lf 3359079))) (node (node (node (lf 110511187435657) (lf 125354526933016) (lf 110511187435657) (lf 110511187435657)) (lf 1333091880732508168) (lf 113263121064070) (lf 991287)) (node (node (lf 99516071190661) (lf 136351522422836) (lf 99516071190661) (lf 99516071190661)) (lf 11745452199) (lf 1008921229322190992) (lf 3227907)) (node (node (lf 121508719763613) (lf 15436734566) (lf 121508719763613) (lf 121508719763613)) (lf 136902151184567) (lf 53332690001951) (lf 3359031)) (node (lf 2886000675) (lf 69823350956079) (lf 128108474212521) (lf 3408249))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 8560226109437932765320) (lf 140754200232120)) (node (node (lf 100615985504407) (lf 105565599039546) (lf 100615985504407) (lf 100615985504407)) (lf 3288702993) (lf 1777753) (lf 3244301)) (node (node (lf 10805829787) (lf 138553498501216) (lf 10805829787) (lf 10805829787)) (lf 9150418326558640242840) (lf 141302345490653) (lf 3211591)) (node (lf 55528894308389) (lf 140200551866543) (lf 8389501035) (lf 3383707))))) (node (node (node (node (node (lf 1335431) (lf 11274616839) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 9371810785588751483038) (lf 8389501029)) (node (node (lf 647185) (lf 139648446742556) (lf 647185) (lf 647185)) (lf 10994736874783114616866) (lf 745551) (lf 208915598770268)) (node (node (lf 48930482233365) (lf 12482953274) (lf 48930482233365) (lf 48930482233365)) (lf 97318524526761) (lf 48934106505241) (lf 3260687)) (node (node (lf 12819095707) (lf 139653278580836) (lf 12819095707) (lf 12819095707)) (lf 172627486793770) (lf 141302345375905) (lf 3490121))) (node (node (node (lf 13221601413) (lf 704519) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 141300197728417) (lf 1135037413930598604)) (node (node (lf 5436088337) (lf 139649252048936) (lf 5436088337) (lf 5436088337)) (lf 103915728511147) (lf 14832738501) (lf 69826438225983)) (node (node (lf 7969714099905612644488) (lf 138551351017536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447589) (lf 1117015867454455960) (lf 3522845)) (node (lf 35736342700049) (lf 103916399599773) (lf 130307497435301) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 94568200896536) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 13490495621) (lf 7449976913)) (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 53331750395977) (lf 141304224751841)) (node (node (lf 51129237020685) (lf 126457259802696) (lf 51129237020685) (lf 51129237020685)) (lf 104465954168998) (lf 139103322218701) (lf 3391789)) (node (lf 123708011454621) (lf 9298023808194401632412) (lf 127558852591782) (lf 3342703))) (node (node (node (lf 7379454313395251101828) (lf 92369446043676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104447402149) (lf 12101460469257547055112) (lf 843831)) (node (node (lf 12147990677) (lf 12214362166) (lf 12147990677) (lf 12147990677)) (lf 16040583343) (lf 1810581) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 17046683727) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288703129) (lf 123160269275294) (lf 3408193)) (node (lf 1351717) (lf 106115691405487) (lf 1117020816129196200) (lf 3539321)))) (node (node (node (node (lf 2483101701) (lf 12080021511) (lf 2483101701) (lf 2483101701)) (lf 125905424130211) (lf 1441187619047604256) (lf 8389500973)) (node (node (lf 1187975) (lf 102265856147496) (lf 1187975) (lf 1187975)) (lf 129204227498147) (lf 1925325) (lf 208915598770268)) (node (node (lf 84628054144109948558278664) (lf 136351925076026) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 97318390276241) (lf 66526963769369) (lf 3178773)) (node (node (lf 14966841503) (lf 138555109113976) (lf 14966841503) (lf 14966841503)) (lf 104466222637226) (lf 9445746397716005126304) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 15301640199) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113757855876) (lf 9445602264933595480224) (lf 1135037413527748780)) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (lf 130304007577765) (lf 15906480269) (lf 140203773386943)) (node (node (lf 7969822190145161560200) (lf 704579) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163456660) (lf 1810525) (lf 3309861)) (node (lf 87046200935750735069642768) (lf 106115557138589) (lf 129757741613220) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 105563317338136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6715398561535624495238) (lf 125907840311429) (lf 1657385143260282928)) (node (node (lf 15944596496389) (lf 109963242962996) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 6510223377) (lf 1157564759124410592)) (node (node (lf 88521223397525) (lf 704591) (lf 88521223397525) (lf 88521223397525)) (lf 104465886920854) (lf 14832738461) (lf 3457327)) (node (lf 123708011454609) (lf 35738356244535) (lf 128108608659657) (lf 3457393))) (node (node (node (lf 24740957888517) (lf 102265050841116) (lf 24740957888517) (lf 24740957888517)) (lf 128105521160329) (lf 119310502125705) (lf 25233924184)) (node (node (lf 17044108140563) (lf 12214517814) (lf 17044108140563) (lf 17044108140563)) (lf 3288719401) (lf 14564237461) (lf 3482023)) (node (node (lf 4228128799) (lf 15435874390) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 53332555800657) (lf 3522881)) (node (lf 29140078338083) (lf 106115691372703) (lf 1630363545496281130) (lf 3391869)))) (node (node (node (node (lf 2483200005) (lf 12482723847) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 1441187619047604256) (lf 59930162339885)) (node (node (lf 1302663) (lf 11274936360) (lf 1302663) (lf 1302663)) (lf 837765199746654370) (lf 5436448781) (lf 140754468831452)) (node (node (lf 10330573015638421438472) (lf 109964048269376) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 864788446912544912) (lf 15101272217) (lf 3408153)) (node (lf 35736342749209) (lf 104466155389082) (lf 59930162274341) (lf 3178833))) (node (node (node (lf 581639) (lf 16643981319) (lf 581639) (lf 581639)) (lf 56628003282983) (lf 581699) (lf 8523735143)) (node (node (lf 11879456905) (lf 13892943916) (lf 11879456905) (lf 11879456905)) (lf 6936768500368374268044) (lf 647239) (lf 1153061708313116862)) (node (node (lf 50031738740763) (lf 16643981379) (lf 50031738740763) (lf 50031738740763)) (lf 103366241058964) (lf 68725987057741) (lf 3408169)) (node (lf 106113677910169) (lf 139101174472861) (lf 61029808136231) (lf 3424613))) (node (node (node (lf 92919001325701) (lf 13892780056) (lf 92919001325701) (lf 92919001325701)) (lf 1333091880732508196) (lf 56630687899719) (lf 1040505)) (node (node (lf 86321931657349) (lf 123157382692916) (lf 86321931657349) (lf 86321931657349)) (lf 11879702695) (lf 123709085524113) (lf 3162371)) (node (node (lf 103914386186381) (lf 15301640271) (lf 103914386186381) (lf 103914386186381)) (lf 136901614297269) (lf 1826911) (lf 3473717)) (node (lf 1335331) (lf 35738356211759) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 9887797121271134789636) (lf 10469629980) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8560118005452542083208) (lf 128107668906121) (lf 136904835801273)) (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 3288703017) (lf 52232641372183) (lf 3211529)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (lf 136901614182553) (lf 12986944728738600452128) (lf 3227973)) (node (lf 24741763391493) (lf 105015911309487) (lf 130857723322538) (lf 3506557)))) (node (node (node (node (lf 11074084997) (lf 13422362631) (lf 11074084997) (lf 11074084997)) (lf 125906229469349) (lf 106115691389089) (lf 139104127590605)) (node (node (lf 927837191354318982) (lf 125355600674856) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 7315628109) (lf 139104060407996)) (node (node (lf 119307817394327) (lf 123158187999296) (lf 119307817394327) (lf 119307817394327)) (lf 20669964308) (lf 136904298930377) (lf 3522841)) (node (lf 53328528777241) (lf 139101174472891) (lf 1603340847750348836) (lf 3211615))) (node (node (node (lf 1630343) (lf 17046683655) (lf 1630343) (lf 1630343)) (lf 88859811120685952352403462) (lf 11953832472922519257092) (lf 131407411994799)) (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (lf 8707709974640019669132) (lf 1695943) (lf 141304359002305)) (node (node (lf 12483543195) (lf 13893173320) (lf 12483543195) (lf 12483543195)) (lf 105015777091751) (lf 12839492372788972978204) (lf 3522857)) (node (lf 106113677893785) (lf 139100905906333) (lf 131407143297191) (lf 3441003))) (node (node (node (lf 110512261177481) (lf 126454038577176) (lf 110512261177481) (lf 110512261177481)) (lf 1333091880732491784) (lf 126457663250566) (lf 1040487)) (node (node (lf 10268876933) (lf 138550545711156) (lf 10268876933) (lf 10268876933)) (lf 12819226795) (lf 1810649) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 16643981391) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107875993) (lf 69825498701855) (lf 3359035)) (node (lf 11208532131) (lf 69823350956063) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (lf 32438747504683) (lf 8560262138234951729288) (lf 136904768684216)) (node (node (lf 86871620378758) (lf 12482797626) (lf 86871620378758) (lf 86871620378758)) (lf 35737416572945) (lf 53332287348809) (lf 3326221)) (node (node (lf 10805829783) (lf 139653010145376) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433495704) (lf 141302345490649) (lf 3342663)) (node (lf 55528088969221) (lf 140200551866527) (lf 7315742765) (lf 10200743943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21624cac2fb0821 0x250a4cbc5010a1e 0x25024ccc96b0a0a 0x26664cc85010a16) (w 0x266e29985590ae9 0x267626485390af5 0x224cfc21d0011 0xdb433f49a183c2)) (q (w 0x267e106899e9347 0x26960e281b5013d 0x1f744d3c7f10ea5 0x26ae3f887dc9353) (w 0x1ba437349ad8fde 0x1bb43aa46e78002 0x26c61d88698935f 0x1e3a4d9c5430d2d))) (q (q (w 0x424586dd0fae 0xfc41fd83c0936b 0x26e62a68492936f 0x1ee23b7c6f30edd) (w 0x26f63ab89bb8fa2 0x1b7c36e49bf8b36 0x1fac38146dd8002 0x1b7e000808d0db6)) (q (w 0x52c03781330262 0x1f843b449c1829a 0x104c4e2c7df1387 0x1d763fe875c938f) (w 0x19ea3dec7fd0f79 0xd5c33d49c986da 0x273610880089397 0x38419a89cf8446)))) (q (q (q (w 0x274e28e867c93a3 0x1fc43f749d586c6 0x1d9a4ecc76713af 0x276420949db8fe2) (w 0xaf40f0829c93bb 0x26bc3f9429d8582 0x27860d5841293bf 0x274a4f1c1fd0639)) (q (w 0x73c04f49e586de 0x80c18e49e78376 0x27ae0fa831c93d3 0x1ba604686e90e15) (w 0x1f4160470b8efe 0x27b629786908eff 0xcda4f7c3a3066d 0x1fa437a49f181ce))) (q (q (w 0x14604680510e02 0x16aa4f9c0410229 0x72c04f49f583ce 0x27e6070833493ef) (w 0x1c5a4fdc7fd0fd9 0x44c4fec7530fe2 0x2806284894093ff 0xc7c3adc6f30eb5)) (q (w 0x85411480089407 0x281e0d58416940b 0x124a504c5f90d31 0x154434f4a0b8c3e) (w 0x282e30c8a0a941b 0x16ba507c19d0831 0x1f843ef4a1189ca 0x1fee3fe87fa9427))))) (q (q (q (q (w 0x281419a47b38f66 0x285e22885ae942b 0xcca50cc5db0b55 0x28760708a1b8762) (w 0x1f2250fc2250661 0x275c3e54a218ff6 0x289627485ae9447 0x1e9a513c7670831)) (q (w 0x15d4514c7ef0fe2 0x28b628e867e9457 0x1ebc3d64a2f86de 0x1062518c76d0f5b) (w 0x173433d4a3393b2 0x28de2a8869a946b 0x106251cc4e10b59 0x62c07f4a3b8ede))) (q (q (w 0x1e3251ec3470696 0x23424587030fd6 0x290631c8633147f 0x1a6a521c4e30cf9) (w 0x62409e4a4589da 0x29265028336948f 0x19f2525c5cd0cf1 0xdac4514a4d86ae)) (q (w 0x1b2446e4a4f86de 0x4aa528c8cb11be 0x13ca529c0e10a36 0xec434d4a5581c2) (w 0x296635e891e94af 0x1eda52dc8190011 0x29763a487b78fc2 0x2252fc51b08fd)))) (q (q (q (w 0x11142d44a61903a 0xddc1b588dc94c7 0x1a0e292868294cb 0x16b2533c3ad0661) (w 0x29ae2ee8a69888a 0x223a1c7eb0e85 0x269c3b3480d901a 0x29be2ec867e94db)) (q (w 0x22538c6210d31 0x85c19a4a739022 0x276e4ed87b494eb 0x1d1a53bc8390011) (w 0x1fac39047478fe2 0x29e64e284168e43 0x1ea253dc52514dd 0x19fa53ec57b0dda))) (q (q (w 0x29742d04a7f8a4a 0xcc252ec615054a 0x1fc43da4a81841a 0x27a542c7cb1507) (w 0x26ac3da4a878616 0x1d2e3e8874a9357 0x1202393c6f30e4d 0x1d5a240c4bd097e)) (q (w 0xfb41a24a898dde 0x2a36121834a9517 0xb64547c181013d 0x2a2e1238a8a9523) (w 0x15ea1f4c3e9013d 0xfc43594a938f4e 0x19f254bc6bf152b 0x90c1384a998d92)))))) (q (q (q (q (q (w 0xc1c12082749537 0x146433f42418416 0x2a7e3e887f4953b 0xd22550c1df0011) (w 0x161c0e94aa387e2 0x16fe2df86b88b0f 0x276e20c89db0b41 0x289a552c6150d11)) (q (w 0x271420c4a278dd6 0x2aa61e7840e954f 0x1f8a555c99f0669 0x289c3a94aad8dde) (w 0x28b2513c3250ea7 0xeec1984aaf86ee 0x2ace12482769563 0x129e25484a70d2d))) (q (q (w 0x1a5a55ac4030691 0x1c8a55bc5f90a5e 0x196c44d47238fe2 0x2aee31085aa9573) (w 0xeec55ec211066d 0x2b061da869a957f 0x1ee437787570649 0x2b1610782769587)) (q (w 0x19e2563c3ab0721 0x91c04f4ac98d76 0x177c1b98a9c9597 0x9e40ef827a959b) (w 0xfcc1fa809e959f 0x2b4e2ef8a9c95a3 0x2b562a883b70d35 0x105256bc4d30b25)))) (q (q (q (w 0x1bac5494ad9879a 0x2a4e0738aaa8dd7 0x13ca56dc3bd0d35 0x152c34d4add888a) (w 0x146c06d812695bf 0xddc2ef868295c3 0x2b8e1fd83488d07 0xfa2572c3ab0d35)) (q (w 0x82c13843e787ce 0x2b9e11881e487d3 0xffe1fe83ff013d 0x1a6a574c21f0669) (w 0x18942494aeb8d76 0x154434f8aed8c3a 0x1bc6378872495df 0x122a392c3f7071d))) (q (q (w 0x1afc34c478d8f1a 0x2bce10d8aba95e3 0x192a57ac5f90d3d 0xdd454c4af78c6e) (w 0x1c96145872495f3 0x2bee09d83f90721 0x226a392c725013e 0x5fc2c34afd8a02)) (q (w 0xb9416d82788b0f 0x23740fe898295ff 0x2c0e4de831c9603 0xb841c74b058b3a) (w 0x2c1e2f8864505ce 0x2c2619189df0d11 0x2c2e22f85d708b9 0x1b6a586c4cf0ca9))))) (q (q (q (q (w 0x156c3544b0f8fd6 0x196c43d4b118c6e 0x1b643c5848a9627 0x2ec16d809e8f17) (w 0x2c561f986b285b7 0x1d7a58bc20f0b55 0xf6c20849fb93f6 0x2c6e0f3831c9633)) (q (w 0x16b258ec0fd013d 0x29a258fc22108a2 0xec45784b218b9e 0x1b5c3f4870e9647) (w 0x1a2206ac00101aa 0x1f0c3b0470f935a 0xf8e04683e30e0e 0x1e5c0d7804d09a1))) (q (q (w 0x23438086d90e56 0x29c12b825f059a 0xc4c1b88430814f 0x1411746d98392) (w 0x1454279422b8456 0x26a418e422f8a86 0x1e5e51986888ec3 0x8e412d4b258356)) (q (w 0xe5c0c2813c964f 0x2cae11c82569653 0x10423dac7b50b35 0x2cbe3448b2d93b2) (w 0x26a418f4b31879e 0x2cd607c89749667 0x2cde17d860f1661 0x11a259cc5110cdd)))) (q (q (q (w 0x142c3374b3b8996 0x27de0dc89f6967b 0x1a3a58bc5d1162d 0x1d543768b3f8fe6) (w 0x1d564e187188ddb 0x11242d64b41881e 0x1c763d7871c9687 0x2d1633781110fca)) (q (w 0x1e425a3c185027d 0x97a371c48b0dc6 0x112c2d7479183ee 0x2cce599866e9693) (w 0x9c25a5c243068d 0x17442d54b4d823a 0x2d4609f8162969f 0x19ba5a9c6591319))) (q (q (w 0x1b2434e47618ec2 0x13408b469d876a 0x2d5e2ec867896ab 0x10625acc19f16a9) (w 0x8c412b4b5b8602 0x2d7e541873696bb 0x1f4438d4b618b42 0x2d9608b8b638e76)) (q (w 0x2d9e180804d04be 0x122a5b4c19d0825 0x197447d478f8f1e 0x2db6265857a96d7) (w 0x105c4e1c9c30e71 0x25fa5b8c25f16df 0x2a9c3374b738d8e 0x2dd625585ae954f))))))) (q (q (q (q (q (q (w 0x2dde10f83650661 0x97a39cc7e10e71 0xda433d4b799386 0x2df6364867a96f7) (w 0x2a9a4d5c9ab0b35 0x9241a34b7f834a 0xb5616a829a9703 0x2cac377c6ef0e75)) (q (w 0x149433e4b838602 0x2ab6556873a970b 0x19e25c3c2570cde 0x39c1994b898ba6) (w 0x2e3607083329717 0x274a5c7c2f3154d 0xdd44e94b9186ee 0x143c17d8b7e9727))) (q (q (w 0xc6c4fe8116972b 0x2e5e4d387808637 0x2a9a381c7030119 0x1bcc38f4b9985f6) (w 0xc844d4866e8de7 0x26a63f087188e3f 0x2d625cdc6070d11 0x14345b64b598a1a)) (q (w 0x1c643f087a9173b 0x1ee654f87b88e33 0x166254fc19f0af5 0xc2404f4b9f8c0e) (w 0x70c1f34ba18622 0x2e961218a3c9747 0x1a245d3ca230ca9 0x1cee544873a9753)))) (q (q (q (w 0x2a2602684cb08d5 0xc825d5c3b90661 0x3c436f4bad83fa 0x18423f40f581ea) (w 0x166a5d7c5250bbe 0x1ea42bd47b98f72 0x19bc53e87de9763 0xc045534a7d8996)) (q (w 0x2ed612383469767 0x181c5dbc70f0cdd 0x2eee3ee866e9773 0xd2c1a482e3151d) (w 0x151428984f2951f 0x2efe32d8974977b 0x9ae1a4826b069d 0xc7a5e0c66912e9))) (q (q (w 0x1ed24fec11713fa 0x2d7c2cd47b58fe2 0xe5a595cb2b0fe3 0x1d5420c4bc38532) (w 0xd5c1a44bc5822a 0x2f260fe825e978f 0x27f25e5c3a1066d 0x1e4c2454bcd81a2)) (q (w 0x1e4e1b2832e8917 0x13ca5e7c53b0d15 0x1bac3f74bd18a4e 0x2f0447d46eb8996) (w 0x2f4e1b6832e8fdf 0x25d25eac66711f5 0xd645454bd78a0e 0x177c03084829517))))) (q (q (q (q (w 0x1f843e64bd98a4a 0x3e408947df8fbe 0x170c355834697b7 0x1f5c3bb4bdd8492) (w 0x1fa436b80008eef 0x1f40de81688daf 0x2f8614681e497bf 0x2f8e105828d056d)) (q (w 0x19525f2c5f50531 0x31c18f4be78996 0x1004201809e97d3 0x2a1e1898a8697d7) (w 0x2fb610181f5113d 0x27a376c6ed0639 0x2d4a5f7c3ef07da 0x62c04f4b538cae))) (q (q (w 0xd1c07e8aca97e3 0x12fc2e44acb8692 0x1cec12b4bf38986 0x10ba5fbc32117eb) (w 0x241a5fcc39b07d6 0x2fee48489130ab6 0x2ff632d865d11dd 0x2daa5ffc1fd1179)) (q (w 0x1f0c3834b6b8cae 0x26b64d6868a8e0f 0x164626084bd0b21 0x1aca600c6310ca5) (w 0x1fa43954c038c7a 0x18c42e5472b8e02 0x1cae395808c980b 0x301e42281fd10b9)))) (q (q (q (w 0xe9c604c291071d 0xec01e83449817 0xec01e834e981b 0x304614781e4981f) (w 0xe2a609c28d071d 0x129406041398272 0x16fe2df834e8717 0x1d7a548c0bb1521)) (q (w 0x155c35c475f8ffa 0x305602a82708ffb 0x1c4236dc6db0001 0x232388c001161e) (w 0x135c04f47078e0e 0x5560aa813c961f 0x1a25f2c2e117c9 0x13042b340698072))) (q (q (w 0x15a626085688acf 0x93a322c4c30c89 0x130c321424f807a 0x94601e82508c87) (w 0x3fa080c03b0201 0x12f426c40ff8076 0x137625e84dc89b3 0x1aa26dc4bd09b5)) (q (w 0xe4032406b8072 0x18e01c806280cb 0xb6a033c03900cd 0xfec35c42db8986) (w 0x3ee01980fa982f 0x1162268c4b509a1 0xdc22d4459806e 0x13e018804e88b7)))))) (q (q (q (q (q (w 0x110221fc435087d 0x12e42b14441886a 0x18ee25d863a8ac7 0x8fa11ec0350479) (w 0x2f42c3423f806a 0x14601880508b0f 0x3d2583c4c3160d 0xd7c56540f58066)) (q (w 0x29e25a80a69597 0x306635585f10c89 0x2370c6e10001 0x1c1404640018dca) (w 0x1c06380808c8dcb 0x2aa046c7090119 0x1ca40bd40ab8e1a 0xb4e3a782d282f7))) (q (q (w 0x14b2250c7950941 0x1efc2f7452d8f36 0x19ae3ec866a8bdf 0x1f3a382c7d10f09) (w 0x1f4416947098fa2 0x12863e884a085a7 0x2aa386c7af0f0d 0x1ebc29640ab8f5e)) (q (w 0x1ca63f087828a5b 0x1cfa3a6c7710e99 0x1fa43bd473f8ee2 0x1cc63f487308e9f) (w 0x1f023a0c7e90e81 0x1fa438047718fd2 0x1bee3f586fa8e03 0x1b6a3bac7eb0ee9)))) (q (q (q (w 0x1fac3c646db8fd6 0x1c4e3eb87128ef7 0x1b82399c7d70e65 0x1e8c00046e18f86) (w 0x2363d1808c8003 0x1cd237fc7630dfd 0x10dc22c47358ec6 0x116e21b845a88b3)) (q (w 0x116a22cc4b708b1 0x2094004445b896e 0x117625f845c8ec7 0x306222fc4bf08bd) (w 0xfc004478385ce 0x1e1e25f8b0a8f0b 0x223c6c8210011 0x210400447959012))) (q (q (w 0x1e8e41880088f37 0x223d7c8050011 0x20a400447bf906a 0x1f0e40a80088f83) (w 0x223e7c8010011 0x20b400447d1907a 0x1f662858a7c8faf 0x29a392c3a70e49)) (q (w 0x1d8c04f40a782de 0x21fa145c28b051a 0x4923f0c86703fa 0x4ec1c947e98202) (w 0x227a3f5c3e7013e 0xc443f548018c0e 0x302184c39b0612 0xfec1c7405580aa))))) (q (q (q (q (w 0x4ec1fc83928737 0xfe61fd83968727 0x2016287850b10a5 0x201442d85111285) (w 0x14142888858900b 0x20c450088529063 0x25ac284885a9063 0x135c0604a01932e)) (q (w 0xb431382c094fb 0x90c0f24b0b88a2 0x162a60cc28d0416 0x17da60dc5930d5a) (w 0x1ba43d24c1d8c7a 0x1dfe1d3877e983f 0x308617885fd147d 0x308e1d3807d056d))) (q (q (w 0x1b7a612c1850201 0x1702613c8971126 0xda41994c298c7a 0x97a616c3b11857) (w 0x24418a4c2f83f2 0x30ce3aa81169863 0x116a61ac2fb0ca9 0x1f32385c4b70e16)) (q (w 0x30e632a8c378e72 0x2ec261dc2f70ca9 0x1b2452b4bb19352 0x23f448888c9187b) (w 0x3d611980f4987f 0xf34620c5570d69 0x3d611a80f49887 0x3116026850d1675)))) (q (q (q (w 0x311e4c585d31295 0x1042624c04d1675 0x17e432a4c4b85e6 0x313e33488d4989b) (w 0x1c6a628c4c9147d 0x8441984c538e0a 0x315e4d389ea98ab 0x24a262cc73f0f11)) (q (w 0xa9262dc6c90d76 0x97a036c2f500da 0x31764a482f5809a 0x317e02381a9022d) (w 0x1f32630c5d30b85 0x174c33f4c638e52 0x319e22a846498cb 0x18c42d485c10872))) (q (q (w 0x1c2432a86530bf2 0x18c43264c698e0a 0x31aa636c5f918d7 0x1912635c6b30e12) (w 0x31be2e085c705ca 0xcc2638c66111dd 0xd5c33f4c7386ae 0x31de2e685aa98eb)) (q (w 0x193263cc7ad0fa5 0xa452d4c7b950a 0x31fe0ef825098fb 0x21f2640c8ed0925) (w 0x32160d58c83833a 0xd1c1a5818b01fd 0x190e2f88642990f 0xd2c06380ed0225)))))))) (q (q (q (q (q (q (q (w 0x9740f38231066a 0x7e42cd4c8984be 0x323646984929917 0x3222647c61f0c32) (w 0x2f22648c73f0de6 0xf7c3724b6596ca 0x18c42e04c9387ba 0x325e5368412992b)) (q (w 0x2ffa64cc753063d 0x246c2494bff83ea 0x32761ae867a9937 0xd3a37ec7770df9) (w 0x32861188c9f81da 0x10cc21683ef1741 0x582652c35d1947 0x1e2c37c4ca7827e))) (q (q (w 0xa941508073050a 0xf3431886b29953 0x32b61ea8b689957 0x1a7a657ca6d0639) (w 0x19844b84cb18c32 0x32d6012822c9967 0x1d5a65bc5fb0b35 0x1ccc11f4cb98e12)) (q (w 0x32f628f8b569977 0x32fe07683cd178d 0x230c11182110fa1 0x319628f8c649983) (w 0x1e3a651c3b51945 0x88c19746098c12 0x33161188c049987 0x124a663c6210d3d)))) (q (q (q (w 0x133c0554cc99132 0x3ea665c0470606 0x6a466547118e22 0x65c0bb8110999b) (w 0xbb41e88410999f 0x65c1e9841299a3 0x259c35f891899a7 0x974167865299ab)) (q (w 0x1f9c39f804d0996 0x335e17787e30e12 0x336625a84b90af1 0x1954167859704ad) (w 0x19ba66dc2ef0ca6 0x18ea53cc30114f2 0xef443447c58f8a 0x12ec3294cdd8776))) (q (q (w 0x29644944cdf896a 0x1afc365897e94b3 0x338e1a8833299c3 0x339601980310229) (w 0x1e3a673c3d51895 0x1b6c36e87030c6a 0x95c007825c99d3 0x33b60d2841299d7)) (q (w 0x45a0d1c1a30af5 0x296a677c047034e 0xd441984cf181c6 0x33d60f6859a99e7) (w 0x33de17b8301115d 0x323267cc65d118d 0x1ddc3724cfb8c3a 0x33fe180841099fb))))) (q (q (q (q (w 0xfc41a34d0187aa 0x3286650825c9a07 0x76612f81d904b9 0x341602181ff04bd) (w 0x2e623c8c0430f21 0xbec4444d07833a 0x342e4e284109a13 0x28fa686c6211111)) (q (w 0x343e4ab8933105e 0x22d440588b1147d 0x12d425d864a9a23 0x89410a880c9a27) (w 0xeb44344d158452 0xee445d4d17875e 0x69c20c4d1990fa 0x18f435c4d1b85fe))) (q (q (w 0x299e1128a669a3b 0x104268fc7430e05 0x104a690c2ed07ba 0x348451f819707be) (w 0xcee19d825c9a47 0x34964018873147d 0x95a693c16d0711 0x104a694c2cf0592)) (q (w 0x2b42693c3d31a4e 0x34ae21684330622 0x2c92691cd1b1a45 0xc045924d2d85e6) (w 0x233c2e988da9a5f 0xfc4361842c9a63 0x1b0c33d4d3386ba 0x133c2648a409a6b)))) (q (q (q (w 0x52a520c6550c9a 0x283a69bc1310326 0x318c2344a0f8602 0x34e625a84b719be) (w 0x1efa69dc3570669 0x22a269ec88101c6 0x31d269fc86b0766 0x34aa6a0c5d90a3e)) (q (w 0xbdc5d44d2b875a 0xb941274d438c1e 0x351e2e385c11a8b 0x322a6a4c3af0665) (w 0x79c12a4d4b8c2a 0x35361a58d3b0462 0x45408b80ed018e 0x181c6974d4f86ae))) (q (q (w 0x354e4ef831c9aa3 0x355e0fe8d558d12 0x288c3254d598c0e 0x1fd43444d5b8d12) (w 0x352c30a8d5d9376 0xccc1088cf09abf 0x174c4864cf198e6 0x358e4d487a89ac3)) (q (w 0x288e3448a230c99 0x192a695c3691a55 0xda45334a219442 0x359e51986909acb) (w 0x2caa6b4c1f91655 0x35ae0fc82f70c16 0x35b607b80f30dbd 0xd2a6b7c29503c9)))))) (q (q (q (q (q (w 0x180c6454d7186aa 0xd241268b1c8c07 0x2c761ad8bef068e 0x45a6b9c0d1063d) (w 0x2c3a6bac043019e 0x2c3e2c685930aca 0x1c0a6bbc3690cf9 0x5340b980750df6)) (q (w 0xe8419841738296 0xd7433e4d79842e 0xb740f182989af7 0x35fe4d481169afb) (w 0x289c20c800f1865 0xb94359400f81a6 0xdb46bc4c3385c6 0x360e4ec86889b03))) (q (q (w 0x361617d860f082a 0x19546c3c7090ed5 0x183c6c5c4151b13 0x6440974d8d85f6) (w 0x268e2ef89a29b1f 0xf646c8c19b0825 0x36565fd85749b27 0x365e114821514b5)) (q (w 0x36526ccc50b16fd 0x10626cac90909fa 0x24145054b7996f2 0x36766c384189b37) (w 0x1eaa6cfc30105e9 0x1aec33e47ab8e0a 0x368e34a867c9b43 0x368a6d2c3570666)))) (q (q (q (w 0x2d8c08a4da389be 0x369e0268b6384be 0x2ba26d4cd9b0d31 0x1aec3594ae986da) (w 0x4426d6c6311b57 0x24144dc4daf833e 0x36c61a98ba49373 0x19e26d9c21514d1)) (q (w 0x14644804db58a32 0x105c35385789b6f 0x1c243b487a90ca6 0x132c08b871b1352) (w 0x1a9e0d58301009a 0x35fe3b4804d1afd 0x26e26dcc0f916c5 0x26e634c869b0c3a))) (q (q (w 0x1a9a6ddcd9b1215 0x361c32646a78a1a 0x36fe28a867c9b7b 0x26ca6e0c0e914b5) (w 0x147c33e4dc38d8e 0x371e0c185689b8b 0x164a6e4c2b10455 0x12a4252822f02b2)) (q (w 0x276a6e5c5430d8e 0x6440ac822f0872 0x276e6e185f911fa 0x1eec6e6c73f05e9) (w 0x11c42d089011b9f 0x1bbc5ae4dd18872 0xc9452d875703ca 0x374411780c701ca))))) (q (q (q (q (w 0x276c2c9862b0be6 0x22b41e082f31b96 0x370c2fc88fd0d8e 0x23240fe85430cee) (w 0x24146e48aed1216 0x24024edc88f1b86 0x1eec2e9873f05ea 0x10e459585a1121a)) (q (w 0x8bc47181f905e6 0xeec1948357115a 0x242c2fc88fd13b6 0x1b1c2a18dc30d36) (w 0x2bb41e049db911e 0x168421c822f01b6 0x7f418e87571376 0x276c426836f1192))) (q (q (w 0x242c2fc8905111e 0x1b1c2a18dc30d36 0x276e333890c845f 0x8bc1b085d511c6) (w 0x36fa117cdc31b36 0x8be1178b5d8d8e 0x19e26e1c2f31ad1 0x1b1c1178dc98a2a)) (q (w 0x372e3638b92845f 0x2fdc48082391ac1 0x34437782f705ea 0xedc4f5886f0eae) (w 0x238c6e5884d0d36 0xdcc44781f51af6 0x1a142058c3f16ba 0x8bc2a18ac1115a)))) (q (q (q (w 0x8be28a86c70cf2 0x22b2560c2f705e9 0x79c0fa8c770c42 0x30fe1b9867a97ef) (w 0x171a5bdc6c916f5 0x19a44714d618462 0x241c3648c9d1b97 0x70c18984329ba3)) (q (w 0x375628e8af89ba7 0x182c6ebcac30b35 0x241a6edc2031bb3 0x1345b24ddd8cca) (w 0x242c447890105ee 0x2d962e685d50ba6 0x2d946efcddd1219 0x22b448385031ba2))) (q (q (w 0xec446480d1076a 0x24241db886f033e 0x2d966ea884d045e 0x7e402687f104bd) (w 0x174c447890105ee 0x242c6ee890d0baa 0x1a6445685f91b52 0x37544268b651372)) (q (w 0x21325b2c6c91ba2 0xd8c5c24da993aa 0x1acc1e68a07109a 0x193431886371226) (w 0x1eec3db876f0f9a 0x174c485890d1916 0xc0411789090bb2 0x10626e8cb6511fa))))))) (q (q (q (q (q (q (w 0x27544268dd58356 0x132c32a87d50ede 0x8bc4848dd11202 0x37465b288fd0602) (w 0xc042658d9d0ca9 0xeec6394de18356 0x166c0f381fd1192 0xf3450387671506)) (q (w 0x18c431b89130d66 0x242c4868d9d0c9a 0x378448085d90ba6 0xc0411789090356) (w 0x37444568b6511fa 0x37846db4dd19b52 0x19e433d8363109a 0x23f411789091ba2))) (q (q (w 0x378e5048dd196ca 0x21bc0fe80d10649 0x22b41dd83bf1192 0x16dc59d4de58c16) (w 0x1434026865304ba 0x1734480890d0996 0x16dc4864de78bb2 0x194c634825d1676)) (q (w 0x36dc6f4c4cb009a 0x242c6f3867909fa 0x269c39c87291bca 0x10643b387690ed6) (w 0x6ac6e883011bc6 0x2d9447e822f1212 0x8bc48481ab1b3a 0x36a45b288fd0602)))) (q (q (q (w 0x374628c8b889b53 0x19543e58a831915 0x374448084cb1bc7 0x22b41808d6b121a) (w 0x1a642fc8dbb1bcb 0x23f411789091372 0x26e66d488e316ca 0x16aa6ddcd9b0d2d)) (q (w 0x79c19a4d979b2e 0x8e4070836f04ae 0x17346f3890d109a 0x1ce439487091b2e) (w 0x69420c87690ed6 0x36ec2a8886f0782 0xc0411789091b36 0x2d9447e8da911c6))) (q (q (w 0x60c2b34d979372 0xc745fb89da9b37 0x69420c8767134e 0xeec1df88c910de) (w 0xc0411789091b2e 0x2d9447e8da911c6 0x182c6f249db9372 0x6943a94bf7915a)) (q (w 0xefc464886f13c6 0x276c4858bf70776 0x238c180822f1212 0x26e45b288fd1b52) (w 0x1d4e305864c845f 0x194a4dcca6d063d 0x155c35849db8996 0x15e4518841696cb))))) (q (q (q (q (w 0x1ac43598557079a 0x365e332890c97ef 0xd846d4c67b0baa 0x8bc447866911c6) (w 0x175433d422f920e 0x37960c785669b77 0x166a6f5c6b10d66 0x3445ac4ded83fa)) (q (w 0x2ec65d88b589bdf 0x1ac26f8c4e10b51 0x133c6284de59bca 0x37ce330890698a3) (w 0x8be11786bb1226 0x10426fac76f1631 0x36c0974df78ede 0x37ee32f890c9bf3))) (q (q (w 0x1ec26fec1ad0831 0xefc34f4a3b9476 0x18262fd86089bff 0x105c700cd870ca1) (w 0x31f61088c7c9c07 0x381638086f900e5 0x170463785f11be1 0x2ac610b8ab09c0f)) (q (w 0x2bd2518ca310af1 0x1da42084e098aa2 0x38363b484189c17 0x10aa707c4cb0af1) (w 0x1b0c0d98e119742 0x34ce1ae8d3307e2 0x33ca709c24b069d 0x1b0c5c94e15875a)))) (q (q (q (w 0x1acc0c88ad89c2f 0x1b04348852f0b26 0x18c431b84c51226 0x1fcc3e6864d0caa) (w 0x18dc5114ad98ed2 0x371436089131c33 0x166c0fe88c906ae 0x147c1808ad90f6e)) (q (w 0x1a241ed89dc95b3 0x23246e08d3a9b8b 0x242a70dc1e703fa 0xc046f34e1d98ee) (w 0x1ca439c85db111e 0x379e3b587090ed2 0x387e2ad855d07c5 0x241a710c36f14fd))) (q (q (w 0x2442711c9090a06 0x7f46a9822f1736 0x1b7464984129aa7 0x7ac18f80cb020e) (w 0x1d6c68d831d03f6 0x27d2712c7f90ede 0x17e46a9890b0ce6 0xd8c4268e250d12)) (q (w 0xd8444783571192 0x23f448188ff102e 0x354e117891106ba 0x1bbc085840d04bd) (w 0x1da451384110eae 0x2de2713c325135e 0xc047138109020e 0x23241b0888f1aa6)))))) (q (q (q (q (q (w 0x23f41b1884d06ae 0x1b04711410786ba 0xd8c42681071226 0x9740ec8cba820f) (w 0x275c3444d539926 0x24042e98d969c47 0x13f433f890709fe 0x181c56c4107820e)) (q (w 0x389e330891295b3 0x41c4848e298d82 0xee46784107920e 0x23f43618e2699e3) (w 0x24445d483011c4f 0x24242658907045e 0x1a1c51485709c57 0x223c3038e2a9c5b))) (q (q (w 0x17342ea89011216 0x24446ee890d0ba6 0x37761b1867f045e 0x181c715c3011751) (w 0x2404485888f0996 0x24442e985cd0baa 0x115c2344e2f845e 0x38a428e8ddc9c63)) (q (w 0x79c6cf4ddd920e 0xd84697888e9c67 0x8bc48886070cfe 0x37a63848de89a5f) (w 0x268a71ac6071751 0xb9c2034e378a32 0x17542e44e398d56 0x377440c8a3c8b93)))) (q (q (q (w 0x22b46b2890a9c77 0x8bc488860f0c0e 0x38f60728a5a9acb 0x38ea57bc4cb15ed) (w 0x28a43454e3b86c2 0x365611789111b2a 0x6ac20987550229 0xd2c1e680ed1c4e)) (q (w 0x1344838107068e 0x38ec4478ddd109a 0x38fe33f85191202 0x389c4838e2f1b2d) (w 0x28ac3454e2f920e 0x38be7178e3e9457 0x104590845f08fd 0x1114192811703ce))) (q (q (w 0x16a42fc8d669c7f 0x38fc06384f30a5e 0x1ca46f48901088a 0x1dac4d389a90e72) (w 0x242c20c87670ed2 0x41c40c8d2f0602 0x19cc33a8e3b111e 0x8bc48883571192)) (q (w 0x38bc1ae88fd0356 0x26d2697cddd109a 0x296c24981d70bd6 0x23fc48184470886) (w 0x296a717c905102e 0x21bc71e84f3088e 0x15ea52dc52f0a76 0x146452d8d670c8e))))) (q (q (q (q (w 0x23fc4818ce903ae 0x1eb41178911102e 0x191e18084190eda 0x17e430381e71c39) (w 0x8bc488864d04ae 0x24043238665121a 0x13402180f701e6 0x1c2467781170222)) (q (w 0x1da43b589a90e72 0x23f418081ab0832 0x41c6f989130d86 0x8c44838ddd109a) (w 0xbc470f46479a5e 0x6ac20984190aea 0x41c19c88171206 0x33a64838ddd109a))) (q (q (w 0x383c480851914b5 0x296e11789110aea 0x1a22677cc210d11 0x9246ef4e3b8bfa) (w 0x191e6978647111e 0x24426efc6c311f9 0x377a71ec22f0d22 0x15c42bd8bfb0356)) (q (w 0x132471e87f70f5a 0x8bc48885370c1a 0x15ac6ee884d020e 0x10641828ce897f7) (w 0x1fe43fb876f0f5a 0x1a2c6ee884d0356 0x365a674c22f1222 0x1064180888f0492)))) (q (q (q (w 0x21340d58d2f120e 0x157452d4d979bba 0xc144478cef0486 0x205c47f89030602) (w 0x2fec6978907020e 0x14c46ee884d0356 0x275c117891119d2 0x365c3b687ad0ece)) (q (w 0x33ac0658e2e9bbf 0x34ec28c88c909e6 0x90c0ef8901111e 0x8c40838a5b1c1e) (w 0x377442681ab1a5e 0x14c432380c70a5e 0x2fec117891119d2 0x1db43d687690e72))) (q (q (w 0x194a52dcddf1b2e 0x17e470e4ceb8c72 0x95c32a81e71c36 0x8c4675890d0496) (w 0x924675890c9c37 0x38c270dce1b111e 0x2b4c48689010092 0x1da70ec3610492)) (q (w 0x353c00988c903ea 0x223c0238ccb04aa 0x15b470d8a3f1c3a 0x1be46ef8a5b0aba) (w 0x1ca43848e3b0f16 0x1db44eb89a90e72 0x365c3b387690ed6 0x41c40b88ff1206))))))))) (q (q (q (q (q (q (q (q (w 0x6ac6978231120e 0x191c29d8ddd109a 0x24446748bfb0a62 0x4e4838e27045e) (w 0x4c4848e29120d 0x79c06383248027 0x1de2228b2109e6 0x95a083c1e70649)) (q (w 0x35742d0425583fa 0x11ea323c1fd0adb 0x65c1f146f9817a 0x346c20c8411059a) (w 0xd846dd4a5b84ba 0x2e9e5d3869097f7 0xd84665c5db0cf5 0x6cc5f78e1099d3))) (q (q (w 0x14546ca4d2f8386 0x365e0bf83489b2b 0x14546eec5670d69 0x4c1ae8d971af6) (w 0x377e6f9891307e2 0x3846265860f1751 0x244c1f8843105d2 0xd7411789111be6)) (q (w 0x145448485191202 0x37ce6ef80131af6 0xc3444784cb1761 0x67c6ca83f10862) (w 0xecc437853b01a2 0x377c6f988ad194a 0x145442689011212 0x35ec5c984fd0a32)))) (q (q (q (w 0x2444482881906ba 0x19525d8c013045e 0x379c384890b0c0e 0x8bc48884190ed6) (w 0x36a44474d958356 0x24242658d950602 0x1454483884d1202 0x19f433d89d30a32)) (q (w 0x36a65d888fd0026 0x2f246ca8de91215 0x1dac026850d0996 0x10643b487290e72) (w 0x37b26cac3010356 0x2d5c4858ddf8c0e 0x2a0c6ca89010a32 0x4c0d584190ece))) (q (q (w 0xd8c426822f1222 0x36a41b0888f0602 0x242a6cacbb111fa 0x37445ab890d15b2) (w 0x2ec447e822f1222 0x14546d48361111e 0x2b660098d951212 0x1cdc6f3c9a70639)) (q (w 0x37ce0fe8bc91bd3 0x296e3b7873f14b5 0x1b6c20880cb1371 0x69c0cb870307c6) (w 0x3876065831e9c37 0xd3a713c7030db6 0x38a66d4836301fe 0x1632717cc9f0219))))) (q (q (q (q (w 0x38a443785650a8a 0x1da44d48e2f01a2 0x8c411b8e1b0832 0x367c0ec825d03f6) (w 0xce440b88ff1206 0x242c525890d0d42 0x2b64480804d1be6 0x23f41808363109a)) (q (w 0x36a41b0888f1762 0x365448485150026 0x164c2628cea9c53 0x21bc0cb854507c6) (w 0x283c20884191a36 0x1f5471487390ed2 0x242c525890d14b6 0x2b64480804d1be6))) (q (q (w 0xc046ca89090a2a 0xd841b1888f109a 0xce440b89031b52 0x1a845d888fd0026) (w 0x3440ce831a9c53 0x3dc28381148637 0x8dc7138e1b120e 0x97452581fb121a)) (q (w 0x1ce4485825f03b2 0x1da46f989a71352 0x145402680a10ece 0x24041e68beb0822) (w 0x2b6471483011212 0x240c1b0888f1b2a 0x241440c881711fe 0x4c4ea884d0672)))) (q (q (q (w 0x386e3508bb111fa 0x38c411b84cd1c4d 0x97452580f7121a 0x1ca448581eb022a) (w 0x3c4d389a90e72 0x1d9c3b48df316f2 0x106428a804d0a0e 0x2b6418089091202)) (q (w 0x205c47f89031b2a 0x23f400989d5109a 0x6441b0888f1762 0x3de4838da91c36) (w 0x37cc4858a4b1bf5 0x24244808515009a 0x21346ca8ad90602 0x3dc489801313aa))) (q (q (w 0x36a207bcbb111fa 0x3de07b888f06c2 0x205e40c8db11b81 0x23f240cc1ab1b19) (w 0x22b41e6881907e2 0x34ec1338217068e 0x132c3308913102e 0x145442689071212)) (q (w 0x19f4117891113aa 0x272c2ef890106ae 0x99e00980f71192 0x274a40bc2f7174d) (w 0x3dc464801306ae 0x6740638d7e9033 0x21bc69d8901141e 0x23f467882250bb2)))))) (q (q (q (q (q (w 0x181c6b288ad1216 0x272c11789110c1e 0x4c1ab867d09fa 0x99c44780f71192) (w 0x2e9a437c819109a 0x242247fc4cb0a76 0xd5c33e8de10a2a 0x223c07b88c90026)) (q (w 0x21bc40c884d04ce 0x23241ab8dbe9033 0xd1a437c01301ee 0xfc454a89018b7a) (w 0x338c63e8cf29207 0x132c6a188ad075a 0x8bc488886f1212 0x99c44780f71192))) (q (q (w 0x19f46db881911fa 0x4c07b88c906ae 0x15742ac8a3e8027 0x8be361867c81ef) (w 0x37f2009c0131b95 0x173433f426785fe 0x1a244ec8b189033 0x2436303830110df)) (q (w 0x1682009c013120d 0xc0412b49138c0e 0x2e0c3ab4ad98472 0x31dc63685c29633) (w 0x2ec62fc8c769707 0x1a2424f85310f1d 0x14c4345449f8d16 0x31f629784f298db)))) (q (q (q (w 0x36c0944cf18872 0x176c33f4d65837e 0x2eae10b8baa9aff 0x36561bb851d1afd) (w 0x1cda6d4c5310d21 0x7f45954db793ae 0x372e06d84f29b83 0x378618087391c15)) (q (w 0x4526fdc3b913e1 0xcee379873f0676 0x318e32a8c6308d5 0x93a6fec6c10cf1) (w 0x181c6b34e0b85c6 0x38a60f385ac9c37 0x3722117c369045d 0x8cc36f4e2f8d9a))) (q (q (w 0x1c2438d4233846a 0x6a418181150caa 0x1c6e4ff8bac846b 0x30824ffc4fd0cf9) (w 0x6442184bad8c1a 0x181630286889843 0x1a2c298853719dd 0x325c18f4e3d87b2)) (q (w 0x38fe07e8ab4992f 0x241a720c0e1025d 0x365c16d4e438cb6 0xb6e1f8842d0856) (w 0x27a6cbc21b0b55 0x1682722c1c30366 0x33418f4e4783fa 0x3360f982070db6))))) (q (q (q (q (w 0x390e0098e43121d 0x3926124835f068d 0x1b92399c7330dc9 0x15ec2ba80a902f2) (w 0x126c21f42c7858e 0x4aa725c59d0b36 0x1062726c12f02fe 0x39460d08e4f860a)) (q (w 0x26ca559c35f1565 0x190458a4e538bf2 0x1b5c3b9843e962b 0x395e3188a949cab) (w 0x1a2a729ce530b35 0x1ee455245358a6a 0xd3607e834c8f73 0xc4c1858bef013e))) (q (q (w 0x132c2b84e5986e2 0x3976124834a9cb7 0x1a2272fc2030ec1 0x32c1904e618c02) (w 0x6472a4e6383fa 0xdfa732ce630642 0x399e19b8335075a 0xcc2734c667118d)) (q (w 0x12bc5ba4e6b842a 0x39b63108af096eb 0x39be16f82e303c9 0x39c6026850d022d) (w 0x19fa739c9611415 0xb40044e758baa 0x17c463b85a91cef 0x171c63785c10496)))) (q (q (q (w 0x21e42494e798b9a 0x11be237845c90f3 0x39ee12485d50b8d 0x88410787850b8d) (w 0x39fe29d8a2a9cfb 0xfc22e85251479 0x175433f82490b8e 0x9cc05b8276947b)) (q (w 0x3a0e3db859a9d03 0x3a16094801d0259 0x45a743c0670259 0x13ca744c0d3008a) (w 0x3fa745c0db0a36 0x6ac7384185830a 0x76c16186de9d1b 0xb0e0d6840d070e))) (q (q (w 0x52c34681351759 0x1304358468d860a 0xee41974bad8986 0x3a46303859a9d1f) (w 0x3a42749c6bb0cf5 0x3a5e3038e959aba 0x3a6649182fb117d 0x231274dc3af19c5)) (q (w 0x22e274ec8c30d76 0x210a74fc91d05f6 0x1edc2cf4ea18a76 0xe8c199459f8fe6) (w 0x3a963038a229d47 0x3a9e106821d0f35 0x1f3a754c21f14d1 0x62c71c4eab843a))))))) (q (q (q (q (q (q (w 0x9242e183470696 0x1314020847c9c73 0x3abe30786889d5b 0x38c2758c21904f5) (w 0x17e42d54eb38082 0x91c20083469d6b 0x9cc74083169d6f 0x15ec5148690862f)) (q (w 0x3aee0cf853b1d73 0xcd4277c4ef0b59 0x132c2868eba9d7b 0x3b0607480089d7f) (w 0xd2a761c3cd1695 0xba762c03b007a 0x13fc42c4ec7889a 0x14ec0d28eb89d93))) (q (q (w 0x3b2e07487ce9d73 0x362a5b2c63116c9 0x15ca6c5c1ab0996 0xeec34c4ecd8f52) (w 0x21fc07187a29d9f 0xd2c0c583469da3 0x10ec21e89b49da7 0x1a3e4eb868e9dab)) (q (w 0x391276bc1e71d21 0x3b66215842d0616 0x166a6cbc5db1b2d 0x2a7276dc2030c16) (w 0x198446a4edd8bb2 0x3b863d68e0e9dbf 0x3b8e12383f7068d 0x381a772c03f08b9)))) (q (q (q (w 0x186434c445d88ba 0x3b9e330889a9c0f 0x3232774c5d10b8d 0x175c2e14eeb8a9a) (w 0x305610c8c149ddb 0x3ba2510ca210d51 0x88453b4eef8492 0x14544b54ef1841e)) (q (w 0x3bd625184da9de7 0x25b277bc6070c8d 0x25a42494ef98cc2 0x3bf6307868e9df7) (w 0x10f621e82070b39 0x36ba77fc4cb08c9 0x1a626d7c0f90a06 0x316c34d4f018c3a))) (q (q (w 0x3c1605a80669e07 0xcd2783ce4d0201 0x3c2e06e8f09843a 0x363a786c73f04ad) (w 0x31642344d8f8082 0x1f453e4c59964e 0x243e009890e94fb 0x1e1a22fc03f08bd)) (q (w 0xfc2374787807e 0x3c3e4b0849288df 0x124a788c9050925 0x338452c4f13916e) (w 0x338668b8d3e94b3 0x28f201bc0370e15 0xd8473a470b86c2 0x30561878c149a2f))))) (q (q (q (q (w 0x3aa2675c2ef19d5 0x1c5d24d3f8bba 0x39f62e88e7c974b 0x309a547cec5151d) (w 0xe743f54c27900e 0x21de43b8d248fd7 0x34ca692c6c31a55 0x10d472a4d2b8766)) (q (w 0x16462c88b0e9a67 0x8ca587c0331ad9 0x12e407b4233806a 0x314625a8c5081ef) (w 0x387a697c3b31a5d 0x10d476a4d6d8972 0x2c2e0138b0a9c3f 0x2902163ccd9058d))) (q (q (w 0x133c11a4a4199be 0x33be1828cee846b 0x18a6314848f0c5d 0x2c2a317c0071b61) (w 0x11c11a4b0b889a 0xdc402d8124846b 0x39562f983969b63 0x2f82754c66711f1)) (q (w 0x188c2d74be18416 0x1ce46cf894a9dab 0x281c4c787690a32 0x218c4be830114f2) (w 0x70c5ef81c5124e 0x6ba78ac4fd0322 0xd6c1a4472b8e56 0x7ec0f586dc9e2f)))) (q (q (q (w 0x1b3428a8d7a9e33 0x3c7606c8ea29e37 0x28fa78fc04d0229 0x1a2c3098f218a62) (w 0x1a42791ce610d12 0x1a2a309c6130a6e 0x20bc4c2889f1c4a 0x389642e89571266)) (q (w 0x10b416c80b717e1 0xe3a5f8c0390866 0x7843e14f258be6 0x3ca62a78c809e4f) (w 0xcda795c75b13d1 0x1344744f2d8452 0x3cc610a83369e5f 0x2a92799c04d185d))) (q (q (w 0x37ea79ac9af0fe6 0x18dc63d4f37844a 0x3cee1f5838e9e73 0x170c18585f50c89) (w 0x9142eb81e504e6 0xda45fe88f69e7b 0x26ac59c4f3f9716 0x2ce455682f49e83)) (q (w 0x8a410a87c2955b 0x382447c4f4393e2 0x6643724e098c0e 0x23c4666857b19b6) (w 0x1b745de849d092a 0x34c21c88e91cca 0x33d47238f41018e 0x1eb43848e630642)))))) (q (q (q (q (q (w 0x1f8c3ad873f1506 0x19bc3f387dd0fca 0x23ac40988e71c12 0x333679f88c703fa) (w 0x391c7a084991cc9 0x1f743ad8a8319ea 0x204c473866f0fce 0x333479f88c703fa)) (q (w 0x181c34f88f88933 0x333429784990bf2 0x33362a68c808933 0x229a66dc9a7063d) (w 0x37f446b4e098cc2 0x1b044784e6591c2 0x1b0448f4f3f91f6 0x12b434d4f459252))) (q (q (w 0x3d2635d8f478d32 0x278a7a5c36d1b75 0x3b927a6c41114da 0x6745134f4f8a4a) (w 0x3bdc46b4a2781a2 0x3d464be8977113a 0x22443038b6105e9 0x213c48b89271242)) (q (w 0x244c19288d896c3 0x25127a9c9a71506 0x1cdc6cf88cf1dee 0x3bdc42e4f539ea6) (w 0x244a77bcf531092 0x3bdc445889f1586 0x3bde18484089587 0x3d4e47c86671315)))) (q (q (q (w 0x3d5647986671301 0x22842d087b31621 0x3d5e44e889b113e 0x1a2277bc2d91ded) (w 0x197c46d4f598fe6 0x3826704889a9eb7 0x124a7aec60712d9 0x8446fd4f5f8c46)) (q (w 0xaf425284d89ec3 0x3d8e1f3807d0182 0x362a7b2c3a70846 0xc045954f678602) (w 0x217c7b389229ed3 0x25e27b3c665128e 0x24727b3cf670cca 0x23bc4b6896f1ed2))) (q (q (w 0x19a44464f679ece 0x3d9c7b6c89b1ed7 0x77c10985f90b8e 0x1f461182bd03ce) (w 0x1c7b286d307fe 0x1a41e6828d074e 0x3d9633d8ee5000a 0xfdc0ef8c23013d)) (q (w 0xe9c0038393190e 0xe9c5774f67851a 0xde420f8f6295df 0xa3400383a71eca) (w 0x140348aef1ec2 0x3d9633089289ec7 0x2a0c5888e91130d 0x105c3b287670ff6))))) (q (q (q (q (w 0x1346f94e918602 0x260442f83011be7 0x25fa7b7c94711b6 0x3d947b78e910cc2) (w 0x3dc674b896c9edf 0x5440a78f151ede 0x13641ca80c10322 0x79c03e8f61074e)) (q (w 0x3c561468c230426 0x264a7b8cf7112e5 0x3dc47b78f738cc2 0x3c5425280c10322) (w 0x19e477285c71c12 0x79c0ef82130da6 0x27c03e8c23057a 0xe6c1c983e507ee))) (q (q (w 0x141d380691ec6 0x2bbc7b0828d000e 0x61c04f4393879a 0x19412083951e2b) (w 0xe9c1c9820b1846 0x9061468007000a 0x308c1ca8e6f1e29 0xa3400383a70416)) (q (w 0xb9c15985f68727 0x61c39284091cde 0x124c1f383ff072a 0x1c1d3808300fa) (w 0x3b942e542e7851a 0x308a7b1c5f11847 0x3dbe1ff8c23960e 0x3c7a7bac3011c05)))) (q (q (q (w 0x3dd442788e501f2 0x132c32587d50de6 0x245c1808f4c9e3f 0x23c27bbc8cf128a) (w 0x3ddc78f8f798cd2 0x3c7e27e81911ed6 0x226c48e84cb1ee9 0x18c478f896b1282)) (q (w 0xfec2798ee50b96 0x39141ca8c23029e 0x129404980c10322 0x124c2a784a91ede) (w 0x16940ef85e51ec6 0x1a415e82b70bf2 0x141d382410726 0xf347b0828d000e))) (q (q (w 0x19a4472424185ce 0x1f543b784111e3f 0x22527b7c4cb0caa 0x3d3448f4f759eee) (w 0x3dde4bb889d11ae 0x3d7a7b7cf6f1ee9 0xe9c1ca4f5f8c36 0x2f9c7ba4f7b851a)) (q (w 0x3dd6208876b0e12 0x3dbe48f8f6f1239 0x3d847b78f751eed 0xa3418482e9079a) (w 0x61c16c809f061e 0x3d7c2fc82411ef6 0x19844b54f6f800e 0x308a7bec97f1eeb)))))))) (q (q (q (q (q (q (q (w 0xcfc0f24f7f8496 0x1b4c7bf85e50cf6 0xabc7af8f6f0736 0xa341848aef074e) (w 0x61c16c809f061e 0x3dbe12080071ef6 0x23544b68f4d1135 0x233c17a888a9eff)) (q (w 0x1ce46578f819092 0xf347b084110ed2 0xb6404f830f05d2 0x9040038f7b030e) (w 0xa347b782bf03ce 0x30e27c1c3a705ce 0x181c7c2c2f50996 0x245c49389211122))) (q (q (w 0x84c7c1891f109e 0xc3c7b782bf03ce 0xc247bd8187013e 0xb9c12082e905b2) (w 0x2bbc14683a7000e 0x3dbe180889c8483 0x2d2610986231691 0x9061d382411825)) (q (w 0x306418783ff1ded 0xa341d3800717c6 0xd046124c1985ce 0x27c05b8127025e) (w 0x3bde0c38a9105b2 0x27541cd83e50da5 0x19fc1ba86d29f07 0x147461185e50cf2)))) (q (q (q (w 0x2614595898a9f0f 0x10427c4c8a511f2 0x2cac46d4f8b995e 0x3e2c46c88c71116) (w 0x3e3e180888a9f1b 0x3e3c37683011149 0x115c62c4f8d9f1a 0x224449184ff0996)) (q (w 0x247c48e891711ca 0x124c0208f631f1a 0x6f4297854f024e 0x3e1c1ff83eb17be) (w 0x79c0ef8f83184a 0xaf415b85f91ebe 0xb9c0c38c191dee 0x14741c78395079a))) (q (q (w 0x1c1d3824101b6 0x9065778f61051a 0x2f7e494865f1245 0x2a0c6ef865f130d) (w 0x25ca60cccff0ece 0x3bde4c98c598cc2 0x197c4704f639832 0x19844b74f639ec6)) (q (w 0xf347b1898d1f07 0x37f47178bdf1c12 0x308a717c5150bca 0xa3415e82b703be) (w 0x162c05f809e9847 0x15a46118a9105b2 0xe3c1ca8187000e 0xfac1bc4c23851a))))) (q (q (q (q (w 0x19f44d2816901b6 0x145436083fd07f6 0x3d7c15f4f638a8a 0x308c7174f878426) (w 0x3d842a28aef1ec6 0x14541c782e71f0e 0xe9c003828d0482 0xc3c737809e8483)) (q (w 0x904611c20b17c6 0xe3c1ca82e7030e 0x90614683a7000e 0x82c5f1826903c9) (w 0xde2134c28d15a6 0x2b8619f8c2515c2 0x139627484e502d1 0x2a742e9845f08f6))) (q (q (w 0x27c05b80bf15c2 0x39bc0f28a910612 0x61c7b08007056e 0xe3c1738269072a) (w 0xe9c1208519051a 0x11ec2e9845e95c3 0x2fc2728e2f8906 0x2a4416c809f016e)) (q (w 0x170c22f4e6f8a32 0x37dc3ea446d88da 0x22327c8c6551ec7 0xc044538f938cc6) (w 0xffc3928bdf1f22 0x13142fc83cd07ce 0x3e5632f88a097bf 0x198c4774f97914e)))) (q (q (q (w 0x18dc5104f998cc2 0x3e643f74a218ab6 0x249c1808f889f37 0x3e7633388e49f13) (w 0x3e747c8c3011f21 0x3e7c71589229f3f 0x3e6c1f58f6d1f12 0x248a715c1e7079a)) (q (w 0x3e4448f89291442 0xe6c1f28f711f2e 0x172c5ef8a7d1c56 0x129424985f108da) (w 0xf345778e2f098a 0x77c0f382691f0e 0x39bc15e85f915c2 0x13940038395030e))) (q (q (w 0x1464146838f05ce 0x248a236c3a70482 0x378412f44e59f3a 0x29f67b28a218602) (w 0x262c58887b31bd9 0x25f44c988df130a 0x29f61e68a7c8f67 0x3dc2588c5450b15)) (q (w 0x197c4b74a7d94fa 0xf943f78bdf8cc2 0x79c236804114fa 0xe3c1738f8715c2) (w 0x3824577828d074e 0xe9c1c782e704d2 0x139253ec241051a 0xfac1fd8f6d1442)))))) (q (q (q (q (q (w 0x79c13483cd14fa 0x9041c782e715c2 0x11b4020828d074e 0x37443c185c288db) (w 0x6f41bc44e58ba6 0xde21ffc3ff07f6 0x1b4c0e089a507ee 0x34c23c1c42307fe)) (q (w 0x1fbc7aa86470cbe 0x7047b38f6d1ea6 0x3e1c2fc84610da6 0x5440a784f30872) (w 0x11b43c18a9d0846 0x61c73782bd09ca 0x9a457081df072a 0xe9c28c838f05ce))) (q (q (w 0x1c7b08aef051a 0x19947bf47838482 0x28867b68f9d0602 0x191e4c0864711b5) (w 0xfec7b68f531442 0xf3457784230f06 0x3d841348f870bf2 0x5440a784f30872)) (q (w 0x39bc15e84e508da 0x77c1738007030e 0x14641ca838f15c2 0x108e1d3828d0482) (w 0x1ecc3238e911ec9 0x191c7ab88a68c8f 0x15a47b885891ea2 0x19e420f83ff08e2)))) (q (q (q (w 0x13cc21c84230cfa 0x11b40c88151029e 0x39bc15e85f909ca 0x9a457081e703be) (w 0xf3417381871f0e 0x90428c838f072a 0xa3400383a715de 0x3a5c452414f9ec2)) (q (w 0x2d4c4c44241913e 0x143c53c42698cbe 0x249c4be8863131e 0x238460c898c87ff) (w 0xffc134841f9252 0x107c4c943ff8482 0x248c6e288f4883f 0xfdc7c4841f0cbe))) (q (q (w 0xf341ff81bd013e 0xffe12081810322 0x261c4948f691319 0x26941fb826911f6) (w 0x23da120c24107fe 0x15bc53c82698cce 0x3e7c1808f8d1eee 0x197447a43ff9f3a)) (q (w 0xffe1ff8989083f 0x228c211c65d1119 0xfec4d283ff08db 0x6441e6824107fa) (w 0xadc2fc81e71746 0x3d845488393057a 0xa341738f87029e 0x2622120c3a7000e))))) (q (q (q (q (w 0xe4e5a989910cbe 0x107a1ffc3a71e76 0x3da447b441f8cb2 0x260c49289891146) (w 0xe4e1c983fb083e 0x181c4c743ff87fe 0x19644c5441f9306 0xb9c7c3841f0c0e)) (q (w 0x191e0a783a7051a 0x191c3c1c6591301 0xa341738f87083e 0x53c1ff814f074e) (w 0xe9c51b828d1f0e 0x7f43c143ff85ce 0x191c32c88da8c8f 0x191c32c88a08c8f))) (q (q (w 0x191c58088a28c8f 0xa347c3814f07fe 0x308c7b082e7074e 0xe9c0038f7b030e) (w 0x3c547bd43ff85ce 0x1c5f1830f05b2 0x5a2323c2e7074e 0x1b442a28c1b09c6)) (q (w 0x61c04f80bf0daa 0x2a4416c83091ef6 0xa341738aef029e 0x1b461ff83a7000e) (w 0x23ca134c2691311 0x20c432e884b0932 0x2ae4451426984d2 0x162c26b82690933)))) (q (q (q (w 0x36c2a284e30ad2 0xf9c367854502d2 0x79c1c983e51e76 0x1b4415e82b70bf2) (w 0x1c1468f87029e 0x61c32383ff074e 0xb9c57782411ef6 0x9a60f3859a8483)) (q (w 0x304a1c9c6371d49 0x108a120c3a70482 0xa3432b88a70736 0xffe0a788a3074e) (w 0x304a323c24517c1 0x304a173c3a705ce 0x33e446e46d1874e 0x7f43f882568f07))) (q (q (w 0x1fc632e88f28f67 0x3d3449247b38f66 0x1e0e3c187b31306 0x263c3d9c65d11f1) (w 0xc242fc87829443 0x92c15b82bf05d2 0xa347c3823103be 0x53c7b083a7000e)) (q (w 0x90432382e707fe 0x288215fc6d1079a 0x264a3c1caef029e 0x263c3c1839b0cae) (w 0xa34577814f074e 0xe0464384088f07 0x110c5618b6094f3 0x307424984b10872))))))) (q (q (q (q (q (q (w 0x31c06d815514f2 0x29e60c381e503ce 0x238253ec6571251 0x29f653e86571f16) (w 0x153c53e8c1d0925 0x79c1e68a7902d2 0x1ed43b34a7983ca 0x249420f87b599fe)) (q (w 0x2fc3c18a791306 0xb647bd8187013e 0xba418482af1522 0x3d841d380071f0e) (w 0xb9c1ff8aef029e 0x79c36883cd0c8e 0xa3412082bf03ca 0xb6633188f6855f))) (q (q (w 0x249479d83e51322 0xc261e689830f6a 0x1e0e79d83e516d5 0x29e64c387b51251) (w 0x1ed453ec65d11c9 0x1e0c53c839b0fe2 0xaf42fc8309079a 0xafc0f281e7055e)) (q (w 0xa347c3814f0da2 0x191c17383ff074e 0x17e418486570482 0xafc0f281e7057a) (w 0xffc157814f0da2 0xb9c7c382410c8e 0x324a0a7c3a7051a 0x148c2c542af9976)))) (q (q (q (w 0x147c2e98482857b 0xb9e31b8928857f 0x181c184cf390b35 0xffe46c88db11c2) (w 0x2a92368c36d1501 0x10223c1c41113b2 0x17dc31f838f0276 0x154c2498295072a)) (q (w 0xc4c3f544098d3e 0x3cf45678aff03c2 0x2fcc0038ee508de 0x19fc12285c70b86) (w 0x11be1b985d51a6a 0x102231fca9d1dc9 0x18fc2e34409960e 0x1fae12285d50f6b))) (q (q (w 0x124a204c3ab0811 0xeac2048f490c7a 0x29e633489728813 0xd842048ac391f2) (w 0x2fcc2e1846f0fd6 0x2862204c2450baa 0xf9c76c446f841e 0x3b6a1f3c39d1ba6)) (q (w 0xe8c36847eb98f6 0x3b6c79587ba9433 0x25940a788c315c3 0x3aa2577ca1911be) (w 0x12a43168d6f0486 0x83c2ed85ab0b5a 0x10244c58aef130a 0x1faa577c965029e))))) (q (q (q (q (w 0x198c47c4aff8c16 0x3b6c6fb87ba960f 0x1aec51b4b5385f6 0x238457088c496c3) (w 0x2bbc1d58a1916c2 0x25a435d86b09747 0x2d825f0c4c30982 0x282c2d54b618756)) (q (w 0x2d844c3820f0bb6 0x2bbc5f0814f1746 0x2e8e33488b89417 0x198474f4be39156) (w 0x198445c4c198816 0x3b7c60c8aff1837 0xbec57f4c198c6e 0x3be460c8f829847))) (q (q (w 0x1a7c30f8a199432 0x30660a783ab0aa6 0x124c30c814f1431 0x1b1c56f4a199832) (w 0x286432f895c95bf 0x102450583ab141a 0x1b241f3440995de 0x3d9448e43e786e6)) (q (w 0xf9c50cc6a11417 0x2d844944c19800e 0xf9e00383e71832 0xc341ca81510865) (w 0x1a6c665862b051a 0x246c1b986c90d32 0x10241f3848d0922 0x2a020a8caef0756)))) (q (q (q (w 0x2c0c6f643e786ca 0x2eb44b4440983fa 0x130c25f85c095df 0x306632b896096c3) (w 0x1d8a63dc3690661 0x14ec6b34c9381d2 0x2c0c2cd4cbb834a 0xd4c1984b038406)) (q (w 0x35be1e686b89a6b 0x13f408a80ed04d5 0x324a135c0411afe 0x7943b14c938486) (w 0x20944e78c729ba7 0x120422380629bc3 0x25425e851908f2 0xd3a240ce21097e))) (q (q (w 0x88c3b144bd84a2 0x196c4a84df78422 0x39be0738e9a9c57 0x27ba145c0810515) (w 0x130c6b749ef81ce 0xbcc6ea4d6f8982 0x3a6e0f389f89d23 0xcca76cc2251795)) (q (w 0xa2c43c4f15874a 0xba40d282b90582 0x124424684110826 0xa2e412809b012a) (w 0xc9215cc3550665 0xd5419a482583ea 0x39ac11487629e57 0x2f360cf8bcc9e73)))))) (q (q (q (q (q (w 0x194a79dc5cd16c1 0x19844a84f3d9b0e 0x93a577caef1e9b 0x198c4764f5183c6) (w 0x3d5e79d89589eab 0x31ea7b2c1df190d 0x199c4ae4f679bee 0x3dc60f38b789ed3)) (q (w 0x31fa7bbc36f0cf9 0x183c5114c7f8ba6 0x3dfe31b82f71ef7 0x25647c3c1e71d2d) (w 0xeb45338c7b1f13 0x25941b48f7f116e 0x2bbc36189690d92 0x22dc1d68f669f1b))) (q (q (w 0x174c49f84cb1a86 0x25547c6895d16c2 0x2bbc36489650d9a 0x3e3606e832e9ecf) (w 0xa47c48e6b0ec5 0x25a46b78b2e9f13 0x2cbe4ac860710de 0x246c6f088ed0602)) (q (w 0x3cec7b44f919ece 0x3da66f088ed1f22 0x259435d8f5512d1 0x37866f08aef1ed2) (w 0x101c1ca81550d3d 0x8b40f081df068e 0xd5c63983330052 0x1234315809d0136)))) (q (q (q (w 0x37d43ea409b8922 0x174c49f84cb0caa 0x23b46b4895d16c2 0x94c4ac860b0136) (w 0x22dc7b3891b0602 0x25a436389551bc2 0x23b204dcaef0d76 0x3cec4ae81558cce)) (q (w 0x3ce46394de18136 0x26e04d8de106ae 0xd5c6398f890665 0x26c4b281551bc3) (w 0x257479d8b2e9beb 0x25946f088ed1bea 0x3d9c48d83010136 0x25542658ba88137))) (q (q (w 0x174c4b4893f0d82 0xc045778b6110de 0x24fa597cf671236 0x8c42e9825908c6) (w 0x1edc2e585c10b42 0x350c3fc87f30e7e 0xc0425f84c30d12 0x7e43058f671236)) (q (w 0x25a25b0cf3b12b2 0x259435d8de19e9a 0x34ea5b0caef16c2 0x283c42b80e11bee) (w 0x1a2447687f90ede 0x21e44b28607165e 0x2d8445b83b90776 0x12442468f3b12b2))))) (q (q (q (q (w 0x2cbe04d8f671236 0x5cc47680c71a75 0x69431c8667082a 0x1c2443c864d0a76) (w 0x13241dc876f0e4e 0x7fc3fc87f5099e 0x1a245d488b703ce 0x1b044aa8d5f1d2e)) (q (w 0x1234303839312d2 0x2bbc41184b30922 0x26c7b3891b0602 0x215a0b9cb2f12ba) (w 0x1dbc69d8a0f01c2 0x2f3c33387f911da 0x12341dc822510f2 0x26c7b3891b0922))) (q (q (w 0x5cc4ac8b2f12ba 0x24fc2ec84808137 0x26c45b8d430996 0x26e0b9895904a6) (w 0x1b040b9c65f12d1 0x2574577809b12aa 0xdbc50a409b965e 0x1aec0b9448181c2)) (q (w 0x2cbc4ae809b12ca 0x26bc18e409b95de 0x215e28e84f282e7 0x256479d866512b9) (w 0x259404d88d31ab2 0x2bbc33089690d76 0x37544ec868a8137 0x28ec707493f8602)))) (q (q (q (w 0x2bbe0d58301142b 0x28da04dc09b12a1 0x36415c4b2f877a 0x342e685866e96c3) (w 0x1ccc11f4df58602 0x37de0a0813c8e67 0x3ce61ad81bf0851 0x2e327aac75b13c5)) (q (w 0x14f43484f6786ce 0xfc435c453d8c1a 0x26c71589609ed3 0x3e2632e88ec8137) (w 0x3d5a7c8cd6f0821 0x1a244b0895d0c0e 0x1d9c4eb865d0cce 0xe9c1454f5791da))) (q (q (w 0x1d8c0d2821910f2 0x3cec32389550c4e 0x25844ae84130d82 0x19743338d6f175a) (w 0x26c44c8491091a 0x130c2608c1711da 0x3e4417d88b70d0a 0x130c2608c171eae)) (q (w 0x9242ea8bf28517 0x3782323c09b1132 0x19944a8428b8516 0x255632c896092a3) (w 0x12fc26185d10b81 0x25444ae809b1132 0x7cc06186de975b 0xe2418282f1002e)))))))))) (q (q (q (q (w 0x2cc418f831d1a4e 0x24b441184b3079e 0x1d6c3b787ed0ebe 0x256430386890ff2) (w 0x234c1458905175a 0x12ce12485ca8517 0x25444ae828b11da 0x26c44c84bf0986)) (q (w 0x12fc26184b28517 0x255236fc09b1132 0xa2c74b81e71a76 0x208c36f895c9047) (w 0x3a431787628dbf 0x1b7c04d889901c2 0x46413846df8516 0x90c0f2834b054e))) (q (q (w 0x37406c83c70ec6 0xd4c10f83350662 0x9c208cc09b1132 0x79469f82a700ca) (w 0x87c19880950ec6 0x3a404d889906a6 0xcd4198840b078e 0x26c44c8353043e)) (q (w 0x38c14d8dd280cb 0x27424880650772 0xd4c10f83350662 0x102c08c809b1132) (w 0xd4c10f83351926 0x1b7c4ac809b1132 0x196342828b0706 0x25a204ac2fb1ef5)))) (q (q (w 0x130c2608c171c32 0x35e445b860f05f6 0x124424680651e22 0x26c44c828b06a6) (w 0x194259895c80cb 0x26c44c84bf0986 0x226204ecf8900cb 0x1cbc104409b8136)) (w 0x1940aa40018002 0x25742ea85c080cb 0x258425f84c300ca 0x32c09b013a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(7,26598766346968594762637317),(9,16711630906),(27,3763523139640452431888),(39,9740205143287027277828),(40,193140408490553001469529890820),(42,62870636635070970534658181),(49,756688309946753156),(50,13892558913),(51,900812294115631236),(52,900812294652502148),(53,900812294652559497),(54,90673421170501635002310673),(59,93095811537533775709282357),(70,14942214005766452543494),(74,68726859243565),(83,402910274813403923555219794054312712437766),(85,129660245848911147956273160),(102,973113961892958792121441296390),(106,163418362088262686699541282820),(122,1582191373794258791633498526580740),(123,2150175607069896720337866078683142),(125,10256777044239291965458),(127,10604445847),(128,12215107735),(131,169335864074260),(156,777511577262181312730958626834),(167,927844339186688157),(168,9187320814757347565692),(185,28253265956),(189,126940679326662691903455254),(194,10403119255),(209,106389051208817216625811473),(236,1333091880732483592),(277,1026919682631073957),(279,1148554808674230453),(281,1582191373794258791636246970105860),(282,32644576194284596244955153),(286,10846928735012546469922),(287,10847144912193109418018),(288,8486430118245580431517),(295,819750800968704162),(296,1035923583082487970),(298,10920927384338698674214),(307,1441205211434917905),(308,195724143591525),(309,46528030739497333575930741539830235161),(334,584378427639960483573290868876),(343,172880391634971897449285331096375063085062),(348,846777347407552660),(350,75263934305763912938946713),(351,75264155680196998796443784),(353,28683051324940164433770421453618362038192623894532),(355,8032705742153564118512365650313222),(361,128452426897000134244384806),(362,1053944579265757355),(364,136351656697976),(365,633902377953528098685929840774),(371,1144019865918300224),(378,10920801280799883427865),(388,4685959440113609343012),(395,574462213456943489783199744164),(397,26598766346961997491544072),(413,8782501254870698537471383854850056),(422,7010591510957521100953),(453,71636418769958504596865160),(457,572025879065829424),(461,1148521271623344298),(497,2555776747748960717202868393869318),(499,869298094323605667),(500,55617081735402543207702664),(508,1148520721598988442),(511,628943061604127035093749727268),(516,59380406329385),(527,1135043460841013357),(529,100066833408040),(542,1603336997580480517),(543,1459208065542299652),(544,1459221259950268420),(556,179226167279687),(557,179227241136199),(558,76775349875236576394018950),(559,1884359),(566,136351657033768),(567,1121526064956645539),(576,1121522213444591750),(581,15053020595190753755202),(588,16644374568),(591,119697676230352541602922562),(592,128452353245149422426816524),(595,140754468577477),(606,69520245214843587771252886),(616,12396644407632368042000),(620,123159329734856),(621,114912656949392),(622,123159329734800),(626,9187546028826126966950),(631,1044961022195302549),(662,1932095923363209242),(666,208915598630941),(670,208915598516253),(689,12913288357382577635358),(691,15034212510),(692,17047478430),(694,563009333827764260),(707,9482567811772752035991),(712,5192928275965058066074050271379590),(719,1715930838434611236),(735,77077544396103195135762582),(740,9187550532425552830630),(759,1891572323883769898),(769,1603340297994346537),(770,208915598762029),(772,14610312254268725903426),(777,1711436584656314445),(788,138554371768492),(791,824258248953847960),(797,13503584176538450182190),(799,136904768544952),(801,131407546204334),(802,139654017663150),(803,136904701501623),(821,15053110683677586276406),(833,1153058407294771353),(838,284375701607084907073009647046406994147816392953593862),(839,229256563884124),(846,9335174027361385980077),(851,38386973769913285627551764),(872,1121499673456353443),(875,14351864145614343290884),(876,9445602264932320223377),(877,14499438098204019703812),(878,14647012050793696116740),(880,14794586003383372529668),(881,14794766178158820032578),(882,14610172612439680614406),(883,15089733908562725355524),(884,15089787958356128956422),(885,14056855883913974325280),(886,563009333223661604),(887,3481897),(888,3514653),(889,3547417),(892,65289410742128095838478472),(893,3219725),(894,2662669),(895,3350797),(896,14351918195407746891782),(897,14462598659850004201478),(898,3481929),(899,14794640053176776130566),(900,3481969),(901,136904701305001),(902,3514697),(903,25301065836),(904,1744450650320982405170890815881220),(905,3252503),(908,10367507069171057033241),(909,250090486259217870514773196808),(910,3514649),(911,544983936980516884),(912,3219739),(913,3416349),(914,62266579616690819971547270),(915,3547421),(916,3449161),(917,1947304454500553425822304321011718),(920,3186983),(921,2068998914540794743476858210353158),(922,3350823),(924,3449129),(925,2531625),(927,3547433),(928,3186987),(929,3219755),(931,3416365),(933,3481901),(934,3547437),(935,3187015),(937,1657385142790258733),(938,2629913),(941,3547445),(942,3383607),(943,3383611),(944,66526359494692),(951,3547457),(952,3187055),(954,3219781),(955,3252549),(957,14499618272979467206722),(959,71333523232275341860118673),(961,4612140917728041369645),(962,13355991172),(963,15637995689),(965,14352044320389790793794),(966,109962035494984),(967,14610298737421724516418),(968,10920688689159931633669),(969,7121289988698977632404),(970,92369849450536),(971,563009331411681312),(973,139648849444990),(977,125355198283876),(981,2892105),(982,3514721),(983,89070911914012),(985,138550679928953),(986,1121523866067730598),(987,3449189),(988,563009333827575844),(990,3383655),(991,126454709911654),(992,10872717398),(993,100066430844982),(994,14905536726140376105006),(999,89070643478552),(1000,138549337817212),(1003,123156175028320),(1004,544988887400390688),(1007,3088753),(1008,8412471988114417819676),(1012,55617303037778584380014728),(1013,4058770140504751734829),(1015,17047142526),(1016,125356540371044),(1021,3383679),(1022,140203706007647),(1024,1026913082406707240),(1026,1008916277895307353),(1030,94568872706092),(1035,4612172457770047873065),(1036,1121523316177961144),(1042,1387137825308483604),(1048,109961364316249),(1067,1121517266648899732),(1079,4686036004053637849136),(1083,386269332112014665571836854288),(1084,128656551936028),(1151,4612172460518357205021),(1152,8818593132952688197815),(1153,77380661344279578776371383),(1158,4686036000205347151913),(1159,12483231802),(1161,1603350193599184932),(1183,4612122918173140131865),(1226,175926223028269),(1227,83571004678233),(1228,123158725075033),(1229,106389051204313617468227613),(1230,12986944725439058542621),(1231,99517145063558),(1232,94019318235268),(1233,1121515067961417897),(1234,8301962670360853979270),(1235,3416373),(1236,3449113),(1237,207265190420516),(1238,25301065820),(1239,3449141),(1240,1153060608667033781),(1241,140754468831457),(1242,2150158270771006118228631549427716),(1243,77076068507949713904205980),(1244,21542379540),(1245,3481957),(1246,2924853),(1247,169881795076132),(1248,25942680003081725013854013281011702741382419578886),(1249,2629929),(1250,3088705),(1251,207262304419872),(1252,1153058409375244457),(1253,1153058409375260853),(1254,815246651383922820),(1255,99517413499014),(1256,828761848849571974),(1257,140754199969945),(1258,140754199961753),(1259,3416445),(1260,3121473),(1261,1657385142522028080),(1262,209461327675424),(1263,3121461),(1264,1441205211435089945),(1265,169331569106985),(1266,140754199945369),(1267,8301962680807086891142),(1268,169331569106989),(1269,169328347815977),(1270,208922041360492),(1271,102816485245085),(1272,103366241058973),(1273,10330793722806957973526),(1274,129757943210021),(1275,8301962670360853946502),(1276,101167217803417),(1277,3121467),(1278,3246865665346995650568),(1279,140754199969881),(1280,123155503849561),(1281,29058572308),(1282,125906229436550),(1283,11806353092076257017881),(1284,140754468438125),(1285,17047224384),(1286,139104060145821),(1287,1441187617638162457),(1288,129757741818020),(1289,3449209),(1290,29319919509897518627815456),(1291,129757741351045),(1292,12885942336),(1293,1139516820946329748),(1294,1139516820946329753),(1295,1031427681110368429),(1296,138555109589116),(1297,68726859595824),(1298,129757741351061),(1299,2398315446753187569689),(1300,3121505),(1301,4612122919274464084000),(1302,136904768422041),(1303,136904768397465),(1304,11843246596168339816480),(1305,209461327560736),(1306,1153058409308528824),(1307,140754468438173),(1308,127558718529700),(1309,194068164771872),(1310,1121523313157791913),(1311,2150158270771006118235229424582662),(1312,7464194160325719286939221154316294),(1313,140754199969941),(1314,1153060607391924373),(1315,14966554779),(1316,1031427680908771462),(1317,1153058409308528856),(1318,1153058408301519029),(1319,833265447134494760),(1320,9482437169997410730036),(1321,7416419879478747119752),(1322,990910678432129177),(1323,1153060607593291957),(1324,1157564200911634496),(1325,589389996430187929964917296504051888881670),(1326,37782658411531216999448588),(1327,8560194582591139160200),(1328,105563988983872),(1329,129757943210185),(1330,833258850064728116),(1331,1031430429889437869),(1332,127558718398628),(1333,125907571646628),(1334,2629941),(1335,1121522215793795256),(1336,1153060608197230765),(1337,98966919217204),(1338,828761848849703060),(1339,136350314561656),(1340,16912449591),(1341,1121522214787023001),(1342,105565331071040),(1343,1121523864054464665),(1344,846777897163497635),(1345,3416421),(1346,3023205),(1347,7600927850414539522182),(1348,99135496273106795925676057),(1349,869295345141883030),(1350,828762948092846230),(1351,7600887321315891134608),(1352,927846538478362758),(1353,828761848581169286),(1354,1153061708312879287),(1355,1148557009173881015),(1356,1139547609419489464),(1357,55617340003330373889319048),(1358,136904768561336),(1359,106389051208817216625811481),(1360,91820294979716),(1361,1148524020201087126),(1362,208915598712877),(1363,544983937785921568),(1364,11806208973589176516640),(1365,828761848581095558),(1366,4464440855001540362265),(1367,136904768299161),(1368,1139511872942612649),(1369,70126220757662197494259848),(1370,1148519072331456662),(1371,140754467790941),(1372,11275280424),(1373,1139538264442904740),(1374,846776247359135892),(1375,1139510223138218132),(1376,10920801279150615986201),(1377,16912924796),(1378,70126146975189502417723528),(1379,1139515171880018074),(1380,1148557009912398040),(1381,62266690297153062937165958),(1382,136902688121001),(1383,8560118009301034098824),(1384,9408767325230800699526),(1385,136902688047273),(1386,140754468479133),(1387,77379554481080115515695264),(1388,10920936398135492943908),(1389,1153060607593193629),(1390,1031445275444060308),(1391,1139547610023428253),(1392,6778429485),(1393,1148520721666203798),(1394,1153060607593242781),(1395,93469495549991),(1396,1121522213444722836),(1397,1148557009912299708),(1398,139104127402157),(1399,29319919509897518627758105),(1400,1148557009039663292),(1401,1139538264442904745),(1402,139102986403949),(1403,13577375654783446949961),(1404,1139547609419489433),(1405,846779546565075101),(1406,756671264362012712),(1407,495451487905120301),(1408,9150611980239077974053),(1409,59380406329389),(1410,55529901039652),(1411,138550679953532),(1412,563009330606276628),(1413,76170960599260626574221445),(1414,1657384043010195473),(1415,1764762774112797123438590556241924),(1416,8302034751047790231709),(1417,10469974044),(1418,1153061707843117231),(1419,1062976521021759651),(1420,11400551744051941285924),(1421,20670881845),(1422,69823067010598546839830662),(1423,127558718136453),(1424,127008962584740),(1425,1148557009039663285),(1426,4612172460517820334105),(1427,10920936392636995239944),(1428,855786744947376279),(1429,32644797613767974040444964),(1430,209461327675440),(1431,140754468380829),(1432,4612172442925231693872),(1433,66526359494676),(1434,1143983578275848215),(1435,562985691509088301),(1436,206716306792473),(1437,12101501009900731940872),(1438,206716306989129),(1439,230905831325788),(1440,1265547233580154912),(1441,1044961021121560709),(1442,4464508400198784040980),(1443,12483518615),(1444,125907840114851),(1445,855785096552456355),(1446,455615133428830169469295992983),(1447,1062976521021759652),(1448,66497856892333821625868436),(1449,454899300653506605),(1450,84628054328766330044620820),(1451,1153058409174204617),(1452,84628386370159656615223316),(1453,175926222856224),(1454,139104932864184),(1455,2924841),(1456,846777347407585433),(1457,217891955536857465156974854152),(1458,140754602025055),(1459,217899512208696292325005139988),(1460,1441187619047448601),(1461,17047142521),(1462,12986944727638820331552),(1463,1337604827618082848),(1464,19647332181198188591710216),(1465,9482770507296993689696),(1466,125907840041101),(1467,1031430430157873321),(1468,2398292924906760044552),(1469,1139547610493231285),(1470,1139547610493231288),(1471,4464548963384440520733),(1472,1040435979876753577),(1473,911199133106640600612258218032),(1474,1153058407294894233),(1475,4464508408995950936100),(1476,1153058409308422345),(1477,103366442524829),(1478,103366442524825),(1479,4464508418342068232224),(1480,140754199847065),(1481,140754200043673),(1482,4464548950738714468377),(1483,2695477),(1484,544983937785896992),(1485,25502392421),(1486,12986944727637813362713),(1487,195721459179588),(1488,7600927850414807957638),(1489,11543175212),(1490,828762948092846232),(1491,563009333223882800),(1492,68726725148720),(1493,828761848849703069),(1495,9187383881097264046233),(1496,1121523316177535085),(1497,544983937785864224),(1498,855785096552505513),(1499,68727597793368),(1500,68727597736024),(1501,27918278744),(1502,1013420430231576724),(1503,17046683769),(1504,17046683703),(1505,70729171052472615723876506),(1506,26598766324441800062976008),(1507,1121500773102297238),(1508,10920927384338698674184),(1509,842272647731773588),(1510,3579064696205866115080),(1511,208915598680093),(1512,74961665948353913049776276),(1513,9187325324954447413396),(1514,139650191573095),(1515,1143983580557942809),(1516,9187415407943923081369),(1517,84628054391824420939399176),(1518,77682892794679635838689449),(1519,1884287),(1520,139104932716670),(1521,12215222316),(1522,131403183644834),(1523,1657384043010400304),(1524,20670750773),(1525,9408767324130752200838),(1526,1026913077574344741),(1527,7600927858112060326022),(1528,633887566915114844498489958537),(1530,1391638675888324644),(1531,5192928279889528504252182466789408),(1532,77380661164111403284799648),(1533,1153058409308151977),(1534,1491065),(1535,1026915276597567525),(1536,202326179184688),(1537,1153061708111863998),(1538,127006881923183),(1539,8412471985915394564120),(1540,1058450378654703789),(1541,1058450378587480221),(1542,104465954168967),(1543,12752183431),(1544,1058441031329284259),(1545,855787295844180131),(1546,6789181034780523896965),(1548,16644694143),(1549,11543765036),(1550,1148547663124029610),(1551,12949965645805820968966),(1552,9445602264933327044641),(1553,495451488710467629),(1554,12215083159),(1555,415961757322706005379592093700),(1556,1148547113166889158),(1557,1121502422705283220),(1558,1139547607875887252),(1559,10920927381589718278152),(1560,797232803100295327),(1561,140754602549415),(1562,1657384041869484077),(1563,3023145),(1564,163284725137456),(1565,1657384041869320233),(1566,1139547609687924917),(1567,1153058409375342761),(1568,140754602672223),(1569,140754601893951),(1570,12101501001654193168409),(1571,9298280537558256238664),(1572,99135496273106796059893785),(1573,1441187619047579689),(1574,202326044966960),(1575,12080046132),(1576,262472608100405034160608231430),(1577,2695449),(1578,846777897163530403),(1579,229251731529769),(1580,16912474236),(1581,1157564209166270528),(1582,732935464036999317579249254425),(1583,84628386437713650757304337),(1584,1121527164602753190),(1585,32644244116880067526000648),(1586,1121523315909402808),(1587,12101960377063193518148),(1588,1052319159613538016908750168112),(1589,15680885524358209830960),(1590,208915598680155),(1591,1144042963783704774),(1592,12214853686),(1593,1121499673590669476),(1594,1121523865061089461),(1595,1121526065091354788),(1596,3023201),(1597,1121502422705283236),(1598,118760410349661),(1599,75264229359068208665256101),(1600,128656552149046),(1601,8264843959344669401113),(1602,1008892082800304153),(1603,101167352037528),(1604,49187115374348159256544574749450379272),(1605,1603340847750160425),(1606,128656552132660),(1607,1139541013222031412),(1608,8782738975630664678577448524390408),(1610,127558852591727),(1611,292768064196575252),(1612,292763116058705940),(1613,128656552230976),(1614,1153058409375342775),(1615,104465886920727),(1616,89467521238415691397390344),(1617,5192923318461507013078398031626374),(1618,5192913414941192748050597348114566),(1619,66497782988262836897218700),(1620,27404360062709763976092039114932252269254893764612),(1621,140754602025023),(1622,11806488200064876650521),(1623,21542379556),(1624,1139539913710731452),(1625,16644038776),(1626,8412490009117514285197),(1627,195720251220004),(1628,3023157),(1629,4612172460517820334109),(1630,1153058409174278345),(1631,1121496924676415511),(1632,1135006622973657132),(1633,6936804533563640938629),(1634,127006881472551),(1635,1139536614571606189),(1636,128656552034344),(1637,1153058409173942441),(1638,1139539363417735222),(1639,84628312650750550461325332),(1640,1441187618846269481),(1641,1441187618846138393),(1642,1157564200911495232),(1643,13909281920876185722905),(1644,1585320401054588960),(1645,27984830484),(1646,1139514621720625180),(1647,24696709168),(1648,869298635421351964),(1649,869298094457921684),(1650,1261056276323049479),(1651,11806488200064876781609),(1652,1153058409173934249),(1653,1657381293090267177),(1654,1441205211435089949),(1655,63140865323836744350787136037151031302),(1656,118757188673605),(1657,869298094457921700),(1658,1603340847750127651),(1659,105564659392553),(1660,100067638714420),(1661,9335119966570986971188),(1662,11990734953972924284934),(1663,175926223028265),(1664,1441221704109482025),(1665,1148524020201087142),(1666,10920927381589449711621),(1667,4464508418342068133913),(1668,774711499246936104),(1669,544983937786036272),(1670,9335119980314075955240),(1671,564532698138107373520033136656),(1672,425883413369146834369548369936),(1673,24696946767),(1674,125906229436460),(1675,1121523315305275561),(1676,8264992624863697272860),(1677,1441187617638129681),(1678,1148547113099706558),(1679,11031504262140027600902),(1680,1441221704109383721),(1681,435582533303392589543607963695420784451590),(1682,631424683268742803478510043270),(1683,1441324508446679071),(1684,1333126515751460900),(1685,631424683268742804578021646470),(1686,37782916796561983975792665),(1687,5192806948168473227682587933384838),(1688,9187527986383426224180),(1689,22972247214591635689095172),(1690,846777347407683748),(1691,85837127659277656353087508),(1692,396360202817241096),(1693,1121496924677243028),(1694,8486317514509389709340),(1696,9187509996730573054133),(1697,68724845813801),(1698,1076460377775333538),(1699,8560329690579020873890),(1700,869295895300251796),(1701,1603350193598996521),(1702,49186486619650446055040710537608765448),(1703,402940850465016744866971733904069310488584),(1704,4612140935320428683289),(1705,27039196526789977676552073950757395873492065386502),(1706,68726724927524),(1707,563009333827641385),(1708,68726255165481),(1709,68726859595856),(1710,23958888556),(1711,68726255099945),(1712,127558852591655),(1713,2892057),(1714,7969862735736215904406),(1715,4612172457769041264672),(1716,32644797613767974040477737),(1717,463926290647719977),(1718,1967628966458137380985054450286598),(1720,824258248752439446),(1721,169328347684889),(1722,84628054184646193965113349),(1723,1153058408301600949),(1725,1153058408301600951),(1726,128654404575399),(1727,1121522215793655977),(1728,1121499123700572329),(1729,21542969452),(1730,562985691710332960),(1731,3023169),(1732,176478864670768),(1733,32644576126743798457171993),(1734,4612046342135866564640),(1735,7969822186296534376457),(1736,1441205211435089951),(1737,1441205211435032607),(1738,136904566972569),(1739,1121526064956678313),(1740,4464548955138103312413),(1741,15034212513),(1742,202864257794080),(1743,10920801290145732263961),(1744,1148557009912266936),(1745,1139547609755001016),(1746,76473745564588279843954836),(1747,217899511581506993818880385046),(1748,1711436585126076507),(1749,1148557009912447166),(1750,1148557009912053871),(1751,84628386433217747979804692),(1752,58336906516562834594365585),(1753,1044961021121700003),(1754,140754200363209),(1755,3121449),(1756,1785067463312683745274795909128200),(1757,1153058409308160169),(1758,176478999117872),(1759,140754200305848),(1760,32644797613767974376046633),(1761,32644797613773472068378665),(1762,4686036004053637849120),(1763,17047478433),(1764,140754200363233),(1765,990910678431932569),(1766,15975209156996300570649),(1767,13171304057792448725017),(1768,140754200355017),(1770,1441205211434975257),(1771,486444288650280980),(1772,454892702442749972),(1773,55528894341140),(1774,1153061707373330590),(1775,1603350193599062057),(1777,3984951627467314274345),(1778,1153061708313133247),(1779,27984830500),(1780,19931766820),(1781,140754603065568),(1782,1603340847750225961),(1783,84628386370166254490329113),(1784,129757943210201),(1785,3726571094802407170073),(1786,544983937786036265),(1787,10604470301),(1788,7969822190145430036616),(1789,99517413490845),(1790,1148554809748234456),(1791,1139540462862180509),(1792,1445715960773869616),(1793,33249444896445932046254112),(1794,1582216129874555527191914881269764),(1795,1153060608600219836),(1796,17047027752),(1797,860287595661549730),(1798,230901804302368),(1799,12986944728738331959328),(1800,563003284634599469),(1801,1040435979809480854),(1802,869295345544568996),(1803,140204444229785),(1804,572025879401390128),(1805,4612140932571649671200),(1806,169328347652115),(1807,2150185509078721673959301611405318),(1808,1121523864054440089),(1809,27985420396),(1810,41875306672608279644283115915339898933),(1811,419240837358325359305714266051415610802180),(1812,127558718357541),(1813,1695865),(1814,37782916796577930048897104),(1815,9187451440589568508040),(1816,99135717634043377827258376),(1817,10921215625711107514393),(1818,68726255386672),(1819,136902688022697),(1820,636371306413483665239481704617),(1821,25502392427),(1822,517249968874847473924858459855352206852102),(1823,1148519072331456665),(1824,7969822201690503454856),(1825,1523770),(1826,7600927848764735201414),(1827,13134568224770857803817),(1828,1040435979809530009),(1829,13135541002290638127108),(1830,7969822189595405746312),(1831,175926222782481),(1832,175926222757905),(1833,13135234841089128833060),(1834,1067482317055287450),(1835,1153061705292898415),(1836,510089633608678640147733094534),(1837,12986944728738600517705),(1838,1040432681274646678),(1839,544991086155046957),(1840,208915598762085),(1841,11363649242107258019859),(1842,75264192533137351372439604),(1843,614073272288841651765791359124),(1844,100067638566964),(1845,1031427681110368419),(1846,9408979014204630991021),(1847,106115154485405),(1848,84628386370159656816549908),(1849,1139547061073256568),(1850,1121523315305283753),(1851,108312969625734),(1852,76775977064535081243566214),(1853,1121523314097316009),(1854,1040457419346722981),(1855,4612122919274195189789),(1856,8560118005452542083217),(1857,231454446231588),(1858,7969822190145161576581),(1859,4381495706021261492624337459609732),(1860,84628054328772927114387461),(1861,990902432094724249),(1862,84628386370172851560062996),(1863,6789217065776431997076),(1864,11806353092075116109849),(1865,1148557009912398008),(1866,68726725320740),(1867,8389435428),(1868,1035933478955040817),(1869,101167217713189),(1870,9482747944760381505580),(1871,105564659695665),(1872,5756068766866727477272),(1873,842274297536028820),(1874,68726859538480),(1875,1144013822497169534),(1876,138550679928935),(1877,6678482553740465471512),(1878,8560194582591138570249),(1879,25502392365),(1880,70124486732196270763475077),(1881,99136972080194934712959049),(1882,127558718095469),(1883,1148519072331587753),(1884,37782916796574630708518941),(1885,37782916796574630708224025),(1886,8560320693825260920996),(1887,4612172460518357049369),(1888,99516675170438),(1889,828762948092846143),(1890,12349530247),(1891,7563903741933061734533),(1892,684600475647549464),(1893,815240603197677592),(1894,126940790151275311411101728),(1895,1153060608666935469),(1896,8412530538214551486492),(1897,101167352037535),(1898,1031437027764445348),(1899,195724143730789),(1900,1031427131153162388),(1901,195719848173613),(1902,136904567234744),(1903,12080635956),(1904,15827743316089602908192),(1905,842274297670394025),(1906,1638599),(1907,11275329576),(1908,1040457421292904614),(1909,1139539363417718836),(1910,1071983718397452454),(1911,1040457421293019305),(1912,1117018613012013176),(1913,136903761068118),(1914,114912388489360),(1915,17047715964),(1916,15301861476),(1917,139653681873022),(1918,229256563753005),(1919,12101501009900731940932),(1920,1153060608599883949),(1921,9335174018563144925248),(1922,900812295256481924),(1923,65288783480748355504734344),(1924,828761848581095557),(1925,828761848581136517),(1926,1950085029682266148),(1927,136355146989688),(1929,128656552067116),(1930,1139513522411446420),(1931,869299193969320086),(1932,119988322805682997972582406),(1933,136904298733751),(1934,842274297536028825),(1935,105565330792512),(1936,170158797699037393845380075860786378047494),(1937,63140865351077167686495637421714178054),(1938,1067482317055295675),(1939,819749151499649078),(1940,1053963821054664758),(1941,824258248618221716),(1942,1031427680908771461),(1943,7379517314305567694857),(1944,1031427680908894356),(1945,89464237222574612355031065),(1946,169882935926829),(1947,125906229502109),(1948,58337681405931214381228185),(1950,176478998888496),(1951,9482747950257939415094),(1952,4464598510127703949337),(1953,8449455562556626411574),(1954,9482747955755497553984),(1955,140754468577468),(1956,1148557009912176828),(1957,1153058409308135593),(1958,1695871),(1959,136903761911961),(1960,819750801170038951),(1961,138553901629564),(1962,238051045842985),(1964,28186746988),(1965,126455917830196),(1966,125352715067478),(1967,130307497509037),(1968,99517413482653),(1969,202864257908784),(1970,828762947824410776),(1971,106115490029721),(1972,1148548761762930871),(1973,100066833129512),(1974,12215189544),(1975,1008898681950707761),(1976,6087718304690961907720),(1977,139654889177175),(1978,15033426016),(1979,1153058408301502617),(1980,123157516910679),(1982,17047486560),(1983,572025879065370665),(1984,732920956189510409038227439652),(1985,15436079206),(1986,32644576126734451198951449),(1987,11073986661),(1989,292768064196706340),(1990,6936804533563036999813),(1991,810740296265924657),(1993,100066833457192),(1994,126455112523816),(1996,1491071),(1997,2080950),(1998,105565330923584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2467962,get4 s2467962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2467962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c4b486c30d61 0x3d34032891b0982 0x2204ecc190137 0x23b208cc335041a) (w 0x1304261865d1ed2 0x26c4b080651236 0xd1a032c09d12d2 0x133c0d1409b86b2)) (q (w 0x5560d68e4e813b 0x2e620d1c1f31c4d 0xef45b042098356 0x1945f089648517) (w 0x1236363867c80cb 0x2a0c76d44918a46 0x12fe79e84168967 0x2aba260c3610cfd))) (q (q (w 0x191c47644c38baa 0x19432f866312ba 0x220a032ce2b12c2 0x153443c44cf946e) (w 0x1c4c07d46478aa2 0x220c2a8898e8dbf 0x25b431088b88e27 0x1d8e65784188e5f)) (q (w 0x208e47c855110d9 0x22660d583010ec5 0x25cc31086191e25 0x173463b85ad0952) (w 0x22de4b681f503ce 0x25bc44c81fd0cc2 0x12fa469c6610cbe 0x2bbc26586a50d46)))) (q (q (q (w 0x26244c18b211292 0x79c0d5865f0cae 0x1a8e180889903fa 0x17e44b68c7712dd) (w 0xc0435188d3164a 0x197c44c81e703fa 0x1b4c52546a38cc2 0x15ac20586a10d4b)) (q (w 0x25bc34286a309fa 0x1fe2469c6610cbe 0x94c3458e251eaa 0x7f44b648ed8d0a) (w 0x253c6914905863a 0x25b4730892f104e 0x24144d787690fe6 0x234c47685370a62))) (q (q (w 0x25c435186610206 0x22da351c6610cae 0x25bc180876303fa 0x198435189710356) (w 0x283a351c6570cbe 0x97a45bc0d11372 0x112400448d39bd2 0x198432b89708893)) (q (w 0x250402688d291db 0x19e44b685d303fa 0x25ac36383011496 0x367a48dc6a30cc2) (w 0x246a39dc3210e76 0x25bc35186611de6 0x25cc330865f11da 0x24b66ac891b8cc2))))) (q (q (q (q (w 0x298c4d785f91eb1 0x22dc43d854500ee 0x25044b685d30a3e 0x1a8c330892d12d6) (w 0x198432f896f1236 0xc046a98cfe80ef 0x1bbc6ac8957105e 0x348468d89050eae)) (q (w 0x1984331865f0ed2 0x1a8e03b804d1236 0x198435189af1209 0x22e430d8c6e8d47) (w 0x27ac0f38c771dca 0x24b633086a1063a 0x1a242fc8e3318ed 0x1d5c4d786ef0fe6))) (q (q (w 0x118448d86a3125a 0x1734351407780ee 0x198432f896f00ee 0x1a8e0e2816880ef) (w 0x25c248dc0d11405 0x1de330865700ee 0x375a496c60b1915 0x2ec24a8c1fd0c0e)) (q (w 0xf42e3495583ce 0x18fc54e845d12b3 0x25bc4aec5cd1032 0x197c3508f9906ba) (w 0x1dc330891d0cc2 0x234a4b0c6571966 0x2e5c18e496585ee 0x16ac21c81e708d6)))) (q (q (q (w 0xd7447c49698b52 0x374454e891d0d92 0x24724dcc9410ba6 0x1a72501c66100ee) (w 0x26ec45c859b0bf2 0x2414469875705ee 0x19844b9896d03fa 0x15445e6887a8d3b)) (q (w 0x280c34e866112e6 0x26e402689610a1a 0x198403b865f12de 0x3c6c4b5469d8cc6) (w 0x1dc34e891d11de 0x25b203bc6630cc2 0x258403b869d9ab2 0x198432b89710cc2))) (q (q (w 0x17542e9889480ef 0x26041b08d7e920b 0xd8456949619142 0x280e45089471373) (w 0x2e5e2ea85cd113d 0x9e25d6caf50b31 0x3b9a5f0c0b9017e 0x356a03bc70b00ee)) (q (w 0x1dc4b74bf38c0e 0x1de7cc86610cbe 0x25c260bc02108a5 0x1de32b866100ee) (w 0x16c2249c0650925 0x1134279444f889e 0x19a443d444d81ca 0x4fc0af4c1990da)))))) (q (q (q (q (q (w 0x348e1b087ee9927 0x3d1c34c861d1df5 0x2394334891c9a7f 0x113e311844e9aa7) (w 0x79c0fe8abb130d 0x25fc0d583010ec6 0x2aee03b86730d8e 0x29c42fc8409130d)) (q (w 0x37444a64d6f8d32 0x1dc27e89fd009a 0x7f439d4d7981a2 0x292c2e98987129a) (w 0x3440ce8d790cf2 0x2aec6b783bf110e 0x19944ba473b80ee 0x229c39d8abb931a))) (q (q (w 0x2c4239dc0771252 0x1b4c0e284d70ad2 0x1c9439d80910cea 0xc641bc80771082) (w 0xf8a588c0650206 0xbb4209811502ea 0x379c3b187670e2e 0x1a226bcc98703fa)) (q (w 0x261c3fc81e71762 0xc046ac8a5b11a6 0xe0c588894d009a 0x24a44538967107e) (w 0x40c18c83790672 0x2c4603b873b1326 0x1d7c3f98d271e45 0x26bc3b382ed05fe)))) (q (q (q (w 0xc746f387630ea2 0x259c49d883f03fa 0x3bea5d8c1ab00ee 0x1dc53186230c36) (w 0x349c6688e269ba7 0x1d7c3b7875b1bc3 0x2ea43f687f9099a 0x7ac63b85f90d12)) (q (w 0x13446981e703f6 0x35644c38dd3129a 0x19b4588890f0602 0x229c4b3893b107e) (w 0x1dc39d89931252 0x1944d24b118ce6 0x27e032809e934b 0x279a392c0650e49))) (q (q (w 0x1944fb49e780ca 0x2a3e0328a8e93ef 0x2b42565c0651595 0x1945f54ad180ca) (w 0x2a460328a9097d7 0x2e825f7c06517dd 0x1946514ba180ca 0x2c760328b1c9947)) (q (w 0x3292692c0651a49 0x1947224ca580ca 0x34ae0328d2a9ba7 0x3962697c0651a5d) (w 0x1940a74de780ca 0x37a60328f5e829f 0x902576c06515d9 0x194543424180ca))))) (q (q (q (q (w 0x1960328bf0950f 0x2c4603b8b111575 0x229c58888b7110d 0x292a588c0771252) (w 0x11766e885cd08ba 0xe0c39280a11af2 0xce44208967107e 0x2534286804d0356)) (q (w 0x28603b897f1ba2 0x243c5d8845d130d 0x25fc420866d0142 0x28603b8abb00ee) (w 0x292c1c1cd59130d 0x117655d80770a2a 0x28603b89290142 0x1fcc5e7845d12fd))) (q (q (w 0x221c068831f135e 0x1cec4c98b110142 0x40c18c8379114e 0x17e471140a180ee) (w 0x1c961ae87ee88bb 0xed46b7473b80ee 0x2c4603b8bc09083 0x1dc050835d11f6)) (q (w 0x264a050c0771a46 0x6ac4bf86c71d5e 0x26bc17987f30ec6 0x1cec0fa89eb1252) (w 0x1dc05088c5114e 0x1d8a39dc0771a46 0x229c0fa82f30356 0x1c944944bb180ee)))) (q (q (q (w 0x28446280771762 0x1c9603b8d2300ee 0x261c65e8ac11299 0x26ec4d985f91916) (w 0x7d44f587570dde 0x1c944bf80a1118a 0x2532560c73b00ee 0x97c4c3804d197a)) (q (w 0xd7449482f31a96 0x2c4437789bb11f6 0x27ac56087571326 0x25fc69188a703ea) (w 0x284462873b0e4a 0x112c24940a180ee 0x26bc3b48b5a8e4b 0x5dc07d473b8356))) (q (q (w 0x1c545e28aef09f2 0x1b84180804d0a1a 0x6ac41d89391296 0x1d9c4eb849e81f7) (w 0xc045928dd50bfa 0x207c4958f190dc3 0x3ad45924715927a 0xc04560c31d03ce)) (q (w 0x79c0f58a6901f6 0xc7c18e80d30196 0x28433986bb0e76 0x7f43b14b118672) (w 0x1b825d8c9850602 0x255c41789330dba 0x34c06581fd03d6 0x1cec370c31f063a))))))) (q (q (q (q (q (q (w 0x1aec0d58b111762 0x1b0c081831906f2 0x27d46cf473b8142 0x1a242fc8a631286) (w 0x1d5c4d786ef0fe6 0x79c75a868893eb 0x346c6f04b11863a 0x1fe43af876f14b6)) (q (w 0x250c0268b110fda 0x34c0f381eb14d2 0x25dc4fa831f063a 0x254c4be8f6f1ab2) (w 0x1dc39d882b1262 0xce436086730d76 0x1b0c081831906f2 0x1434707473b8142))) (q (q (w 0x298c677889502f2 0x1a2c2fc860d0a62 0x1fcc20c84130d12 0x1d644d787ad0ed2) (w 0x6ac4038893112e 0x76c390813894b7 0x14a4713870307c6 0x132c707857b02f2)) (q (w 0x1eb444a84130a1a 0x1fdc534875f0ede 0xc1417887ed0ff2 0x34c06880cb03ce) (w 0xc7c18e8ac11622 0xce4339807714b6 0x1b0c081831906f2 0x22944038893112e)))) (q (q (q (w 0x1cec44e81ab0d76 0x13ca09cc0a10d82 0x1e5458584930a9e 0x243c0a78c0b074e) (w 0x1f840f98e271a4e 0xf3406380d301a2 0x1d6c209831f063a 0x1fe4444875f0ede)) (q (w 0xc1417d82f10fda 0x2004592868905d2 0x22940d58139113e 0x225c4498807113a) (w 0x19d435d866d0e76 0x25a209cc0a10d82 0x245c026850d0996 0x1fcc34485f914c6))) (q (q (w 0x24847a28673135e 0x1aec49380771ab2 0x16b21f1c0a10d86 0x1434265846b0872) (w 0x29a43948917009a 0xc7458881e70fe6 0x249c6ac892107c6 0x1dc09c88911e8a)) (q (w 0x19cc05086c30d76 0x15ec29485628273 0xbc437487a51c1e 0x1da46c981550832) (w 0x132c3ac89af0f5a 0x1c8635d8ac287c7 0x1cee09c83610142 0x24f440f892b1c79))))) (q (q (q (q (w 0x19a42b14b0b91d2 0x1ba451f87a511ce 0x339466c8e0f02f2 0x14c45318b0b0a1a) (w 0x38ec17885f90c1a 0x375420986890d16 0x1eb43b487f302aa 0x6ac3ac89af0e3a)) (q (w 0x23a433489408dd3 0x2c2e6f485aa8f4b 0x2b040f382fb17c6 0x19cc03b86e9063a) (w 0x2b0639d813906c2 0x20bc4998d9319dd 0x183429888f312ae 0x3754344868b0c0e))) (q (q (w 0x1132588c7690fe6 0xb0414886271e52 0xe9c3e18081056e 0x1dbc693890f029e) (w 0x1fb43fc87030ebe 0x1b6c174830505e2 0x7cc59286891156 0x21b4479860713d2)) (q (w 0x34c47588e71026 0x79c18f80cb01a2 0xb0658889af063a 0x1a225e0cf5d1649) (w 0x24bc36d4bf19eba 0xc74381896d03e6 0x209c18f80cb01a6 0xbc418286691b26)))) (q (q (q (w 0x2fc43fc876f129e 0x26bc16086691782 0x19d435d866d1622 0x1cec09c83610142) (w 0x19a44b5473b9582 0x1cec5e0c8f11583 0x4e41b080a10d82 0xd8405086c31aa6)) (q (w 0x17ac62841398272 0xf4c068814b026a 0x243c43385771992 0xefc2ab852f0a9a) (w 0x29c435a86970752 0x224c40388890c42 0x1cee1e681ab114a 0x86c34b84eb0b61))) (q (q (w 0x23e445586790c42 0xbc439d83610bb6 0x1064209830105f6 0x26bc37887ad0ed2) (w 0x13ae0d5866d0eb2 0x3ea39dca390cf1 0x1cea07dc8a503d6 0x1a5a538c1e70272)) (q (w 0x28425f8c4f30b46 0x2fc65f886470c32 0x29c433b85d901f6 0x380207dc1e70272) (w 0xbec5fb84190c62 0x17e447488ab0996 0x1a5c27e8519077e 0x21b44118679146e)))))) (q (q (q (q (q (w 0x3ec1b085db11f2 0x31c06980d10196 0x284275831f063a 0x383a07dc1ab0272) (w 0x29c644a84eb9882 0x29c41b084eb11d1 0x15da538c4fd0a32 0x192434b8c518a5e)) (q (w 0x8f42dd46498bf2 0x19943a7873108b2 0x241421f88a10ee6 0x1324265801b03e6) (w 0x192432585990b36 0x36ac35a86310aae 0x13aa11ec89f114a 0xd842ef88e90a1a))) (q (q (w 0xf345388679047a 0x1064209830105e2 0x1eb44dd87090ed2 0x1d643ab89af0f7a) (w 0x6ac09c80a10ea2 0x2ffc444423d81f6 0xefc51b445997da 0x13ac5d888a489d7)) (q (w 0x22aa2ddc7e108b2 0x23cc43684eb0406 0x3442dd836111f2 0x3ec11e831f063a) (w 0x25ba07dc1ab0272 0x380a11ec6790baa 0x243c5fb83cf0c62 0x1a5c1d58e9f0bf2)))) (q (q (q (w 0x30643238a3709d6 0x132c1f1831f01a2 0x253c4b789411852 0x14647728ac3104e) (w 0xde411e84fd0cee 0x3ec19c86670cd2 0x1dc08183190356 0x102c09c80a10cda)) (q (w 0xf8e0f38a3881f7 0xc0417d8d0d1365 0x154464146479ede 0x19342fc86971366) (w 0x10441e68dab0c62 0x1d5c38486470832 0x25ca323c9af0ed2 0x1cc64c586498cca))) (q (q (w 0x25f428a874f9496 0x3ec09c80a10c8e 0x18743128cc88c8f 0xbec4d987bd9112) (w 0x29c620c8f6f0602 0x1a5c4d985511909 0x19341e68dac97db 0x13ac4334bff8822)) (q (w 0x2ffc18082fb1112 0x29c40ce8bed0bf2 0x392c1668cfc94e3 0x341412a81971b3e) (w 0xc0468d8cff03fa 0x258c45289851762 0x1da43238a711076 0x26bc37789bb0e12))))) (q (q (q (q (w 0x3ec09c80a10eae 0x1cec33b8bf08c8f 0x116427587e08e77 0x261239dc1e70e76) (w 0x25f40fe85150e9e 0x31c068873b114a 0x4e4323831f063a 0x14545e0464781f6)) (q (w 0x1d3e33288ee8e77 0x19a411e4a7191ea 0x1754538823d8cce 0xd84538c73b0cf2) (w 0x3ee09c80fb0c8e 0x1a5c323c54d0925 0x2fb633288be9763 0x19a44b74bf19172))) (q (q (w 0x199c3a74bff91ea 0x6ac51884128e9f 0x141c02689fc9463 0x320e0fe896d128a) (w 0x322e4b686651301 0x25e465ec66512d5 0x2284332889a99fb 0x1ac420185669a1b)) (q (w 0x23cc334896c9a47 0x10e42868a889adf 0x32c50884f30e2a 0x269c394831f018e) (w 0x17e43b3876903ce 0x6ac5928dd50ec6 0x13ec2334d798602 0x251c4b7804d178a)))) (q (q (q (w 0x36b620c87690e52 0x124c1478ae704b9 0x19944a087c1009a 0x10e422584511b5a) (w 0x1a2c063852f09e6 0x269c4eb8739063e 0x7d43b3876917e2 0x2b9e3b1841903ce)) (q (w 0x1da43298cab0821 0x36b63ab89af0e12 0x2fc249828f0575 0x114426d87bf00fa) (w 0xc7c06384f30896 0x2fc45d485f91b5a 0x164c0f381f5098a 0x2204026854511a6))) (q (q (w 0x33f445b8301128e 0x30dc12e42bb9af2 0x389c11b8ceb1bc3 0x7ec0f584c51b5a) (w 0x1342a288d30b26 0x209c4a7894110f6 0x65c15d8665125e 0x22dc1808191034e)) (q (w 0x25ba15dcd7919fa 0x124a675c9470a0e 0x33ac33287c11822 0x97422584510462) (w 0x31c084852f09e6 0x275c39c831f0d16 0x1d9c3b48bf1134e 0x106457381e703ea)))))))) (q (q (q (q (q (q (q (w 0x343418082bb0ec6 0x3ec0508b571496 0x1de422041098272 0x1a2437384670c1a) (w 0x275c39480cb09f6 0x7ec0f58c83178a 0x13428387670ed2 0x25144b684190ec6)) (q (w 0x3564180882f1266 0x5ac2a28ddc8577 0x1f8421c8c2709e6 0x31c06880cb03e6) (w 0x166418282f1079a 0x104c18f831d1d12 0x1d6c37987b70832 0x1a243fc87f30ede))) (q (q (w 0x225444d88010a0e 0x3ec05082bb172e 0x4e433c85d30212 0x2fc3bf8ca682d7) (w 0x13cc25184db00fa 0x36b418f40bf8a8a 0x2ea42fc80bf018e 0x79c22c8565098a)) (q (w 0x1514469858d0b26 0x25144bb887f009a 0x389a05fcd590602 0x192c5d481f30592) (w 0x1c24262831d087a 0x1fd42c9875b0f6e 0x1a242a287f90fe6 0x2254400889d10ce)))) (q (q (q (w 0x225c4498807172e 0x6ac0ce8197017e 0x2840b58191034e 0x19e42e9810901f6) (w 0x356464540bf8272 0x42405f816b9a1a 0x25543b140bf81f6 0x1cda084c1ab164a)) (q (w 0x79c12e8c7708ba 0x27d44a1831d009a 0x145407d83010212 0x146477285c70462) (w 0xf8c18e41978cee 0x227422eca5b07c7 0x19dc28a80fb032e 0x6ac4bb4197817e))) (q (q (w 0x356a3bccd590576 0x2274265877f992a 0x65c3bc88951002 0x3b9428a867701f6) (w 0x1c520cbc0bf0a32 0xc7c21c80cb1512 0x79c4d387290b62 0x1d8c3b387690bf2)) (q (w 0xc040d58dd5164a 0x65c0b58d0d19fa 0x13f433b85150a32 0xb0205fc0fb017e) (w 0x19b433c85db047a 0xd8453880fb0d0a 0x28e20cbc139017e 0x1d3c5ff8ee904c6))))) (q (q (q (q (w 0x3b9433b80bf06c2 0x383a11ec1970a32 0x334c33584131ada 0x1b9c3b787ad1b26) (w 0x1fe43fb84bb1c4e 0xbc406581f3086a 0x16643448d5b060a 0x3394744831f063a)) (q (w 0x26bc3db86071c6a 0x8f45888d6f1352 0x14643a787a50996 0x29c40d5819709fa) (w 0x19b403b80bf06c2 0x250205fc0fb0272 0x220207dc9470cca 0x3c820cbc87b0cca))) (q (q (w 0xd743d2423d82ea 0x13ac4c24263922e 0x19ae0fe84590fc2 0x383c27d8177006d) (w 0x1c343d681151892 0x1d6418182ef0e3a 0x344335831d11a6 0x1b9e026850d13fa)) (q (w 0x44c2b880c718f9 0xdc21c84fb09ea 0x1c343d68c4908d6 0x234c3ac82ef0e3a) (w 0x6640cf866b063a 0x132c02686e70352 0xd747b541a98a1a 0x23c2177c8911136)))) (q (q (q (w 0x249a38ac91f06ba 0xd7438a89211ca6 0xed450447e18672 0x2b0c6b78be30b36) (w 0xbdc4dd87e106f2 0xc6418e88d30eae 0xd746b747e185de 0x6a43f049559242)) (q (w 0x1344aa8d5903fa 0x2fc081826305de 0x19e42e985cd0b66 0xed457841398272) (w 0x22cc3f0c5f90353 0x245c4a2892d0b36 0x6a445d49f59296 0x26f44fa41a992fa))) (q (q (w 0x26f64a281fd063a 0x3114394819f1d99 0x248a4fac4cb0a1a 0x2ffa504c91d0cca) (w 0x28241ae8a5b8e9e 0x2a262a68c9a94e3 0x4e605f813914e1 0x132c4b4861f1935)) (q (w 0xce41ae8715124e 0x351c0ef8a3895cf 0x98c28a84fd15ce 0x146477285c71852) (w 0x25a2573ca710cee 0x2bc62658d5b0bf2 0x1cea38ac3390e2a 0x18c4573871515e2)))))) (q (q (q (q (q (w 0x145433b84fd0b82 0x29c428c82631dca 0x1bbc6b0825a8e2b 0x25540fe831d0eae) (w 0xbbc050804d0e2a 0x19dc28c8ee504c6 0x28605f813914e2 0x2841b083731aa5)) (q (w 0x147c67e40a1817e 0x7d417988d2817f 0x11a42dc825a8273 0x1d643ab870d0dde) (w 0xbec6ea4263863a 0x93e0ef824e85df 0x1cc22dcc0771575 0x2a742e985b90d76))) (q (q (w 0x25560508a9c8e2b 0x5aa538c6651239 0x1c544aa85d90ba6 0x6141c847158142) (w 0x1aec360897c92ab 0x2b9c5b9899295cf 0x25d427c8bc495cf 0x6ac1808aef00ee)) (q (w 0x253462d804d0a1a 0x2b9c38a88a71326 0x314c6224af180ee 0x13427c84f5022a) (w 0x2bbc4b98b738a1a 0x22944a581ab0a1a 0x2bc435d86c3124e 0x2bc638a807715ce)))) (q (q (q (w 0x2aea629c43908d5 0x2846ac898712ba 0x2bc403b88a700ee 0x132c62985b098fb) (w 0x17e40f38729009a 0x2c943b1876901f6 0x1de41808dd50212 0x19fc27e81ab0ad6)) (q (w 0x117457841098142 0x1ff222ec0a10cfe 0x20043bf45b1879a 0x343444a84cb08ba) (w 0x2bc438a863f0212 0x17e46ad41098142 0x28242e089690c62 0x18fc02684cb1242))) (q (q (w 0x42448b88911ab2 0x1c54050867f09fa 0x42663e86c315e2 0x35e46ea8a6d0dc1) (w 0x16c4707445d8602 0x18c43b787ad0826 0x1a246ad87f90fee 0x132c68685cd1002)) (q (w 0x6ac22e88950a1a 0x248440c8a0888bb 0x19c422e88911ab2 0x2bc438a80a10212) (w 0x1a22084cc7d0d86 0x17e412e845d9b6e 0x33f43da8c770462 0x16c42e68cfc8b63))))) (q (q (q (q (w 0x79c6ac89770142 0x3dbc4a1804d11a6 0x1b0c3608f45113a 0x1c54578810918fa) (w 0x1b0c4bf410980ee 0x28f44c645b18d9a 0x1cc2370c9750cca 0x42437086bb147a)) (q (w 0x1fba38ac0770142 0x1c5603b87150e42 0x1dc08480a10dc1 0x14dc17880f68dc3) (w 0x383c6ea81551c76 0x1eb43b487f30af6 0x132c0d58759135e 0x28451c867e8ef3))) (q (q (w 0x1de418e81e70eff 0x1c54419893512de 0x2b4c07d867f09fa 0x1ed60508109147a) (w 0x79c10d8e9f0ec5 0x4243da86650efe 0x1dfe0d586e10d86 0x7cc21a81791c4d)) (q (w 0x339474485991c1e 0x1edc3d68413063a 0x12ec3b7875b0de6 0xbc43fc87f30fee) (w 0x38d43448d5b060a 0x132c3bf8c8b0c0e 0x1c5433f84fd01f6 0x2840848a3d15a6)))) (q (q (q (w 0x31c678477f8356 0x1eb418f85990af6 0x1fcc3fb875b0f6e 0x132c30386890ff2) (w 0x383a3daca0312c2 0x104c713817982f2 0x1fdc3b7875b0f5a 0x7cc18282f10ff2)) (q (w 0x3a5c71a8689040e 0x209c4a7892f0c0e 0x132c33281ab1916 0x94c3da80fb040f) (w 0x2845698a3d0e2a 0x1dfc2ed86710356 0x143407d477f8212 0x42451e8ad30efe))) (q (q (w 0x28f43608cfd0142 0x1dfe05081090dc2 0x1dfc3618a3d1411 0x1b8608480a10dc2) (w 0x35fc2ed86e907c5 0x28408486e10e2a 0x5d408a43e380ee 0x389c3b780410826)) (q (w 0x1fe421a84bb04f6 0x356c174830505e2 0x7cc71a86890b32 0x35bc67284cb0c0e) (w 0x6ac33f84fd0f4a 0x26a408480a115a6 0x79c18f80d30f6e 0xf8c58889af063a))))))) (q (q (q (q (q (q (w 0x2ffa0bac7150dc2 0x19c42ea82c10cce 0x1a1433683e302ea 0x5d608486e10e2a) (w 0x1b0433f85d512f1 0x3cfc33387ef0e76 0x261c36089768583 0x42437082c087c7)) (q (w 0x4260ba80770142 0x1b843f786c31aa5 0x3d12084c0770212 0x19ac3b141758b62) (w 0x383a160c301116e 0x1c743d6811109f2 0x34222d8c31f0eb2 0x16ec433876309d6))) (q (q (w 0x226c45285b101a2 0x6ac27e82c1120a 0x19f433d85d5146a 0x104a160c0a10212) (w 0x1dbc3d68c2702f2 0x1fdc18282f103e6 0xc7406980cb0ff2 0x1de42d88689164a)) (q (w 0x24145cb889b1002 0xb0415d8893100e 0x28d42ea81ab09fa 0x42433e867b0ba6) (w 0x187466441798142 0xb060bc85b88577 0x7ac06581770e21 0x98c00789fd178a)))) (q (q (q (w 0x209c4b7892f0cce 0x1342658aef16e6 0x6ac68680fb0602 0x19f427e867b0bb2) (w 0x98e0bc80a10212 0x4242dcc5190cf9 0x8f420945bb8142 0x1cc43458e6119b2)) (q (w 0x4542ce84350876 0x1da43f984eb19ca 0x2fc438e87ad1376 0x1d5c4d782ff05da) (w 0xc7446981390eb2 0x1340fe831b032e 0x13f468680fb1916 0x6ac05081090cfa))) (q (q (w 0x8f62dd817904c6 0x1da47078c430825 0x6ac3ac89af0f5a 0x65c2758bf084c7) (w 0xc7c18e80d10406 0x1574713426384c6 0x34c18e8e0f03e6 0x1fdc2d887790f5a)) (q (w 0x256c4b7830505e2 0x38d43448833126a 0x98c3988607040e 0x13f407d8c8b0996) (w 0x332c0bc81ab0cfa 0x42433d823d0bbe 0x250a0bcc2c10142 0x42433d85d31b7e))))) (q (q (q (q (w 0x3ea103c1790142 0x42433e8207017e 0x25da05fc1790142 0x36fc44e8f6f1be6) (w 0x42433d85d5146a 0x2fe05f81790142 0x2fc103cdbf19f9 0x2fe0bc80a10212)) (q (w 0x252c4828d591289 0xe0c45341798ba6 0x175403b8993047b 0x4240508a350cf6) (w 0xb0616d8a9484c7 0x25344a28d591379 0x28d405f8077120a 0x284084867b0ba6))) (q (q (w 0x7f44b288c485b7 0x229c4c38841009a 0x35ba18dc0771252 0xda1c1c9211206) (w 0x1b9c2b8819901ee 0x132c1818c49196e 0xd43ac87ad0e1a 0x234c377825b058a)) (q (w 0x167421d8435009a 0x7f418e87571376 0x166c2fc86970a5e 0x7f418e87571376) (w 0x240c44642c58d0a 0xb1444d88910cd2 0xb162d9831b0706 0x2b0c1f88c210dcd)))) (q (q (q (w 0x7f446982e9124e 0x26ec2cd8607009a 0xc0e0fe831d0eae 0x1d6c1d984590639) (w 0xfc417487f90856 0x22344338ba90d12 0x22443348ebf0996 0xc0c452889b1002)) (q (w 0xb142d982630706 0x2fc2ea8a3505b6 0x42433d867d09fa 0x177c45342638142) (w 0x34bc65242c5929a 0x98c05f8a0885b7 0xc6e28c80fa8607 0x98c05081090cfa))) (q (q (w 0x2f3456a81968707 0x19f427e8d0d009a 0xc0c13180a10212 0x30cc12845bb8706) (w 0x1b6c3cf85628cd7 0x13e4295843503e6 0x16642cd80c502e2 0x26ec088814b0ae6)) (q (w 0x1d5c38e86f10f5a 0xc7c01880450eb2 0x65c068819f179a 0x1a6c51b85f90a5e) (w 0x2fc2062c0770d32 0x132c06283b515c2 0xe0c18184fd1916 0x42433e85bb1996)))))) (q (q (q (q (q (w 0x34aa062c2630142 0x234c0fa8bf1181a 0x5c61f8842b05d2 0xecc5f881f512c9) (w 0x1345e6819702e2 0x42433e831b09fa 0x2aec05f8a090142 0x5c61318a5b00ee)) (q (w 0x132c3038e571ab5 0x5c46868ccb1916 0x28243988abb14b6 0x31418d80bf00ee) (w 0x284084867d04c6 0x5c66df897e818b 0x1cec6df8903123d 0x19ec0b880bf0cfa))) (q (q (w 0x1dc0508109018a 0x28408480c5040e 0x2fe0b587308143 0x2642062c1fd0e3d) (w 0x42603b80a1177e 0x5ae2e78e7314c5 0x18940b8c61d1e1d 0x98e34f88c1040f)) (q (w 0x26240b58b011131 0x24944bd89710cca 0x1cba181c0a10632 0x16542e78a63171e) (w 0x25b40fe87608637 0x25ac0d5831b0707 0x196c500896f123a 0x126408183030cb2)))) (q (q (q (w 0x2dcc57743038142 0x252428681ab12e2 0x24944bd831b8142 0x6ac5d944f98142) (w 0x17e45f388b28ae7 0x15ca2ddc69f198e 0x247408184f9100a 0x196c4b584f90cb6)) (q (w 0x28424c830309f2 0x79c2fc8d548607 0x13e62e78b2114c6 0x1b6e4c4866512e1) (w 0x35644c146e189f2 0x284374c6e10dcf 0x17e40f385ae8e2b 0x249438a831a8e3f))) (q (q (w 0x2844bd898f0142 0x143c2b943038606 0x25ac32d891d0637 0x13ca181c3030cb6) (w 0x196c4b94573888e 0x28418184988e2b 0x1a7c2fc859a8607 0x1af473989b28ec3)) (q (w 0xc0c08480a10eff 0xc742fc89be8f6b 0x260c58087ef9366 0x42418c86bd0f6a) (w 0x1ed605088a30606 0x2106311861b1e1d 0x92c64349038142 0x23dc7628009120b))))) (q (q (q (q (w 0x16bc22889710cd2 0x13446981e70206 0x28437089490602 0x4e446089030db6) (w 0x2843708949009a 0x228c08183190702 0x28449287b5131e 0x1ed44c788a30dce)) (q (w 0x141c4b847b58142 0xd416687329207 0x5bc08281eb04ba 0x2a9c5998d1b063a) (w 0x1cfc3848cdf19fe 0x1f9c3f1876f0eb6 0x197432c83010cde 0x1ed432d891d0f6a))) (q (q (w 0x4e40858762820b 0x21ec27588b903ea 0xc0445b89730d7a 0x13e434e41398cb6) (w 0x4e432d865912de 0x42418187b5020a 0x414288865b1282 0x1ed432d891d0f6a)) (q (w 0x4163da865b1136 0x317209ccf471e1d 0x26ec496898302d6 0xbdc4f587570dde) (w 0x4e41da88c103ea 0x262435f8a950c7a 0x41433488f70cca 0xc0e03b80a11322)))) (q (q (q (w 0x1ba605086e9131d 0x3122226c54f0899 0x1c74386811309f6 0x134281831f0eb2) (w 0x2f442258f0e89f7 0x1ccc2a78f0e8e67 0x58c1558a108e67 0x159c0c1818902be)) (q (w 0x186c31e8c1d0d72 0xecc27d80c70e66 0x2f346a188831182 0xfc433289890a06) (w 0x26444b8866911ee 0x132c026810300ee 0x1b9c050894912f6 0xc0c4c786e90142))) (q (q (w 0xaae050810512e2 0x24b42cd87e11181 0x39c40cc80368607 0x126c343403798be) (w 0x25d224dc4410a5e 0xaac27dc65b00ee 0x1cce35f8ad48dd3 0x21e23dac65b12e6)) (q (w 0xc8430c861f01a2 0x2c842e781e714c6 0x19bc3f3875b12de 0x25023f0c65b0cb2) (w 0x2a5243cc87b1bde 0x1bcc43c48b78c7a 0x21e632d866f0fce 0x15344b0c61f0d2d))))))))) (q (q (q (q (q (q (q (q (w 0x143c3f0887892cb 0x25cc155865b12d6 0xaac32d81050f6a 0x34406247b58dd2) (w 0x143c32d887b12da 0x6a2062c1050e66 0x26ec496859b0bf2 0x3440fe83210eae)) (q (w 0x1ccc062887d12ee 0x1ed438a82ab020a 0x3122062c6e90556 0x1f9c3798cd7006e) (w 0xde4a087e50e1a 0x1df427987750935 0x3124235845b0872 0x2504293804d0996))) (q (q (w 0xdc06380d30206 0x165432d86590142 0x1f9438687dd13ae 0x31427c850f0cde) (w 0x196c32c896f0556 0xaac32d896b0556 0x2a0c6ef896c806f 0xdc32d866f0fba)) (q (w 0x6a615580c50a1e 0x3140d48d5912ed 0x79c12d4037806e 0x1dfc4c740c58b5a) (w 0x1de05080771322 0x186424941a989f6 0xc864b289b30557 0x116e32d89730d8a)))) (q (q (q (w 0x124a24dc54712c1 0x25bc54a84fb8c7a 0x1b1432d865917fa 0x1dc22d81a88dd3) (w 0x220c48d87ba80ef 0x2c0405087330606 0x28418c898f1306 0x3446eb41a980ee)) (q (w 0x1ccc4d9887b0bf2 0x196c4b681fd0d8a 0x4240d4865b12e6 0x1de01b810500ee) (w 0x6a62a0851315ad 0x164c26a8c0f013d 0xe7409f43038a82 0x1fc22dc16902c2))) (q (q (w 0x1dd62718c0f013e 0x1df62a081c70606 0xd3c11885bd0189 0x13f4026811301da) (w 0x26240d483031292 0x31633488f70cca 0x3143dacc0f13cd 0x1d643ab871d0dde)) (q (w 0x1df444180d1063e 0x18f42b28f0f0e4a 0x262454a8b150d6a 0x19a447b83f10cca) (w 0x2844b886c50142 0x31608280370212 0x21ea3bec7b50605 0x160459980d10eea))))) (q (q (q (q (w 0x1594320877d09fa 0x1acc5fe896f0dd2 0x196c32c86c50d6a 0x16041f88bfc8b03) (w 0x31408280370212 0x16042a086e88b03 0x31408280370212 0x16063038f40818b)) (q (w 0x31403b80a10dcd 0x6a42c089408dcf 0x2544068887b038e 0x25b445b81fd0926) (w 0x19643628bfd12de 0x31403b86e70cb6 0xde08280370212 0x23dc03bc66912e1))) (q (q (w 0x28401b8498818b 0x92473e8b20806f 0x1c7464f8110820b 0x6a60d5831f0eb2) (w 0x59c0bf80af03a9 0xbec3b1458182c6 0x1602374c2030dcf 0x1a7a2c0c34f030a)) (q (w 0x220c38983bf040e 0x25ec28181a901a2 0x263c4b8866911ee 0x2c6a0d4c0a1124a) (w 0xc3c3b38275134e 0xf345f5841300be 0x260c37488c10352 0x6ac41c85d7020a)))) (q (q (q (w 0x23dc01b824912f6 0x28449289710cd2 0x1aac2c041a98212 0x23042e584eb077e) (w 0x260c44187130dd2 0x16c477480c701a2 0x9240d489491dca 0x25c4334850311ee)) (q (w 0x4240d580370206 0x2844bd8925131e 0x27ca0d4c0a10db6 0x79c0f98275161e) (w 0x1bcc18f831d01a6 0xba417883050eb6 0x107c5cd8b250ff2 0x257c37085d71306))) (q (q (w 0x140c34281ab126e 0x262433488f70492 0x81e05080370cca 0x1b943d6855d1c1d) (w 0x1b7417883050fee 0x260c0f98e351736 0x3ba406980cb063a 0x3b9426585b10ef2)) (q (w 0x24dc4af82071292 0x92428181ab106e 0x19944c4866911ee 0x34e01b80a112e2) (w 0x6a20f9c7250b59 0x284492897b01a6 0x186430f849281a7 0x124a103ca630353)))))) (q (q (q (q (q (w 0x2bb434f42758c3a 0x1ba445c83bf0b03 0x21ec2a8820712da 0xdc2eb8b3301a2) (w 0x6ac32d865912de 0xefc21c8bac8b63 0x3a7c5e88a8310f6 0x14bc3ee80c701a2)) (q (w 0x25b43378b33154e 0x3b944a08ee90fb2 0x25cc12481ab0b62 0x2ff4500896b12de) (w 0x196401b80a10206 0xd3a2d8c0d30cb6 0x16c448e46e587f6 0x3ba22d8c0d30cb6))) (q (q (w 0x25b2374c4f91dca 0x92437487759772 0xdc0818bfd1402 0x25bc2d880d30cb6) (w 0x34e069865b0cb2 0x16c612483f10135 0x2844b8866911ee 0x16c45fe4779806e)) (q (w 0x16c608480370ef2 0x196c4b740d381a6 0x1b6e36d87798cb2 0x3c3a069c0a101a6) (w 0x68c18e477d8c4a 0x260c58188c08347 0x18f47878e730c4a 0x1af44d985f90d66)))) (q (q (q (w 0x129c0b889b68f6b 0x135c2c88483038a 0x26cc28985d700be 0x10042a186bd0d36) (w 0x172a02fc83917d6 0x12942c741718c7a 0x163e1df89a50c56 0x1abc2c7877d136d)) (q (w 0x3b9477481710b96 0x1a6c3da840100be 0x92418c85431366 0x20e406986bd006e) (w 0xc7202fc1090142 0x3a7c3f5458f9972 0x1df62fc86251172 0x124c24d896d1366))) (q (q (w 0x1af435986310c7a 0x3a7a24dc65b01a6 0x135c70181d1077e 0x16342c48191098a) (w 0x175c2e186310d5e 0x1a6c48e83cd0a26 0x1af44d985f90a86 0x26541df88b883a3)) (q (w 0x1f9c068876f10f6 0x20c44a08b391666 0x150c48e869b03a2 0x34c35e80370206) (w 0x100c24d83cd0cb6 0x924084805f0936 0x18f4787405f806e 0x220c5de85c30886))))) (q (q (q (q (w 0x175c12480c701a2 0x4145cd898283a3 0x74418f89af0fe6 0x41601b80d30142) (w 0x2425882ad03c9 0x26940b4802f098a 0x1904041826f1ab6 0x172c7878c870c62)) (q (w 0x230421c88830a8a 0x166406380d103ce 0x1edc18f831d13d2 0x2e6c3fc87f30eb6) (w 0x34c08185c7083e 0x3ba44c181711072 0x9244c781051dca 0x42402f80a1006e))) (q (q (w 0x110c06384f28107 0x1d6c249831f0a82 0x3bb431e8b9b0ff2 0x196c374896d0a26) (w 0x4144188bb8820b 0x196c4b986e912da 0xdc12480d30206 0xde041810900be)) (q (w 0x17e2e587870b85 0x2ff405080370189 0x16c405086db006e 0x10fa01bc0a10db6) (w 0x154c34f40838dfa 0x28660484930c4a 0x2194069c66110b1 0x42601b8363020b)))) (q (q (q (w 0x25740e8cbdf1575 0xdc082426f8212 0x1046fc887a855b 0x1d8c4698191034a) (w 0x24744b6830103fa 0x221a24dc89b12d6 0x6440d280411bf2 0xc040fe876311a6)) (q (w 0x24a4453897f130e 0xab428e849b0cc2 0x412137c10904de 0xdc084848d0a46) (w 0x206434e45b184de 0x19840e889731136 0x16c408482ad0a46 0x20640e845b184de))) (q (q (w 0x229c5738d59130e 0xab4291856b0b62 0x148c33e826f0212 0x4261378109055a) (w 0x424137ccb31321 0x345c7a785c68213 0x17541248105055b 0x39722d8c03703a2)) (q (w 0x16c413746af86be 0x198c42541098212 0x1372374c8650b63 0x6943b144dd8126) (w 0x1ed633188e48dfb 0x198c47a47e19252 0x4247cd47eb8cbe 0x79c51c8c068213))))))) (q (q (q (q (q (q (w 0x214c2658dad063a 0x211433c83010a32 0x1aec33d836310b6 0x13e44314879806e) (w 0x149440c4951806e 0x21724a8c95106c6 0xdc42288631ab2 0x25841b18a7e92c3)) (q (w 0x2c6c63b495192a2 0x356c63485f90eae 0x214c18084ff0996 0x211442d885910c6) (w 0x3b942e08631006e 0x265618089da92d3 0x25a44dec3631459 0x1ae24a8c87912a2))) (q (q (w 0x26f44b049698ace 0x21e6084887912a2 0x27a4a8c1bd025d 0x66c16149bf80ba) (w 0x254602e89508587 0xd2412680fd013d 0x279e7628beb068e 0x213a4f9c053025d)) (q (w 0x21e643c8037137a 0x26f618084cb1b59 0x216c6038853063a 0x1aec4ea8037108a) (w 0x21e42e985cd0212 0x2214303887e9407 0x1c24097865501b6 0x1d8c3ab80410322)))) (q (q (q (w 0xc0418e86fd11a6 0xb440b78f20947b 0x33fc0aa84190d16 0x1da43f98a7f932a) (w 0xc043ab89af0e12 0x4bc0c88a149577 0x119423584f50082 0x1fda232c4cb09fe)) (q (w 0x127c2ac80c30a5a 0x1ddc297878b0dae 0x10e422084f30ee6 0xb44790452d818e) (w 0x275c3e68a7e8ab3 0x1e243c087290ede 0x31c232c52d08ca 0x18342fe8abb063e))) (q (q (w 0x255c41789331752 0x7f40fd81eb130a 0x14b618084cb147a 0x14b44bb8d5912f9) (w 0x5e633885cd02f2 0x15c466485eb01ed 0x10ec279852f0a9e 0x1eb406d85990872)) (q (w 0x219c18282f10f6e 0x3ae471a87f30fee 0x200427f84cb1736 0x2274452889f112a) (w 0x126c0bc8893100e 0x25841b185d30ce2 0x275443c85cd1406 0x21e42e68a0312c2))))) (q (q (q (q (w 0x126e35d89d482f3 0x249a296c037109e 0x2244490852d1ab2 0x42443c85cd02f2) (w 0x2164332885e82f3 0x126e01b849b0a5b 0x1b5e01b8a2d0a59 0x4a435c80fd0acd)) (q (w 0xf340c8819701b6 0x33fc20c8bcf0c62 0x1c243b487f3132a 0xdc2968757135e) (w 0x1c0a417c30119fa 0x1dbc693815519a2 0x26543e487d50ebe 0x9042fb80130c62))) (q (q (w 0x114439287c1051e 0x14ec279877b032e 0x253c413852f0a62 0x363c12e4241925e) (w 0x1c244ca85b50832 0x1fe43fa876f0e7e 0x17e44b782410d16 0xc045d4860d0bfa)) (q (w 0x9062658d4317e2 0x20cc49a895b08c9 0x2ea430685fd0cca 0x90406384cb0602) (w 0xc7406381fb03d6 0x3ec2ca882f063e 0x14b41b186d70bb2 0x14b428e8cfd006e)))) (q (q (q (w 0x126c39880bf006e 0x74a05fcd0d1412 0x5e405f41fb8126 0x145452540bf8212) (w 0x1b043f741798d82 0xdc0bc885d180e 0xd8c2918da08483 0x5e44b042418482)) (q (w 0x2fc36089d50482 0x275429641798212 0x2fc360803702f2 0x2c7c3c240bf8212) (w 0x5e612485d51dd2 0x3a0401c8beb068d 0x1d6c18e81e704ee 0x218c1248b9b0ff2))) (q (q (w 0x5e442e85d51d26 0x5e601b8361174a 0x90612485d50559 0x2bc04f417982f2) (w 0x24726812f005e 0x2faa136c24304da 0x9b41a3827100b6 0xba45f48ec51d6e)) (q (w 0x10e40f384cb1c6a 0x177c2cc859b01f6 0x1fcc3ad87b7145a 0x322c5cd86070ff2) (w 0xdc29683611afe 0x5e435d873119fa 0x9b61218ac481f7 0xab67628beb1595)))))) (q (q (q (q (q (w 0xdc296851d01f5 0x5e42968b9102f2 0x1b045c840fb806e 0xdc0bc852d01f6) (w 0x3c3a05fc109017e 0x240f388c1089e 0x92c3ab831d13d6 0x132c61485c718d2)) (q (w 0x5ac4a48ee509fe 0xc0436d89711072 0x3ee45186bd12f6 0x1c9406f854109e5) (w 0x92c28b80091e1e 0x3b9461485c70daa 0x218441c81090dc2 0x2fc4c786db006e))) (q (q (w 0x113e12585c682f3 0x249408480fb02f1 0xefc46040fb817e 0x1d5c4dd892d0ec2) (w 0x2c044c18713063a 0x1bf444186850632 0x5e618c8b010602 0x263a232c6bd12f6)) (q (w 0x260c232849b9ab2 0x95c662899488cb 0xc743ab86ef0e12 0x92c0b845b58602) (w 0x11442258f0f0012 0xcfc35c46d79072 0x188436b85ae8e63 0x16d40f381f51182)))) (q (q (q (w 0x2494232856b0daa 0x1d8605f86db0212 0x28fc3968535035d 0xb340b7860d0e0e) (w 0x95c67f86891c76 0x12c37787690fe6 0x234c3b18757135e 0x12e1808037063a)) (q (w 0x230436b88410b5d 0x6be02581e703ea 0x1d844bd86bd131e 0x3ec2e789491dca) (w 0x119441b893712be 0x2fc49288a30db6 0x3b940d740fb8212 0x24dc4af86e11292))) (q (q (w 0x16ba0d7c6db106e 0x79c46084658c42 0x1b5c4de85b513d6 0x1b6c0b589491dca) (w 0x16d438f8ba882d7 0x3b9436b83010996 0x5ac4c786e11292 0x6bc4c7416b8db6)) (q (w 0x228c0b5897b0efe 0x39cc60e8f0e82d7 0x228c0b58178835f 0x5e43f7897a82f3) (w 0x228c0b58b011306 0x5ac4c1849b0632 0x2494451810901f6 0x15446e540fb817e))))) (q (q (q (q (w 0x192c318805e82d7 0x1b6c2cd87b70f9a 0xc3c1f48a7682f3 0xd7c15643e9982a) (w 0xd7c2eb8bdc855b 0x260c30581788937 0x252477284cb1dd2 0x230424d81798db6)) (q (w 0xd7c156805b07d2 0xdc43086db0492 0x120c274812e8937 0x18413c8be10176) (w 0x924156835f0bae 0x1b8601b88610db6 0x3c3c4db84a702d5 0x3b940b88139068e))) (q (q (w 0x1b8402d83e90e0f 0x21841af8319055a 0x1b8636d8249006e 0x2182357c6af0db5) (w 0x23040bc80370a36 0x1abc09082ad07d2 0x9241af849b0dc2 0x126e01b88610db6)) (q (w 0x23042e882031305 0xab402d83e91d02 0x1abe0f3824906be 0x260c2b6c4390ad9) (w 0x2f8473e84830c1e 0xfa446085d71566 0x146c1af824900b6 0x16c1f488c102f2)))) (q (q (q (w 0xd7c24d898f055a 0x218436d86af0492 0x150c2c84179806e 0x24c18c87070d7a) (w 0x16c12483e90396 0xd7c36d86bd055a 0x145c41c803710c2 0x5e44bd803710c2)) (q (w 0x31c28b812e8937 0x1a243fc875b0646 0x72c1f488c10c1e 0x126c4c782ad00b6) (w 0x924357817912f6 0xdc430835f0db6 0x126e06b8a7682f3 0x42405f817901f5))) (q (q (w 0x212c3348858817f 0x35ba0bcc03701f7 0x2b0c52d84f91ab2 0x164652d85d31592) (w 0x2b242de8de51b55 0x79c2da46e18d76 0x2ea46b785f918ee 0xc043708ac31ab2)) (q (w 0x16443d28ee50996 0x15ac7b68a5b1aa6 0x1c7e5608f3e8e0f 0x95439b8a831ca5) (w 0x1b845258d6f03fa 0x8c47b68a5b0d76 0x292c6fe871e84ab 0x2b0c6ac8d6f0b9a)))))))) (q (q (q (q (q (w 0x1474383830104aa 0x296c6a981790d42 0x17e45d842559eda 0xc743ab89bb0b36) (w 0x1aec5258d6f03fa 0x17342e346e194b6 0x1b845618d591ade 0x296c2c88ee502e2)) (q (w 0x5e428e82551eda 0x95613a88ba82f3 0x2f3a2c8c2911839 0x422370c1a51466) (w 0x27a084c0bf02f2 0x2abc07d4179837a 0x1042383c5d5006e 0x1c1a38fc3d705e2))) (q (q (w 0x2fc52d8109017e 0x1ba205fc0bf018a 0x1b0c4ae837506ba 0x181c6ae4109806e) (w 0x1c1e34e889a8dd3 0x345c38386610479 0x1b2477b81091f36 0x412084c0bf0d86)) (q (w 0x2fc36181090a3a 0x2fc36181d1006e 0x3e6c4ea81048213 0xdd407d423d806e) (w 0xdc2e68a35193a 0x2df44808daa8e0f 0x3ea396c35d07e2 0x21123b0c037193a)))) (q (q (q (w 0x218c3b085d51ab2 0x217411e80fb0e5a 0x8f470b80370e0e 0x1c1e01b852d047b) (w 0x1c1c11e8e1703a1 0x27a084c0bf0212 0x9ba0e8c1c9036e 0xd6c062423d8212)) (q (w 0xdc0848861017e 0x114411385ae8e0f 0x36c4a889e68e5b 0x4bc02e89e68ec3) (w 0x1fe43ad8323018e 0x1d84441853b0d0e 0x2c8453181e70bf2 0xdc08488610b9e))) (q (q (w 0x1045f4812e8ec3 0x1eb42b884f51676 0x1fcc3fb875b0e52 0x220c29d8bcf0ff2) (w 0x23045d084290766 0x252426584ff1a86 0x3c5c07e88390ec2 0x19a447b80bf07e2)) (q (w 0x1d8601b810910c2 0x2f723b1c1c913cd 0x1d8c3b088a30ba2 0x1b144bd803710c2) (w 0x23dc38386bf131e 0x8f405f81090cd2 0x20e471f8ba08ec3 0x29dc12583468ec7))))) (q (w 0xbc15a85ae8eff 0x2cec020877f044e 0x1ca43d6857109ea 0x14ec5e787f30fee) (w 0x1d8c21483b31106 0x19a447b84cb07e2 0x44f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(7,26598766346968594762637317),(9,16711630906),(27,434201),(37,20771134738601972534472954964955398150),(39,9740205143287027277828),(40,193140408490553001469529890820),(42,62870636635070970534658181),(47,130857387237542),(49,756688309946753156),(50,77378373745326614822183049),(51,900812294115631236),(52,900812294652502148),(53,900812294652559497),(54,90673421170501635002310673),(59,16643981367),(65,1211510086036922372),(70,14942214005766452543494),(74,68726859243565),(77,869299193969451174),(78,12986944727638819971089),(79,95668115996806),(80,9334908288592877297821),(83,402910274813403923555219794054312712437766),(85,129660245848911147956273160),(95,12885884981),(98,16644489336),(102,973113961892958792121441296390),(105,10201587736),(106,163418362088262686699541282820),(122,1582191373794258791633498526580740),(123,2150175607069896720337866078683142),(125,12215058456),(127,10604445847),(128,12215107735),(130,17046896664),(131,169335864074260),(132,16711090229),(140,6789217063576334811268),(156,9445872512800162021496),(167,102815948365981),(168,9187320814757347565692),(170,175928370536465),(181,1139529466135158937),(184,1148547113099509926),(185,28253265956),(186,1157562001888378944),(188,6420192104062886551686),(189,126940679326662691903455254),(194,10403119255),(203,15436316700),(209,419244659132234344739753235654598394429444),(212,16980484325),(215,631425893744260083475486687352),(232,869290396399902854),(236,1333091880732483592),(249,128658431582372),(253,8265006132368407511196),(259,139103792046281),(260,4464548963384440496153),(275,104913370715267148171617144114501745341217246461725996413556023369),(277,1026919682631073957),(279,1148554808674230453),(281,1582191373794258791636246970105860),(282,32644576194284596244955153),(286,17046634549),(287,10847144912193109418018),(288,1121523313090568345),(295,819750800968704165),(296,1035923583082487970),(298,9335119977567713230892),(305,9335169514963517505580),(307,1441205211434917905),(308,195724143591525),(309,46528030739497333575930741539830235161),(310,70126146975197199200444552),(311,17047683192),(314,139104127385773),(325,1139511323186667673),(334,584378427639960483573290868876),(341,139104127590604),(342,1148518521636069520),(343,172880391634971897449285331096375063085062),(348,846777347407552660),(349,9335119966570517168168),(350,75263934305763912938946713),(351,75264155680196998796443784),(352,77380661164111953577566342),(353,3501349038688984916231740900099897708934905860),(354,9372067513853228417064),(355,8032705742153564118512365650313222),(361,128452426897000134244384806),(362,1053944579265757355),(364,136351656697976),(365,5192913411011999348847916925296774),(371,1144019865918300224),(375,1441205211434950681),(378,10920801280799883427865),(385,5192853996842064329698943478005918),(388,4685959440113609343012),(395,574462213456943489783199744164),(397,544988885588189209),(400,140754468774113),(413,8782501254870698537471383854850056),(422,7010591510957521100953),(449,8412260281550750785577),(453,71636418769958504596865160),(457,572025879065829424),(461,1148521271623344298),(497,9482747975546706886752),(499,869298094323605667),(500,614073876456585538401729577080),(508,1148520721598988442),(511,628943061604127035093749727268),(516,59380406329385),(527,1135043460841013357),(529,100066833408040),(542,1603336997580480517),(543,1459208065542299652),(544,1459221259950268420),(548,1031434828808208518),(550,118761014403205),(551,1044962120432017571),(556,1026915284315185189),(557,66498041242679868830941324),(558,19932356716),(559,1884359),(562,1139536612960870564),(566,136351657033768),(567,1121526064956645539),(576,1121522213444591750),(581,15053020595190753755202),(582,1139547610023657656),(584,1139547610023395481),(585,1917132),(588,16644374568),(589,9150314730021503279224),(591,119697676230352541602922562),(592,128452353245149422426816524),(595,140754468577477),(601,229254952820781),(606,69520245214843587771252886),(607,4058644019924580040736),(608,1121523865061089449),(609,136904701190297),(615,9445872512797074456604),(616,12396644407632368042000),(620,123159329734856),(621,114912656949392),(622,123159329734831),(626,9187546028826126966950),(629,140754468315293),(631,1044961022195302549),(636,1040457421493870645),(637,140203773452492),(662,15436283928),(666,208915598630941),(670,208915598516253),(684,1393947677893315411185873823138376547330818054),(689,12913288357382577635358),(691,15034212510),(692,17047478430),(694,887277853317308452),(697,990910678767403141),(704,139102986404013),(707,9482567811772752035991),(711,24763605028),(712,9408902456312050704557),(719,1715930838434611236),(728,100065759715352),(730,571988143556913759957679415332),(732,140754200109240),(733,7464553201022813759584925961814060),(735,77077544396103195135762582),(740,9187550532425552830630),(759,1891572323883769898),(769,1603340297994346537),(770,208915598762029),(772,14610312254268725903426),(777,1711436584656314445),(788,138554371768492),(791,824258248953847960),(797,13503584176538450182190),(799,136904768544952),(801,131407546204334),(802,139654017663150),(803,16980459741),(804,16912449639),(821,9445881510099382755490),(833,1153058407294771353),(838,284375701607084907073009647046406994147816392953593862),(839,229256563884124),(846,1026889440289005609),(849,68010194767478374821666956),(850,628949711471127907417156419776),(851,38386973769913285627551764),(855,5172628537012879858991169297358885),(872,1121499673456353443),(875,631424381959787242440738922616),(876,9445602264932320223377),(877,2031846),(878,14647012050793696116740),(879,14647102133782165250066),(880,563003284097728541),(881,14794766178158820032578),(882,1148520721598955670),(883,292763115857412128),(884,23958888549),(885,14056855883913974325280),(886,563009333223661604),(887,3481897),(888,3514653),(889,3547417),(892,65289410742128095838478472),(893,3219725),(894,3578961113415711752221),(895,3350797),(896,14351918195407746891782),(897,14462598659850004201478),(898,3481929),(899,12416122933),(900,3481969),(901,136904701305001),(902,3514697),(903,25301065836),(904,1744450650320982405170890815881220),(905,1117014211945234460),(906,16912449657),(908,10367507069171057033241),(909,250090486259217870514773196808),(910,3514649),(911,175926222970927),(912,1157565308678357116),(913,3416349),(914,15705350341),(915,3547421),(916,3449161),(917,1947304454500553425822304321011718),(918,129757741424773),(919,1139541004564217900),(920,9408911456361392824487),(921,140204712665245),(922,3350823),(924,3449129),(925,136903761772640),(927,3547433),(928,3186987),(929,3219755),(931,3416365),(933,3481901),(934,3547437),(935,1491047),(937,1657385142790258733),(938,2629913),(941,3547445),(942,3383607),(943,3383611),(944,77682007337445048265138229),(951,3547457),(952,3187055),(954,1026889442638102614),(955,3252549),(956,1884281),(957,14499618272979467206722),(958,626469296297244407706847723573),(959,74961924067654159196782712),(961,4612140917728041369645),(962,13355991172),(963,15637995689),(965,14352044320389790793794),(966,109962035494984),(967,14610298737421724516418),(968,10920688689159931633669),(969,7121289988698977632404),(970,92369849450536),(971,563009331411681312),(973,139648849444990),(977,125355198283876),(981,2892105),(982,3514721),(983,89070911914012),(985,138550679928953),(986,105565331120192),(987,3449189),(988,563009333827575844),(990,1139541009127276584),(991,126454709911654),(992,10872717398),(993,100066430844982),(994,14905536726140376105006),(999,89070643478552),(1000,138549337817212),(1003,123156175028320),(1004,544988887400390688),(1007,3088753),(1008,139650863120448),(1012,55617303037778584380014728),(1013,15436529791),(1016,125356540371044),(1021,3383679),(1022,140203706007647),(1024,1026913082406707240),(1026,1008916277895307353),(1030,94568872706092),(1035,4612172457770047873065),(1036,1121523316177961144),(1041,995395581528948764),(1042,1387137825308483604),(1048,109961364316249),(1056,1117023015085121656),(1067,1121517266648899732),(1079,4686036004053637849136),(1083,386269332112014665571836854288),(1100,3578961113415241990169),(1115,9445881512852389896375),(1142,2031743),(1151,4612172460518357205021),(1153,1116958684258836505),(1154,1040432681274597528),(1158,4686036000205347151913),(1159,12483231802),(1161,1603350193599184932),(1165,238047824420889),(1174,195719848108073),(1183,4612122918173140131865),(1192,65289410679056260041703569),(1194,855787295844008087),(1196,127558852591751),(1202,140754468774093),(1204,1148548761897123998),(1226,13577299087540454170665),(1227,83571004678233),(1228,123158725075033),(1229,106389051204313617468227613),(1230,12986944725439058542621),(1231,99517145063558),(1232,94019318235268),(1233,1121515067961417897),(1234,1013405584475791494),(1235,3416373),(1236,3449113),(1237,207265190420516),(1238,25301065820),(1239,3449141),(1240,1153060608667033781),(1241,140754468831457),(1242,2150158270771006118228631549427716),(1243,77076068507949713904205980),(1244,136902688039081),(1245,3481957),(1247,7416374830838089588870),(1248,25942680003081725013854013281011702741382419578886),(1249,2629929),(1250,3088705),(1251,207262304419872),(1252,1153058409375244457),(1253,1153058409375260853),(1254,815246651383922820),(1255,99517413499014),(1256,828761848849571974),(1257,140754199969945),(1258,140754199961753),(1259,3416445),(1260,3121473),(1261,1657385142522028080),(1262,209461327675424),(1263,3121461),(1264,1441205211435089945),(1265,169331569106985),(1266,140754199945369),(1267,9408879910273145839760),(1268,169331569106989),(1270,208922041360492),(1271,102816485245085),(1272,103366241058973),(1273,65288783381669163501232261),(1274,240188780772654427937049911321),(1275,1013405584475758726),(1276,101167217803417),(1277,3121467),(1278,3246865665346995650568),(1279,140754199969881),(1280,123155503849561),(1282,125906229436550),(1283,11806353092076257017881),(1285,17047224384),(1286,139104060145821),(1287,1441187617638162457),(1288,129757741818020),(1289,3449209),(1291,129757741351045),(1292,12885942336),(1293,1139516820946329748),(1294,1139516820946329753),(1295,1031427681110368429),(1296,138555109589116),(1297,68726859595824),(1298,129757741351061),(1299,2398315446753187569689),(1300,3121505),(1301,4612122919274464084000),(1302,136904768422041),(1303,136904768397465),(1304,29319919509901366918627353),(1306,1153058409308528824),(1307,140754468438173),(1308,127558718529700),(1309,194068164771872),(1311,2150158270771006118235229424582662),(1312,7464194160325719286939221154316294),(1313,140754199969941),(1314,1153060607391924373),(1315,14966554779),(1316,1031427680908771462),(1317,1153058409308528856),(1318,1153058408301519029),(1319,833265447134494760),(1320,9482437169997410730036),(1321,7416419879478747119752),(1322,990910678432129177),(1323,1153060607593291957),(1324,1157564200911634496),(1325,1884342),(1326,37782658411531216999448588),(1327,8560194582591139160200),(1328,105563988983872),(1329,129757943210185),(1330,833258850064728116),(1331,1031430429889437869),(1332,127558718398628),(1333,125907571646628),(1334,2629941),(1335,1121522215793795256),(1336,12885745728),(1337,98966919217204),(1338,828761848849703060),(1339,136350314561656),(1340,16912449591),(1341,1121522214787023001),(1342,105565331071040),(1344,846777897163497635),(1345,3416421),(1346,3023205),(1347,869292046204256390),(1348,1139539363417817152),(1349,869295345141883030),(1350,828762948092846230),(1351,828762947555868816),(1352,105015240040582),(1353,828761848581169286),(1354,1153061708312879287),(1355,1148557009173881015),(1356,1139547609419489464),(1357,55617340003330373889319048),(1358,136904768561336),(1359,106389051208817216625811481),(1360,91820294979716),(1361,1148524020201087126),(1362,208915598712877),(1363,544983937785921568),(1364,11806208973589176516640),(1365,828761848581095558),(1366,4464440855001540362265),(1367,136904768299161),(1368,1139511872942612649),(1369,70126220757662197494259848),(1370,1148519072331456662),(1371,140754467790941),(1372,11275280424),(1374,846776247359135892),(1375,1139510223138218132),(1376,15033172023),(1377,16912924796),(1379,1139515171880018074),(1380,1148557009912398040),(1381,7010586999660439797894),(1382,136902688121001),(1383,8560118009301034098824),(1384,1148524020670529670),(1385,136902688047273),(1386,140754468479133),(1388,10920936398135492943908),(1389,1153060607593193629),(1390,1031445275444060308),(1391,1139547610023428253),(1392,6778429485),(1393,1148520721666203798),(1394,1153060607593242781),(1395,1157562001888608352),(1396,1121522213444722836),(1397,1148557009912299708),(1398,16980484269),(1399,29319919509897518627758105),(1401,1139538264442904745),(1402,139102986403949),(1403,13577375654783446949961),(1404,1139547609419489433),(1405,846779546565075101),(1406,756671264362012712),(1407,495451487905120301),(1408,9150611980239077974053),(1409,59380406329389),(1410,55529901039652),(1411,138550679953532),(1412,563009330606276628),(1413,127558718169252),(1414,1657384043010195473),(1415,1764762774112797123438590556241924),(1417,10469974044),(1418,1153061707843117231),(1419,1062976521021759651),(1420,11400551744051941285924),(1422,8523265057397478129798),(1423,127558718136453),(1424,127008962584740),(1425,1148557009039663285),(1426,4612172460517820334105),(1427,10920936392636995239944),(1428,855786744947376279),(1429,32644797613767974040444964),(1430,209461327675440),(1431,140754468380829),(1432,4612172442925231693872),(1433,66526359494676),(1434,1143983578275848215),(1435,562985691509088301),(1436,206716306792473),(1437,12101501009900731940872),(1438,206716306989129),(1439,230905831325788),(1440,1265547233580154912),(1441,1044961021121560709),(1442,4464508400198784040980),(1443,12483518615),(1444,125907840114851),(1445,855785096552456355),(1446,455615133428830169469295992983),(1447,1062976521021759652),(1448,66497856892333821625868436),(1449,454899300653506605),(1450,84628054328766330044620820),(1451,1153058409174204617),(1452,84628386370159656615223316),(1453,175926222856224),(1454,139104932864184),(1455,2924841),(1456,846777347407585433),(1457,217891955536857465156974854152),(1458,140754602025055),(1459,217899512208696292325005139988),(1460,1441187619047448601),(1461,17047142521),(1462,12986944727638820331552),(1463,1337604827618082848),(1464,19647332181198188591710216),(1466,125907840041101),(1467,1031430430157873321),(1468,2398292924906760044552),(1469,1139547610493231285),(1470,1139547610493231288),(1471,4464548963384440520733),(1472,1040435979876753577),(1473,911199133106640600612258218032),(1474,1153058407294894233),(1475,4464508408995950936100),(1476,1153058409308422345),(1477,103366442524829),(1478,103366442524825),(1480,140754199847065),(1481,140754200043673),(1482,4464548950738714468377),(1484,544983937785896992),(1485,25502392421),(1486,12986944727637813362713),(1487,195721459179588),(1488,869292046472691846),(1489,11543175212),(1490,828762948092846232),(1491,563009333223882800),(1492,68726725148720),(1493,828761848849703069),(1495,9187383881097264046233),(1497,544983937785864224),(1498,855785096552505513),(1499,68727597793368),(1500,68727597736024),(1501,27918278744),(1502,1013420430231576724),(1504,15033876576),(1505,70729171052472615723876506),(1506,26598766324441800062976008),(1507,1121500773102297238),(1508,10920927384338698674184),(1509,842272647731773588),(1511,208915598680093),(1512,74961665948353913049776276),(1513,9187325324954447413396),(1514,139650191573095),(1515,1143983580557942809),(1516,9187415407943923081369),(1517,84628054391824420939399176),(1519,1884287),(1520,8560230603689764896913),(1521,12215222316),(1522,131403183644834),(1523,1657384043010400304),(1525,1148522920622030982),(1526,126455380631596),(1527,869299743725060230),(1528,15436447788),(1529,68726859538512),(1530,1391638675888324644),(1531,5192928279889528504252182466789408),(1532,77380661164111403284799648),(1533,1153058409308151977),(1534,1491065),(1535,15436529766),(1536,202326179184688),(1537,1153061708111863998),(1538,127006881923183),(1540,1058450378654703789),(1541,1058450378587480221),(1542,104465954168967),(1543,12752183431),(1544,1058441031329284259),(1545,855787295844180131),(1546,6789181034780523896965),(1547,1026932878649893001),(1548,12215091228),(1549,11543765036),(1550,1148547663124029610),(1551,12949965645805820968966),(1553,495451488710467629),(1554,12215083159),(1556,1148547113166889158),(1557,1121502422705283220),(1558,1139547607875887252),(1559,10920927381589718278152),(1560,797232803100295327),(1562,1657384041869484077),(1563,3023145),(1564,163284725137456),(1565,1657384041869320233),(1566,1139547609687924917),(1567,1153058409375342761),(1568,140754602672223),(1569,140754601893951),(1570,12101501001654193168409),(1571,9298280537558256238664),(1573,1441187619047579689),(1574,202326044966960),(1575,12080046132),(1576,12987503176741796053024),(1578,846777897163530403),(1579,229251731529769),(1580,16912474236),(1581,1157564209166270528),(1584,1121527164602753190),(1585,32644244116880067526000648),(1586,1121523315909402808),(1587,12101960377063193518148),(1588,1052319159613538016908750168112),(1589,15680885524358209830960),(1590,208915598680155),(1591,1144042963783704774),(1592,12214853686),(1593,1121499673590669476),(1594,1121523865061089461),(1595,1121526065091354788),(1596,3023201),(1597,1121502422705283236),(1599,75264229359068208665256101),(1600,128656552149046),(1602,1008892082800304153),(1603,101167352037528),(1604,49187115374348159256544574749450379272),(1606,128656552132660),(1607,1139541013222031412),(1608,8782738975630664678577448524390408),(1609,56826376431345803499569292),(1611,292768064196575252),(1612,292763116058705940),(1613,128656552230976),(1614,1153058409375342775),(1616,89467521238415691397390344),(1617,633901771793477301443899949190),(1620,27404360062709763976092039114932252269254893764612),(1621,140754602025023),(1622,11806488200064876650521),(1623,21542379556),(1624,1139539913710731452),(1625,16644038776),(1626,8412490009117514285197),(1627,195720251220004),(1629,4612172460517820334109),(1630,15033229408),(1631,1121496924676415511),(1632,1135006622973657132),(1633,6936804533563640938629),(1635,1139536614571606189),(1636,128656552034344),(1637,1153058409173942441),(1638,1139539363417735222),(1639,84628312650750550461325332),(1640,1441187618846269481),(1641,1441187618846138393),(1642,1157564200911495232),(1644,1585320401054588960),(1645,27984830484),(1646,1139514621720625180),(1647,24696709168),(1648,869298635421351964),(1649,869298094457921684),(1650,1261056276323049479),(1651,11806488200064876781609),(1652,1153058409173934249),(1653,1035937872303824921),(1654,1441205211435089949),(1655,63140865323836744350787136037151031302),(1657,869298094457921700),(1658,1603340847750127651),(1659,105564659392553),(1660,100067638714420),(1661,9335119966570986971188),(1662,15436873824),(1663,175926223028265),(1664,1441221704109482025),(1665,1148524020201087142),(1666,10920927381589449711621),(1667,4464508418342068133913),(1669,544983937786036272),(1671,564532698138107373520033136656),(1672,425883413369146834369548369936),(1673,24696946767),(1674,125906229436460),(1676,8264992624863697272860),(1677,1441187617638129681),(1678,1148547113099706558),(1679,11031504262140027600902),(1680,1441221704109383721),(1681,9445881514501187559607),(1682,77078208348275562740187270),(1684,1333126515751460900),(1686,37782916796561983975792665),(1688,9187527986383426224180),(1689,22972247214591635689095172),(1690,846777347407683748),(1691,85837127659277656353087508),(1692,396360202817241096),(1693,1121496924677243028),(1694,8486317514509389709340),(1695,9445877019145481330814),(1696,9187509996730573054133),(1697,68724845813801),(1698,1076460377775333538),(1699,8560329690579020873890),(1700,869295895300251796),(1701,1603350193598996521),(1702,49186486619650446055040710537608765448),(1703,402940850465016744866971733904069310488584),(1704,4612140935320428683289),(1705,12886392896),(1707,563009333827641385),(1708,68726255165481),(1709,68726859595856),(1711,68726255099945),(1713,2892057),(1714,7969862735736215904406),(1715,4612172457769041264672),(1716,32644797613767974040477737),(1717,463926290647719977),(1719,15302312036),(1720,824258248752439446),(1721,169328347684889),(1722,84628054184646193965113349),(1723,1153058408301600949),(1725,1153058408301600951),(1726,128654404575399),(1727,1121522215793655977),(1728,1121499123700572329),(1729,21542969452),(1730,562985691710332960),(1731,3023169),(1732,176478864670768),(1733,32644576126743798457171993),(1734,4612046342135866564640),(1736,1441205211435089951),(1738,136904566972569),(1739,1121526064956678313),(1740,4464548955138103312413),(1741,15034212513),(1742,202864257794080),(1743,10920801290145732263961),(1744,1148557009912266936),(1745,1139547609755001016),(1746,76473745564588279843954836),(1747,217899511581506993818880385046),(1748,1711436585126076507),(1749,1148557009912447166),(1751,84628386433217747979804692),(1752,58336906516562834594365585),(1753,1044961021121700003),(1754,140754200363209),(1755,3121449),(1756,1785067463312683745274795909128200),(1757,1153058409308160169),(1758,176478999117872),(1759,140754200305848),(1760,32644797613767974376046633),(1761,32644797613773472068378665),(1762,4686036004053637849120),(1763,17047478433),(1764,140754200363233),(1766,15975209156996300570649),(1767,13171304057792448725017),(1768,140754200355017),(1769,869290396399935622),(1770,1441205211434975257),(1772,454892702442749972),(1773,55528894341140),(1774,1153061707373330590),(1776,1661854653530554376),(1777,3984951627467314274345),(1779,58337423101966889293914246),(1780,15906676909),(1781,140754603065568),(1782,1603340847750225961),(1783,84628386370166254490329113),(1784,129757943210201),(1786,544983937786036265),(1787,10604470301),(1789,99517413490845),(1791,1139540462862180509),(1794,1582216129874555527191914881269764),(1795,1153060608600219836),(1796,17047027752),(1797,860287595661549730),(1798,230901804302368),(1799,12986944728738331959328),(1800,563003284634599469),(1801,1040435979809480854),(1802,869295345544568996),(1803,140204444229785),(1804,572025879401390128),(1805,4612140932571649671200),(1806,169328347652115),(1807,2150185509078721673959301611405318),(1808,1121523864054440089),(1811,419240837358325359305714266051415610802180),(1812,127558718357541),(1814,37782916796577930048897104),(1815,9187451440589568508040),(1816,99135717634043377827258376),(1818,68726255386672),(1819,136902688022697),(1820,636371306413483665239481704617),(1821,25502392427),(1822,517249968874847473924858459855352206852102),(1824,7969822201690503454856),(1825,1523770),(1827,13134568224770857803817),(1828,1040435979809530009),(1830,7969822189595405746312),(1832,175926222757905),(1834,1067482317055287450),(1837,12986944728738600517705),(1838,1040432681274646678),(1839,544991086155046957),(1840,208915598762085),(1841,11363649242107258019859),(1842,75264192533137351372439604),(1843,614073272288841651765791359124),(1844,100067638566964),(1845,1031427681110368419),(1846,9408979014204630991021),(1847,106115154485405),(1848,84628386370159656816549908),(1849,1139547061073256568),(1850,1121523315305283753),(1851,108312969625734),(1852,76775977064535081243566214),(1853,1121523314097316009),(1854,1040457419346722981),(1855,4612122919274195189789),(1857,231454446231588),(1858,7969822190145161576581),(1859,4381495706021261492624337459609732),(1860,84628054328772927114387461),(1861,990902432094724249),(1862,84628386370172851560062996),(1863,6789217065776431997076),(1864,11806353092075116109849),(1865,1148557009912398008),(1866,68726725320740),(1867,8389435428),(1868,1035933478955040817),(1869,101167217713189),(1870,9482747944760381505580),(1871,105564659695665),(1872,5756068766866727477272),(1873,842274297536028820),(1874,68726859538480),(1875,1144013822497169534),(1876,138550679928935),(1877,6678482553740465471512),(1878,8560194582591138570249),(1879,25502392365),(1880,70124486732196270763475077),(1881,99136972080194934712959049),(1882,127558718095469),(1883,1148519072331587753),(1884,37782916796574630708518941),(1885,37782916796574630708224025),(1886,8560320693825260920996),(1887,4612172460518357049369),(1888,99516675170438),(1889,828762948092846143),(1890,12349530247),(1891,7563903741933061734533),(1892,684600475647549464),(1893,815240603197677592),(1895,1153060608666935469),(1896,8412530538214551486492),(1897,101167352037535),(1898,1031437027764445348),(1899,195724143730789),(1900,1031427131153162388),(1901,195719848173613),(1902,136904567234744),(1903,12080635956),(1904,15827743316089602908192),(1905,842274297670394025),(1906,1638599),(1907,11275329576),(1908,1040457421292904614),(1909,1139539363417718836),(1911,1040457421293019305),(1912,1117018613012013176),(1914,114912388489360),(1916,15301861476),(1917,139653681873022),(1918,229256563753005),(1919,12101501009900731940932),(1920,1153060608599883949),(1921,9335174018563144925248),(1922,900812295256481924),(1923,65288783480748355504734344),(1924,828761848581095557),(1925,828761848581136517),(1926,1950085029682266148),(1930,1139513522411446420),(1932,119988322805682997972582406),(1933,136904298733751),(1934,842274297536028825),(1935,105565330792512),(1938,1067482317055295675),(1939,819749151499649078),(1941,824258248618221716),(1942,1031427680908771461),(1943,7379517314305567694857),(1944,1031427680908894356),(1945,89464237222574612355031065),(1946,169882935926829),(1947,125906229502109),(1948,58337681405931214381228185),(1951,9482747950257939415094),(1953,8449455562556626411574),(1955,140754468577468),(1956,1148557009912176828),(1957,1153058409308135593),(1960,819750801170038951),(1961,138553901629564),(1965,126455917830196),(1968,99517413482653),(1969,202864257908784),(1970,828762947824410776),(1971,106115490029721),(1974,12215189544),(1975,1008898681950707761),(1976,6087718304690961907720),(1977,139654889177175),(1978,15033426016),(1979,1153058408301502617),(1980,123157516910679),(1982,17047486560),(1983,572025879065370665),(1984,732920956189510409038227439652),(1985,15436079206),(1986,32644576126734451198951449),(1987,11073986661),(1989,292768064196706340),(1990,6936804533563036999813),(1991,810740296265924657),(1993,100066833457192),(1994,126455112523816),(1996,1491071),(1997,2080950),(1998,105565330923584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2467962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fa08dc11b0691 0x230401b8861044e 0x89e08484cb1a86 0x47c04f824d0689) (w 0x228a0dbc1c9036e 0x46c0db82271dde 0x146c4a48ee50dae 0x23dc1f8876109fa)) (q (w 0x218441c89710cd2 0x263c362897b006e 0x1c1c05f823d0d7e 0x14c4f341b78212) (w 0x14e3bf80df025e 0x1abc74a42b587e2 0xdc4308d571146 0x25c433488f71306))) (q (q (w 0x263c0db841f0212 0x42405f823d0d7e 0x6ba0dbc1090db6 0x10c41cf82d512ca) (w 0xd6c45b82c11946 0xdc430883907e2 0x42405f823d036e 0xad20d7c109018a)) (q (w 0x6dc58a81d106b6 0x20e401b8861047a 0x193a15ac109017e 0x25ec265859b150a) (w 0xad428d85171292 0x2304174860b0406 0x2a5465184310c62 0x6bc4c183f106b6)))) (q (q (q (w 0x8f40db8b1503a2 0x2fc41c803710c2 0x6be08480c50212 0x218211ec1091965) (w 0x23dc1f8803700a6 0x8f44c889710cd2 0x14e38380bf0212 0x89a15ac2491bcd)) (q (w 0x2524772897b0dae 0x263c28d811b0a2e 0x10c415a88a3035e 0x6dc11e899107e2) (w 0x25c433488f70e0e 0x2fc41c803710c2 0x14e02984fd0212 0x14c20f8d571305))) (q (q (w 0xfc421882b51146 0x2fc4b8866911ee 0x6dc01b88611072 0x8f44c881af131e) (w 0x742029c7070212 0x8f44c88053162a 0x4244308839017e 0x42436d81b7006e)) (q (w 0x196c32b897480a7 0x2162084c053017f 0x46e029865b006e 0x79c0b586fd10f5) (w 0x14c32d8b21088a 0x22e41df85ba835f 0x21ec0fa87090aa2 0x19bc5bf85b50fc6))))) (q (q (q (q (w 0x6bc4cc8ee51282 0x14c180865b12d6 0x33fc65589da835f 0x1f9c3f1876f0e12) (w 0x13e44cc89410cde 0xc040d789730daa 0x4244b5811b0cda 0x196c48e80530cb6)) (q (w 0xc0437e41af80a6 0x2c1421c816b10f6 0x5ae0fe80530cb6 0x21ec2978e8b1331) (w 0x1f745e7868b0cde 0x26bc4d384390fe6 0x5ac4b9831d160a 0x7f4029865b12d6))) (q (q (w 0x46c029865b12da 0x14c32d891d035e 0x42435e832082d7 0x10244b641af82d6) (w 0x196c4d985f9035e 0x5ac08486bd00a6 0x16bc22887c0835f 0x6de0b8861b0496)) (q (w 0x6dc3928ed50925 0x79c0fa88b9036f 0x13e477289410096 0x209c5fe856b0212) (w 0x14c32d892f129e 0x25cc029865b0d3a 0x5ac0d780530cb6 0x12e029865b123a)))) (q (q (q (w 0x21ec0b5c5511bfd 0x7d45bf88b90e5e 0x3b944a085b50602 0xdc42c85950a36) (w 0x14c32d891d12d6 0x13f41c1804b09fa 0x6be029865b0096 0x33fc34585591329)) (q (w 0x275c38485fd0c1a 0x2ea40cd81ad0ede 0x2ecc3f387dd0fc6 0x250459e84cb0602) (w 0x216402584fd0a36 0x24bc4a78827006e 0x24740d7897312d6 0x216428b80530cb6))) (q (q (w 0x12c029865b006e 0xc5404885668097 0xb040e883b50862 0xfc41ad86b5181a) (w 0x196c01b8bfd10b2 0x1afc58a805304a6 0x5a20d7c1090096 0x79c0db422780fe)) (q (w 0x350c3ad88b9063a 0x250433784cb0fce 0x25ac27c89991dca 0x25cc0848d5912da) (w 0x2ff4029865b035e 0x159418141af80a6 0xfc428b8b150d6a 0x22dc24981cd0d8a)))))) (q (q (q (q (q (w 0x196c0d786c510b2 0x12c084803700a6 0x12c5fe80528097 0x10f406182c28097) (w 0xe242088413063a 0x1d7c3b7875b1506 0x2ccc3ed87e70fba 0x392444d41af8cde)) (q (w 0x6de029865b0096 0x17445798e7d062d 0x3e2a11ec24906be 0x2acc13c81e705d2) (w 0x9241af80610bae 0x26640d789408583 0x241c11e896d0582 0x6dc1e683fb0802))) (q (q (w 0x253c497896b1136 0x14c32d891d104e 0x6be08d804b0212 0x74421882b51135) (w 0xfc41ad8b15181a 0x196c08d81af0d7e 0x2ff4084804b00a6 0x6dc42c411b80a6)) (q (w 0x6be01b80530cb6 0x26647728ee90ee9 0x24740d783cd0582 0x46c4b9803710b2) (w 0x196c025889b0492 0xd7c1248d0300a6 0x196c01b88591136 0x2ff4025810900a6)))) (q (q (q (w 0x2ae4029411b80a6 0x18c43be404b8096 0x5c44d9805f0926 0xb047728ee912da) (w 0xdc42c81af079a 0x196c0258249123a 0x42408d86bd00a6 0x76c0a180d4836f)) (q (w 0xc7c18e843d0186 0x1edc1c483870826 0x1fcc3af876f0eb6 0x25cc5cd87ed0ff2) (w 0x2504774896d036e 0xfec72182c11dca 0x12c12481af079a 0x24bc413803710b2))) (q (q (w 0x424029865b123a 0x1b1436c82ac8187 0xdc42c80c307e2 0x46c08480530cb6) (w 0x1b6c0298bfd0096 0x238201bc0530cda 0x14e01b804b9dbe 0x221c061c66110f5)) (q (w 0x4262a78c8c81ab 0x46e106821d14ed 0x50e10882230f35 0x48e09181bd151d) (w 0x6be12683f7069d 0x6de0d78afb013d 0x34020edcee10ed9 0x244033423d995e))))) (q (q (q (q (w 0xcd420382c1803e 0x29da161c0d91e3a 0x29da16ac2150452 0x7c033430381ba) (w 0x2440c08125062b 0xe0e4e2866e862f 0xa1a091c11f0245 0xc5c19a42879a3e)) (q (w 0x10f61798418873f 0x94227ac2230fad 0x13e61a7838f05ba 0x1566649818702bd) (w 0x78e1a781e3071d 0x13e22dac039137d 0x29439541e383c6 0x13e60d8815e814b))) (q (q (w 0x220a2ddc51d12e1 0x6c40bc460d8a3a 0x6c61af834882f3 0xcd234ec0dd0669) (w 0x8743e046af818e 0x87453046d7841a 0x8743eb46fd841a 0x91c1384707841a)) (q (w 0x6040fd84068e5f 0xc1c187809e83f7 0x2d6a3b0c20b04e2 0x2d45474763834a) (w 0xcc23bac12b0252 0x183c348477d874a 0x13e609d84f88eff 0x223d2c3a11185)))) (q (q (q (w 0x173c10347c9842a 0x1f6e22887c8840f 0x3aba3f6cefd0ecd 0x20be3ee87ef93ae) (w 0x22a2419c2290fad 0x7f411e48798752 0x189430e8c9a916f 0x240668a8c7291a7)) (q (w 0x24c097847500cd 0x3b4c1a3840703f6 0x13cc016800903be 0x3846d28f15066a) (w 0xa2c1b18ec518ea 0x9b4224847e83f7 0x37c53b426d8bba 0x20e41368982880f))) (q (q (w 0x11142ee847e84db 0x18dc611444980c2 0x174473e8ab2920f 0xec4cf49358492) (w 0x256e070812b066a 0x119c382c7050fc5 0xe4070811888cf 0xd7c01cc95b00ae)) (q (w 0x256e10183248233 0x238e1ed83d511c5 0x257611482150f29 0x35122d2c5a50d31) (w 0x25862e385c103be 0x2e2a013c02708a5 0xd419e496f877a 0x2774345433d8066))))))) (q (q (q (q (q (q (w 0x26f611183369333 0x2124dfc22314ed 0xdbc75149c58122 0xefc45449e781b2) (w 0x174c71049eb877a 0x3641b783329407 0x285606e8cc29413 0x266209ec1870279)) (q (w 0x26fa0c3c1a50a76 0x298a4cccdfb1ec2 0x2bb40b549bf8bb2 0xe3c09e839482d7) (w 0x11341488492827b 0x53c1d38009071e 0x1fbe3f78766872b 0x2472519c28d0279))) (q (q (w 0x13fc72d4a3d8cb6 0x2a0c2d04a7f8ab6 0x2aee307886e950b 0x1aa2122c2450b8d) (w 0xcba562c4bb0972 0xc0c1994ad78dae 0x18642d54af19502 0x182c2658c34960b)) (q (w 0x2c562978a7e9623 0x33638180cd0639 0xe258dc3830825 0x17442d6403986d6) (w 0x2d6e79a89e89667 0x3325b9c5b308bd 0x17541224b8f832a 0x2e5e06e879a848b)))) (q (q (q (w 0x16825d6ca051641 0x3647474bb183ce 0x189434f41438286 0x2f362ef84c0977f) (w 0x2c125eece1d1e31 0x187c34f4b058bb6 0x301e1ab833297d3 0x3aaa606c36d0665)) (q (w 0xd4c5584c21841a 0x308e0068e049563 0x1e52613c3530665 0x219c444814f01c6) (w 0x3b1401489a09867 0x2686603835718e6 0xe3a2a9c55317d1 0x268600983a51342))) (q (q (w 0xf341ed83d511e2 0x1b7e36f811497d3 0x273250fc3a1143d 0xee419883330052) (w 0x30d61ed88f8939b 0x312647c83531149 0x1e52629c2150b55 0x317644482230422)) (q (w 0x85c106821d1019 0x1e9262ecc5d18bf 0x33d414447a5874a 0xc468f4c7d8c06) (w 0x33d412c82a10512 0x38ba641c1f90c06 0x322e11685e5005a 0x228a4aec21f12b9))))) (q (q (q (q (w 0x182c1844c958236 0x38469d430983f2 0x92c1618346993f 0x7c03380090126) (w 0x3b1429181c1025e 0x7e42cf42c3993e 0x29da2cfcaa50c2a 0x251a64fc2230422)) (q (w 0x19fa651c9891a82 0xbec3a94ca58bca 0x32ae02d812e994f 0x27dc116801f025d) (w 0x301a65cc24d0496 0x22f41d1814f1da2 0xe8c4804cc390fe 0x24066618a1f10d2))) (q (q (w 0x1e0a537c51f14dd 0x260445f8347079a 0x34f410a821103be 0xcc2661cc73180e) (w 0x32840864cc598ba 0x11c3b489a90e72 0x9720d3c1a71a36 0x279c43f4ca1809a)) (q (w 0x8443d149e791b2 0x21fc1dc8c730446 0x30cc5e54cd7917a 0x1ce46444c339112) (w 0x2440804c899352 0x34061118bca99e3 0x19f2619cc5d1865 0x17cc6404d0386c6)))) (q (q (q (w 0x238c1c786991e8e 0xea44594c81879a 0x197c69886789a13 0x345e33388da9a1b) (w 0x123268fc65f1301 0x18646644d2786ae 0xc141788b8e9a57 0x1dbc3ad84110826)) (q (w 0x34be28f8bcc971f 0x34f61bb836d1091 0x35060b4808114ed 0x3aba052c0310149) (w 0x2526a2c2fb165a 0x68420c4d558c6e 0x201c180825c8343 0x21e201ac031006a))) (q (q (w 0xb747a84879874a 0x9e255802685bb 0x39b21f3c3b107cd 0x7246d844ab876a) (w 0x35761d78b8a9aaf 0x1d826b0c36b1e15 0xdac5784761800e 0x2861d580a095e3)) (q (w 0x308a18bc18b062d 0x174471c4c238146 0x2fa65f4897e9adb 0x9aa0c5c18b073d) (w 0x322c2f1426b86c2 0x11961098464873f 0x3a0a611c0311845 0x14345774c8b8c0e)))))) (q (q (q (q (q (w 0xc2617b830895df 0x35e61d583a910d1 0x2372579c5d115e5 0x23726c7c8830516) (w 0x2bc6451886115e2 0x3c9a24dc49b1a81 0x1df478a838f0052 0xf341ed88e3074a)) (q (w 0xf341ea89a08efb 0x26861a98e5c91c7 0x1f1a6a0c3531701 0x8a419a47358e6a) (w 0x3b144e847c781ba 0x364e31485f693a3 0x1efc0f084930422 0x38bc27980590a82))) (q (q (w 0x1fcc3db85a10872 0x2ea43448631098a 0x329418086071d4a 0x79c291868504a6) (w 0x22e2652c0e1066a 0x1fcc3db8661125a 0x2e415e852f0d16 0x27c2b489f7025e)) (q (w 0xf1c1a38ed307ee 0x319416189cf1972 0x94c350840b194a 0xcd41998ec50d0a) (w 0xaf677c852301c2 0x27444c18d5f1181 0xaf6069865f057a 0xcd2161cec50901)))) (q (q (q (w 0xb0c07083f785aa 0x19f215ec0d3057a 0x1b4c330826f0b76 0x1a14350840b057a) (w 0x145469342bd81a6 0xaf615e8c588587 0xaf4248851d03f5 0x34c12986a10816)) (q (w 0x25215ec6a104de 0x3b944448cb9180a 0x197c45085d3139e 0xcd424081190da6) (w 0x3844ea851d145e 0xaf4350840b0d0a 0x7ea04acec501a6 0x147408c88a50586))) (q (q (w 0xaf4350840b012a 0x256350826f01a6 0x30d20fdc2f30f05 0x118c32a42bd8efa) (w 0x1ce438485a104be 0x1d9c3b4876b1506 0x312c248c60b03f2 0x25604a8f988efb)) (q (w 0x16c61ab836f0b61 0xb623c1c4e90b59 0x2542d8886106aa 0xb660bf80fe812b) (w 0x26fa2d8c9591cf1 0x6a434b49598bf2 0x32c42a984928353 0x274601b8848939f))))) (q (q (q (q (w 0x27ca4fbc6a100a5 0x9c0b04c0581be 0xbcc17f8286986b 0x25604a89f6850f) (w 0x13ca157c3dd055d 0xdc46e42ff81be 0xbfe22882fe994b 0x29da65cc0df0ae5)) (q (w 0x360c5074dad85fe 0x1ee630a87b89b07 0x25aa696c6151a59 0x360a6d8c50d0a0e) (w 0x375e04a8dcb8c0e 0x243c45c83d503f5 0xd5c5c583a30772 0x367a6efc8d510f6))) (q (q (w 0x377a6f2c60708ba 0x22aa6ebcdd70cc2 0x21b40f381f91bf6 0x372c4868de5118e) (w 0x3796330892e9bbf 0x375e04a8dd71bbd 0x375c6efc6611281 0x3e0c3858ee69baf)) (q (w 0x2e2a6ebcdd70cbe 0x198c4634de78746 0x375e6eb8f989be7 0x11a62bc87ab08d1) (w 0x2de26ebcdd71df1 0x2d0408a4df985e6 0x375e6eb8c589683 0x375a6fec55b15dd)))) (q (q (q (w 0x34464b4dd7806e 0xd845c04c97833a 0x380633188e89bff 0xf341ea8395121d) (w 0x380e0728168872b 0x24025eecbdd0639 0x3554444490186ae 0xe8c4404e059142)) (q (w 0x283c4808d551986 0xc0412e87390ed2 0x22ca480c59506ae 0x24040268ca31aaa) (w 0x24061ab8a1f012a 0x1da40268ceb1911 0xc0432f8411128e 0xd1c1e68ca386ae))) (q (q (w 0x287c70289010462 0x25428a83571032 0x3d6c7728e789203 0x375c35089011022) (w 0x330e1d18f429203 0x97432a84cd055d 0x1dac0f487390e12 0x6745078b790ed2)) (q (w 0x204c0268cc310da 0xc041ed88e911d6 0x330e2d9860f1a8a 0x1e0e11287831db1) (w 0x1e0c66186631155 0xbec55d4cc38b9a 0x1e0c6618889111a 0x345a3c1c7eb0b9a)))))))) (q (q (q (q (q (q (q (w 0x1e0c46383791032 0x240428a81030816 0x328a3c1cdd7012a 0x2064487809507aa) (w 0x20647ca8dd706ae 0x2e0a480cdd706ae 0x2aee12e81e70462 0x173439c87091f02)) (q (w 0x104446d87690ed6 0x222c7c7804d0cbe 0x2540818901119e 0x243c1ea85151bae) (w 0x2aec6cf49018f06 0x380418085cd009a 0x1da43b587390e12 0xf543f583010822))) (q (q (w 0x1e0c48789011f26 0x35fa3c1cdd7012a 0x231a480c51506da 0x13044808abb989e) (w 0x14546eb87830bb6 0x16c62e685b08f07 0x21d23c1c0370f05 0x1344eb8943179e)) (q (w 0x321420c8bc50ece 0xd5c6f3490185e6 0x240607689009707 0xd5c50f8bc71172) (w 0x504330889b11aa 0x2f1c48088689947 0x21ac4338357143e 0x2e0c76f490189fa)))) (q (q (q (w 0x13f41e68ca31202 0x275c5e78f7c9203 0x1a840ce84130ece 0x30c5c18052943f) (w 0xdc3508901143e 0x23c433389789203 0x24064808f989947 0x9fc1428281050d)) (q (w 0x1341c388b91a9e 0x25041ab855f139a 0x3b7c35480c319ca 0x26a439c8661158a) (w 0x1d943b4875f0ff6 0xf547ba81ab13c2 0x18c401e8a1f006e 0x2f7c2e685c10b8e))) (q (q (w 0x3e6c77383d51dca 0x1a8427e8901121e 0xa063c18dd7012a 0x250c6d885031281) (w 0x1a945ef42879b62 0x375c14086a10816 0x3a43eb42818f06 0x87c2778d3a870f)) (q (w 0x22277c5db0982 0x40c5d28ec5163e 0xa047cc85db06c2 0x283a140cdd7012a) (w 0xa0462c455f8ed2 0x1a966db8c2e8503 0x32ca354c1f91bf1 0x2e9453b42818502))))) (q (q (q (q (w 0x1e0e10b833501d2 0x29da480c1c5151d 0x76c6ea49cd81d2 0x2fa40d5855b0602) (w 0x23bc64085070d8e 0x238c1d2888d11d2 0xd3a0edc3db0d42 0xe3c0c28f251afa)) (q (w 0x15441d58ac70d3e 0x76e0ed89f6943f 0x332050c0a1143d 0x1ec43b7875b02aa) (w 0x238c6384a1f9c1e 0x238c15e4ac787b6 0x25b215ec68506da 0x1244998957161e))) (q (q (w 0x45c088820303de 0x1da44d480d1144e 0x238e17d8419001e 0x6141c883a91835) (w 0x287a5f4c3610692 0x204c47788f10ab6 0x2fa447988eb11ce 0x3214143810311c6)) (q (w 0xf7c3638a1f8186 0x76c15e8edf07ba 0x238a640c3cd07b6 0x21b44558507033a) (w 0x1a6c1b083a911de 0x287c28a8543091a 0x3b7c1ee83df1902 0xf341ed81db057a)))) (q (q (q (w 0x1d6c0aa81a2891b 0x383c00587b10ede 0x5440d5855b0f86 0x239c40988ef11e2) (w 0x28414388f311d6 0x40c24683ab15be 0x3b7c1ee83df0d0a 0xf341ed81db057a)) (q (w 0x241c684839082a3 0x1c2c1a48947030a 0x5444a288e906c2 0xf6c1e681031dbe) (w 0x289a0a8c1db057a 0xc820d1c2fb0406 0x34435341db8d8e 0x442190ccfd0186))) (q (q (w 0x7ac3b48b0f1352 0x289c507800f034e 0x24ac4a0887501a2 0xf341808321127a) (w 0x3824642828707ba 0x3b9435085b10d42 0x3b7c08180a103b6 0x69e1e68151158e)) (q (w 0x1454525865f11e9 0x69c1ed81510d8e 0x25414083d5121e 0x7ac6fe88f083d7) (w 0x69c44688e911de 0xa041ea890f07b6 0x41c58241a7812a 0xe5c38b8299134e)))))) (q (q (q (q (q (w 0x61414f80d10222 0x2fa427e80c301da 0x13041a481db190a 0xd840508b4b1dc6) (w 0x31c476f85db0206 0x243c0a881a7057a 0x2541e683d507b6 0x2dbc61740a18502)) (q (w 0xb0c7cc410785e6 0x21b4333888082a3 0x21ec0a3857a834f 0x3e426680ab12d6) (w 0x5c6f28c7101ea 0x2b1408b8d4f04ba 0x1fec4d487390f5a 0x2d043b287690eda))) (q (q (w 0x32141808b71082e 0xef419b4017809a 0x6ac5e040ab81ce 0x2ac0f3830116e2) (w 0x5c1de80e7180e 0x3b9c0a88287009a 0x22dc46a40179bbe 0x5c02940ab92da)) (q (w 0x198405540178d42 0xa0400b80948157 0x32c424940178142 0x76e1b68b5c82a3) (w 0x25e20f5c4cb1461 0x182c17d865f1b16 0x2ac473d8ef91836 0x39c60642bd9dca)))) (q (q (q (w 0x76c15e8f988643 0x5c05080951bbe 0x13bc7cc40a18502 0x19e200bc0170142) (w 0x5c4fb40a18baa 0x76e01b88d4802f 0x233a140c03711ad 0x5c13742bd806e)) (q (w 0x46c4f740178d42 0x41e02681068237 0x9be1d183a110d1 0x9bc43583a71151) (w 0x10e415f898a87bb 0x168402084c50c6e 0x7e43548655194e 0x3abc4c288a50c16))) (q (q (w 0x1c243b389d71506 0x5c17d84190ed6 0x2c1c5528d1e857f 0xafc1b68d2f18ca) (w 0xbec20c876713ae 0x34bc45542bf802e 0x181c6e58dc51112 0x67415f87a5117a)) (q (w 0xafe1d08095002e 0x21b444085d318e9 0x185417d886f0726 0xafc137887f110a) (w 0x9be00b851f0746 0x229430581f90b41 0x2a0c4eb8eaf130a 0x268c17d84110ece))))) (q (q (q (q (w 0xf1c0738bbd0872 0x5c28f840b053e 0xafe137890f07aa 0x26042e98c751add) (w 0x1d9c4eb865f1736 0x105e00b8095195a 0x123643383b91111 0x2e6c45e83b910fd)) (q (w 0xc04208876713ae 0x105e1ea8417091a 0x275c32f8b9b1301 0x268c20b44c18ece) (w 0x2b0a20bc0170a3e 0x197c4c585d318ea 0x243c00b851f082e 0x29a2137c2bf04de))) (q (q (w 0xc9c53742bf8bb2 0x9be00b826f057e 0xe541578c831151 0x21ac67a83d507be) (w 0x346c69083930822 0x222c7c78a0f121a 0x203c4688811012a 0x1cfc3a6876f0c0e)) (q (w 0x2e6c3f987b70ff2 0x34bc6f942af91b2 0x237c00b851f055e 0xe5c2728f5a855f) (w 0x29cc53481e103be 0x2ef44df80e502a6 0x16a2072c4450bb2 0x3d6c2228b210562)))) (q (q (q (w 0x54e00b840b0796 0x26fc1e182b114d1 0x1764205815301ca 0x39600b826f055e) (w 0x1faa0a9c20f0f09 0x1b1c6e8851f1a4e 0x3432137c01701ca 0x9bc28f801708c2)) (q (w 0xdc00b80e50d8e 0x3e3c370886a81cb 0x22f2137c8d711be 0x29343f542af9736) (w 0x1a8420586d304de 0x3e3c0fc83fe84df 0xf7446f88d91116 0x1a8413781410746))) (q (q (w 0x104c2608f5284df 0x1b4c1e28c85149a 0xac61ea86a10816 0x13044bc8e991ba9) (w 0x29341dc8f530cbe 0x9bc48782b11a1a 0x2546e8851908c2 0x39420586d3002e)) (q (w 0x3b7a137c0370d42 0x1b4c28c868106da 0x177c35080e50816 0x9be01b801704de) (w 0x9bc158c5d91b69 0x1a84072840b0da6 0x32bc21e426f802e 0x31d42e98bde8727))))))) (q (q (q (q (q (q (w 0x21f21cac0170a32 0x8f4513890f0756 0x25dc46b81fd1ede 0x9bc0728095113a) (w 0x8f61ca8ede81cb 0x35e2055c0ab121d 0x11641808a270726 0x25405581ab0752)) (q (w 0xe54072823d1dce 0x26fa055cf9904de 0x2ac2ec86790d26 0x26e413780170a32) (w 0x2ae3508f9b002e 0x26417180ff178d 0x2eb2072c357190e 0x2bec07f423d807e))) (q (q (w 0xdc44541e383c6 0x18c00f8a6884df 0x111423f84790172 0x321c0728c7e80c7) (w 0x2e61ab8c7318ea 0x18e28c85d900c5 0x40c35080b91f35 0x5c28c80ab012a)) (q (w 0x26e400b40ab93ee 0x1a6a00bcf990156 0x90c53b40ab8c8e 0x3965968b9a8173) (w 0xdfa1c9c0171965 0x3e44b84395842e 0xf16541892c8787 0x45c2bc845f1d59)))) (q (q (q (w 0x79c4d487ad1642 0xbbc51387690eda 0x3440d5844505f6 0xf5632b83928797) (w 0x35f21efc0030f9d 0x2f9435943ff8bea 0xa8400a8072882f 0x209c51f40158546)) (q (w 0x38c79642a3925e 0x38e07189bc88ff 0x269404f8549044d 0x89e14982950926) (w 0x1eea149c8411181 0x13066a581f91e1a 0x95a151c94f0545 0x17c424944e583f2))) (q (q (w 0x16c63598f470d32 0x158a340c3cf11f1 0x1f3465346a7983e 0xcdc1ca83328f4b) (w 0x24241e788f0872b 0x383c02486a68f9f 0x129c30f85a88d4f 0x25dc674889c8fd7)) (q (w 0x1a5a3fdc20303ea 0x204e2a3880f8c4a 0x210676283531011 0x1a22437c2171a69) (w 0xfec1a348b793ba 0x7ae2ab81ea91c7 0x23d6328863117ed 0xeae1d583fb0b61))))) (q (q (q (q (w 0x27c5f586410d65 0x2a4405a82788b63 0x16fc2de847c920f 0x104a484c34f0d72) (w 0x23e44b98daf0eaa 0x2bc0b1490d833a 0x1aac6c949b982ce 0x27766f485ae937b)) (q (w 0x27de1fd8a470d69 0xa7614e807d013d 0x46e451811b1949 0x296a190c3a30641) (w 0x287e3608dc90baa 0x183c3cbc2fb0f2d 0x287e50f897d1176 0x2574541859b113d))) (q (q (w 0x10644f7876703ce 0x1b046df82fb06f2 0x229444e88890c1e 0x102c081811b143e) (w 0x28c63608dbe8237 0x23c4537cb371175 0x243c1b68a3112fa 0x29ce08d80c51eda)) (q (w 0x22e4548cb5312d9 0x2a961e7866911aa 0x22ac4638b5b11e5 0x37242ed8aa511f2) (w 0x28c2140c2810d82 0x29cc140889d06f2 0x40c08d890f018a 0x2b844c2411b8816)))) (q (q (q (w 0xa02539c8df0503 0x389a140cdc90bb6 0x25b2552c31d0402 0x2602562c8d515fe) (w 0x2b1433288db1606 0x372405085db0c1e 0x103435986310a2a 0x2352206c6c1079a)) (q (w 0x37242ed86691522 0x2a92206c6c1081a 0x166a548c31d03de 0x10345604aa58406) (w 0xdc454440d8642 0x1036190840d1583 0xbec2c984c51751 0x23c42a285150c1e))) (q (q (w 0x1034562cf3f1156 0x237a206c1910d42 0x230c4be8ae70502 0xa063508321081a) (w 0x37241b685db14e5 0x2e8c3608b371462 0xc84537897c8643 0xc8456288f88643)) (q (w 0x6443508281121e 0x46e08d80c51eda 0xbe471e89df1521 0x127a140c3d907ae) (w 0x7bc10080cb0dba 0x275c18e831f0c0a 0x8066ea8767134e 0x78409d8be512d1)))))) (q (q (q (q (q (w 0xe8c1c7839113e2 0x4ee1e683cf121e 0xbe644d80e715d1 0x15ac09d81ab1b09) (w 0xbe445e432194f2 0x1d9c4eb8b9b0cd2 0x4ec19088c30826 0x80209dc1ab0ad6)) (q (w 0x1fb417742818502 0x2354413828085f3 0xa06334894f125e 0x253c49782fb0401) (w 0x1d7419e8c4f0cd2 0xa040d584130eca 0xa0601b88de8403 0x46c062813b0402))) (q (q (w 0x37540aa8e3c8403 0x31409d8ac08643 0x2c9209dc2010236 0x22ac100c60f05f6) (w 0x46e08d813b11f2 0x4ee35d8b2f189d 0x4ea19ecae112d9 0x4ee08d80c5006e)) (q (w 0x1dac265870911e9 0x23c46ea88e90356 0x372417d84fd0a32 0x1a5c2fc85db1592) (w 0x26ec76d440d8d76 0x23ca3aec31d0eae 0x208c463840d15c2 0x1a140a0813b111a)))) (q (q (q (w 0x46c06286bb165e 0xd4c549411b97c6 0x46c4518ca51072 0x2c3c31c89888277) (w 0x132c0248eef0ca2 0x24dc4af89491dca 0x18e6535804992e2 0x14a4371879d0a7d)) (q (w 0x6ac2868e0f16da 0xbec6c482ee8a7f 0x24aa328c8cf0996 0x1b8e21b84351dfe) (w 0x8043cecbe71295 0xbec177876b0e12 0x2c7c5d287d70fdb 0x28c456981030bb6))) (q (q (w 0x20b4549482386c2 0x235a416c3611462 0x28c44bb882d1606 0x46c09d882306c2) (w 0xbbc6c38b109047 0x23d646788d9105b 0xd8456987ed1045 0x14fa411c11b0276)) (q (w 0x24e44a5876d0f5a 0xbbc2ff861112c6 0x2c7c0a087d70c1e 0x176c23786c115a6) (w 0x11be2fc836119d2 0x11bc307860b1309 0x11be09d811b1046 0x1b0428a8a4d04dd))))) (q (q (q (q (w 0x14fc100889c8a7f 0x4ec08d846f114a 0x2c7c5d2880c88df 0x2fb229fc3610bb6) (w 0xf3445b46119702 0x22ec0d588b90c22 0x4ec44483611462 0x181c23788c30236)) (q (w 0x230c444853f117a 0x4ec08d810308de 0x25dc57088d688df 0x132c76d89448a7f) (w 0x1dac54187090caa 0x14fc17786510ece 0x28c434b85f905f6 0x3a4c2ef86bb0aa2))) (q (q (w 0x1ac41e681ea8a7f 0x14fc56041eb9b56 0x14fe35d836119d2 0x1aec34b89651a55) (w 0x227c22c875c8c23 0x222444585510c22 0x11bc35d8b2f0a7e 0x1e5a08dc11b0276)) (q (w 0x263c30788c1033a 0x4ee08d88c11106 0x176c4358ae110fd 0x28c43608dc906da) (w 0x287a22cc86910fa 0x21a222cc459033a 0x33b2237c8850402 0x1e9c3b789d70642)))) (q (q (q (w 0x22cc2868b6d0f62 0x202c0d5836d15a6 0x14ec17c88b51162 0x1d9c3f983208a7f) (w 0x325c18f8cdb135e 0x202c29f88a901a2 0x14ec17c88b51162 0xc8629d82f91156)) (q (w 0x87c4b986af1b5d 0x2b4c4a58b11130a 0x1da44d488f906da 0x14fe177876b0e12) (w 0x237c0688daf12e5 0xbbc3b489a90a7e 0x11bc19088c311f2 0xc8608d813b08b2))) (q (q (w 0x8ec141863505a5 0x1e843cf86dd0ef6 0x114078856307ae 0x45c0888ccf0d4e) (w 0x14cc2868e0f05f6 0x6742868b6d133a 0x36bc3b687ad0ed6 0x11617787691352)) (q (w 0x3062078c03710d5 0x3d2c52d423b8236 0x176c6e442838d76 0x25b2169c96b067a) (w 0x1140d189410562 0x253c49780d105a6 0x1a8433488d5104e 0x1032022cbe30d76))))))))) (q (q (q (q (q (q (q (q (w 0x79c4798b05199a 0x231c17d8a270346 0x8ec14180451156 0x2fda022c321018a) (w 0x8ee265850d1802 0x2aaa022c0451ed9 0xd4c31782839d82 0xfe2169c8390206)) (q (w 0x1d2c150827d13ee 0xbec10183250eae 0x17e41e08e731306 0x102c2a189b30d36) (w 0xf2a190c8dd1182 0x1244db85dd1882 0x26d42f585ff0272 0x45c4cd899d01e6))) (q (q (w 0x26a438487ad0222 0x1dac3b681ef1306 0x289c0d1800f0ed2 0x25ec28182fb05de) (w 0xb4c46e80d10642 0x230449b895f106e 0x1264b88883033a 0x3cc4da85ff0c71)) (q (w 0x45c4c181e703de 0x68c0078a270222 0x267416988dd01a2 0x26a438487ad1336) (w 0xbbc3b4876b0eda 0x1af44bd850305f6 0x6744b8813b0092 0x24dc45188c11106)))) (q (q (q (w 0x11408d883712be 0x12629d82f8801f 0x1e7209dc46f10f9 0x1c2402489850c16) (w 0x7be17d82ef0ed6 0x3afa169c1a311ad 0x22ec45983218c0e 0xa0a19ec8c3117a)) (q (w 0x21d2141c3611082 0xf2e43f887d105a 0x235c06887fb1bb1 0x8ec4a243d792ee) (w 0x23d43b581a30e12 0xbec1e583d705de 0x2e941418bf1190a 0x1c2c6748a3115a6))) (q (q (w 0x11408d810306c2 0x35cc44541a3801e 0x1d9c28a89a7149a 0xbec0248419113a) (w 0x219c0ce800f008a 0xa0e0d188890236 0xf2e1ab866b190d 0x321c0ef84e31a75)) (q (w 0x16f40f543d786ae 0x22541eb83cb190e 0x293444e84fd0a32 0x40c1ab82c31396) (w 0x68c14188a504de 0xf8a0d1c00f008a 0x33f20f5c1ef05a6 0xcf436086bb03de))))) (q (q (q (q (w 0x1b0435d84ef0276 0x46c0d18ad30e16 0x7be007804506c2 0x1102141ceaf15cd) (w 0x3a243c78eff0eee 0x237c2ff899b08ae 0x26744b9898b1296 0x1243f686e319b2)) (q (w 0x26a439487ad0506 0x1d9c3b4876d13ae 0xa0e14382fb0832 0xb0e5b68cdb0f4d) (w 0x22cc454853b01a2 0xa0a169c8c31176 0x4ec16981eb0b2a 0x1c2c569828703de))) (q (q (w 0x1aec02286a106c2 0x3c0d186c1190a 0x12444e40458236 0x1144338889114a) (w 0x3c0d186bb0d82 0xf3c0c3400f8236 0x46e39285ae808b 0xe845e58c131d81)) (q (w 0x4ee1e683cf121e 0x61e08183530f05 0x32920d1c50312f5 0x3c45180c5030e) (w 0x7ae5088696830f 0x275c3b4868d0831 0x44438b89a90e46 0xf341e98bc701da)))) (q (q (q (w 0xe9c4aa41ef833a 0x34ea141c3fb15c6 0xc8446742d3842e 0x360455d433d91b2) (w 0x2aea1f1c187001e 0x2eaa206ca3106da 0xc84479444186da 0x296a22cc86d11d2)) (q (w 0x39d452d446f9b76 0x116475a8ebe8a7f 0x2db222cc86d11d2 0x21ec4a085638a76) (w 0x104c3b687ad0cd2 0x19c439d8459079e 0x3214143846f0a7e 0xdb410b844115a6))) (q (q (w 0xf8c487840d1576 0x25f21f1c187001e 0x28c409d8885121a 0x237c1b682170882) (w 0x22da206c83d11f2 0xf8c20644598c0e 0xcf21f1c187001e 0x231a19ec5df0bb6)) (q (w 0xdb453a440d8cd2 0x3c1f18abb018e 0x1bcc13543e3830e 0x181c13d87b111b2) (w 0xaa4153833d16da 0xfe41c8853b1d72 0x6144358c850996 0xa0c46f88d7119e)))))) (q (q (q (q (q (w 0x40c6c083fb15c6 0x1e8a135c28706c2 0x1ebc153c78d0642 0x13bc07487d10fae) (w 0xd8456982d30882 0x176c51c8d7e8553 0x383a169c3610436 0x356c3d686310ffa)) (q (w 0x23645cd86070fee 0x233c26581ab05a6 0xd8451888d715a6 0x9ec75988da85a7) (w 0x86c67485db1ada 0x275c3948b9b11b2 0x104c18787670ed2 0xd8420583cd17d6))) (q (q (w 0x6ac26582d31022 0x237c46a88d7119e 0x2e94143826b0552 0xf8c1b08a3115a6) (w 0x86e0c3800f0206 0x86a135c61b0b55 0x28cc760421b806e 0xe841128ed913de)) (q (w 0xa7c0a08c32844b 0x22dc62e813a8553 0x2024112829f1002 0x3c1548867033a) (w 0x86c446821b114a 0x9ba154c21b04de 0x86c404800f044a 0xe841ab8cc4844b)))) (q (q (q (w 0x19d46ee42d3853e 0x1e54664844d0a2a 0xa0c1d38afb1816 0x2e6a141c3fb029e) (w 0xa0c433891b0ff2 0x89444f82d31116 0x61c00781030552 0x2e2a112c21b114a)) (q (w 0xa0e0a08357091a 0x2892154c21b1ed9 0x33c02842d39bd2 0x3b40f78b6d022a) (w 0xf341e880a9178e 0x1eb44f08dd50af6 0x1fdc2ae876f0de6 0x14ec5e78a2b0ff2))) (q (q (w 0x219c44e8c850a06 0xa7c1ab82831462 0x224c44b8187001e 0x2294112890f100e) (w 0x9bc154821b1136 0x29145e941ef8436 0xdb410b83bb1b42 0x86e55d82178d76)) (q (w 0x236c112c66511a9 0x85e10b821b0e16 0x1aec40982751365 0x14400681488437) (w 0x155c2f78e0f070a 0xdc10b41498c62 0x85e007818703de 0x1aec7a482bb0d31))))) (q (q (q (q (w 0x26fc161889484eb 0x140c31086970a5e 0x222c068821b113a 0x219c0ce82750776) (w 0x61c0f786bb09d6 0xa0e10b889b001e 0x17ec6d581490d69 0x27846698a3f079a)) (q (w 0x1eb43b4899b133a 0x26bc17883050de2 0xc7c64c89fd0eb2 0x22742818283113e) (w 0x243c068889b0436 0x9d41dd83a91116 0x201c2758867033a 0x1aec10b88971126))) (q (q (w 0x3e007818703de 0xd1a0a4c41707f1 0xe4c493418786a2 0x85e1fd83e51326) (w 0x30210dc1df068d 0x77c116826104ca 0xd241a58ec517d6 0x5a45a383b9064e)) (q (w 0x2a841a5426182c2 0x210455542759d8a 0x39c141c25306a6 0x25c40d188608553) (w 0x5fc25e41a39402 0x1cc215dc0990806 0x124c36d81710c7a 0x2440048567089a)))) (q (q (q (w 0x2e2c2938ee5011e 0x1ae422684fa8587 0x100c0c182bb0012 0xb45e842bb812e) (w 0x23c161800902ba 0x39bc29382bb03aa 0x124a161c2a901ce 0xa5c31484b1183a)) (q (w 0xcf604980bd04a2 0xcf40ea817f151d 0x5740ad8009005a 0x3b1464383bd0772) (w 0x2e0c1ab8c071a76 0x56e15480e71cde 0xcf619f8d1d04a1 0xc00289a50585))) (q (q (w 0xe16200835506ae 0x3b941d4c1710db5 0x2f442a7849307c7 0x39c1168007134a) (w 0x10041aa83570552 0xb0a1fcc385067e 0xfe47b0835506ae 0x105e4e38b388587)) (q (w 0xf7c410881d1072 0xfe47b082c3134a 0xd541ab81911cde 0x59a161c401079a) (w 0x114c2a783df827e 0x39c1c282c3004e 0xb0e20183fb064e 0x260c4608d2d131d))))))) (q (q (q (q (q (q (w 0x32541c2c86112f6 0x2c6c51e43f9924a 0x1e141dc80e2889b 0xe14451446f9ec2) (w 0xf7a1c2c44d124a 0x2bc1c28551077a 0xf340c083fb17d6 0x39c5de8e6f0322)) (q (w 0x268401f851909fa 0x8f4237812305b2 0x366c2df403f88be 0x39c5de845f007e) (w 0x242201fc12305b2 0xaa42f180bd016a 0x2d405e847d0ace 0x39c5de8e6f03aa))) (q (q (w 0xfc09182d90a32 0x2be2a886d4807f 0x59c0ef82b31969 0x1b541de89f10d3e) (w 0x2f1c1a786b5015e 0x39bc0bf817d0306 0x59e15480e7177a 0x301c057c0af0d69)) (q (w 0xfc279815d0ace 0x39c5de8e6f02ce 0x57460386d4807f 0x2ef473784f30aa2) (w 0xef436a416781ce 0x75426f813f1372 0x39bc0b381230a32 0x39c5de840307f6)))) (q (q (q (w 0x62419e834e82cf 0x2bec15d815f168e 0x2ba0afc0990806 0x64422640af8a8a) (w 0xf341fd83f91926 0x137c0af8567015e 0x88c24980250346 0x153c2a285511cde)) (q (w 0x309c4f882b9180e 0x1f02057cb8b01ce 0x2bc53b815f8cb6 0x1b6a057c0e7180e) (w 0x3d840f08d930c7a 0x124c4f88551015e 0x2be0738c070a9e 0x11fc10a815f05a9))) (q (q (w 0x39c60389f1015e 0x57e7488862815f 0x3b120bec3531e11 0x60e53b800906ae) (w 0x6261cf84dd04a1 0x62460e824d052d 0x8a40978629190e 0xd5c69d8c75003e)) (q (w 0x4bc1fc418982fa 0x94619a801f0452 0xace1aa82f910c1 0x25ec460898f04a2) (w 0x60e0c18189124a 0x85464a8d5f1305 0x23044c782b3066a 0x124c0c1892512f6))))) (q (q (q (q (w 0xe8c1dc815d09be 0x15442a2854f015e 0x6260738e6f0a5e 0x86c0f082151379) (w 0x6241ab8d3b149a 0x14bc73780e70306 0xee41d185450aa2 0x124c26f80af02ba)) (q (w 0x25441f141838a9e 0x86c0ef8beb190e 0x22920c4cec50cda 0x1a2c4be88c302be) (w 0x1f9c3ee876f13ae 0x68c51e866f02bf 0x2400f812f0347 0x2aac762866d0312))) (q (q (w 0x39bc07383351d8a 0xee42a285510a5e 0x124c26f80af02ba 0x1aca0c4c1830a9e) (w 0x16bc2f886d51a46 0xd4c1aa81a284a3 0xee40c1866d0312 0x14bc2a88545015e)) (q (w 0x34b442c40af9cde 0x25b44b988b91136 0x34420c1c65b12d6 0x346c29b853119a2) (w 0x22ec46188ad19a6 0x3a444bb4189908e 0x181445e41a390ba 0x60c51e42b39cc2)))) (q (q (q (w 0xd4c7378dfb0307 0xd4c0c142bb86aa 0x7545a842f986aa 0xf404780970dca) (w 0x3d8407180090076 0x39c15d832705f2 0x23e1aa80af1cde 0x38e4238dd51175)) (q (w 0x95c07181f90345 0x19bc3f3876f0e7e 0x227430a8b2481c7 0x227c4448845114a) (w 0x7e455640e381c6 0x2484448884f122e 0x105a071c0e3115e 0x22ec45981a38356))) (q (q (w 0x68c44e41d5908e 0x342a0d1c845112a 0x68e0ea81a305e6 0x225430a870f1671) (w 0x75644f8845114a 0x1dbc4eb82b30311 0x2ce43f387dd02be 0x211c46188891166)) (q (w 0x6265a3816082bf 0x2a9c1188191069e 0x68c1e682f301c6 0x57c0ea8a3d02be) (w 0x20bc33740e3947a 0x196c6af896c82bf 0x2114284889a8347 0xd541a9815f0346)))))) (q (q (q (q (q (w 0x196c45c41a38e2a 0x58a0d1c1a303ab 0x25c607813f0586 0x25e05780e70012) (w 0x124c237803d0751 0x25c5de84430012 0x3d846fd83b90446 0x23c1ab80e70346)) (q (w 0x6dc01286a2812f 0x78c11381850012 0xe3c1c88afb181e 0x25c1d183fb13de) (w 0xd4c05780e7011e 0x303c3e4408f86aa 0xe8c1fd89ef08fe 0x244035802e812f))) (q (q (w 0x1ae20abc13f02ae 0x68e31e8c030afe 0x58401781c500d5 0x124c0d185e6836f) (w 0x2ef40ab81b716ea 0x25c1aa835706a6 0x2bc07384f308fe 0x68e22882290b5a)) (q (w 0x11dc2498b75005d 0x11442d6852704a2 0x2fac03c81b683c7 0x78c5de81a302ae) (w 0x11fc228822909e6 0x2bc73780e70012 0x25c1aa835706a6 0xf343f78c4a82af)))) (q (q (q (w 0x2104607881d101a 0x3cdc0ab8003107a 0xa6a001ce6f011e 0x7940b885cb05c2) (w 0x1b6c590824b1dca 0x25c00181a3842a 0xe1ab808f1e6e 0xfa047c3bd139d)) (q (w 0x2f440b4803f82ce 0xd5c07384a9095e 0x1af41de869f06aa 0x59e057808f15b6) (w 0x5a409f80251389 0xfc5e841b782c6 0x23c56d86bd06ae 0x18742f9839b036e))) (q (q (w 0x59c34f83550926 0x39c05783bd13e2 0x2fac09f89b8807f 0x1c0ef834f0806) (w 0xb6401f802d045a 0x18742f9839b036e 0x1a7c04781670926 0x2bc07383bd13e2)) (q (w 0x37ea003c35506a6 0x167c4608f611cee 0x20e41a988a30872 0xc1ab8983131e) (w 0x1174617403f800e 0x25ec5de8949009a 0x230417986151a5a 0x39c4c1803f1332))))) (q (q (q (q (w 0x263c43083531146 0x39bc0038003124a 0x55a01fc35506ae 0xfc79b80970346) (w 0xd5c00380031072 0xfe440280e28007 0x86c20089a502f2 0x128c13082a9045a)) (q (w 0x2bc737802708a6 0xee41de83a31d8a 0xc19a802d0666 0x254407f400781ce) (w 0x100c5f5834b09c2 0x39c19a821b03be 0x39dc01fc0031d8a 0xc19a8ec5000e))) (q (q (w 0xfc116400781ce 0xb419983b915a6 0x1c0738003066a 0x3fc2008178800f) (w 0x8b413a821b02fe 0x114c25182610552 0x3b140578007004e 0xb419983b90746)) (q (w 0x1f6c0738003066a 0xc76280e7066a 0x61455a813e800f 0x28c428e815b02c2) (w 0x8b401284f30746 0x281455583330772 0xcd476280af000e 0x58201fc0e70006)))) (q (q (q (w 0x25e0da8ab5030a 0x4fc07f890102c1 0x49204bc527012e 0x25a071c1230312) (w 0x7c01280e3007e 0x281455583b9045a 0x1c27983351d8a 0x2bc00183330746)) (q (w 0x60c1fc403f81ce 0x38c01f8519177a 0x39bc116801f004a 0xccc1dc83bd0746) (w 0x1c50284f31556 0xc19a8ec5015e 0xea4249402581ce 0x14740718ee500fe))) (q (q (w 0xd2c64381211d16 0x9410d81df17d6 0x3b141d1800709e6 0x2bc0018333066a) (w 0x7e4448400381ce 0x4aa003c921115e 0x1b2445740259e0e 0x2f3a01fc3931182)) (q (w 0x143c337407f93ae 0x1d8204bc53b135a 0xdc46540af8486 0x48e17b84e481c7) (w 0x249c49087b9115d 0x56e3db892c82af 0xf840c980ef02f5 0x1e2c380863b0ac2)))))))) (q (q (q (q (q (q (q (w 0x10fc09987730ee2 0x1a6a077c4951a66 0x19bc32b850f14b2 0x1f740778a8482cf) (w 0x1bc0b3864d0bda 0x1b415082a504fe 0x56c3e687490caa 0x246448a8659155a)) (q (w 0x182c448884f1036 0x3684173892281df 0x245c318851918c2 0x1cfc3e682f50c9a) (w 0x24942cd87bb0f6e 0x2484305884f01de 0x22bc0ab889119ee 0x854108832d03be))) (q (q (w 0x21c40148a6103ae 0x38437e832b01ce 0x4f447e40ef83ce 0xcb40f080e701de) (w 0x3be273802914c2 0x186464d415781c6 0x5ee6d7891c82cf 0x60e37283fb1651)) (q (w 0x38a0c4c51d1b41 0x34ca0c9c6990776 0xa545f241a38266 0xf044db81830d66) (w 0x8c411c88e5140a 0xb7c14b4183903a 0x307460181e1071a 0x78e1938da2836f)))) (q (q (q (w 0x60c12b8c570e6d 0x24940f188cb0456 0x33dc0db89230cb2 0x153464d8193115e) (w 0x79c34c86970aa2 0x21820c1c92904a6 0x110c2494193801e 0x78e0d28418836f)) (q (w 0xfac56880790ab1 0xc14178872a844f 0x53c04080088457 0x8e45fa831c84a3) (w 0x5bc052426183ea 0xa5632d885884eb 0x8ea14bc29b03c9 0x1ddc3cc423b8356))) (q (q (w 0xace30086868553 0xaee1b781891415 0xcd2161c4cb1a85 0x1a243f987b704d2) (w 0x120449082698c0e 0x249c070881d06de 0x33c403342bb8576 0x5c47058c0285b3)) (q (w 0xb9e15d80e285c3 0x292a178c19f1cfd 0x7d412b42f989c2 0xcf65648a0a860b) (w 0x25940b3818303d5 0x224450586a10d76 0x2b520b3c33d0bb6 0x3c4ba41838d92))))) (q (q (q (q (w 0xa9424e85a083d7 0xdc470433d8c2e 0xe1632e884a869f 0x23521c6c8d3115d) (w 0x54a1c8c0370cb6 0x29ac2ee8449163e 0x28fc67781a082a7 0x68671d85350a7a)) (q (w 0x1dfa1cdce851d0d 0x7dc4da439f8a76 0x175c13b41e983d2 0xdc46d41f780c2) (w 0xf7e5418d4a8753 0xf86336800f10bd 0x380a1f1c6c30d69 0x27ec34443f98102))) (q (q (w 0xc0437044038712 0xe4c4c680031102 0x105e450898b0cda 0x2a742ec892d1301) (w 0x1fcc75f87b7128e 0x110e1ab839f0c1e 0x179410d80590f7d 0x10742138335025e)) (q (w 0x28b44e980e10902 0x22fc221885f0a3a 0x248c1d783ad1102 0xd5c41a88a1082e) (w 0x147408c44179316 0x26341c989228887 0x117600183af089b 0x217c27783211301)))) (q (q (q (w 0x105c56989470886 0x117444083571316 0x94c1e544178cda 0x6246d083e107ae) (w 0x248c1c9898d0d76 0xd5c33684170762 0x3c6c518844c8797 0xd5c33683cb12f2)) (q (w 0x3847b287be8797 0xf2c19883330052 0xf7c5dd43cb86ae 0xf2c3bc898887af) (w 0xaae15586968797 0x10cc21683ef150d 0xfbe074832e87c3 0xe2220bc3c50e6d))) (q (q (w 0x14942f241318262 0x8ba221cf770cf6 0xf2c5ff444d8a32 0x11763078c3a8797) (w 0xe761ce83e51e71 0xea21f2c767141d 0x69464c43a98796 0x28a45ce43cb8602)) (q (w 0xc046ea445f979e 0x11de307881688df 0x331a16dc35d05b5 0x146c224447d876a) (w 0x74408f8a8a8893 0x11fe1078a9a823f 0x2db2246c1a50ac5 0x1aec6f544b19476)))))) (q (q (q (q (q (w 0x13761da8f00897b 0x13965ce8d631bdd 0x19f2277c7350c75 0xdc40844fb86ea) (w 0x205401d8d710a6b 0xf4643403b807a 0x14d201dc03b102a 0xee40a803b06ae)) (q (w 0x20a401d865b1071 0xf66c38dd48077 0x14f618085358476 0x2c9a29fc6bf14ad) (w 0xc341be454f809a 0xea186c42f085a 0x1a5a01dc8290cd2 0x28d41d445598a9a))) (q (q (w 0x15862d985e68abb 0xea22b1c5b30bc1 0x171c1d4457f8b82 0x16fe2e183a88b3f) (w 0xea22e0c5c50751 0x173c1d445c38b96 0x171e2e983a88b8b 0xea22e5c5d50751)) (q (w 0x17341d445cf8ba2 0x17462d985e48b9b 0xea2124c2490751 0x19041d445d38c7a) (w 0x16f62de83a88bab 0xea2125c24b0751 0x292c1d4424d849a 0x177659083a88baf)))) (q (q (q (w 0xea22f0cb170751 0x30a41d445e398d2 0x179e60e83a88bcb 0xea22f7cc770751) (w 0x351c1d445f3963a 0x180640c83a88bf7 0xea2302cbfb0751 0x36ec1d446119566)) (q (w 0x17262e483a88c53 0xea231acdd10751 0x31bc1d446399c26 0x18f673e83a88c77) (w 0xea2320cf4b0751 0x81c1d444c38986 0x17e02f83a8840f 0xea2227c44f0751))) (q (q (w 0x300c1d4417182e2 0x65e2d981968ca3 0x2fc22c8c5910751 0x16cc296466b8b66) (w 0x1a365c083a88a5b 0xea2351c5b30db5 0xad41d446a7920a 0x6be0d783a8856b)) (q (w 0xea2357c9610751 0x9141d446db926a 0x1b8659983a8848b 0xea2371cbad0751) (w 0x3bbc1d446e595e6 0x1c2e73a83a88dfb 0xea2387cd410751 0x2e241d442418482))))) (q (q (q (q (w 0x28605083a88e57 0x328a0d3c5b3034d 0x37fc1d447318b66 0x16c62d883a88e6b) (w 0xea2321c5b30c85 0x7dc1d4423d847a 0xbe617c83a883ef 0xea23aecb4f0751)) (q (w 0xb841d447619406 0xea62d9844285c3 0x170a130c2f704c1 0xec00444438c62) (w 0x16ce17b864c8013 0x1c423b8c6710c75 0x17342d640338066 0x27e01d809e8e23))) (q (q (w 0x2b423bcc03b1595 0xec5f7477b8076 0x1e0e01d8ba08eff 0x34922f9c03b0be5) (w 0xec6e947858076 0x1e5e01d899e8f17 0x12023ccc03b150d 0xec76044818076)) (q (w 0x74601d81d08f3b 0x2aaa15ac03b0569 0xec524479f8076 0x1b8e01d86e28f43) (w 0x16c209dc03b0275 0xec14e45b18076 0x1ee601d8906853b 0x39da113c03b044d)))) (q (q (q (w 0xec0bc47bf8076 0x94601d825082f3 0xb6a3e4c03b1409 0xec08f42db8076) (w 0xee01d83e0823f 0xbc21f0c3671439 0x53c09e42f18ab6 0x2ec04f428d851a)) (q (w 0x1f6e21682d702fe 0x1eae5ce87ab1889 0x250a3f6c3731995 0xbdc12f47fb8c6a) (w 0x209402687570dde 0xdcc31447fd83ea 0x201607e809e9003 0x20261af824903ed))) (q (q (w 0x1e62346c35f0d19 0x20361b88421069a 0x10c2182c2f70609 0x146c0a948118efe) (w 0x7241f6877882a7 0x1dfc3bc43ed83a2 0x1714531481380b6 0x1f5c38383ee902b)) (q (w 0x205e32d896a8e0f 0x1f1a40cc36b13f1 0x95434c47c786aa 0x207626e80aa84ab) (w 0xa41b48f650459 0x20861d88c7b185a 0x205c4bd8c3d12f9 0x30b2411c03711ae))))))) (q (q (q (w 0x205c4bd897d09da 0x19f4411803711ae 0x25ec1b4897d0d92 0x208e01b88d7102e) (w 0xa7c1dd8f4904a9 0x25f44bf803711ae 0x208c48f839315ce 0x3a12ac81712f6)) (q (w 0x17c425e482584a6 0x25fc57586990c8e 0x247c1c98ae712fa 0x12f640b897b1046) (w 0x1f3c33381070ff5 0x25fc412889d11e2 0x216c4be8b2f190a 0x2b9c01b88d713ca))) (w 0x25ec411891f0726 0x7cf902e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(1,140200014946461),(3,8412580083309285474341),(4,1327236),(7,1148483880039546905),(9,16711630906),(10,6085386449600359341903236829511696),(11,136897721466945),(18,7969822202239789465736),(19,125357748953229),(25,212945636025510547506212257796),(26,162738995732487),(27,53),(28,118759403888793),(29,77378373745326616365834400),(30,1661881593176129561),(31,9482765959158958063660),(34,4612122903329330618397),(36,4612122903328390881305),(37,17047126068),(39,9740205143287027277828),(40,193140408490553001469529890820),(41,2080948),(42,62870636635070970534658181),(47,130853226463334),(49,9187509983536232071320),(50,77378373745326614822183049),(51,900812294115631236),(52,900812294652502148),(53,900812294652559497),(54,90673421170501635002310673),(59,16643981367),(63,229256563793949),(65,1211510086036922372),(70,14942214005766452543494),(71,1139536614571548829),(74,69827041959960),(75,563016480384589849),(77,869299193969451174),(78,12986944727638819971089),(79,11678236816),(80,1153058408301404262),(82,237708063293524588113074257929),(83,402910274813403923555219794054312712437766),(85,140754468815036),(87,55617339989819574940057736),(92,9150409312211687211128),(95,2080889),(97,10470023196),(98,16644489336),(102,51177326554227825285614408649511403526),(105,10201587736),(106,17046929436),(113,12886376512),(114,563005483121098800),(119,864790645331632192),(120,12080873500),(122,1582191373794258791633498526580740),(123,2150175607069896720337866078683142),(125,12215058456),(127,10604445847),(128,12215107735),(130,17046896664),(131,250085953230210760012963512345),(132,1053963820920447028),(140,972878136974057625),(141,129758077427876),(143,8006756223334684565657),(145,1333121018059104294),(152,1414164371814473757),(156,9445872512800162021496),(157,54710276649667787609333815),(158,103366643761308),(161,76773578762594728556044414),(164,633902376145720155115045011610),(167,102815948365981),(168,1139536614571737276),(169,125907571646617),(170,175928370536465),(171,105564190449728),(173,231453976010793),(175,68727597629485),(179,9335174023512826839104),(181,16979959965),(184,1148547110884655206),(185,28253265956),(186,1157562001888378944),(188,95668317429913),(189,693304454018111067058216312852),(190,824258248953725061),(193,139104932602013),(194,10403119255),(195,869299193969549478),(196,1148557009912004761),(197,495233748711255771530059260052),(201,9408956453870396514344),(203,10469826588),(208,63144820480365258807557029473636556806),(209,1541641414099331304270959623585796),(211,100066027954204),(212,140754468774108),(215,842273747377504358),(216,855784545856987286),(219,15705120965),(232,106114550341785),(234,11543715884),(236,1333091880732483592),(237,1474646),(241,1441205211434975261),(244,17614096554156082120578501895277133830),(245,4649119985813453864985),(247,9408974450673028759577),(249,128658431582372),(251,60755311598653848641806438),(253,4612140917728041345065),(256,563003284097703961),(259,139103590490214),(260,4464548963384440496153),(267,9298019303495060914296),(269,855785096552423587),(274,12080439348),(275,631407757753843346914694824069),(277,1947304460243541378314050268758022),(279,1148554808674230453),(281,1582191373794258791636246970105860),(282,32644576194284596244955153),(285,911201249574771585485199769625),(286,1031434828942581862),(287,10847144912193109418018),(288,1121496923871846502),(290,1121505170209136742),(292,100616656707686),(293,100616522457190),(294,100617059360870),(295,819750800968704165),(296,102815948316813),(298,123156913160288),(304,463901001746063401),(305,9335169514963517505580),(307,1441205211434917905),(308,828761847171620965),(309,1058473471150235812),(310,41210449367518525230849456903348486244),(311,12080971816),(314,237708063920772435063622270985),(320,16912908412),(321,100617462030484),(323,123158724812825),(325,1139511323186667673),(326,103366643785891),(329,1117023015084687404),(330,10201538584),(331,70729023419972130977382563),(334,4787228079226556281432398797979805),(337,32039855021072293331976208),(339,564561110182453760571430117401),(340,2761029),(341,1153060608197492940),(342,1148518521636069520),(343,1711493214270103596),(344,140754200338633),(345,1711436585059000412),(346,7121267468501817434214),(348,846777347407552660),(349,1121501872479477824),(350,13423247432),(351,136904567234724),(352,900812295525097609),(353,563003284634574889),(354,9372067513853228417064),(355,8032705742153564118512365650313222),(361,125905692557461),(362,1117018613817319544),(364,7379517376985113370756),(365,77380439803183068995756189),(366,100067035119783),(368,633902377805976660794781483110),(371,136902083813440),(375,1441205211434950681),(376,38388006895680451890094105),(378,10920801280799883427865),(380,1153058409174048870),(383,1031445275443667077),(385,9150400301163202388088),(386,1333094629780037670),(388,572013784303247401),(390,42540326380601299624570971658780934296),(394,900812295524974729),(395,495233748711197223085636001940),(397,544988885588189209),(400,4612140935320965455897),(413,8782501254870698537471383854850056),(414,107605466447052119063502884),(422,7010591510957521100953),(423,17047126142),(449,21542936664),(450,100065759666200),(451,1008905833206161504),(453,71636418769958504596865160),(454,1139541010738053164),(456,1474681),(457,8523808833),(458,614076294861685644914737741972),(461,534850550051423522048869318800),(462,7121285486199331594393),(463,1711436584387452957),(468,633900564158929770874546626663),(469,9445881522745041674397),(481,1116958681976741911),(482,229254952755241),(485,3578961113415241932820),(490,1040449),(491,4612231009513542885417),(494,851283137400242204),(495,1878069770868596777),(496,139101174407321),(497,1148554809076883646),(498,1873533181865730073),(499,1139516820744904867),(500,614073876456585538401729577080),(502,869295344739164313),(503,846777897163456645),(507,9150616486041823117432),(508,8117414164280642871429),(511,131403183644839),(513,563009331210444826),(515,1116981778298609784),(516,59380406329385),(518,100067638435892),(523,163284255088681),(527,1135043460841013357),(529,100066833408040),(542,1441187617906696224),(543,1459208065542299652),(544,1121495824628785309),(545,108862792130662),(548,1031434828875374745),(550,1148554807667597493),(551,1044943977483362406),(556,563005483121098784),(557,66498041242679868830941324),(558,1657393387718156329),(559,37782510945678761402802201),(562,1139536612960870563),(563,13909241388481083113480),(564,240188780625112002195978715144),(566,136351657033768),(567,1441205211434917913),(571,563000536325267497),(574,1139536614571647149),(575,69217792399012145541701768),(576,136904567070873),(581,15053020595190753755202),(582,106390084249003342028087325),(584,11843264599019292565545),(585,1917132),(588,16644374568),(589,5030582332148796657468059751227512),(591,119697676230352541602922562),(592,128452353245149422426816524),(595,140754468577477),(597,1148557008569901229),(600,29319845722921223789608992),(601,229254952820781),(606,123157919793248),(607,4058644019924580040736),(608,4612140908381051625510),(609,136900540309606),(615,9445872512797074456604),(616,12396644407632368042000),(620,123159329734856),(621,114912656949392),(622,1153060608599924909),(626,240188175608678257885429604377),(629,140754468315293),(631,10884146518071693852718),(634,8264956591673263276128),(636,56826413320329801267052684),(637,1153058408301600921),(662,10201391128),(666,77380660731703159444340761),(670,77380660731703159444283417),(671,1148557007965921461),(679,89464311009554755215458329),(681,1139536613564973213),(684,140754468831437),(686,1153058409173942374),(687,1891547580375212057),(688,1117020814115668071),(689,1117020815994978407),(691,15034212510),(692,17047478430),(694,887277853317308452),(697,990910678767403141),(703,130857454583910),(704,139102986404013),(707,9482567811772752035991),(711,24763605028),(712,9408902456309097799782),(719,127556637737062),(722,9445872504553489268901),(728,9445881484260188225638),(729,1657385143259996201),(730,905319193217540233),(732,140754200109240),(733,119307280253014),(734,131407277252710),(735,130857454321766),(736,1071984267951915110),(737,130855172620390),(738,128108474212454),(739,136904835670118),(740,9187550514281664790630),(741,136904835407974),(742,136904835899494),(743,128108473950310),(744,1049464070926041191),(745,140203773485158),(746,140203772993638),(747,1153058409174204518),(750,125907571605606),(752,1062975417483550822),(753,1052319159539179083461235908656),(754,1148547113166618726),(755,1148547663123529830),(759,1121526064956604518),(761,869295343665283174),(765,8560181062994285052006),(768,1121522215793655910),(769,1603340297994346537),(770,1153058406086811750),(772,14610312254268725903426),(774,977366891315003420),(776,70124449807177977076711526),(777,1711436584656314445),(788,1153058406153920614),(791,824258248953847960),(794,140754200109158),(796,855784545454309478),(797,1144042963783434342),(798,1031417234541813862),(799,136904768544952),(800,1153058405952594022),(801,131407545745511),(802,139654017663150),(803,16980459741),(804,16912449639),(808,1153061708111528038),(821,11543568428),(832,9297978736455878959163),(833,1153058407294771353),(838,855784545856987238),(839,229256563884124),(846,828761848245592197),(849,2031719),(850,14056873874120342052872),(851,828762947690102886),(852,3726535061606871859208),(855,8560181062994285076582),(872,1121499673456353443),(875,99517145063510),(876,9445602264932320223377),(877,8449433037409784758374),(878,14647012050793696116740),(879,65968618583418913472311265149333946376),(880,1031432078150107238),(881,125907571744870),(882,1139536611417333862),(883,292763115857412128),(884,23958888549),(885,14056855883913974325280),(886,563009333223661604),(887,3481897),(888,3514653),(889,3547417),(892,65289410742128095838478472),(893,3219725),(894,1031433178601300070),(895,3350797),(896,14351918195407746891782),(897,14462598659850004201478),(898,3088713),(899,67706782702952797156163680),(900,3481969),(901,1121515066820468838),(902,3514697),(903,855784546662424678),(904,1121522214451314790),(905,1117014211945234460),(906,16912449657),(908,10367507069171057033241),(909,250090486259217870514773196808),(910,3514649),(911,175926222970927),(912,1157565308678357116),(913,3416349),(914,15705350341),(915,3547421),(916,3449161),(917,1153058408301666406),(918,129757741424773),(919,55617340003333672759754888),(920,123157516968032),(921,140204712665245),(922,1121500773102198886),(924,3449129),(925,136903761772640),(927,3547433),(928,3186987),(929,3219755),(931,3416365),(933,3481901),(934,3547437),(935,1491047),(937,1657385142790258733),(938,2629913),(941,3547445),(942,1062975417483559014),(943,3383611),(944,1121506820281802854),(945,1441205211434917917),(951,3547457),(952,77682855977754333567041638),(954,7969822202789545296020),(955,3252549),(956,855784545856987280),(957,140200686117008),(958,30528070462672212117004329),(959,106115691372688),(961,106114751766686),(962,9408960980014106779808),(963,15637995689),(965,106114550341789),(966,109962035494984),(967,14610298737421724516418),(968,10920688689159931633669),(969,7121289988698977632404),(970,92369849450536),(971,12148088997),(972,106114751733918),(973,139648849444990),(974,12148031637),(975,101167217844372),(976,125906699329684),(977,125355198283876),(978,1891572323413663789),(981,29319845655365578500866073),(982,3514721),(983,89070911914012),(985,138550679928953),(986,105565331120192),(987,3449189),(988,70124745022639900491784337),(990,1139541009127276584),(991,13221798050),(992,10872717398),(993,100066430844982),(994,14905536726140376105006),(995,1031424932129742981),(996,15369412773),(999,67706708906937962417881133),(1000,138549337817212),(1003,123156175028320),(1004,544988887400390688),(1005,633883637795520632512555835543),(1007,3088753),(1008,139650863120448),(1012,55617303037778584380014728),(1013,1153060608398893261),(1014,1153058409174016169),(1015,21542969389),(1016,125356540371044),(1022,2693463350283608465428),(1024,1153058406757900390),(1026,824254399589310608),(1028,7416415369282788204646),(1030,77680605177708426292412569),(1031,1153060607593390253),(1032,77378373727311667630702736),(1033,869295344739098761),(1034,129757741654118),(1035,15033376864),(1036,99517145055385),(1038,1153060605781311661),(1040,5132066192779329722140118339616920),(1041,123158255337568),(1042,1148510821765619737),(1046,3726679192189721223193),(1048,109961364316249),(1049,8449617691592382234720),(1067,1121517266648899732),(1079,846777347407716521),(1083,386269332112014665571836854288),(1084,1139514622123343916),(1100,3578961113415241990169),(1115,563009331411796000),(1137,1148520721666203814),(1142,2031743),(1151,4612172460518357205021),(1153,1116958684258836505),(1159,12483231802),(1161,1603350193599184932),(1183,4612122918173140131865),(1194,855787295844008087),(1196,136904567234669),(1197,1387164214124453908),(1198,125906229436456),(1202,140754468774093),(1207,139100570427549),(1226,13577299087540454170665),(1227,83571004678233),(1229,106389051204313617468227613),(1230,12986944725439058542621),(1233,1121515067961417897),(1235,3416373),(1236,3449113),(1237,207265190420516),(1239,3449141),(1240,1153060608667033781),(1242,2150158270771006118228631549427716),(1245,3481957),(1247,136905037226185),(1248,25942680003081725013854013281011702741382419578886),(1249,2629929),(1252,1153058409375244457),(1253,1153058409375260853),(1254,1116992224263053432),(1256,12080840728),(1257,140754199969945),(1258,140754199961753),(1259,3416445),(1260,3121473),(1261,1657385142522028080),(1262,125907236135076),(1265,169331569106985),(1266,140754199945369),(1267,75264044828565527350116380),(1268,169331569106989),(1269,1139514620110077996),(1270,208922041360492),(1271,102816485245085),(1272,103366241058973),(1273,65288783381669163501232261),(1274,240188780772654427937049911321),(1276,101167217803417),(1279,140754199969881),(1283,11806353092076257017881),(1284,1121499673456255129),(1285,17047224384),(1286,139104060145821),(1287,1441187617638162457),(1289,3449209),(1290,6936804533563640979589),(1291,129757741351045),(1292,12885942336),(1293,1139516820946329748),(1296,138555109589116),(1297,68726859595824),(1298,129757741351061),(1301,4612122919274464084000),(1302,136904768422041),(1303,136904768397465),(1307,140754468438173),(1308,127558718529700),(1310,12885893184),(1311,2150158270771006118235229424582662),(1312,7464194160325719286939221154316294),(1313,140754199969941),(1314,1153060607391924373),(1315,14966554779),(1318,1153058408301519029),(1319,833265447134494760),(1320,9482437169997410730036),(1321,7416419879478747119752),(1322,990910678432129177),(1323,1153060607593291957),(1326,37782658411531216999448588),(1327,8560194582591139160200),(1328,105563988983872),(1329,129757943210185),(1330,833258850064728116),(1331,1031430429889437869),(1332,127558718398628),(1333,125907571646628),(1334,2629941),(1336,12885745728),(1339,136350314561656),(1340,16912449591),(1341,1121522214787023001),(1342,105565331071040),(1343,12987079838376689066057),(1344,846777897163497635),(1345,3416421),(1348,1139539363417817152),(1349,869295345141883030),(1350,828762948092846230),(1354,1153061708312879287),(1355,1148557009173881015),(1356,1139547609419489464),(1358,136904768561336),(1359,106389051208817216625811481),(1361,1148524020201087126),(1362,1603340847750225965),(1363,544983937785921568),(1364,11806208973589176516640),(1366,4464440855001540362265),(1367,136904768299161),(1368,1139511323186798761),(1371,140754467790941),(1372,11275280424),(1373,12215287860),(1374,846776247359135892),(1375,1139510223138218132),(1376,12081004588),(1377,16912924796),(1380,1148557009912398040),(1382,136902688121001),(1383,8560118009301034098824),(1385,136902688047273),(1387,6936804533563372503126),(1388,10920936398135492943908),(1390,1031445275444060308),(1392,6778429485),(1394,1153060607593242781),(1395,1157562001888608352),(1397,1148557009912299708),(1398,16980484269),(1399,3579091728801162666009),(1400,9150431803264070909976),(1402,139102986403949),(1403,13577375654783446949961),(1404,1139547609419489433),(1406,756671264362012712),(1407,495451487905120301),(1408,9150611980239077974053),(1412,563009330606276628),(1413,127558718169252),(1414,1657384043010195473),(1415,1764762774112797123438590556241924),(1416,13577258555143807836205),(1417,10469974044),(1418,12987503193234671853641),(1420,11400551744051941285924),(1423,127558718136453),(1425,1148557009039663285),(1426,4612172460517820334105),(1429,32644797613767974040444964),(1431,140754468380829),(1432,4612172442925231693872),(1434,1143983578275848215),(1435,562985691509088301),(1436,206716306792473),(1437,12101501009900731940872),(1438,206716306989129),(1439,230905831325788),(1441,1044961021121560709),(1442,4464508400198784040980),(1443,12483518615),(1444,125907840114851),(1445,855785096552456355),(1446,455615133428830169469295992983),(1450,84628054328766330044620820),(1451,1153058409174204617),(1452,84628386370159656615223316),(1453,68726255165485),(1455,2924841),(1456,846777347407585433),(1457,217891955536857465156974854152),(1458,140754602025055),(1459,217899512208696292325005139988),(1460,1441187619047448601),(1461,17047142521),(1465,1630311),(1466,125907840041101),(1467,1031430430157873321),(1468,2398292924906760044552),(1469,1139547610493231285),(1470,1139547610493231288),(1471,4464548963384440520733),(1474,1153058407294894233),(1475,4464508408995950936100),(1477,103366442524829),(1478,103366442524825),(1479,8782533445845597685855752194072582),(1480,140754199847065),(1481,140754200043673),(1482,4464548950738714468377),(1483,9371761230047717007486),(1484,544983937785896992),(1485,25502392421),(1486,12986944727637813362713),(1487,195721459179588),(1490,828762948092846232),(1491,563009333223882800),(1492,68726725148720),(1495,9187383881097264046233),(1496,1603372184301772868),(1497,544983937785864224),(1498,855785096552505513),(1499,68727597793368),(1500,68727597736024),(1503,1139531665762648237),(1505,70729171052472615723876506),(1506,26598766324441800062976008),(1507,1121500773102297238),(1508,10920927384338698674184),(1509,842272647731773588),(1510,1121515067961434281),(1514,139650191573095),(1515,1143983580557942809),(1516,9187415407943923081369),(1517,84628054391824420939399176),(1518,119997251088368065889640454),(1520,8560230603689764896913),(1521,12215222316),(1523,1657384043010400304),(1529,68726859538512),(1532,77380661164111403284799648),(1534,1491065),(1538,7969822190145161535621),(1539,1121499673590669460),(1540,1058450378654703789),(1542,1121499673456353428),(1544,1058441031329284259),(1546,6789181034780523896965),(1547,1026932878649893001),(1548,12215091228),(1549,11543765036),(1552,815244452360814616),(1553,23576857594766550171230217),(1554,12215083159),(1555,846777347407683732),(1557,1121502422705283220),(1558,1139547607875887252),(1559,10920927381589718278152),(1560,797232803100295327),(1562,564567156213797136540489695380),(1563,3023145),(1564,163284725137456),(1565,1657384041869320233),(1567,1153058409375342761),(1569,140754601893951),(1570,12101501001654193168409),(1571,9298280537558256238664),(1572,9297992278594801811496),(1573,1441187619047579689),(1574,202326044966960),(1575,12080046132),(1576,12987503176741796053024),(1577,1062977070777671843),(1578,846777897163530403),(1580,16912474236),(1581,1157564209166270528),(1582,99516875636776),(1583,99517145063468),(1585,32644244116880067526000648),(1587,12101960377063193518148),(1589,15680885524358209830960),(1590,208915598680155),(1593,1121499673590669476),(1594,1121523865061089461),(1596,3023201),(1597,1121502422705283236),(1598,7221275663808132390701008557531177),(1602,1008892082800304153),(1603,101167352037528),(1604,8539350060386844633490081508958216),(1605,231455587082276),(1606,128656552132660),(1607,1139541013222031412),(1608,8782738975630664678577448524390408),(1610,1116992224464142376),(1614,1153058409375342775),(1615,1116992225001382008),(1616,10920801280799883444249),(1619,1657385142790397997),(1620,27404360062709763976092039114932252269254893764612),(1621,65288783422205408773832849),(1627,195720251220004),(1628,990910678767444101),(1629,4612172460517820334109),(1630,15033229408),(1631,1121496924676415511),(1632,1135006622973657132),(1634,846777897162473512),(1636,128656552034344),(1638,1139539363417735222),(1640,1441187618846269481),(1641,1441187618846138393),(1642,1157564200911495232),(1643,75264044810566522003357724),(1646,1139514621720625180),(1647,24696709168),(1648,869298635421351964),(1649,869298094457921684),(1650,1261056276323049479),(1651,11806488200064876781609),(1652,1153058409173934249),(1657,869298094457921700),(1658,1603340847750127651),(1659,105564659392553),(1660,100067638714420),(1661,9335119966570986971188),(1663,175926223028265),(1664,842272647731642501),(1665,1153058408301519001),(1666,10920927381589449711621),(1667,4464508418342068133913),(1671,564532698138107373520033136656),(1673,24696946767),(1674,125906229436460),(1676,8264992624863697272860),(1677,1441187617638129681),(1684,1333126515751460900),(1686,37782658542144952042070041),(1688,9187527986383426224180),(1689,22972247214591635689095172),(1691,85837127659277656353087508),(1692,396360202817241096),(1693,1121496924677243028),(1694,1121498023382646808),(1695,9445877019145481330814),(1700,869295895300251796),(1701,1603350193598996521),(1702,49186486619650446055040710537608765448),(1704,4612140935320428683289),(1705,12886392896),(1707,7121204404911619604625),(1708,68726255165481),(1710,106115221594269),(1711,68726255099945),(1712,99517144965253),(1713,2892057),(1714,7969862735736215904406),(1715,4612172457769041264672),(1716,32644797613767974040477737),(1717,463926290647719977),(1719,15302312036),(1722,84628054184646193965113349),(1723,1153058408301600949),(1725,1153058408301600951),(1727,1121522215793655977),(1729,4612172442924023521305),(1731,3023169),(1733,32644576126743798457171993),(1734,4612046342135866564640),(1735,76473708499928707739582492),(1736,1441205211435089951),(1738,136904566972569),(1739,1121526064956678313),(1740,4464548955138103312413),(1742,202864257794080),(1743,10920801290145732263961),(1744,1148557009912266936),(1746,76473745564588279843954836),(1747,217899511581506993818880385046),(1748,1711436585126076507),(1749,1148557009912447166),(1750,74961850415803443956621432),(1751,84628386433217747979804692),(1753,1044961021121700003),(1756,1785067463312683745274795909128200),(1758,176478999117872),(1760,32644797613767974376046633),(1761,32644797613773472068378665),(1763,17047478433),(1765,4612140917726631927833),(1766,15975209156996300570649),(1767,13171304057792448725017),(1773,55528894341140),(1775,13422813256),(1776,1661854653530554376),(1777,3984951627467314274345),(1779,102816686710941),(1780,15906676909),(1782,1603340847750225961),(1784,129757943210201),(1785,100067638763572),(1786,544983937786036265),(1787,10604470301),(1789,99517413490845),(1795,1153060608600219836),(1796,17047027752),(1798,230901804302368),(1799,12986944728738331959328),(1800,563003284634599469),(1802,869295345544568996),(1803,140204444229785),(1804,572025879401390128),(1805,4612140932571649671200),(1807,2150185509078721673959301611405318),(1808,1121523864054440089),(1812,127558718357541),(1814,37782916796577930048897104),(1815,9187451440589568508040),(1816,99135717634043377827258376),(1818,68726255386672),(1819,136902688022697),(1821,25502392427),(1824,7969822201690503454856),(1827,13134568224770857803817),(1830,7969822189595405746312),(1832,175926222757905),(1834,1067482317055287450),(1839,544991086155046957),(1840,208915598762085),(1841,11363649242107258019859),(1842,75264192533137351372439604),(1843,614073272288841651765791359124),(1844,100067638566964),(1845,1031427681110368419),(1847,106115154485405),(1848,84628386370159656816549908),(1849,1139547061073256568),(1860,84628054328772927114387461),(1862,84628386370172851560062996),(1864,11806353092075116109849),(1866,68726725320740),(1867,8389435428),(1869,101167217713189),(1870,9482747944760381505580),(1871,105564659695665),(1872,5756068766866727477272),(1874,68726859538480),(1875,1144013822497169534),(1876,138550679928935),(1879,25502392365),(1880,70124486732196270763475077),(1882,127558718095469),(1883,1148519072331587753),(1884,37782916796574630708518941),(1885,37782916796574630708224025),(1886,8560320693825260920996),(1887,4612172460518357049369),(1889,828762948092846143),(1891,7563903741933061734533),(1892,684600475647549464),(1893,815240603197677592),(1895,1153060608666935469),(1897,101167352037535),(1899,195724143730789),(1901,195719848173613),(1902,136904567234744),(1906,1638599),(1909,1139539363417718836),(1912,1117018613012013176),(1914,114912388489360),(1917,139653681873022),(1921,9335174018563144925248),(1922,900812295256481924),(1935,105565330792512),(1941,824258248618221716),(1943,7379517314305567694857),(1944,1031427680908894356),(1945,89464237222574612355031065),(1951,9482747950257939415094),(1955,140754468577468),(1956,1148557009912176828),(1968,99517413482653),(1969,202864257908784),(1971,106115490029721),(1975,1008898681950707761),(1976,6087718304690961907720),(1977,139654889177175),(1979,1153058408301502617),(1980,123157516910679),(1983,572025879065370665),(1986,32644576126734451198951449),(1987,11073986661),(1990,6936804533563036999813),(1991,810740296265924657),(1997,2080950),(1998,105565330923584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2467962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250c0838cbf1b4d 0x1f3c52684fd0a32 0x2cbc64284bd074a 0x216c412889d03f2) (w 0x95445d82fb13ca 0x25fc4be803711ae 0x208c48f839315ce 0x41e4bb881712f6)) (q (w 0x157212ac36f0311 0x19a44788357197a 0x25ec573810712d6 0xdc46b88170726) (w 0x3832083c823123e 0xd5c0018c89190a 0x250c1438731009a 0x22747b78b7300c6))) (q (q (w 0x247c3368103104a 0x17940f943a5845e 0x3b920f9c5cd0d5e 0x173463a81f3047a) (w 0x8bc48f8825074a 0x3dfc44e43a58cda 0x22ec4bf81070bb6 0xda4300867f14ce)) (q (w 0x19b44bf8393123e 0x20944bf43a5874a 0x28e225ec66d0726 0x1cc62e685e58f92) (w 0x5d21d2c3a5197a 0x17ec32084bd0cc6 0xf7c39b47cf91e2 0x43a411cd9f0ff7)))) (q (q (q (w 0x51c0a2827f161e 0x1b415082a519ea 0x1d1c541868f0e3a 0x21f479987370e7a) (w 0x247c1cc83af0026 0x88c45d82f71046 0x181c49889530016 0xcd40f3804d020e)) (q (w 0x3dbc5bc400b8666 0xeb41dc891f190a 0xccc0f3800b045a 0xe944bb8387066a) (w 0x1cea005c89d009a 0x19dc2e5800b0d4e 0x250c4b584fd0206 0x1fec617410f8a32))) (q (q (w 0x51e0268107028b 0x25dc28c8943113a 0x22ec17b88bb074a 0x3154005473b913a) (w 0x3dbc48f4823875a 0x209a411c823104f 0x25ac27e882306d2 0x208e39d85191286)) (q (w 0x243c1d0828d0bf5 0x247c47886071662 0x41c336836906ae 0x25dc28c810f1dca) (w 0x1cee411873b074a 0x1cec00586a71ef1 0x250c4b584fd0206 0x1c3c3e7473b8a32))))) (q (q (q (q (w 0x12f4383891f083a 0x1cec1b68641048a 0x43e28c8ee5021e 0x2a122c36d0e15) (w 0x250c122896b050e 0x2e087867f0b8e 0x25dc2e381471285 0x227433f82f7074a)) (q (w 0x247a0a3c10f048a 0x315468c83ad1b06 0x181c0a388bb0016 0x227408383a512ee) (w 0x1162005c10f048a 0x3d841088c850276 0x13d45e5413b820e 0x2cc4487813b070e))) (q (q (w 0x41c303891f0602 0x125c24a8a5c8277 0x312c5078655014e 0x1d9c39b87cb0832) (w 0x4ec45d81f907be 0x247c47886070602 0x2274005836906ae 0x41c415810f048a)) (q (w 0x32f41d289770cda 0x43e39f8ad88017 0x20cc0838f8712ed 0x4ec34e87d68277) (w 0x4ee005885b06de 0x79c10a8e9712ed 0xdbc08380e1066a 0x2e09d800b10b6)))) (q (q (q (w 0xe6a083c36f1719 0x79c535413b81fa 0x9162e3867e828f 0xa1e1f886d90ef1) (w 0x235c005881712f5 0x3843cf400b806e 0x921cdc367070f 0xb5c12743a58a36)) (q (w 0x13d61b5879e897b 0x13420e4c1c91955 0xaa624a843f0552 0xcd2268c3510669) (w 0x16c156470786a6 0x22dc0b6822a8e77 0x2a2a0b6cb310806 0x8ae0e88247169a))) (q (q (w 0x27a201c30f0559 0x10c23e7c30f060e 0x17ba3ebc6c307e2 0x141c71848178bf2) (w 0x209e0748d009047 0x20a62e68c9d0d5d 0x3aa17cc2f90e21 0x17c42d440eb800a)) (q (w 0x3da2d4c57f0c76 0x2a62bd85750152 0x1642415c6351dc9 0x367466f45918c3a) (w 0x147c005482f8602 0x144e289800a8a3f 0x2a365c6cb0015 0x1b1c00546c18d82)))))) (q (q (q (q (q (w 0x71e0e3800a8d8f 0x2a28ac5150015 0x1b3400546c58d8a 0x1af635e800a8d9b) (w 0x2a291c5230015 0x145c00545438a86 0x152e2a5800a8a2f 0x2a0e2c1c50015)) (q (w 0x151400541c18382 0x134e269800a8a8b 0x2a2a3c5470015 0x150400545498a92) (w 0x15f62be800a8a83 0x2a2b2c5650015 0x135400544d789ae 0x160e2c1800a89ab))) (q (q (w 0x2a290c5210015 0x161400541cd839a 0x6ee0dd800a8b0b 0x2a0dcc1b90015) (w 0x73c00541b5836a 0x72e0e5800a839f 0x2a2c9c5930015 0x163400545898b12)) (q (w 0x2e2c5800a8b1b 0x13622b3c56b0acd 0x15ac36a44d98ad6 0x149e2b585268b17) (w 0x74a2aac56b0aa9 0x15ac36741d38ad6 0x15ae2b586d28d9f 0xea369c51b1971)))) (q (q (q (w 0xdc40e4403b86b2 0x1b561ae87d68393 0x8aa0a4c3fb0291 0x1544047422b86e2) (w 0x1f5e3618828811f 0xea23b8c6c30ee1 0x195c66a43a986de 0x150c34d48298816)) (q (w 0x79c67988ea9067 0x1f2c541859b0cba 0x17e430c89571a26 0xdc46883b10d32) (w 0x20a47a384931052 0x20a601b88d10762 0x20a44af85c716f5 0x2b22414c03711a2))) (q (q (w 0xe4c2e389670a32 0x20a6414891912be 0xa8a41ac65b129d 0x20d441448398cb6) (w 0xba40c884329053 0x21540268d3908d2 0x225c27e851513a6 0x1b241b486410cfa)) (q (w 0x257c1c989190762 0x12e425b84b50cae 0x20a449e803711a2 0x21544fa887688d3) (w 0x12dc08385430aa2 0x22c04480870972 0x23442448487090a 0x190444b852f006e))))) (q (q (q (q (w 0xdc4688aeb0d76 0x11a44b38829127a 0x12e61808aac896f 0x21c25b883912bd) (w 0x121c242808b0112 0x20bc44b44b78912 0x6742348967104a 0x121424383bd10ee)) (q (w 0x1224043808b0112 0x234425b83b11232 0x14445cc482f806e 0xeec45a819d105e) (w 0xef443b83b11232 0x24f401b88d1096e 0x22424284871052 0x20be24480870116))) (q (q (w 0x284c33785050545 0x2240438cdf0f9a 0x122424384850116 0x9544af42a385f6) (w 0x22d423489670546 0x12dc1d889190776 0x20a449e803711a2 0x19f212ac82f10aa)) (q (w 0x19944a742a38a46 0x162212ac25508d3 0x13d205ec58d017a 0x12d45f944b781c2) (w 0x95612a89630976 0x19a447585e518e9 0x343c23485cd129e 0x22c044808704aa)))) (q (q (q (w 0x23442448487090a 0x21e41a895f006e 0x1c3c124841b04e5 0x2262e7821f16ee) (w 0x30c2045c7e50cdd 0xec467942558132 0x11a636487ec84e7 0x340c33e837511c9)) (q (w 0x121e17b8aac890b 0x2702244cc910fcd 0x21c02844b5810e 0x12ee043878e80a3) (w 0x1c0207ac08701e9 0x21c0464701810e 0x1c0e0438702811b 0x32a2245c0870915))) (q (q (w 0x21c51f478f810e 0x20be0438b0e9053 0x387a119c0870465 0x21c6114835810e) (w 0x33604380cc9073 0x2e3a052c0870149 0x21c4da483d810e 0x7a604381e89083)) (q (w 0x9d20d0c0870341 0x21c3044275810e 0x5b6043816c8c13 0x15fa043c087093d) (w 0x3c462449f8c62 0x21561c9830105f6 0x216e4b285430555 0x217e455860b11e5))))))) (q (q (q (q (q (q (w 0x1d243bc5231eed 0x1672006c00d092e 0x2af203ac7671506 0x256c463487d81c2) (w 0x10fc3bb84ba9103 0x1dde1d887928977 0x22343bb820911c9 0x225e0f388f303f2)) (q (w 0x23cc14f885f0b35 0x220429f8b6a913b 0x23cc44e87bb0eb6 0x139c0638b9511ca) (w 0x3a41f387c28a7f 0x80c0fc88c7111a 0x2e5447288f30a7e 0x80c44b88c68a7f))) (q (q (w 0x19ba3e1c8f30a1e 0xa7c42f850f1356 0x14fc3e1c7c311e6 0x39c01b88c68a7f) (w 0x14fe29f886d0f86 0xdfc448866d002d 0x13cc2c2812e802f 0x77c12c87bf0082)) (q (w 0x329c31885c30462 0xf7c77287370f96 0xe40f388a70ba2 0x148c33f80e1066a) (w 0x16164c382fb15ce 0x13cc21c8bb10669 0x41c070851d0d2a 0x15ac58887cb1506)))) (q (q (q (w 0x2534205860b0b0a 0x3443fe4585930e 0x4cc064814a8d2b 0x4ee048813a8f87) (w 0x217e07087c90669 0xc72440c1e10f7d 0x4dc1c448979632 0x20e405183d30f1e)) (q (w 0x391c19e801104fe 0x26ec5e482a1054a 0x1d5c3af86ef0e96 0x460fe89e30ea2) (w 0x2cfa09bc3b305b5 0x27a13fc6071916 0x36f216dc1bb039e 0xe261808cff0c0e))) (q (q (w 0x73c3c1877b0855 0xf4c6c841bb8376 0x1d2e772857e839f 0x69420a8c431c1d) (w 0x8c422a85c28ea3 0x22764e18ca08f1f 0x19520e2c1c5013d 0x1c244dd85a10552)) (q (w 0x22d62a186969143 0x1e7a45dc50f0411 0x2e943cd48bf86da 0xd4c25b870701d2) (w 0x1772468cea71f36 0xd5c6a6463d8c7a 0x25d407c88d391f6 0x26a439c8e8d018e))))) (q (q (q (q (w 0x78c5e2876901da 0x234445382f3009a 0x234a46bc1ab0a1a 0x1da407680f90e72) (w 0x23444538419178a 0x235c44380e712ea 0xbcc026850d0356 0x1e6a469c8d1114e)) (q (w 0x235e1dc8f6107f2 0x2194443836f0285 0xcd20a1c1ab034a 0x2e5c3cd836f0446) (w 0x236c10889f891b7 0x151446b48db86de 0x236c432819d110e 0x2e120a1c1910286))) (q (q (w 0xb1461f48d786ea 0x34fc4c942c5914e 0xbdc6e088e091b7 0x19f46bd836911f6) (w 0xac428c8635130e 0x236c4628461058a 0x236e4c986990bf2 0x23ae2ec8ae1130d)) (q (w 0x147c4ba8daf11f5 0x1c744758679193a 0x3440fa83250eb2 0xed444388e1118a) (w 0x264c46d83b70762 0x4ba162c461058a 0x31c5e5475983a2 0x352c5af854e91b7)))) (q (q (q (w 0x371c2c4454f83f2 0x23ae28a85430b26 0x136c04885690179 0x150c4758697094a) (w 0x264c2308ae70a2a 0x278c5368762817b 0x21941b7858489b7 0x16541dd88c511a6)) (q (w 0xdc4708c5b08c2 0x1cfc6cf886491a7 0x2c440fc87d5020e 0x23c61808d9c91d7) (w 0x31c0f38d3b11f5 0x281c7468d9f0676 0xc043b786f30e7e 0x25d219dc50d009a))) (q (q (w 0x15e42cb8da709ee 0x1e243d88c4508d6 0x143447886550676 0x132c0838865009a) (w 0x23ac46281430602 0x316c01b88d311c2 0x1f2c5418aa48677 0xd3a2cbcb110c16)) (q (w 0x383a3d8c8a711a2 0xcec3d848d39ac6 0x21b23d8c99315ce 0xfba475c8c71aba) (w 0x23d662a87af0446 0x2247ec0e11e55 0x146c0974901841a 0x2a043ce490580c2)))))) (q (q (q (q (q (w 0x24263cb8336920f 0x1a6a185c30b03a1 0x21a2486c5430d96 0x78409e48f591ea) (w 0x7862238008827b 0x1842248b730db5 0x72c0dc809e8893 0x24661108a168373)) (q (w 0x204248dcee50df9 0xd7c138822b00b6 0x1e3428287c09023 0x1e3627e812f0052) (w 0x261445e860f1611 0xfc4029491f91b2 0x17ca491c7970d1a 0xad4491827100b6))) (q (q (w 0x145a15ac35f0492 0x248e3368aa30d9e 0x145c36785670d71 0x48413882470c86) (w 0x19b4349892301fa 0xd7c20e8425056a 0x11fc48c80088c87 0x190c1af84250242)) (q (w 0x11fe1af841d0692 0x6c2321c65f0f35 0x37c3214693883a 0x4842b1827a8d9f) (w 0xad4336847f0d26 0x109628d835f084a 0x15426c84a50b5d 0x494004802b0046)))) (q (q (q (w 0x9ec12183430ac6 0x10a43bf805b04e2 0x1094336811f06be 0x1de2011c2b50a36) (w 0x145c01183130842 0x9ec33886a28047 0x6c407e81210f32 0x355a02ac2b506be)) (q (w 0x90c1a18671080e 0x108402d827104f6 0x8c1af80550efe 0x203440982708047) (w 0x2014094405586be 0x47e0e8835f0392 0x22090c0df0f81 0x8c08f824301be))) (q (q (w 0xa1c011c055048e 0x37e185822a80ab 0x47e02a86430569 0x3f41a186d9013d) (w 0x1b3c08f8057024a 0xad41af82470486 0x15601180df00aa 0x20443cc841b0699)) (q (w 0x8c06f803b06be 0x1dfc1a2402380aa 0x8c1af826500b6 0x49454684068077) (w 0xd7c54581d10076 0x74401d812d0a3a 0x158a01dc35f1516 0x25ca02aca77041e))))) (q (q (q (q (w 0x264a06fc6611d2e 0x82c48f80df1d2e 0x79c4ea86c90012 0x35fc0118029018e) (w 0x8c014890106be 0xec07e87990daa 0x2b3a06fc35f025e 0xad406f8a7700aa)) (q (w 0xec07e879908c2 0x8c1af812f0052 0xa628e881307da 0xee4b886650569) (w 0x3a5c4c740298052 0x37e1af8ad280ab 0x1b244a28e971295 0xec06f89d51b2a))) (q (q (w 0x8e01181e70052 0xa60e68517025d 0xee15a86590045 0xcd206fc0571d61) (w 0x1cba08fc0e106be 0xf544ba4125860e 0x25c2096c03b123a 0x25c20d8c6591b2a)) (q (w 0x6c437e41c98cb2 0x297a0d8c4491dca 0x22e20e8c06116e6 0x23544b884fd1cbe) (w 0x1b5c5ec8483061e 0x9240fb8be104f2 0x6c44b6835f03a2 0x74609682ad00c2)))) (q (q (q (w 0x235445c878d1cbd 0x90436b830f12e2 0x184422787b904f2 0x25b41af82490d1a) (w 0xab402d8ee50362 0x28b40e441f7825a 0x7440e4c1f706be 0x148c3608d0283a3)) (q (w 0x1ec090802e83ef 0xd7c05787c10432 0x25ca090c05b0122 0x1f2c4eb8189073e) (w 0x22e448e81f71622 0x16ec08c420b92da 0x7da115caa511aa 0x8ac3db87cd1622))) (q (q (w 0x247409088b90c16 0x6c44b6812d0076 0x25c43c38baf1282 0x48609682ad03a2) (w 0x2bc3e041d18cb2 0x1cec1568ed3182a 0x924057c12d06be 0x3d8c65341d183a2)) (q (w 0x17e1e6805f0c62 0x6c44b682490d1a 0x74474f88b9123a 0x48609086590076) (w 0x16620e8cab103b5 0x25ca0edc6070dd2 0x6c44b681db03a2 0x74645c81210872)))))))) (q (q (q (q (q (q (q (w 0x4ba0f0c1e10241 0x21ec2cb81790a46 0x158c69d820b11aa 0x250414f896d123a) (w 0xd7c0f081c902f3 0x91c0e881b10076 0x1efc096873b0492 0x72609080090056)) (q (w 0xec0f08eb702f1 0xac13b81d10362 0x1cec09087bf0012 0xae1af812d0392) (w 0xba4015805f068d 0x72439d87bf04e2 0xec48e835f03a2 0x4840d8896d025a))) (q (q (w 0x2354106811e8057 0x90c05788b915c2 0xae0d8896d0056 0x17e2288221005d) (w 0x2be01586650985 0x2bc46e865b0055 0x62c28d8128815f 0x3f407083490302)) (q (w 0xd543ba411f86aa 0x15ac19d894c8243 0x4b60e586650ec2 0x5e611182110011) (w 0x161a0c0c585118a 0x1efc3698e2f02ba 0x62e08e851d0f36 0x2b9c4c9828b03a5)))) (q (q (q (w 0x231420a876707be 0x62c10d8211079a 0x261c2058191025a 0x6041808975171a) (w 0x38469d851d0242 0x4b61aa848113aa 0x36944628d5f1325 0x11d43cd84f30422)) (q (w 0x604096812f00b2 0x3844ea851d1a76 0x12044c38355145e 0x170a096c8a7023e) (w 0x337444241819dca 0x90c1f482ac8317 0xe4c4c8835f0e76 0x9220d8c023124a))) (q (q (w 0x86413880df0ac6 0x2644201835f00ae 0x165401189250726 0x17c03d82ac81bf) (w 0x6c41c98991080e 0x260c02b8023124a 0x1ec04f405f81be 0x101c2238e4d005e)) (q (w 0x864092805f0a36 0xd7c0d88a7700ae 0x1be4602405f9146 0x15c1af851b088e) (w 0x2644156880916e6 0x1ee01189250726 0x3b1a06fc6bd0d35 0x5c40028493080e))))) (q (q (q (q (w 0xe4c4c8807b1dca 0x9c40588023124a 0x15c1af86a30492 0xe4c4c882ad1146) (w 0x15e4518023124a 0xab402d86a30db5 0x2c60b8829680f7 0x1e1c058807b0ac5)) (q (w 0x238c156805b04ee 0xe4c4c8835f1d6e 0x2ba03dc023124a 0x9b408c80c71bb6) (w 0x29dc03d851b120a 0x9dc13887870176 0x16c1af88c10172 0x24941c98991055a))) (q (q (w 0x17c45180570046 0x325401b80ae80af 0x264202bc8a300ae 0x321a02dc393001e) (w 0x15c1ac805f8492 0x16c492407b9146 0x1a8c02b886100f6 0x1ee28182f080af)) (q (w 0x1e4a058c18d1545 0xd945408c95139a 0x147c39540b99146 0x22f42fc84088177) (w 0xe4c41288c4824b 0x1b0c60d88c4831b 0x72655788c08363 0x2b020e5c6cd1725)))) (q (q (q (w 0x3a7474b81e713f2 0x176c45e8c1b1722 0x72646083770392 0xe4c46283cb0d81) (w 0x6c445741d19182 0x72444481d103c3 0x38445480c71182 0x3a720e8c0db10d2)) (q (w 0xfe46088c3007e 0x786460839303c1 0x22246ac82691151 0x19cc01f81d10392) (w 0x1204560420b9182 0x2304423820b117a 0x132c75a8ba88417 0x225c0f38a691166))) (q (q (w 0x28b41b188ab19ee 0x28bc4548d59117a 0x385c45781c91112 0x118477242219182) (w 0x17e429786ec8457 0x17745318add03ce 0x90411588b28483 0x356445e822103e6)) (q (w 0x28bc51688a906c6 0x78446286c10416 0x724444803f03a2 0x72642388c10a3a) (w 0x230428e8f771581 0xf8a0e4c8470392 0x356445441d187e2 0x63e0c7856683c3)))))) (q (q (q (q (q (w 0x145445e866b0bad 0x22bc1c988c50d82 0xd5c5f1420b9182 0x222445a81251152) (w 0x1b0428a867d031a 0x22bc1c981c9118a 0x49610585951182 0x22dc3b583cd18d5)) (q (w 0x22ca110c19d141e 0x10e431a89131b9e 0x39c0f384f31656 0x88443489ef0a8a) (w 0xd5c4558b31121e 0x231436085150cfa 0x222467b88c10726 0x181c45781c9031a))) (q (q (w 0x88609288c30416 0x8840f0c1e11185 0x22bc0e4818d1112 0x175a092c20b024a) (w 0x19e2105c6670a2a 0x88646081250d9a 0x3bd4059809108b5 0x71c2a2859309e6)) (q (w 0x1c6c06380d110d2 0x22f445c80f90a0e 0x222402684611152 0xdcc36681c90416) (w 0x4941ae88ab06d2 0x199c2e340b39182 0x22ac11080b31166 0x1454460812506ba)))) (q (q (q (w 0x145446040b39182 0x494366867c8417 0x2ce10580b31182 0x22aa092c3691581) (w 0x1694139420b8cce 0x13b419942218762 0x1a1401f8d770d36 0x22a41d888c106d2)) (q (w 0x2934105422b806e 0xfc46085190e56 0x33dc29a42418d0a 0x231405982411166) (w 0x2224342803f0726 0x8ac45781c9031a 0x8ae3b7846e807f 0x82a01fc03f1581))) (q (q (w 0x22f433e81e106ae 0x22cc15885190c6a 0x63444488c1007e 0x23c45f3420b8392) (w 0x222429e820a8483 0x7241c9818d118a 0x36a441a420b8166 0x398c67a8e47196e)) (q (w 0x181c4d38a8313ae 0x21a46708b8a848f 0x7245ce819f04cb 0x2b041b483190166) (w 0x9a610588af1182 0x2cc134853b04c9 0xda418c803f1186 0x2304560820b115e))))) (q (q (q (q (w 0x38c42ae82ae84cb 0x1ea445c89d70e52 0xfc46182650f4e 0x13405984cb0a1a) (w 0x82c45783690392 0x2002132c8c11582 0x222410588af0cd6 0x2302132c8c104ca)) (q (w 0x49413288b30b72 0x49610588af1182 0x82e28c865f0489 0x6c609281b11181) (w 0x359c001853b10d1 0x15ac461860703c2 0x33dc05981ab007e 0x7240c68889024a))) (q (q (w 0x22ca0f0c1b1115e 0x23045ce869112b2 0x275c0d5803f1186 0x11bc3b687ad0ece) (w 0x2cc0e4818d1112 0x78445e81b1115e 0x2f7471d808683c3 0x21a400188a9010f)) (q (w 0x269c4eb81e10a76 0x634444846f0ece 0x202c0d888af0ad6 0x230c05981c91162) (w 0x9120d8c125007e 0x17c42f741e18a32 0x9962bf863b0d5e 0x6c445586631189)))) (q (q (q (w 0x22cc4df88bc84d3 0x1a445ce85f90c0e 0x1d9c3b689d70f5a 0xfc461853b141e) (w 0x63444480b30356 0x230413486c3115e 0x2a72136c1c9024a 0x176415f87a1064e)) (q (w 0x17bc2fc8d8a84ef 0x27bc4568667079e 0x22ac13b88b30f92 0x22bc0d888550166) (w 0x2b04136886901ce 0x49446082690d86 0x354445e41b18392 0x22bc0c688890362))) (q (q (w 0x230c09282690d86 0x23040e480b3007e 0x13cc440838e807f 0xfe0ea803e8167) (w 0x2eca092c5091765 0x1c74045418d833a 0x3845d2879c8117 0x6c61a98797066a)) (q (w 0x3fc0c280991785 0x6162db89948133 0x1d2a04dc2490135 0x5fc04f41c98bd2) (w 0x9a63ed842a83ab 0x1aca136c3b119c5 0x192a13cc6b1031e 0x9ee2fc85a3093e))))))) (q (q (q (q (q (q (w 0x2592143c62d0b5d 0x17d42e1428b8d7a 0x37e2a580de852f 0xab6070836b1209) (w 0x394438f83d90199 0x3363ad876f107a 0x2e2c986ad0015 0xd9c070805d0eb1)) (q (w 0xabe29d8a9e80bb 0xad629081cd025d 0x1ac435983f50acd 0xbc63cb89f0857f) (w 0x24a436386571249 0x37e48680df146e 0x283425485a708a5 0xc1e23089f1005a))) (q (q (w 0x17a432c8b610d5d 0x28dc33a89250a4e 0x3b944f88b8b011e 0x39c18384f305e2) (w 0xc1e06f855108c2 0x38a185c2030b41 0x15c47b4307860e 0x5462a88150861f)) (q (w 0xbc4470865711b9 0x7e424342f18e66 0x212446e88d91116 0xd0e0f384868677) (w 0xbd21a2c65d0a7d 0x7e41a6c60b1872 0x2e4430898305ee 0xcee265833b0cae)))) (q (q (q (w 0x23844328e6f0689 0x1ccc178833b1322 0xbc42a9815085e3 0xc1c01b80df007e) (w 0x1ccc1f0804a81bf 0xc1c01b818301be 0xedc1de80e281bf 0x3b9422140df81be)) (q (w 0x60e17e8b0c82a3 0x1584125829703c9 0x111422880091dca 0x1f242d585af0e4a) (w 0x4a4782812a852f 0x6d60da81c48257 0x6b60cd81ad0e05 0x7162bd85290af1))) (q (q (w 0xdcc178c5150cf9 0xcee1da803e860f 0xd162fc860b0d32 0x221c36181970c81) (w 0x2c4c07888830186 0x3c636682f08187 0x12e6bd86c30095 0x1b0c33c435f9be6)) (q (w 0xd7e698835f11c2 0x12e1af804b1cd1 0x17521afcf491919 0xe3e1fe86b30cce) (w 0xf2e34889d919fd 0x177c4128d3d0cfd 0x1bfc24543d98cda 0x18c41e6838887c7))))) (q (q (q (q (w 0x3921c4c6b10d6a 0x2362072c8cb079a 0x2c921f4c8df1aa2 0x21241f488150bf2) (w 0xf647c7888b06c6 0x237c46782451cca 0x23841128d311592 0x19b402588cb0726)) (q (w 0x1314005404b9576 0x2f9c32a852f0372 0x275c38483fd0d22 0x2cc43b3876b121e) (w 0x34f44458f8f19fe 0x23841e681030096 0x2ea2005c66d0726 0x199c38542459f1e))) (q (q (w 0x1b04265824507d3 0x12c303800b0cfa 0x19b41c988e1118e 0x198c470400b91b2) (w 0x2c46584fb0d86 0xe4c3d8400b918e 0x237c33686bb14a2 0xe4c57c88ca87db)) (q (w 0x16441af43fd8cda 0x1012201c03f10f2 0x179c35882df0aca 0x203a16fc61d0ba6) (w 0x100c16f8c8d0a8e 0x18942ac42df807e 0x15dc5b284be8807 0x21ac3b681a50f5a)))) (q (q (q (w 0x1a62202c9eb0822 0x132c297840519f6 0x2f9a201c03f0806 0x101634b85f91ec6) (w 0xf3402582df0806 0x17447c7877d1196 0xdd469e88cb1116 0xff447086791b42)) (q (w 0xf3400588df07da 0x40c46c804b08c2 0x13542a385928017 0x6e42b2809f191a) (w 0x694572886a85bf 0x10141e78419121e 0x1f543b78eeb0cda 0x175435a82df132a))) (q (q (w 0x232c0258dab0c62 0x19f469e888b06ea 0xb7e47086510206 0x237c30384cb0489) (w 0x13544f6859287fb 0x6e42b2809f191a 0x19343e589d707fa 0xe3c35986b50c62)) (q (w 0x237c3038b31121e 0x17447c7865105be 0x19f41ba8d3d1196 0x118433688e10cf2) (w 0x236400588c70206 0x13ec465400b8096 0x2e336800b0726 0x6e6465839311c1)))))) (q (q (q (q (q (w 0x36c6128c3509e5 0x14ec43581bf1aca 0x13fc2ad8e2d0a5e 0x23842b5837511aa) (w 0x132c303868508c2 0x12c46c800b07da 0x2364303824485bf 0x231c1f488cb0996)) (q (w 0x1b0c02588d907da 0x9121c7c00b05be 0x181c081838f1a7a 0x12c26588d907da) (w 0x2c16f86c31196 0x1b3436081b8848b 0x19b4005824505bf 0x1b340fb81b88017))) (q (q (w 0x14bc5d341b98cda 0x10e45cf41f789e6 0x3ae443580db03ee 0x23543e584ff1506) (w 0x232c0578f8f17ce 0x6e426580530d86 0x2c68183ed0c0e 0x902005c8d90096)) (q (w 0x15ac412888b1f1e 0x1a14336840b0356 0x14a0dcc3ed0c0e 0x21240dc88cb0d86) (w 0xb7c02588d90016 0xdcc33e41b98cda 0x6e433683931196 0xbdc20b8c2e83ef)))) (q (q (q (w 0x2432120c04d007e 0x36844704245876a 0x904445837303ee 0x237c0058849048a) (w 0x2a0fbc5150b2a 0xcfc0b842418a46 0x7e45b341718ca2 0x164c01f80c70322)) (q (w 0x129c252862509e6 0x3b942838171191a 0x39941bc85d111aa 0x14542a182f1116a) (w 0x90442488251116 0x7dc465839311c2 0x165446f84610cda 0x23c411d41f787da))) (q (q (w 0x8ee44581ab1f1e 0x3342120c519119d 0x8de1768237113a 0x21aa122c45711a9) (w 0x1f540da876f141e 0x150426a864d0b26 0x323431885d50b62 0x222c1c486b30aca)) (q (w 0x7dc07286510c0e 0x19f41bc88d91f1e 0x209433c85d10206 0x12c230866d1196) (w 0x19b446588250476 0x8942e640e58096 0x1e22072c67901ca 0x14340268e310456))))) (q (q (q (q (w 0x222c46a81b58996 0x7de025866d104a 0x17342f1876b08dd 0x1b0428684cb03ee) (w 0x222c02580e50372 0x232c33688251f1e 0x8c46f0899481cb 0x6d42bf859f0c62)) (q (w 0x3b9446a8f8f0ce2 0x1464467804d0a2a 0x232c412888b01ca 0x1464467823b0cda) (w 0x232c41280e50a2a 0x18c415f40e58cda 0x199c2e6857e836b 0x276c3188a95118e))) (q (q (w 0x118407286c31dca 0x1ca41228c448373 0x1c420fbc1b90f9a 0x10e40fb822b8fae) (w 0x1ca4622846b08aa 0x13f407281b90f9a 0x6e602682530996 0x1f2c4eb8b9b11b1)) (q (w 0x30bc01f41f78372 0x8ee0268aeb076a 0x153415f85d31919 0x1cfc0fb88df0476) (w 0x236407286c30faa 0x6d432741f78372 0x2f9a0dac6c3068a 0x6d446f423b8c0e)))) (q (q (q (w 0x236407284cb0476 0x38c446a41b58372 0x6d43e681f70e52 0x6d626584fd009a) (w 0x39436182251001 0x2a520dac1b51116 0x39446a840d0d86 0x1f41c586268373)) (q (w 0x1dec1fa8069053a 0x1e2c21783f917f2 0x42639983b30212 0x181c1578c790c95) (w 0x237c1da835e83ef 0x174c084886b03ee 0xfc0dc86310baa 0x894400888b05ee))) (q (q (w 0x13f436181030b2a 0xba407284cb08c2 0x1fb41154109836a 0x11ac21c82450d86) (w 0x1ea43d5872908aa 0x13f40cf82af0a76 0x12ac46f804d0996 0x1fb444582f7007e)) (q (w 0x236407281b50d86 0x7411341f78212 0x188c26c80c100d2 0x1dec1fa829d00fa) (w 0x174c3c5842f17f2 0x118408186670baa 0x338401f8137118e 0x23643f6888b05ee))))))))) (q (q (q (q (q (q (q (q (w 0x21ac0da82e90212 0x6e407286c303ee 0x7440588566803b 0x74120406986ba) (w 0x35ec206401d8a2a 0x235400e80e50d86 0x233c292804a803b 0xd8c77281f28097)) (q (w 0x12c23084c30c02 0x74424851d0016 0x1734132400b844a 0x12e2f8857e803b) (w 0x2352029c00b00a5 0x2c602988dd0a12 0x1932060cb7308f1 0x1e7419940e58c1e))) (q (q (w 0x4261b483ad18aa 0x19a443d804512e5 0x6d6797888c826f 0x213a0dcc3010961) (w 0x1bac34541d18576 0x218c4218853034a 0x4dc47c41f783a2 0x89669d8d52826f)) (q (w 0x89e084817909ce 0xe845e5828d0f39 0x8ee1b689f88457 0x2b4c4298ec903ed) (w 0x110411d81f786da 0x89c084852f104a 0x52a084c1790cda 0x1c9c00d80010266)))) (q (q (q (w 0x2e6c3fc81db1d2e 0x139c69d4001834a 0x76e33681ee8037 0x211411dc36f13f1) (w 0x5e4113810903b6 0x3e00788448213 0x210a0edc1791bf5 0xc043038cbb0476)) (q (w 0x90411d885c8483 0x90411d88628483 0x199c40b83ca8483 0x6c4254245879e) (w 0x9042408863048a 0x89c11580130a5e 0x6e0ed810902f2 0x1822120c52f127d))) (q (q (w 0x4cc0eb8a410dba 0x34dc0a58009026a 0x34ec0f080c701d2 0x2614682813706ae) (w 0x1c8c49c883b0602 0x1c243b487390ece 0x1eb45ce894b0ed6 0x14bc4428a0f0eda)) (q (w 0x31d475441338356 0x146409985d90bba 0x1db43d68b9d1296 0x14bc1208885141e) (w 0x4240ed801b0356 0x89c0bc822b0026 0x14340d581b88027 0x4263618f728037))))) (q (q (q (q (w 0x7e417b84cb0699 0x19f41d88a448267 0x4d63648369185a 0x2f12009c013007d) (w 0x4de0d580f90a06 0x24820dcc213007d 0xde20edc9870726 0x2372109c63f047a)) (q (w 0x192a113c0530722 0xf8a115c6550592 0x28c00684970a56 0x5340a585750af6) (w 0x1c7437887ad022e 0x26fc429400d833e 0x28e2fc83010962 0x6940518d971089))) (q (q (w 0x21741cf803f0bf2 0x213c29d86910c0e 0xc740a3885c8147 0x2f341ec884b019a) (w 0x214c20c8301108a 0x1dbc3ad87ad091a 0x214405187f90fee 0x19b41c988650ffe)) (q (w 0x3ae2051c84f034a 0x191a0a3c4cb0c0e 0x3b9211ec69b1c0e 0x90612486fd0c7a) (w 0x9162a880e709e5 0x2d0a132c15b0f49 0x265214ec2290b8a 0x193a15fcb3d0fbe)))) (q (q (q (w 0xc2c118846302a2 0x26ec38483051792 0x182c4f487570dde 0x2ec2eb885310ba) (w 0xdcc42282f704c2 0x21243638d7b1096 0x2a641da803f0762 0x54628a86c71066)) (q (w 0x98642284091091 0x9845268d691095 0x22d42fc82fb108a 0x54442786c70a2a) (w 0x9845708d3c84c3 0xb82130c6c705e2 0x12a4229862b000a 0x161bc832909e6))) (q (q (w 0x291c1e080eb0291 0x13cc2c9858902b2 0x5c424984a7094a 0x284772800506ae) (w 0x219442e82610176 0xbc42a18833053e 0x213c1ea88b50a2a 0xaaa002c6c702a2)) (q (w 0x21942a180050516 0x1b1c0a8884f07aa 0x150c5768696800b 0x1b1c00280a1807e) (w 0x2ee1ea884e800b 0xa5443040eb90ca 0x210a002c0050293 0x5ac01f41518006)))))) (q (q (q (q (q (w 0x5ae23e803e82b3 0x1d4a0b8c60b1875 0x14b4314426185ee 0xd8406988650d76) (w 0xfa145c29510c2 0x14642e842ab8776 0xb7e3e48d3a8593 0x3ae35d86c901d5)) (q (w 0x213401f860b0021 0x214442183ab09d6 0x4618083d510ca 0x1ac434b855718a1) (w 0x26545f386310bf2 0x1dac3b687090f5a 0x132c18081a50ec6 0x15440d4885c85c3))) (q (q (w 0x214c17088430022 0xa2c42280050c6a 0x3ac1ea88650a5a 0x1d42008c29510c2) (w 0x1f543e9876f0f5a 0x1a5c2fc8be70353 0xf54432800509be 0x13f414588450602)) (q (w 0x272c2e38853149a 0x3ac29680111092 0x21240a8829510c2 0x213c1ea88650022) (w 0x2a5c2de83468023 0xed440e415187e2 0x32740a881048517 0x3ac296801106ba)))) (q (q (q (w 0x2c52008c29510c2 0x30843bb40eb8f5a 0xe12082c3e71d96 0x1b2443081518022) (w 0x12f4171842a85c3 0xcbc77285c3049e 0x146408284ed0ba2 0x21841b48a990cf6)) (q (w 0x1a6424985f102a2 0x441d882e11e8e 0x93e1708a56820b 0x1b24170c65d10c1) (w 0x212c1d884931c0e 0x153412781050022 0xbdc01f4105849e 0xb8e585803e849f))) (q (q (w 0x17e4310824f0c99 0xba61b3885e849f 0x1f42176c9dd007d 0xd9c1d68a1510fa) (w 0xc2e0588848860b 0x25ca082c10510c5 0xac477431d8a0a 0x23940158890868b)) (q (w 0xade15b803e8057 0xfa1a6c5011281 0xee401f435f875a 0xe2e1d3803e8713) (w 0xfa1c7c3b3007d 0x88c01f43118622 0x846108803e8447 0xfa10cc219007d))))) (q (q (q (q (w 0xa7c1e443a18742 0xeae14f83c6874f 0xfa1d6c625007d 0xa7c14d43b38c46) (w 0xa6614f82988537 0x8b2042c29f0109 0xefc01f422d853e 0x206040803e876b)) (q (w 0xfa1dcc29f0c55 0x187401f43bb8c36 0xf0614f862c877f 0xfa147c28f007d) (w 0x1f401f42918522 0xf1e55f803e80fb 0xfa1e4cc09007d 0xa7c67b43cb8f06))) (q (q (w 0xf8e533803e87b3 0xfa1f4c785007d 0x2d2401f43ed9c2a 0xff67b0803e87f3) (w 0xfa201cde9007d 0x119401f414f829e 0x101e372803e880b 0xfa206cc9f007d)) (q (w 0xa7c1ff44178936 0x9ae135803e87ff 0xfa20dc86f007d 0xa7c0034395872a) (w 0x108655e803e800f 0xfa212cc11007d 0x94401f44298b02 0xc36186803e84a3)))) (q (q (q (w 0xfa220c4dd007d 0xb4c01f444398aa 0x111e14f882085a7 0xfa224c7cf007d) (w 0x209c01f428d851a 0x114e733803e889f 0xfa12ac29f04a9 0x236c01f44578e5a)) (q (w 0x118e5df803e88b7 0xfa0a1c143007d 0x6ec01f44659d9e 0xa1e14f82868377) (w 0x26206fc29f01bd 0x5e401f4099853e 0xa2e145803e82f3 0xcda01fc305007d))) (q (q (w 0x39c1fe84f30f7e 0xa7e28a83890a8a 0x3cfa182c2110f7d 0x11e61c989750cd2) (w 0x229a23ecd3b1f35 0x2194443862f141e 0x1a9c3b7865f02ea 0x3e6c34483570ff2)) (q (w 0x84417681db0c0e 0x1b34336879d09d2 0x84423e42ed853e 0x1f84336847888fb) (w 0x11f400482231a76 0x34ea176c6cd05da 0xecc77d447982f2 0x34542e685ef04d6))))))) (q (q (q (q (q (q (w 0x1d9c4eb8b9b03b6 0x3cfc18086671552 0x50c4c988d1114e 0x19b436686c70726) (w 0x11e43da447d88f2 0x11e6366847d1252 0x11f615d82ed124d 0xbb223fc6cd0d8e)) (q (w 0x11fc1c9899301c2 0x11e633686c708f2 0x264c1d0810705d9 0x11e448783930d8e) (w 0x1b1c366847d0cda 0x113c146800885db 0x354a23ec90f08f3 0x120e1b4847f86ae))) (q (q (w 0x264c243c2ab1065 0xda45ab81db1b96 0x221c432836d114e 0xbb41b78515053e) (w 0x122e33684830726 0x195408684cd01e9 0x1ce4384845b04ba 0x243c0f381ff1352)) (q (w 0x2cc45bc87690ed6 0x24ec1808607141e 0x2f5207ac04d0726 0x2f222dc66d0726) (w 0x116c2eb81db01ea 0xa7c443848b129a 0x229c47d88650a2a 0xda424183930286)))) (q (q (q (w 0x19b41ab836d06de 0x3d617682f105da 0xda41af81bb07d1 0xbc20a1c0f50d82) (w 0x220ddc0f50d82 0x108419b82ed8446 0x6ec1ab8f1e87d3 0x10860a1891d0286)) (q (w 0x25b40ce83cf08b1 0x116642c88ef10f6 0xdbc1ab866d121e 0x175c210829f0376) (w 0x11e407a86c10a2a 0xd5c33388ee88b7 0x20ba22dc45b0376 0x2f140ec8d75099a))) (q (q (w 0x6d428382371c62 0x2e6c4798b5711d2 0x275c4d487390e52 0xc0450787670ed2) (w 0x212c43688e7033a 0x145414f83570cce 0xdb41b7800f0d82 0x116c33680f50376)) (q (w 0x372c47941b58842 0x19a411bc84b10da 0x14541ab81b50bae 0x108400786c1053e) (w 0x3d40dd836d06de 0x19b423e845b0cda 0x6d41ab8ac2836b 0x3d436088330376))))) (q (q (q (q (w 0x1b0423f82f0836b 0xbc41ab874e8377 0x108607a86c1053f 0x21fc18086071661) (w 0x62e1c4886d0316 0x2b0c11b866908b1 0x6ec00784210bae 0xbc428a835706da)) (q (w 0xaac1c4890f10ee 0x1b040a181b50742 0x191a07ac66d01ea 0x1a6c34c8143877e) (w 0x6d63908ac30556 0x1aec232814315d5 0xe8423c41438556 0x15ca210c90f0377))) (q (q (w 0x116628c80090f3a 0xcdc48785cd0315 0x3b94111844f0bf6 0x1a140f780090f3a) (w 0x11643368825036a 0xcd411187ae8317 0x3ec083836f0712 0x38476540fb8316)) (q (w 0x306207dc18b01f6 0x8da07dc0fb07fa 0x19b434281ef0282 0x173413587248317) (w 0x1140c542378e22 0x62c022884a8317 0x84411d818b846e 0x8de07d81b501ea)))) (q (q (q (w 0x3d407d82ed0315 0x8ea07dc237036a 0x108411b80fb05da 0xc0470d40fb8cda) (w 0x3d400980fa8317 0x2207dc1b50d0a 0x8ec69d80e90d4e 0x3ee07d817906ae)) (q (w 0x9e20dac3bf0925 0x345408d42378be2 0x9ae07383e88237 0x1d3c07d42798712) (w 0xff6750886285db 0x14ec66b8d5110cd 0x17f4348442181ea 0x1d9c3b689d7001a))) (q (q (w 0x62c237893319ae 0x227a227c0f50356 0x219c44988070002 0x3d418c8421089e) (w 0x28c42140018c92 0x50c07a800110c6 0xb4c06381bb121e 0x34ec3ce84e303ae)) (q (w 0x19b407d82ed02f2 0x181c65d40018816 0x210c42e88450602 0x10840c540a390c6) (w 0x140c4b9896d1136 0xb4c00080a30356 0xbb407a81791a76 0xff40fb40018286)))))) (q (q (q (q (q (w 0x9e42058001104a 0x607a866d0286 0x147411d830509e5 0x50c009800101c2) (w 0x88c19b400181ea 0xf1c004401381d2 0x10a2009c2ab0026 0xaac00980a389ce)) (q (w 0x31cc33488fa81f7 0x19b41c9817912ea 0x11407a41438002 0x23446a888a6808b) (w 0x25320ddc66d0726 0x261c2b5801b0562 0x23ec09688650376 0x243c443853b008a))) (q (q (w 0x264c0a183a10712 0x446888a701f6 0x3d4336840b0726 0x1161af8c7a8003) (w 0x5e402280011415 0x33041538eca8287 0x11422188f507c6 0x3a408380f506d2)) (q (w 0x39c2022c51901ce 0x67c15788911ac6 0x21c448b84cb0da2 0x1140e8892714c2) (w 0x407a84fd0a32 0x11607380e9018e 0x23940bd807f0e2d 0x249c077887118e6)))) (q (q (q (w 0x39c022822f03a2 0x2bac00080f5018e 0xfa2022c3e90286 0x116022807f89ce) (w 0x52c2cc849d0345 0x7fc39387b7029a 0x2e6c74b87f90fe6 0x118416989210c0e)) (q (w 0x2482077c0c71036 0x249c07a832105a6 0xe2443881d10556 0x4022835f065a) (w 0x177c07788908287 0x19b41d0890f0cfe 0x21c429d81d1033e 0xaac49380f50712))) (q (q (w 0x29840eb832d0652 0xd7c0a1891701d2 0x245c28c8001008a 0x1141af80010286) (w 0xd7c000822501df 0x1fcc3db8ed7008a 0x249c13b89211736 0x4022835f0556)) (q (w 0x117c48b40ef81de 0x21c40cf853b01de 0xd7c1c4892703a2 0x3d400080450556) (w 0xe4c09688fa8003 0x102400540458cda 0x1ec4a040ef86ae 0x3cc064811080f7))))) (q (q (q (q (w 0x3d606481e881e7 0xdfc19984430f39 0x4b658988828223 0x109c10d89f30459) (w 0xae469d85f3083a 0x19b401183750002 0x8e19c840b090a 0x45a0a1c14f082d)) (q (w 0x17ba08bc50d0e32 0x18042ae87710096 0x52e01b80528097 0x147401b80390015) (w 0xe4c44388251086 0x2e06188710cda 0xe4c43883690295 0x2212061c66d110e))) (q (q (w 0x21d20a6c4090c0e 0x1ca422a8213188a 0x4748876903e6 0x1b0c360887106f2) (w 0x30c421800b10ce 0xbe20bdc1a70b9a 0x5ec2e6882b0d5e 0x13ca0bdc1a70016)) (q (w 0x68e41985430652 0x14540d183df1109 0x1f342d08b110872 0xbd439b87391506) (w 0xbdc30581f910e2 0x21d40a5800106d2 0x21fc0d388430c6a 0x68e005886702f6)))) (q (q (q (w 0xde44428d2d0001 0x1b0c36086bb10e2 0x219c0bd887f0346 0x5ee06188430016) (w 0x536005814d10cd 0x2c43381fd1131 0xca0d1c87100a6 0x3a24065817709ee)) (q (w 0x3a3459d8bc503b2 0x21d4026850d15de 0x26a40d5830110e6 0x11bc3b487290e72) (w 0x2212019c00b10ce 0xcc15886bb010e 0x11bc3b389a713ae 0x21cc40181a310fe))) (q (q (w 0x2c43380530672 0x175a019c84310e2 0xcc3608515032e 0x5ec1ae80c306ae) (w 0x22d42fc80ee810f 0x219c043887f029a 0xcc36080530016 0x5ec1ae80c306ae)) (q (w 0x21c1b7814a810f 0x18fc27085a8810f 0x3be04382f08187 0xa8a034c069034d) (w 0x357c433414d8d82 0xdc02980010016 0xdc240805282ef 0x21d20bdc17710fe)))))))) (q (q (q (q (q (q (w 0x1dac3848be71dba 0x221c36188711d22 0x21c0bd88430cbe 0x14c000860f05ee) (w 0x219c0bb887f006e 0xe4c438417b8016 0x1b043668197910e 0x3bc0bdc66d02f6)) (q (w 0x134411887a81df 0x2f9c3e687290996 0x5ec33d85d910ea 0x3bc0bb887f010e) (w 0x14c00082f70c1e 0x3be0058867006e 0x19f4077860d1085 0x3be043866d02f6))) (q (q (w 0x30e30085cd0185 0x3bc2e685e50c01 0xdc029817710fe 0x1aec0cb40ef810e) (w 0x3bc442866d0d92 0x2c099886682ef 0x78443a855d10fe 0x210c000808705e2)) (q (w 0x5ee0a5817713ca 0xc043c48c910065 0x69c02688711046 0x1834421887b00d2) (w 0x219c0bd866d0996 0x21c6d084fd0016 0x21d2005c0ef110a 0x21c6d0800b0a32)))) (q (q (q (w 0x21c17880ef110a 0x2e09680d502ee 0x1f12019c7c904e5 0x3841f44069811a) (w 0x132c285846a810f 0x3be68a82d281ab 0x166410281f11a65 0x146c08c412d8b36)) (q (w 0x176049805c8233 0x9ea0bbc6cb1169 0x1c243f2870d18ce 0x24320bdc4390fc6) (w 0x13bc11f41978676 0x48c694860319ea 0x1f9c3ee873f1506 0x229a0d1c60b03f2))) (q (q (w 0x69e00088d11a96 0x261c53d8be71299 0x1fd43db8709034e 0xbdc307839f0fe6) (w 0x69e00088d1114e 0x69c4c983b1020d 0x1b3443b41a786d2 0x2c1d78a088377)) (q (w 0x35220d3c1bb034e 0x39c4c8800b06d2 0x1edc6a541bb8016 0x264c0ecc39f0fe6) (w 0x234445380010d92 0xec42768f0283d3 0x19f40ec899303e3 0x446888a703d2))))) (q (q (q (q (w 0x6ec4c883690816 0x19f420581f083e7 0x183c75f41f186d2 0x25340f8899303ef) (w 0xda4000867b0bb2 0x3afc76e894c83e3 0x7c436489930c1e 0xda400081f3130e)) (q (w 0x25320f8c1bb1322 0x43078ebf04ee 0x2df42d2832e83e7 0x7cc4c983b118b6) (w 0x369a0f9c3690816 0x111c4a688fb166a 0x76427e8993058a 0x261c0fc81e90cfa))) (q (q (w 0x6ec0cf81f103e6 0x234445382f706d2 0x6ee08189910002 0x3242998d370511) (w 0x34cc25d87410e02 0xb3c0ee85ed0ee6 0x984150806d087e 0x341419e85a10246)) (q (w 0x1c8c0fc860b1622 0x1ce43b38a830e8e 0x78c3b587090ed2 0xcac2d640c985ee) (w 0x176413b8445153a 0x14e42ff80f483d3 0x2f9c5ac8d9f038a 0x2534265801b0a1a)))) (q (q (q (w 0x1eb406481db03d2 0x1db44d487390e12 0x20fc0f187690ed6 0x264400082f71276) (w 0x24a40d588d1114e 0x361c5f3401b8376 0x23c4c9860f1d22 0x229c17b8277129a)) (q (w 0x23e073800111a2 0x17c40ef8d6b0b7d 0x28340db8673066e 0x146422c824512de) (w 0x1ec4603894d11f6 0x264c59783bd0aa2 0x39c04789871a5a 0x6ec494801b0016))) (q (q (w 0x264400088d1114e 0x25345ea85c68037 0x1b1c05e8679149a 0x2972047c5150d0a) (w 0x117405382a9092e 0x10645078d9f0f22 0x1cdc3e58d1b19fe 0x23c4c983df0ece)) (q (w 0x7e400d82f7107e 0x264446888a70002 0x29e1b482f0811f 0x23c05ec92902ea) (w 0x72047c01b1322 0x1f2469d801d97aa 0x234407382771dca 0x76772801c81eb)))))) (q (q (q (q (q (w 0x283c3b48bd71911 0x2534026801d06ae 0x446888a705ee 0x7a405e80f50016) (w 0x264400d808f130e 0x6c24088648037 0x16144f2401d9322 0x21940d382bb06de)) (q (w 0x2644000801d0036 0x23c6e18760811f 0x11400e89870c16 0x6c43281a70576) (w 0x234445389910002 0x4e07080128037 0x2a00dc0bf0035 0x9ac005401d838e))) (q (q (w 0x23e073800a808b 0x11da00dc01b069d 0x183c5f340bd8996 0x1fe434440bf85ee) (w 0x69e2a2800a81eb 0x2a0dbc6c705e1 0xeb40da41bb871e 0x71606d800a836b)) (q (w 0x71e297853b09e6 0x77e00d865f0985 0x58c0b48251168d 0x25b432f860083d3) (w 0xe3c0f441f186ea 0x2c06d81bf1aca 0x25120f4c52f0a76 0x197c53f80c303c2)))) (q (q (q (w 0x30e00d87f70f5a 0xdd430781e90d16 0xdd4061868683d3 0x5841ce8b468187) (w 0x24405b80ad0202 0x84516847500ce 0x36c0df8d65025e 0x14ec005402186ea)) (q (w 0x8629781c70042 0x77c01081e90185 0x1a142b5801b03e2 0x404160823a8043) (w 0x109c09781290046 0xdd40f0810701c2 0x165400d865f0296 0x84342856b03be))) (q (q (w 0x8e1c98a188043 0x6c4e983750cda 0xb9a010c1cb0042 0x8400d866d0726) (w 0x4244b940218a3a 0x2a641ba89d30042 0xe4c50c83750a3a 0x235a010c01b0cda)) (q (w 0x19409440678d92 0x2b60e0800a80cb 0x30e0108525045d 0x211206dc05d0be5) (w 0x385c36182f11d7e 0x3afc07841098036 0x4243508021108a 0x183c1d7800b06d2))))) (q (q (q (q (w 0x228c00083b1114a 0x82c00d41099572 0xda40848895089a 0x3a084cab91146) (w 0xe4c00d88a306de 0x4a655c81091122 0xe4c0e5c00f0035 0x77e55c81091122)) (q (w 0x120444f8e9b1d2d 0x4a455c88a303be 0x6a60d4801a83bf 0x77c4528189001d) (w 0x22441c9801b0252 0x42655c88a30212 0x35dc71a84cb0a29 0x1e52094c895113e))) (q (q (w 0x424735895d07de 0x1b0c226812883bf 0x4a6704836903be 0x2c8c7a482370771) (w 0x77c28a8129114a 0x4241b4822f0d86 0x2242094ce090002 0x19b47048129001e)) (q (w 0x12d2007c109020e 0x1e540cf853b03ae 0x31c07380e90016 0x1c9c19988071126) (w 0x1b344528b9b0ff2 0xbac08388450d92 0x77c44f810905fa 0x3c17d889106d2)))) (w 0xe78002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711589932),(1,140200014946461),(2,139098422247448),(3,8412580081103282741285),(4,1327236),(5,1277980),(6,71282001449572276923670720557107847188),(7,1121495824292249640),(8,139100503080984),(9,139100368871468),(10,6085386449600359341903236829511696),(11,58035265456556974279745576),(13,2080894),(14,106113677393948),(16,17047691417),(17,12885942392),(18,7969822202239789465736),(19,125357748953229),(20,7121271958905895845984),(21,7084238822330750910504),(25,1139536612759625909),(26,162738995732487),(27,53),(28,118759403888793),(29,106115154387097),(30,1661881593176129561),(31,9298028307393767505964),(34,103366240075804),(36,4612122903328390881305),(37,616564265711157629992312275046),(39,9740205143287027277828),(40,21762362033678585266511876),(41,16711581748),(42,1135043453593100324),(43,136351723749416),(45,1116958682647953433),(46,7969898769482647806097),(47,828762948092756070),(49,9187509983536232071320),(50,5192831706969406513737127857127561),(51,1139547608412856473),(52,311994441502579271313374969862),(53,900812294652559497),(54,90673421170501635002310673),(58,176478394810404),(59,16643981367),(61,60450977016729465528754201),(62,86321394720812),(63,121508652818476),(64,86321126219820),(65,1211510086036922372),(66,918813498284212269),(67,103366240968748),(68,69218124444912921037054054),(69,18858582104),(70,1823983139865886726),(71,12147925020),(74,69827041959960),(75,563016480384589849),(76,70729171052466017311842349),(77,869299193969451110),(78,12986944727638819971089),(79,11678236816),(80,140754467684396),(81,139100838600748),(82,29015916919841163728584713),(83,1153058406757998688),(84,3925075450783719799298179654463236734967873542),(85,140754468815036),(86,88520954478620),(87,824257699197952052),(88,98962019614745),(89,66498889928031742979252372),(92,9150454358654260805672),(93,105563317854232),(94,4612122918173677035561),(95,13577366641534864564265),(96,8560262142083443753063),(97,1121506821087338649),(98,16644489336),(100,2048763550286114379647491600752646),(102,1072086601833347569394869575686),(105,10201587736),(106,12101609101239591141384),(109,65289410719602952218288230),(111,1139497022286987309),(113,12886376512),(114,1657393389731446829),(115,9482747949711001870376),(117,15828301780585942802505),(119,125906229305388),(120,136902151176288),(121,84628054391811776824156179),(122,28992053356),(123,2150175607069896720337866078683142),(125,16980025388),(127,10604445847),(128,12215107735),(130,869294244086382616),(131,136901815607449),(132,103915996905512),(135,15975344274331910086692),(136,614076294861685644914402197548),(139,29319845655344686706098184),(140,905324142563500185),(141,1062978170289299500),(143,824258248886706329),(144,7969817698090406297748),(145,1333121018059104294),(146,4464503914742172352537),(149,534850550051423518200377278596),(150,881445952694904966762341744646),(152,1414164371814473757),(153,3726679192188379013145),(154,139104932602037),(155,29319661151887798518882312),(156,9445872512800162021496),(157,534850550051491080441796223129),(158,846779545357148316),(161,5030582332149313157293274827784236),(162,4612140908381051625480),(163,37782658542157598305034269),(164,16644243480),(165,2039988),(166,1148554806526419040),(167,102815277228076),(168,139098422452248),(169,125907571646617),(170,175928370536465),(171,105564190449728),(172,16979828780),(173,231453976010793),(175,68727597629485),(179,9335174023512826839104),(181,1139536614571647020),(182,20771378172080639769551529881188368390),(184,1657380193578623017),(185,28253265956),(186,1157562001888378944),(187,139104060186720),(188,12148056108),(189,933478426925484945019106885705),(190,824258248953725061),(192,130855306838118),(193,1657384043010170897),(194,911155002332892111136480370727),(195,869299193969549478),(196,1148557009912004761),(197,4612140932571649613856),(198,4464508418341799698457),(199,14966841441),(201,9408956453870396514344),(203,139101173710892),(208,7708107968794144530410048858595334),(209,933444874880131195147416608809),(211,14831845404),(212,7484843007132322883705306477887517),(214,14462684238689358585862),(215,842273747377504358),(216,12282405033),(218,16980484140),(219,139104932528224),(220,125905155678252),(221,106115556016156),(224,88521223381088),(226,10268876828),(227,7969876229490519842909),(228,9150657042629000495206),(229,6198790625187055804456),(230,106113677860960),(231,1441205211435065375),(232,1121501872478748696),(233,7084274890716363227233),(234,95668317380752),(236,4612140935319086506013),(237,1144039662563557476),(240,136902688047206),(241,1441205211434975261),(245,4649119985813453864985),(247,9408974450673028759577),(251,4612122907726437392409),(253,4612140917728041345065),(256,563003284097703961),(259,139103590490214),(260,4464548963384440496153),(264,99516876611628),(265,41376927454870847589478084065042301030),(267,9298019303495060914296),(268,92919806599212),(269,855785096552423587),(272,77380587557302184426528949),(273,99516876365868),(275,1474612),(277,202317387923503),(278,8412471993069535789101),(281,163424709428498568361369796612),(282,32644576194284596244955153),(285,136901345706137),(286,140754468774076),(288,125906363687014),(291,69288544831582403414149754794883096582),(292,100616656707686),(293,100616522457190),(294,100617059360870),(295,13577943179263451447337),(298,97318054649901),(304,1657385142790234153),(305,9335169514963517505580),(306,495451488710402089),(307,1441205211434917905),(308,77378373754336014710923415),(310,1139516820879220884),(311,12080971816),(314,29016544167688114276597769),(315,1121522214786998420),(319,68726255484964),(320,16912908412),(321,100617462030484),(323,76170960743384612085202989),(325,140754468479020),(326,103366643703852),(327,129204093214764),(328,129205167022124),(329,1117023015084687404),(330,10201538584),(331,9150648035978360823976),(332,1053937981793255469),(333,1053944579064422445),(334,1031434827734229094),(335,1153058405952053344),(341,139100905971756),(342,905323042246492313),(343,106390084249003342497554457),(345,1711436585059000412),(346,60755643707594021924831328),(347,6936768498718703976492),(348,846777347407552660),(349,1121501872479477824),(350,13423247432),(351,4464607515127935672361),(353,563003284634574889),(355,8032705742153564118512365650313222),(356,9187528012779423596647),(361,125905088454700),(362,1117018613817319544),(364,7379517376985113370756),(365,106114550341728),(366,100067035119783),(367,1121522213579038868),(368,136349642842136),(369,127558718095404),(372,125907034874009),(375,1441205211434950681),(376,140754199969888),(378,10920801280799883427865),(383,1031445275443667077),(385,9150400301163202388088),(387,1153058406757900384),(388,572013784303247401),(389,98966247776308),(390,42540326380601299624570971657908453420),(391,136347495350312),(392,106114751537196),(394,900812295524974729),(395,495233748711197223085636001940),(397,544988885588189209),(398,1134975283939188809),(400,4612140935320965455897),(414,107605466447052119063502884),(417,6087970520014258511897),(418,92919000907830),(422,900786452437868616),(431,106115557138476),(449,21542936664),(450,100065759666200),(451,101167217844377),(452,103915996815404),(453,103916399468588),(454,1139541010738053164),(456,1474681),(457,8523808833),(458,614076294861685644913328422956),(461,106115020169369),(463,1711436584387452957),(464,103916399665196),(466,7416419880028502917256),(467,9298010295745849294893),(468,77380439960805206656229479),(469,9298023808194401501229),(470,139104127393836),(473,130307497500716),(474,139100905775148),(476,1067481769849749549),(477,130307900350508),(479,139104127639596),(480,1135037413930401837),(481,1116958681976741911),(482,229254952755241),(483,1139510222467006508),(484,1058450378654703660),(485,106114751643692),(490,1040449),(491,4612231009513542885417),(492,105556404969513),(494,851283137400242204),(495,1878069770868596777),(496,139101174407321),(497,1031430429889437740),(498,1873533181865730073),(499,1139516820744904867),(500,103366240927788),(502,869295345544495148),(507,9150616486041823117432),(508,125907840032812),(511,131403116503085),(513,15906676780),(514,1139536612960788524),(515,1139536611148349484),(518,1116992224464142380),(525,846777347407683628),(527,1135043460841013357),(529,100066833408040),(530,1058437182904361004),(542,1441187617906696224),(544,1153060608599924780),(548,97318121750572),(553,614073272288819131567825911852),(555,129757741097004),(558,1657393387718156329),(561,1139531665762648108),(563,13909241388481083113480),(564,1139547610291904681),(566,136351657033768),(567,1441205211434917913),(571,563000536325267497),(575,1121501872748142656),(576,136904567070873),(579,1153060604975251500),(580,7646924037826171134836402452373512),(584,11843264599019292565545),(585,1917132),(588,16644374568),(592,128452353245149422426816524),(595,140754468577477),(600,29319845722921223789608992),(601,229254952820781),(603,12148088985),(604,4464440864347389198361),(605,32039854976034099578814468),(608,4612140908381051625510),(615,9445872512797074456604),(616,869295345544495252),(617,114912724066400),(619,114912455172192),(621,3726679187790869372957),(626,240188175608678257885429604377),(634,99517144965268),(636,56826413320329801267052684),(649,14564270176),(650,16711884896),(651,14563876960),(656,119310501748832),(657,136903761535072),(673,16980353120),(676,121509793472608),(677,139103053258848),(679,309516143387771241327747211289),(682,1135028615823720545),(686,1153058409173942374),(687,1891547580375212057),(688,1117020814115668071),(690,140202699120736),(691,14966571105),(692,17047478430),(693,1157564759123951713),(694,887277853317308452),(702,141302211256416),(703,130857454583910),(705,141302076940384),(709,1157563659343888481),(710,9445732885817342558304),(711,24763605028),(713,9445723876418527690848),(719,127556637737062),(729,1657385143259996201),(730,905319193217540233),(734,131407277252710),(736,1071984267951915110),(737,130855172620390),(738,128108474212454),(739,136904835670118),(740,9187550514281664790630),(741,136904835407974),(742,136904835899494),(743,128108473950310),(744,1049464070926041191),(745,140203773485158),(746,140203772993638),(747,1153058409174204518),(752,1062975417483550822),(754,127558718529717),(755,1148547663123529830),(759,1121526064956604518),(761,869295343665283174),(765,8560181062994285052006),(770,1153058406086811750),(777,1711436584656314445),(791,824258248953847960),(794,140754200109158),(796,855784545454309478),(799,136904768544952),(800,1153058405952594022),(802,139654017663150),(803,16980459741),(804,16912449639),(832,9297978736455878959163),(833,1153058407294771353),(839,229256563884124),(842,2693463350283608498201),(846,828761848245592197),(849,2031719),(850,14056873874120342052872),(851,828762947690102886),(852,3726535061606871859208),(855,8560181062994285076582),(862,141304359002208),(864,141304358969440),(866,141304358510688),(869,141304224292960),(870,141303955857504),(872,1121499673456353443),(873,120959769190533),(879,65968618583418913472311265149333946376),(880,1031432078150107238),(881,125907571744870),(883,292763115857412128),(887,3481897),(889,3547417),(893,3219725),(896,1751925545827958790),(898,3088713),(899,824258248953856148),(900,3481969),(901,1121515066820468838),(902,3514697),(903,855784546662424678),(904,1121522214451314790),(905,1117014211945234460),(906,16912449657),(910,3514649),(914,15705350341),(915,3547421),(916,3449161),(920,1121522215860740198),(922,1121500773102198886),(924,3449129),(927,3547433),(929,3219755),(931,3416365),(933,130857454600294),(934,3547437),(938,2629913),(941,3547445),(942,1062975417483559014),(943,3383611),(944,1121506820281802854),(951,3547457),(952,77682671442750254937022566),(967,130848729391143),(969,7121289988698977632404),(970,92369849450536),(971,12148088997),(972,106114751733918),(974,12148031637),(975,101167217844372),(976,125906699329684),(977,125355198283876),(982,3514721),(985,138550679928953),(987,3449189),(990,1139541009127276584),(991,13221798050),(992,10872717398),(993,85837127659278206108901395),(995,1031424932129742981),(996,15369412773),(1000,138549337817212),(1004,544988887400390688),(1007,3088753),(1012,55617303037778584380014728),(1013,1153060608398893261),(1015,21542969389),(1016,125356540371044),(1021,1337637815584137257),(1022,2693463350283608465428),(1034,129757741654118),(1036,99517145055385),(1041,99135717629535929439035400),(1044,262470491963644309505084358662),(1045,140754200092774),(1046,3726679192189721223193),(1048,109961364316249),(1049,140754468438112),(1052,2804112281281264459785),(1054,1072086601833347573243160272902),(1056,262470491963644302907209203716),(1067,1121517266648899732),(1069,140754468773984),(1104,8620291507129364616734062768422916),(1114,140754468831328),(1117,544988885588221977),(1119,136901345747092),(1129,10367507070271575629856),(1131,1153058407294967961),(1141,7121271974842505527324),(1142,2031743),(1150,100617461989529),(1151,4612172460518357205021),(1153,1116958684258836505),(1154,7416419872882147139732),(1155,846777897163497621),(1156,103366241099924),(1159,12483231802),(1165,1031434278112927846),(1194,855787295844008087),(1198,125906229436456),(1227,83571004678233),(1229,106389051204313617468227613),(1230,12986944725439058542621),(1233,1121515067961417897),(1236,3449113),(1239,3449141),(1240,1153060608667033781),(1245,3481957),(1247,136905037226185),(1252,1153058409375244457),(1253,1153058409375260853),(1254,1116992224263053432),(1256,12080840728),(1259,3416445),(1261,1657385142522028080),(1265,169331569106985),(1267,75264044828565527350116380),(1270,208922041360492),(1272,103366241058973),(1276,101167217803417),(1279,140754199969881),(1287,1441187617638162457),(1292,12885942336),(1293,1139516820946329748),(1296,138555109589116),(1297,68726859595824),(1298,129757741351061),(1301,4612122919274464084000),(1303,136904768397465),(1308,127558718529700),(1310,12885893184),(1313,140754199969941),(1318,1153058408301519029),(1319,833265447134494760),(1321,7416419879478747119752),(1322,990910678432129177),(1323,1153060607593291957),(1330,833258850064728116),(1332,127558718398628),(1336,12885745728),(1339,136350314561656),(1340,16912449591),(1342,105565331071040),(1345,3416421),(1348,1139539363417817152),(1356,1139547609419489464),(1363,544983937785921568),(1366,4464440855001540362265),(1371,140754467790941),(1373,12215287860),(1382,136902688121001),(1385,136902688047273),(1387,6936804533563372503126),(1388,10920936398135492943908),(1392,6778429485),(1397,1148557009912299708),(1400,9150431803264070909976),(1402,139102986403949),(1403,13577375654783446949961),(1406,756671264362012712),(1407,495451487905120301),(1408,9150611980239077974053),(1416,13577258555143807836205),(1423,127558718136453),(1426,4612172460517820334105),(1432,4612172442925231693872),(1435,562985691509088301),(1436,206716306792473),(1442,4464508400198784040980),(1445,855785096552456355),(1450,84628054328766330044620820),(1451,1153058409174204617),(1453,68726255165485),(1457,217891955536857465156974854152),(1460,1441187619047448601),(1465,1630311),(1466,125907840041101),(1468,2398292924906760044552),(1471,4464548963384440520733),(1475,4464508408995950936100),(1478,103366442524825),(1482,4464548950738714468377),(1485,25502392421),(1486,12986944727637813362713),(1498,855785096552505513),(1499,68727597793368),(1500,68727597736024),(1507,1121500773102297238),(1508,10920927384338698674184),(1517,84628054391824420939399176),(1523,1657384043010400304),(1534,1491065),(1542,1121499673456353428),(1547,1026932878649893001),(1552,815244452360814616),(1554,12215083159),(1555,846777347407683732),(1557,1121502422705283220),(1563,3023145),(1564,163284725137456),(1570,12101501001654193168409),(1571,9298280537558256238664),(1572,9297992278594801811496),(1573,1441187619047579689),(1574,202326044966960),(1575,12080046132),(1577,1062977070777671843),(1580,16912474236),(1581,1157564209166270528),(1582,99516875636776),(1583,99517145063468),(1585,32644244116880067526000648),(1590,208915598680155),(1594,1121523865061089461),(1598,7221275663808132390701008557531177),(1603,101167352037528),(1604,8539350060386844633490081508958216),(1606,128656552132660),(1607,1139541013222031412),(1614,1153058409375342775),(1616,10920801280799883444249),(1619,1657385142790397997),(1629,4612172460517820334109),(1632,1135006622973657132),(1634,846777897162473512),(1636,128656552034344),(1638,1139539363417735222),(1640,1441187618846269481),(1641,1441187618846138393),(1649,869298094457921684),(1650,1261056276323049479),(1651,11806488200064876781609),(1652,1153058409173934249),(1657,869298094457921700),(1658,1603340847750127651),(1660,100067638714420),(1663,175926223028265),(1666,10920927381589449711621),(1667,4464508418342068133913),(1674,125906229436460),(1677,1441187617638129681),(1686,37782658542144952042070041),(1689,22972247214591635689095172),(1693,1121496924677243028),(1701,1603350193598996521),(1705,12886392896),(1708,68726255165481),(1711,68726255099945),(1712,99517144965253),(1716,32644797613767974040477737),(1717,463926290647719977),(1719,15302312036),(1722,84628054184646193965113349),(1725,1153058408301600951),(1727,1121522215793655977),(1729,4612172442924023521305),(1734,4612046342135866564640),(1735,76473708499928707739582492),(1740,4464548955138103312413),(1743,10920801290145732263961),(1748,1711436585126076507),(1750,74961850415803443956621432),(1751,84628386433217747979804692),(1753,1044961021121700003),(1756,1785067463312683745274795909128200),(1760,32644797613767974376046633),(1765,4612140917726631927833),(1766,15975209156996300570649),(1775,13422813256),(1777,3984951627467314274345),(1779,102816686710941),(1782,1603340847750225961),(1784,129757943210201),(1785,100067638763572),(1786,544983937786036265),(1787,10604470301),(1795,1153060608600219836),(1800,563003284634599469),(1803,140204444229785),(1804,572025879401390128),(1808,1121523864054440089),(1812,127558718357541),(1819,136902688022697),(1824,7969822201690503454856),(1832,175926222757905),(1834,1067482317055287450),(1840,208915598762085),(1845,1031427681110368419),(1849,1139547061073256568),(1862,84628386370172851560062996),(1864,11806353092075116109849),(1866,68726725320740),(1874,68726859538480),(1879,25502392365),(1885,37782916796574630708224025),(1886,8560320693825260920996),(1887,4612172460518357049369),(1889,828762948092846143),(1897,101167352037535),(1901,195719848173613),(1906,1638599),(1912,1117018613012013176),(1941,824258248618221716),(1944,1031427680908894356),(1955,140754468577468),(1971,106115490029721),(1976,6087718304690961907720),(1986,32644576126734451198951449),(1987,11073986661),(1990,6936804533563036999813),(1998,105565330923584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2467962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec44881091855 0x39c5218001001e 0x3c17d889106d2 0x3e000866d121e) (w 0xcc4074813d0f29 0x3c08483331bce 0x5c0e58890801f 0x5e336835706d2)) (q (w 0x3e0848107001e 0x25c1bf80030015 0x211400788a30816 0x22441a884228007) (w 0x3c451800301cf 0x27c40054003914a 0x6c1ea80e68253 0xe001800f1146))) (q (q (w 0x2292073c3931249 0xdc67c413d9b82 0x75e51e89248397 0x77e2248219056d) (w 0x37ca09ec13d11f1 0x2fc49341e9806e 0x14c46e41f1922e 0x7fe10d87be83e7)) (q (w 0xd1c1a4824d03a9 0x13e414881de83ab 0x29dc2a480810926 0xe2c0a781c10286) (w 0x33418f800b018e 0x3d441b89370eb6 0x228c3428595083e 0x39c00d8d590326)))) (q (q (q (w 0x20f43fc40cd924a 0x3d61e7868902da 0x3d44878b5b0199 0x6c20f8d5903de) (w 0x24dc2ca80e7124a 0x1f02066c685106e 0x40c41840f581d2 0x36e28d80da8287)) (q (w 0x17da0a7c0e90459 0x1034795416d85ba 0x5a60b4800a8327 0xcd20c9c0e10325) (w 0x8444fc41c18606 0x2cc20e0c40d0382 0x49a0efc98f083e 0xc040ef41ef984a))) (q (q (w 0x179c147800883bf 0x16bc08d84450ac2 0xdac14985ab08ae 0xd9c19380e70036) (w 0x243c0ef80870382 0x249404383a10556 0x23dc0e08a4f06ce 0x12440f140878326)) (q (w 0x2cc447b411b85e6 0x2bac0ed4193924a 0x8743c941c19306 0x34406f800a83b7) (w 0x77e1d8832e81bf 0x25b20acc1590015 0xdc46c42058cb6 0x83610687a28417))))) (q (q (q (q (w 0x112210cce170041 0xa1400a42259da6 0x33440d688290df6 0x5620c819b04ce) (w 0x2a0d6c3a30015 0x17fc00a422f8716 0x78c0aa81cf1052 0x5617d841107a2)) (q (w 0xd220e7c299072d 0x8de1a8818704d2 0x118a11fc6bd0035 0x341445042458a9a) (w 0x1bbc180846f1b3e 0xf4c09842519a36 0x132c307894a8263 0x3232133c6530c9a))) (q (q (w 0x9a61df82ab075a 0x532135c51714a9 0x1b8c0c0427386ee 0x25633680948303) (w 0x82043c001010d 0x3a40be41898312 0x9e6000840c82fb 0x8200bc36d002d)) (q (w 0x9cc010414d829a 0x2261ac80888043 0x2d520f5c39303d5 0x173402542738a22) (w 0x9ee21a84ba8097 0xe52142c2f70921 0x4229428f8002 0x44600081108523)))) (q (q (q (w 0x6a0d4c2fb0351 0x1aec00d42938d86 0xa9e35f801a8547 0x6a154c3fb0035) (w 0xfc400d42b18d56 0xb061f5801a856f 0x6a162c5d50035 0xfcc00d42e78802)) (q (w 0xbb61fa801a85d7 0x6a17cc5d30035 0x1b1400d42fd8d82 0xc162b2801a8607) (w 0x6a18fc6b70035 0x1ad400d43278d66 0xcb6358801a8657 0x15a200dc6b90035))) (q (q (w 0x1a84322433b8d42 0xdd6350856a869f 0x2a06cc0d90015 0xedc0054377875e) (w 0xe2e1de800a86f3 0x2a1c7c5510015 0x6f400541bf837e 0x70e0e1800a837b)) (q (w 0x2a06bc0d70015 0x204005407980f2 0x5760ae800a8103 0x2a03ec07d0015) (w 0x152c00541b38366 0xe761da800a872b 0x2a1c4c3890015 0x584005416382c6)))))) (q (q (q (q (q (w 0x2e0b2800a82c3 0x15520b2c141074d 0x5040e943a38282 0x5060a083aa83a7) (w 0x1a7a1d3c2e7013d 0xcb21c6c38f071a 0x9620c7c327031e 0x3b942e182311872)) (q (w 0x213c02683d90996 0x17c46294259922e 0x15fc2fd82e5069e 0x2722172c5cd0b3e) (w 0x30dc130434f8bbe 0x15fc11886310246 0x35c09743ab8b3e 0x18c418f405980b2))) (q (q (w 0x13cc2c18b5681af 0x111428c8a6902ae 0x111428c80c10bb2 0x12b41d140c18bb2) (w 0x26fc534815709e6 0x59c22285d90182 0xd8c0c440c18a32 0xc7e53885ca82af)) (q (w 0xc7c33d83611aa5 0xe3c34d431f98b6 0x59c333873086c7 0x59e336803703e6) (w 0x132c3278631031d 0x1ce43e68c5b0a2a 0x182c1ec81d105ea 0x418f80071122)))) (q (q (q (w 0x2484336803703e6 0x67c1c7418f82ce 0x44c06384f30a86 0x13407c850716c6) (w 0x168421c818f123a 0x1cdc39e8a830e3a 0x1c1ec81d105ea 0x2484305831f1122)) (q (w 0xdc0f9800102ce 0x35a431a418f8cda 0x2484305818f122e 0x7cc00083d902ce) (w 0x224462d866d006e 0x29340714167863e 0x59c4728c5b0a32 0xd5c538855c831f))) (q (q (w 0x321c2de8258875b 0x248400385d10c16 0xd5c4e581b7075a 0x55c0c780e30002) (w 0xc7c448816711ca 0x7820abca1918b6 0xe7434d416788fe 0x6de154801a831f)) (q (w 0x14746a9836100bd 0xac42e4425994e2 0x1814124873506ea 0x29c439880e28493) (w 0x170433b8c868563 0x8c4119863111ca 0x192c00c80cb0332 0x44c08a825b08d6))))) (q (q (q (q (w 0x1c5c39b87810f96 0x206c0fe8235048e 0x132c77284fd122a 0x24843038a710a2a) (w 0x1340ab89270562 0x14744278519122e 0x7e46e687d48033 0x7cc00081f107b2)) (q (w 0x146448b866d0032 0x248428a851d109e 0x224200cc1570562 0x248200cc01904b2) (w 0x22444938d590562 0x6407c88e50492 0x29c428e884f123a 0x14640ab85151dca))) (q (q (w 0xf6464487cc8197 0x7cc000835703e2 0x924448804d0196 0x29c400c80f911ca) (w 0x245c772891d109e 0x13f428c851d0a2a 0x1a9200cc1570cda 0x2484065cb9b009a)) (q (w 0x31d42e385cd122e 0x74400c8157124e 0xb9207cc00107b2 0x24842eb81751dca) (w 0x249c00c8461028a 0x41ec825302ae 0x1fec12f40f981f2 0x245c3718921000e)))) (q (q (q (w 0x94c0ab892701f2 0x2e6a07cc00107b2 0x248400388a10fea 0x11c02189170dc6) (w 0x183c0e880f9009a 0xf641298157124e 0x32c48b40f98002 0x55c49381d102ce)) (q (w 0xbd2065c00107b2 0x318c39f84391c52 0x134265850d0faa 0x183c0e8891703e2) (w 0x41ec8157124e 0x44c10980628227 0x32c49085cd18ea 0x94c15d801901f2))) (q (q (w 0x3e62838bda8197 0x30613b80c1011d 0x23945268e1902e9 0x74400c8ebf0cce) (w 0xf640ab89270c1e 0x44e06589170002 0x44c04782df1f39 0x2482060c0cb0182)) (q (w 0x55c49380c11abe 0xc840ba40c18002 0x249c3cf808f0cc2 0x19f448e81d102ae) (w 0x35fc49089a3122e 0x224400c82bb002e 0x13ca00cc0e30182 0xc9a060c1c5034e))))))) (q (q (q (q (q (q (w 0x37dc1cb40cb8552 0x4562f8874a8227 0x2a0a2c01903ad 0xec4578400b80fa) (w 0x10ec250407d83e6 0x1c630b853900e2 0xcaa0abc2b7064d 0xbac04f4167856e)) (q (w 0xddc219417585da 0x275c4f64199803a 0x75e013816883a3 0x7c6047838907d1) (w 0x9ea119c08f0665 0x75c0604235892a 0xe5c0488df683af 0xadc1818430848f))) (q (q (w 0xd7c660832e8493 0x96e38a898e84b3 0x96a158c219131d 0xbe43a5425b8432) (w 0x170a15dc5ab0782 0x2ce20b6c2f902da 0x35602680d50e0a 0x7aa16fc037044d)) (q (w 0x23a406481eb8cd2 0x1c24588892b103e 0x2442175c2ef0ed6 0x131c03842ef8d02) (w 0x22e0458d7480e3 0x5f60be8b4b0fa1 0xab4529817f0201 0x4661b580610232)))) (q (q (q (w 0x1e8a0bfc3cd064d 0x38479582230422 0x674092889e8423 0x21744b680011306) (w 0x260c3f881f10422 0x1d545b441258002 0x2d2c07683cd021a 0x89413880410696)) (q (w 0x1e7442e8243033a 0xd4c38380c701c2 0x317c00089830fe2 0xe240944211824a) (w 0x4960928c5f0422 0x6440e38475025d 0x86a094cd8d08ee 0x4bc11685b505ce))) (q (q (w 0xb9c0ff41c780b2 0x6f408e809f08f6 0x2dcc09484c5038e 0x199c479811f0242) (w 0x25143b085251c42 0x40c04a889f0586 0x26140a68125066a 0x23c1b783330716)) (q (w 0x71c0ae84f2823b 0x14bc42b41218a4a 0x4844a284cb08ee 0x23cc08f821b0f7e) (w 0x227c08e83cd079e 0x49419a8103012a 0xccc1c58985029a 0x19b4487808f06de))))) (q (q (q (q (w 0x75204ac31913ce 0x4760de809f05ce 0x162090c3ff068d 0x2e3428d86d302ba) (w 0x4a6102898280b3 0x8741064095812a 0x23c27a809482bb 0x242c59b8984812b)) (q (w 0x57419b81ad0716 0x756047812511e6 0x23c0ea815d0e0d 0x254592885c83ab) (w 0x183c0ea889f05e6 0x19a44794095824a 0xbf45268d6e83ab 0x260c1c980950a2a))) (q (q (w 0xe2c1c781c0812b 0x8142058095130a 0x7061548348812b 0x3cac1aa81ff04d5) (w 0x2d2c3d141ff81c2 0x8144c183571ac2 0xd5c10d823a841b 0x16f2108c2051306)) (q (w 0xa8c4e583270752 0x44a10ec357068e 0x1fe43a682a104fa 0x26140a0860f073e) (w 0x1a7419981e7043a 0x83410887a301ba 0x10541e68bc701fa 0x254205814d034a)))) (q (q (q (w 0xd5c09282fb0726 0x261207ec2051306 0x1d9c4eb839f0312 0x254092814d01fa) (w 0x3f6102898306ae 0x25145f38ab70961 0x26141518a4d0a32 0xbec1c98503073e)) (q (w 0x67409282051306 0xbf41784189812a 0x1dac4eb87090312 0x21740ce84190ece) (w 0xbec1c9809501fa 0x8144c18357024a 0x2564b681d512da 0xcb419382ed0acd))) (q (q (w 0xda42768a9881fb 0x295c50d80951242 0x25449086c906d2 0x1e8c0748792824b) (w 0x25449086d102ba 0x3afc569894481d3 0x86442e80f10c1e 0x24841b480e906ee)) (q (w 0x40928985012a 0x18dc149867c81d3 0x251428c81e10c9a 0xe7c3fa8709017e) (w 0x183c04a892106d2 0x4074889f05ee 0x8ca074c125130a 0x24841b480e906ee)))))) (q (q (q (q (q (w 0x24841b480f1012a 0xadc11b4095812a 0x35e2ab80d681d3 0x124a072c7df01c9) (w 0x146c02e40f185f2 0x148403282b480bb 0x2dc18a4065839a 0x82c04a8128824b)) (q (w 0x4a60ba842e812b 0xf2a050c23f0141 0xb04195842f060a 0xa34040800882bb) (w 0x8bc0d381c502d2 0x4fc0054081815a 0x7140eb400b834e 0xf2a0c4c1a70a2e))) (q (q (w 0x10cc21681d585da 0x81615483c883af 0xc1a105c175064d 0x2ed416d420d8606) (w 0x59a108c2b706b2 0x67c2724167860a 0x88e14988d6843b 0x4fc238802702c1)) (q (w 0x164c33c83050102 0x69c0e280c10b1a 0x9e29182fd015a 0x9e0138b5b0129) (w 0x2540138d591145 0x2061b7814c804f 0x19340b782cf0149 0x1f2c20c812304be)))) (q (q (q (w 0xf7c0fd87670e6e 0x29617981f90c2a 0x21c04089251146 0x40c04a802703e6) (w 0xdc0f888ca804f 0x145c2b680c0829b 0x2540a68615000e 0x4fe09f8160800f)) (q (w 0x53601381f10721 0xd5408f81c7065d 0x42406c865d111a 0x62404a8b5b1116) (w 0x29444581090a2e 0x9c003814d16b6 0x1e0568103012a 0x63a00cc0191249))) (q (q (w 0xb3413a4027872a 0x97c12b8cff0832 0x1d5c4d786ef0ed2 0x40c0fe89e30602) (w 0x25404381f30032 0x9e11f8026815b 0x2b600380ad114a 0xe540a6c38b0d35)) (q (w 0x2044c78161847e 0x2540568ae103e6 0x1c38a40ad800e 0x5341c84007815a) (w 0x2b4003823f072a 0x2b601b81f2800f 0x534056416f83e2 0x21220c7c23f072a))))) (q (q (q (q (w 0x2ee20fecd5903e2 0x7f40f88d590162 0x7f604a800702de 0x237a112c00510c5) (w 0x7f4117c03703e2 0x29404a4027804e 0x1fd43b7825083fb 0x18540fc86890ff2)) (q (w 0x6401381fd012a 0xbd456c8c4683fb 0x10e42d087bb0e7e 0x23c1ab84f311f2) (w 0x19e401b81f30c16 0x69c17e851505e2 0x63c0fe898f044a 0x7e4003801905e6))) (q (q (w 0x28f4003c095004e 0x10f4085825e831f 0x2941ef87670e6e 0x29617981f907ae) (w 0x29416f81610e29 0x63c04a8027000e 0x222c0078498800f 0xae2003c007006e)) (q (w 0x4841cb402781b2 0xa82052c0cb0552 0x1d343db819318fa 0x1d143fc87f306aa) (w 0x10404681a1025e 0x97c0c88195059a 0x1cdc72884190246 0x7e40fd83df0ece)))) (q (q (q (w 0x3840438937106e 0x356430381f30102 0x292046c5170602 0x23404a40a59bee) (w 0xe44046c145000e 0x4860bc8f2a8217 0x3caa0b0ccd11051 0x42c0708bfd1f0e)) (q (w 0x402046c095011a 0x644093812f0682 0xc141e68041081e 0x1cfc196832704be) (w 0x124c3dd85f10ede 0x9ac21c84a70b42 0x182c11f8543116a 0x384043898f03f2))) (q (q (w 0x25418080ad0102 0x1060468517028a 0xf340ff40818722 0x7e403a8bfd1896) (w 0x20cc13582690872 0x1c5411f8543116a 0x23402080810632 0x7ca020c145012a)) (q (w 0xe8408840759ab2 0x18c417e83268103 0xf34507826110c2 0xf7c0fd87670f96) (w 0xce4598890f0102 0x206303830105be 0x2182046c6310195 0xf9442540cb9b06)))))))) (q (q (q (q (q (q (q (w 0xbc4000835707be 0x32a080c6070196 0x181c040810105fa 0x51404a804105be) (w 0x372c14a4081800e 0x1040038081012a 0x22843b54081828a 0x1064023804d0086)) (q (w 0x182c17981f90d52 0x263c11f84868197 0x25416f80cb0002 0x1040408225033a) (w 0x1c52080c007028a 0x40404082df090e 0x42c11f87148217 0x67406581010102))) (q (q (w 0x5140208081044a 0x52a003c007012a 0x12640038041801e 0x19740154007800e) (w 0x23da015c0190cb6 0x2442040c98f019a 0x29941c340cb835a 0x8402b808103e6)) (q (w 0x15e0038253012a 0x2061c4808f051d 0xdc0f9800100ed 0x7cc000830e819b) (w 0x1c12980cd006e 0xbf400b82f0819b 0x2b840f98077002f 0x1c1298095019a)))) (q (q (q (w 0x5c18740cd80ae 0x15c066803703e6 0x7ca02bc00704a6 0x284066c09515c2) (w 0x28600384b700ae 0x94c05081eb0009 0x160a28057000e 0xc3c01080170159)) (q (w 0x160038253000a 0x5e1a98907184d 0x89c04083890835 0x19740d888ee8043) (w 0x1c00282df0cb6 0x40438860800b 0x15e181815c800f 0xc141e5800b0251))) (q (q (w 0xc0c28a80570b1a 0x1400e81bb034e 0x58c23981ee8017 0x7140c480c10b26) (w 0x1400e83030a2e 0x7542194057834e 0x2c02b837d061a 0x740dd81f10606)) (q (w 0x59c1e5400b800a 0x6ec00582b7085e 0x2e002801d0606 0x10b418b81250fd1) (w 0xd9c197819900ca 0x15e1bb801d01b2 0x196475836911ed 0xa42518473182d))))) (q (q (q (q (w 0x7141ad80c10b26 0xa60d3801d0a2e 0xcda040c303014d 0x21e2f48ee50d5e) (w 0x134c19b802d0109 0x144c2c984f309ae 0x25242a78086805b 0x263c47b8861005a)) (q (w 0x15c0b480811146 0x2b41bb808f01d2 0x25400e800b034e 0x2b2005c0050606) (w 0x2b200ec0050102 0x7403b402d800e 0x2161af80e880af 0x1d5c4dd8ded0129))) (q (q (w 0x2c040f980d1064a 0x1418188f7010a 0xb402b841f1146 0x292005c01d0016) (w 0x10c4216816504aa 0xc0c0e6835b056e 0x21e1828df680af 0x228c4c78d5f0015)) (q (w 0x1974005c095003a 0x7341b381d6803b 0x17ca050c35f0606 0xd6c12483110cb2) (w 0x2840e68037118e 0x2742050c00b000a 0xc0c050884b010a 0x357c050c01d000a)))) (q (q (q (w 0x357c04a40a5812a 0x42402b80288203 0x223415b835b085a 0x1418181cd014a) (w 0x2c14a80a1003a 0x15e18c82808053 0x27c05b85171c81 0x15c46f818705ae)) (q (w 0xd6c0e6843104aa 0x89447c8303056e 0x1400e80a10052 0xa65fe800a803b) (w 0x21401b80b1176d 0x1418186070052 0x40400e800b012a 0xa608480e8803b))) (q (q (w 0x7432e888d04de 0x7600580050606 0x2e00e87150015 0xc3a00ec20d12e1) (w 0x94c00e820d0cd2 0xc3a00ec0050016 0xc0c195405780ee 0x765fe801c80ef)) (q (w 0x1da042c005056e 0x8441248799060a 0x14042801d06b2 0x17c41dc400b8016) (w 0x20ca00ec6991e8e 0x1de00580050606 0x228c0f986951291 0x1dc1d880ac810b)))))) (q (q (q (q (q (w 0xec41c880050016 0x16005800500ee 0x313a005c9e3118d 0x1f9c3ad800b13c6) (w 0xe4403a80948017 0x1de6af800680eb 0x28603a809517fa 0x252052c51b038d)) (q (w 0x482058c07500ee 0x71c4a040b781c2 0x13f4280850b023a 0x18541eb86591976) (w 0x3cac05880b705e6 0x25408f80e106aa 0x1d40508145000a 0x28414a80768143))) (q (q (w 0x252a03ac09500ea 0x199c6258761050a 0x1de47c898f05de 0x252c39c8ad903c1) (w 0x6b40f1811b0ed2 0x7e417988f900ee 0x1de4c7836f020e 0x8b40de83a70435)) (q (w 0x3847958059014a 0x2c441e287ca80b3 0x263c1b780591296 0x2540028077023e) (w 0x123c04981ce80b3 0x4bc1d181d31bee 0x8b43df801f09e6 0x1640a082170436)))) (q (q (q (w 0xdbc03b811f1e56 0x1c4c781070a3a 0xa040708005012a 0x1c5403a8863028a) (w 0x166137801f80ea 0x4240708c5d066d 0x38415c846c80eb 0x211402c8109001e)) (q (w 0x34b40b7401f803e 0x166202cc005012a 0x36a42bd82b3046a 0x143c005866e80ef) (w 0x70415489548017 0x24e01b810307ba 0x39843098cd302c1 0x24c4648d1b18da))) (q (q (w 0x40c1c088cd0016 0x1dbc1eb866d006e 0x1bcc67287dd13ae 0x143c0d5866f0fce) (w 0x16428783d703e2 0x7c0a28005012a 0x6ac0c580948017 0x51400580050a76)) (q (w 0x20c039400b803e 0x2a0c15285a1067a 0x1d9c02380430e8e 0x182c7c2846f16f2) (w 0x10e0fc82f30356 0x249c0028095045e 0x12023c00b003e 0x237c000898f0636))))) (q (q (q (q (w 0x2c00f8927006e 0x20ec49c80470192 0x1404a800b124e 0x25c047400b803e) (w 0x3c00188a30666 0x229401b888b0212 0x1400f81030016 0x7e1ce838c8017)) (q (w 0x1404a84db03e5 0x5140ac80478722 0xaac02240598016 0x1c009815080e7) (w 0x1cda009c00b00b2 0xb4441c8bc90966 0x984152819b0992 0x1d24625841902e2))) (q (q (w 0x182c0b987690f9a 0x140f981f905e6 0xe440a280950026 0xeaa023c145008e) (w 0x3b9458887d5021e 0x2540fc89490bd2 0xf3c059890e80b3 0x1eec3b78411079a)) (q (w 0x13cc19b84390b42 0x363c47b80590a36 0x23c0a682a310c2 0xbcc002860b071e) (w 0x25400981f9028a 0x2c023838b0632 0x20e32e81a280b3 0x24e32c82650cde)))) (q (q (q (w 0x23bc04782b90021 0xe2c04985010cba 0x4c0a2800500b2 0x11e0058047012a) (w 0x1d0c38081310511 0x77402786f70dea 0x193416585ed00de 0x1b415082a50246)) (q (w 0x1d7c3a387390e12 0x1d9c3b4876b0062 0x106408d8b790eca 0x182c0d281f905e6) (w 0x4c0238005012a 0xaac03f4013828a 0x7cc00082ab04c6 0x62023c00b006e))) (q (q (w 0x10d42d040438086 0x1d9c0188a830192 0x182c02181e30d52 0x254180804703f2) (w 0x4c00c80050356 0x9ec0f6859c8063 0x2a243ec85eb1082 0x10e40d89150a5e)) (q (w 0x34cc19b80c704e5 0x33d42cd859903ce 0x3cc021869f0bf2 0x2a0c3f386f31336) (w 0x2674045881b0fba 0x143c33787e50f5a 0x38c155891d033e 0x1404a800b003e))))))) (q (q (q (q (q (q (w 0x1dbc23780310026 0xc4287866f0fce 0x193200fc013000a 0x182c33787cd0106) (w 0x7c17b815b0cb2 0x25400980310a1e 0x1044514013800a 0x1d4445401f8026)) (q (w 0xc60098845006e 0x78c06c82b90845 0xbec33787e70ede 0xdc4458afd0212) (w 0x1400f8031108a 0x1b7a00fc0131122 0xb1c06780510152 0x2a9c3e1800d07a2))) (q (q (w 0x8144478b6919a6 0x2e7404e8cc90bd6 0x26743de869f0a5e 0x1dbc37987270f5a) (w 0xce433787e70fca 0x224c0888073048a 0x2c0d58103100e 0x3c451850f0212)) (q (w 0x1400f80371116 0x228a005c0131122 0xdc445800f1176 0x4c00f800b1122) (w 0xac427400b800a 0x143c5dc400d84a6 0x14005800d0032 0xd12006c927012a)))) (q (q (q (w 0xe12009c65b0cba 0xa5200fc08f0e0e 0x4e005802d0026 0x16a015c53b0d21) (w 0xdc12981f30002 0xb404b8020805b 0x4c01b81030016 0x263a010c00d000a)) (q (w 0x237c016c0010cba 0x104a018c021006e 0x3124383879d1d86 0x1f9c3b7803111f2) (w 0x317c0d582530cde 0x44c7850f0016 0x84006803711be 0xcda006c013000a))) (q (q (w 0xb7c62f82ab0146 0x1e7a006c00d0016 0x293c009c00b011e 0x86056800b04a6) (w 0x6b44878b3714f1 0x2182018c08f181a 0x94c010803103d6 0x2b400c800d0016)) (q (w 0xc3c1b680128043 0x2b400582530042 0x860578aba8027 0xdc01080d909e9) (w 0x143c5db40218016 0x343058927109e 0x840098095000a 0x212418582088063))))) (q (q (q (q (w 0x804610801e8083 0x218a00fc0370082 0x84018801f1176 0x4c006800b000a) (w 0xe2c04789088027 0x4e009800b05be 0x7cc10181a50dcd 0x4c0068005012a)) (q (w 0x12dc005401f8722 0xa8c1a74021803e 0xc402d88608063 0x2c00f802104a6) (w 0x218441689488063 0x214c0d48b108083 0x1e7a021c62f05d6 0x19f427e80430f3a))) (q (q (w 0xc4020836d0546 0x1400580950042 0x8600f8013001a 0xbec71b8cbb131d) (w 0x3400580950c16 0x8400f8013000a 0x252447f898e8063 0xe628e80388083)) (q (w 0x218c4a5803d1621 0x10401c8cbb05f6 0x84018860b05f6 0x34002800b012a) (w 0x7a010c01f0026 0x502018c00b0232 0x1c2400b8ca7011a 0xac32e87f51096)))) (q (q (q (w 0xc40a8858b10c6 0x34005860b172a 0x254336801f0026 0x218a00bc0050042) (w 0x214c0a8850b028e 0x8400b8b95096e 0x2c0028095003e 0x2e0a28013001a)) (q (w 0x2412006c2930d05 0x4e1b881bf038a 0x1d6c19180c70749 0xdc41018edb0f76) (w 0x206200bc03b00c2 0x1fcc3db859b03ce 0x7cc03e898f073e 0x4c0068103002e))) (q (q (w 0x94c30580050016 0x10b2006c659012a 0x23da009c2a706f2 0x864451401780ce) (w 0x35ac10c88f6803f 0x4c02a401f803e 0x7c15b835b0446 0x19640df81f30406)) (q (w 0x4e006800b012a 0x7e45180671149 0x2bfa00bc0170279 0x263c15381570c62) (w 0xbdc6b580170446 0x1edc3f9839f003e 0x19640f9860b1db6 0x2c00280950026)))))) (q (q (q (q (q (w 0x1741054013801a 0x4c15383b1003a 0x3a544c740178016 0x3445181f9002e) (w 0x182c00580130186 0x2b2006c659012a 0xf8400540138cb2 0x4a00fc013002f)) (q (w 0x228a010c00b0736 0x4c010800f801e 0xa4c1d440218cb2 0x1f3405f402b8016) (w 0x25244c78d4b0f6e 0x84129802b0cb2 0x140068013003e 0x208c4b9400d812a))) (q (q (w 0x7e32c80cc8027 0x19f400484ed03b5 0x3c1b283e70172 0x7c1d882a714ae) (w 0xc6403240218016 0x19ec164867c8057 0x2c153803186d2 0xe46b488f68073)) (q (w 0x254010825305ee 0xec407489b10bf2 0x86005801f054e 0x8201cc1c302e9) (w 0xe421940218cb2 0x10b201cc3770856 0xc4c3cc81750366 0xe61bb83650072)))) (q (q (q (w 0xddc01c82930171 0x3dc42c4039801e 0x192c11585710c66 0x1eb426580710306) (w 0x1fd43fb88530e12 0xe7c29d834f09fa 0x21443ff88630cfa 0xc3a01ec60b10c2)) (q (w 0xadc0be40418cce 0x4b2021c36511f2 0x132439387b70f86 0x3aec3fc87f3103e) (w 0x10c1cf853b0642 0x19f41a784fd0cce 0x182c1cc890f0082 0x3c1b2803d033e))) (q (q (w 0xc8447440478072 0x1041a786670086 0x3c1b28039007a 0x10201cc04701d2) (w 0x263a01cc0390526 0x8e426080318062 0xbdc1bb80e90056 0x7c010803904a6)) (q (w 0x254002800b001a 0xf40ec8030807b 0x7c010803904a6 0x254002800b001a) (w 0xa4c6af898e8063 0x1404a80390062 0x8400f800d0016 0xadc04d400d8cb2))))) (q (q (q (q (w 0x15bc0d1866e803f 0x1f3422e85b30cba 0x7e430a815b04fe 0x222c00f81ca8043) (w 0xdc066800d0016 0x18c40ab8cf8803f 0x182c0ad87cd0b66 0x8446f4031854e)) (q (w 0x2c002801f0062 0xdc04a80cd001a 0xec400e80fc803f 0x2c00282a7003b) (w 0x190402b4031803e 0xa4c02b4039801e 0x7c006800b0072 0x2ff415b870e8073))) (q (q (w 0xe4005800d003e 0x33cc125814e807b 0x223415b818719c6 0xe401e81090cba) (w 0xe600f800d0016 0x7c00580170561 0xda42e3867a802f 0xa4c153898e807b)) (q (w 0xd8c615898e8083 0x10400f8377011e 0x744c740438016 0x7c0068005007a) (w 0x1201ec00b0082 0x7600f800b003a 0xadc0c385bd064d 0x67c4b98db911f2)))) (q (q (q (w 0xda433d89ff009a 0x744c7894b10c6 0x5c0208043007a 0x7c006800b000a) (w 0xe417b809503f2 0x21847c28948802f 0x2546af8038803b 0x143c5c34017802e)) (q (w 0x61c12d823110c6 0x197401888f9056e 0x2540fc801f0016 0x1400b803905ee) (w 0x3401c80170042 0xa2a006c005012a 0xa04006800b054e 0x11041af80aa802f))) (q (q (w 0x7e006800b054e 0x7c005803f10c5 0x112010c00d002e 0xd443d9403186be) (w 0x96201cc001131e 0xcca01ec039011e 0xf40cf8b45018e 0x23e415b834901da)) (q (w 0x842878039005a 0x41af801f131e 0x340058005002e 0xb7c018800a802f) (w 0xd7c7b3401f801a 0x3416f8007052a 0xd9400140218016 0x5c3428005198a))))))))) (q (q (q (q (q (q (q (q (w 0x2c00682df06be 0x1c5a016c0210206 0x31c4b88daf0d1e 0xd7c1f4853b0c0e) (w 0x3416f80010016 0x8400f8017012a 0x9e41f64031800a 0x401888f70073)) (q (w 0x2e005800d05be 0x22c3038b9d00ed 0x1eb400f853b033e 0x1f743f28a8313ae) (w 0xb4005850f0cde 0x25400280170042 0x12005c663000b 0x1b24452400d8cae))) (q (q (w 0x5e0f0863506e6 0x2b400fc3b10171 0x263c00283930032 0xb618480948043) (w 0x2732010c0050042 0xd4413680db0d4e 0x2b4010800b11ee 0x141c98019131e)) (q (w 0x14331830e8043 0x2540108d5f0063 0xf632f80048043 0xe4c00c8021002e) (w 0xb40024017800a 0x7841b480ac805b 0x8400283930032 0x7ca00bc017005a)))) (q (q (q (w 0xf45ad81e106d2 0x6404a8021002e 0x133a00bc0050726 0x378a010c6cb06f2) (w 0x2524265803105ee 0xb604a860b002e 0x23dc1ad813b0675 0x73428b858d0016)) (q (w 0x94c00b8085044a 0x842a186cb0062 0xe4c00c898f005a 0x1b2c2a18a57000a) (w 0xe4c00c898f005a 0x18c40e44021800a 0xc2412980171d4a 0x1404a803105ee))) (q (q (w 0x3d456b40218042 0x198462c83b107ce 0x2b40108369001e 0xb600283930032) (w 0xaa018cddf0009 0x13f402f884b055e 0xc42658af70e16 0x1fdc38487ad0016)) (q (w 0x182c10c8eaf0fea 0xe4c00c8369002e 0x254056800f0042 0x1902005c005005a) (w 0x3c00586cd0cbe 0x141c98019015a 0x5c6ef400b8042 0x163c0b8402d800a))))) (q (q (q (q (w 0x2c0fc802d0996 0x4d44a5402d812a 0x6401681f3002e 0x5e01080050726) (w 0x5c08281330129 0x6401681f30432 0x1400580210726 0x1b3405380ac802f)) (q (w 0xe4c00c8021002e 0x2c04a8d5f000a 0x263a005c0050cae 0x40624017832e) (w 0x8632e88e68033 0x62016c0371199 0x140f4800d0016 0x8c01c80ac8033))) (q (q (w 0x64006800b000a 0xaea005c3e3000b 0x173c10f85ad0896 0x22006c0050dc6) (w 0x1e840024019853a 0xe604783770063 0x3abc1f480ef0009 0x50c33787dd13ae)) (q (w 0x3abc1af80050dc6 0x50c33787dd13ae 0xf60e580050dc6 0xc200cc0190009) (w 0xf4062403f811e 0x10e7488a3c807b 0x1468a85cf05c5 0x1141698290808b)))) (q (q (q (w 0xfda023c0051a2a 0x157a027c005011e 0xcd4063810d1352 0x1b8c4a4804d033a) (w 0x249400688a3009e 0x2d8a028c0050046 0x13402881e71206 0x67437183c31292)) (q (w 0x228c1bf82f3009e 0x249447b8047001a 0xf45fe802303e6 0x97201ec0050206) (w 0x13462286310f1e 0x11e17b894b04ce 0x212a01ec03d1441 0xba4002404f85c2))) (q (q (w 0x2aec01e804f00a3 0x15632b8022809f 0x2ff40034057809e 0x12003cabb007a) (w 0x6b401840598dc6 0x1d3400a890f0063 0x14ec29b85310ede 0x132c05f84770faa)) (q (w 0x5b42d1857e802b 0x1c94772805b85f2 0x145c02c84b70182 0xb74089405d800a) (w 0x18c400d8181060a 0x1c24625864d079a 0xbcc3fc87f50ede 0x1c9202fc0050c1e)))))) (q (q (q (q (q (w 0x17c4f6826b00b6 0x183c02c84b71dca 0x1d9a02dc00500ba 0x3cc467f8dad03a2) (w 0x16c4878141079e 0x183c00a851700ba 0x249447b89491146 0x1c02c8bfd106e)) (q (w 0x52407084b700ae 0x1401e8abb009e 0x1417488de800f 0x252c18e8df4809f) (w 0x12dc452805907b6 0x15e4c7892710c6 0xafc318817f1be9 0x249c4c7858b0a16))) (q (q (w 0x16bc0b6872480b7 0x15f4135405d800a 0xc9c2bf801b0b46 0x1742fc864d0c62) (w 0x37d43f183cd0e12 0x3b9428287c90cde 0xc0402c894b12e6 0x16c00284b7114a)) (q (w 0x252c027892700ae 0x218c25b8059114a 0x1c47c88df131e 0x25740024007807a) (w 0x13e0848cf3007b 0x1202bc5d90009 0x16bc002405b8bb6 0x1862d5800480bf)))) (q (q (q (w 0x12032c4510009 0x187c00240678896 0x1be1d9800480db 0x12038c2150009) (w 0x83c00240738452 0x1de2d6800480eb 0x1203ec6190009 0x2c7c002407f8776)) (q (w 0x22e64780048107 0x12046cd7f0009 0x39cc002409399d2 0x25e7358004812b) (w 0x1204dcb750009 0x81c002409d87f2 0x28e39280048143 0x12052ca390009))) (q (q (w 0xb5400240a7880a 0x2ae17f80048153 0x12031c0630009 0x1f2400240af9be2) (w 0x2ce38880048163 0x1205bc6e10009 0x173400240b98aba 0x3062f78004817f)) (q (w 0x12061c5c50009 0x178400240c98fd6 0x33e2408004819b 0x1206cc75d0009) (w 0x22400240db8b9e 0x38e23480048113 0x12076c7c70009 0xa5c00240ef8bca))))) (q (q (q (q (w 0x3d6703800481e7 0x1207bc8150009 0xa1c00240fd84ee 0x40e77880048203) (w 0x12082c2210009 0x8f400241079236 0x4360b580048217 0x12087c1b90009)) (q (w 0x115c00241118806 0x46620380048227 0x1208dc24f0009 0x12c002411d8426) (w 0x47e75e80048097 0x12019c0330009 0x904002412182a6 0x49679880048247))) (q (q (w 0x12093c17b0009 0x60400241299b66 0x4be5128004825b 0x12098c2e50009) (w 0x2a4268400590b6 0x195c3538133939a 0x1c4004413586a2 0x38407684d10277)) (q (w 0x4d60038227026a 0x2c14a814302bd 0x1cc004413d86a2 0x92c09e8132828b) (w 0x22099c2b7030e 0x92c00c813301da 0x89c09a82b7030e 0x1cc03b4133800e)))) (q (q (q (w 0x1c43e8413580ca 0x2ce20a3c4d1027b 0x5260a1804d0912 0x218c07080ed028d) (w 0xbdc02c894b0292 0x22402783510016 0x1c1138133131e 0xe1a98002809f)) (q (w 0x41c01e81090661 0x4a400c40038006 0xc604780308033 0x274044c4250925) (w 0x3b409d8f2a8267 0x1bc02f414781c2 0x3ca037c0a30926 0x5e4022806f00fe))) (q (q (w 0xc1c18042808b 0x4fa001c0590286 0xbc03580b50122 0xc1400d404380ca) (w 0x170c126833f013e 0x26c03c810105f2 0x3b9414183350086 0x19404781a700b2)) (q (w 0x6e01880090162 0xbc14c824700d5 0x124c04c84af035e 0x395404381b6805f) (w 0x24032802f05f2 0xcdc0a082a901e6 0xbe00d80590506 0x1e740228003028a))))))) (q (q (q (q (q (q (w 0x3ca001c055052a 0x6747b840318222 0xc400a801b005e 0x21844a48301009a) (w 0xc41b8925061e 0x16419c879d0506 0xbe414d400380aa 0x4940d6812d058a)) (q (w 0x3943374015811e 0x4241ec812d0c62 0x1640a181250506 0xbe12580710266) (w 0xa6c15489550c71 0x1a9c0968329058a 0x10e125807103ca 0xbc02182f90259))) (q (q (w 0xa54038824b0266 0x1934318812c805f 0x54507876b0e12 0xc3c43083010c1e) (w 0x794099802f124a 0xce400180710496 0x632001c14700aa 0x263c43181f10286)) (q (w 0x5e447e88a5124e 0xcdc67380ca805f 0x79c3f3808f0ede 0x50c5568b391a0e) (w 0x3caa021c3011296 0x11607080ed027a 0x229401780430176 0x249c4c78059020e)))) (q (q (q (w 0x6c00a81e4805f 0x1c2412e80470462 0x1f943f1873f0e1a 0x2ce468381e70fce) (w 0x218c0a18aad009a 0x2294180898f1296 0xbc02c81070062 0x13c0018045124e)) (q (w 0x4c2001c007044e 0x18fc149804b0f2e 0x1e05f83690172 0x5605f811d00c5) (w 0x30403381150781 0x8c00680150166 0x28bc00380010cda 0x2fc09a813b017e))) (q (q (w 0x1c0778c74800f 0xc0298007817e 0x1da006c0370007 0x2200ac0d9024e) (w 0x1a14006401b80ea 0x860108936805f 0x354467402f805e 0xf1a018c88b1092)) (q (w 0xaac34f800909e2 0x34408b4043836a 0x134297838f033e 0x5c4518949021a) (w 0x195c0f980e710c2 0xbc02f8043008b 0x6d408980f70232 0x10c0bc80448087))))) (q (q (q (q (w 0xbc0da811901ee 0x18403e80a28087 0x17a022c0b701b6 0xbdc2658047989a) (w 0xc4467888b0872 0xbdc21c80468097 0x124a023c4cb01aa 0xe2c19b404f80fa)) (q (w 0x3da029cd07011e 0x25406c4061812a 0xde457a801c80cb 0x2140fa82f70e26) (w 0x19e0f988611146 0x184033810300c9 0x340738043005e 0x67c46940658cae))) (q (q (w 0xcdc063808f01f2 0x14341d889710ab6 0x7c0308949009a 0x3ac4b8406781ce) (w 0x7417a8af50e7a 0x1844a4806703ce 0x19400f83b105ee 0x39c43088f70086)) (q (w 0x5da00ec657001a 0x195c073801d012a 0x36c00a401d801a 0x5606d80830036) (w 0x2200dc02f0f65 0x44c0188439014e 0x6d407b811901f6 0x22c07b401f806e)))) (q (q (q (w 0x12a00cc0c30032 0x1c2400a888b0686 0x233c265866f0fc6 0x5600c801f132e) (w 0x42a021c7970089 0x245a022c2a70762 0x1c240228891008e 0x19bc05880530fc6)) (q (w 0x265c00c80150086 0x5614a8037003e 0x1200fc06d009d 0x6c00a8005847e) (w 0x3d409c4015803a 0x6e4c780410762 0x4dc04a823f1169 0xbdc00d892512e2))) (q (q (w 0x10c4a488a3009a 0x740f9801901f6 0x544c7886111ee 0x560108037005e) (w 0x274125810f0111 0x6d408980088033 0x43c2128c8c8037 0x3ec00d809d0496)) (q (w 0x760f3805e8037 0x1a7a010c12301e5 0x872017c38f06f2 0x43400b802f0a5e) (w 0x1ff200bc685036a 0x25240f9801701be 0xe4c07380610066 0x340088657061e)))))) (q (q (q (q (q (w 0x8200bc0150672 0x195c49b402f803e 0x640044017802e 0x2ce200cc1110226) (w 0x50c449804d08ce 0x10dc02c892b020e 0x24dc428802d086a 0x233a006c015001a)) (q (w 0x1c244ed811b01ee 0xbdc318866f0fc6 0xcc153888b02ae 0x6e287801b0246) (w 0x232c21c801d0971 0x8446780311116 0x4400d812301ee 0x7c00a8017001a))) (q (q (w 0x254010401b801a 0x34002801b03e6 0x3601b8015002e 0x1e00680070295) (w 0x292004c0cd0011 0x17c405740158d5e 0x18fc33f857f0ee2 0x5e05f835d193a)) (q (w 0x1b2433c882b0029 0x3405f80e3002e 0x3bc33c4015800e 0x54011814b0546) (w 0x3433680bf000e 0x24dc32d892e800f 0x72a001c0370006 0xc07d80ad01f6)))) (q (q (q (w 0x20c004400d8032 0x26001801f01b6 0x3b9406480f10afd 0xa9c003812101b6) (w 0x28400140158006 0x1a5c0b68646802f 0x5c772801f0006 0xc32b8015054e)) (q (w 0x9416c812a802b 0x5402a40198156 0x17fc16880688037 0xaf42658be70ca6) (w 0xd455384110336 0x1dbc39f870902aa 0x13f433787e70fc6 0xdec00381c50032))) (q (q (w 0x2400a8a7d05f6 0x6600d8017001a 0x645bf8d990699 0x540068a7d05f6) (w 0x1f40b6400d802e 0x342a68493002b 0xc00b8ee50012 0x1b402e40098036)) (q (w 0x12dc00a84930162 0x2402c8ee5000e 0x6c002801b0006 0xbc00140058006) (w 0x1600283910007 0xc0564009818a 0x52a001c0050012 0x1c00180bf145e))))) (q (q (q (q (w 0x1e5401e8f8c8007 0x77a002c109012e 0x1e1b3807301ba 0xb7a004c6590005) (w 0x199c001400d8072 0x5e32f8002802b 0xa00cc2930cf5 0x2b34031401b8d46)) (q (w 0x86400d800316e6 0x199c474401d8036 0x295c07a8ccc8043 0x1b2462c40238762) (w 0xb602882de804b 0x23dc149802305bd 0x202011c0170012 0x401188f903ee))) (q (q (w 0x23dc01588e91096 0x5c16f801d002a 0x2a419a40158012 0x2416f836701c2) (w 0x5600a8219002a 0xec400380970f81 0x1e16f836712e6 0x74006807b10a5)) (q (w 0xd440fb800a8047 0x34c00682df002a 0x94476400d8046 0x41462c4023801a) (w 0x23b40068023193a 0x9a006c2df002a 0x8e00a82df06ee 0x3616f80510019)))) (q (q (q (w 0xbdc51580d71445 0x74429819f0c1e 0xa41a882b70016 0x14ec6bd84fd0126) (w 0x6c14980e906ee 0x2f416f8015001a 0xa41a8800b0a76 0xa4c07483770126)) (q (w 0xb7c00a800d0036 0xa4c00c81050c92 0x3416f83510036 0x2522006c003002a) (w 0x1405e801d0012 0x34011853b0076 0xb7c00a83510016 0x1a002c00d0432))) (q (q (w 0xc00680050cca 0xc0c0b380fe800b 0xb7c1a882b70692 0xb400b8005002a) (w 0x1e1c5803e800b 0x16001800514e1 0xc16f80010d45 0x32840c28c448003)) (q (w 0x43f78e908017 0x2400288bf001e 0x3600d82df011e 0x10643b487290025) (w 0xc265804d0356 0x3c17d800d1296 0x23c00380fd117e 0x14000800905be)))))))) (q (q (q (w 0x16c08f40078036 0xb7c3cb836d011a 0x1c0248000801b 0x4a43ce4013800a) (w 0x5616f80fd00ae 0xc16f8d3b0041 0x2c00a82df0162 0x1dac39c87290e12)) (q (w 0xbec0038a0f0ed2 0xb7c006800f0002 0xc00d80050012 0x252c00f812e8017) (w 0x283c3b489a91d1a 0x2c063879d00e2 0x340078013002a 0x2416f801b000e))) (q (q (w 0xbec7084007800a 0x5442980050002 0x6004800710c2 0xc00886671095) (w 0x140008862800b 0xbf414f4001800e 0x6c16f8001002e 0x33c0a540018006)) (w 0x1b0002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h52 h56 h58 h59 h64 h73 h105 h107 h109
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2467962 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z881,Z1597,Z2758⟩,⟨⟨Z290,Z3975,Z290,Z290⟩,Z1028,Z1869,(R Z3103 u123 123)⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4053,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R u56 Z1200 56),Z2229,Z3382⟩,⟨⟨(R u71 Z739 71),Z4153,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1446,Z2468,Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,Z906,Z1641,Z2797⟩,⟨⟨Z334,Z3994,Z334,Z334⟩,(R Z1098 u30 30),Z1931,Z3211⟩,⟨⟨Z581,Z4073,Z581,Z581⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2267,Z3443⟩,⟨Z772,Z1531,(R (R Z2567 u52 52) u58 58),Z3753⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,Z944,(R Z1737 u42 42),Z2850⟩,⟨⟨Z386,Z4014,Z386,Z386⟩,Z1128,(R u101 (R u71 Z1999 71) 101),Z3296⟩,⟨⟨Z652,(R Z4106 u107 107),Z652,Z652⟩,Z1373,(R u106 Z2366 106),Z3517⟩,⟨Z797,Z1547,(R (R Z2641 u113 113) u123 123),Z3818⟩⟩,⟨⟨⟨Z187,Z3957,Z187,Z187⟩,Z997,Z1818,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u106 Z482 106),Z4033,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u71 Z1171 71),(R u106 (R u105 Z2145 105) 106),Z3323⟩,⟨⟨Z700,Z4127,Z700,Z700⟩,Z1429,Z2398,Z3610⟩,⟨(R u65 Z843 65),Z1569,(R Z2694 u120 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3900,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z885,Z1604,(R u56 Z2765 56)⟩,⟨⟨(R u7 Z315 7),Z3980,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1049 u5 5),(R u37 Z1880 37),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z561,Z4058,Z561,Z561⟩,Z1210,Z2233,Z3388⟩,⟨⟨(R u71 Z746 71),Z4159,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2482,Z3660⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3924 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,Z910,Z1653,(R Z2801 u120 120)⟩,⟨⟨(R u7 Z344 7),Z3999,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1107,(R u101 Z1937 101),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z595,Z4078,Z595,Z595⟩,Z1326,(R u37 Z2278 37),Z3463⟩,⟨Z776,Z1535,(R (R Z2588 u113 113) u122 122),Z3760⟩⟩,⟨⟨⟨Z159,Z3942,Z159,Z159⟩,Z952,Z1754,(R u56 Z2875 56)⟩,⟨⟨Z441,Z4018,Z441,Z441⟩,(R u7 Z1139 7),(R u56 Z2025 56),Z3303⟩,⟨⟨(R Z673 u30 30),Z4111,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1390 u89 89) u123 123),Z2370,Z3530⟩,⟨Z801,Z1551,(R Z2645 u123 123),Z3826⟩⟩,⟨⟨⟨Z191,Z3961,Z191,Z191⟩,Z1001,(R Z1843 u52 52),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R u106 Z486 106),Z4038,(R u106 Z486 106),(R u106 Z486 106)⟩,Z1182,(R u106 (R u105 Z2152 105) 106),Z3328⟩,⟨⟨Z704,Z4131,Z704,Z704⟩,Z1433,(R (R Z2434 u107 107) u109 109),Z3616⟩,⟨Z865,Z1582,(R Z2699 u120 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3904,(R u1 Z39 1),(R u1 Z39 1)⟩,Z895,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z320 71),Z3984,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,(R u101 Z1896 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z569 u28 28),Z4063,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1222,Z2243,Z3424⟩,⟨⟨Z758,Z4166,Z758,Z758⟩,(R (R Z1496 u89 89) u125 125),Z2486,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3928,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,Z1657,Z2806⟩,⟨⟨(R u71 Z363 71),Z4003,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1120,Z1957,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z602,Z4089,Z602,Z602⟩,(R (R Z1336 u89 89) u122 122),Z2332,Z3498⟩,⟨Z785,Z1539,(R Z2593 u122 122),Z3764⟩⟩,⟨⟨⟨Z164,Z3946,Z164,Z164⟩,Z966,(R u106 Z1758 106),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z452,Z4023,Z452,Z452⟩,(R u7 Z1149 7),Z2033,(R Z3312 u120 120)⟩,⟨⟨Z682,(R Z4117 u107 107),Z682,Z682⟩,Z1421,(R u106 Z2374 106),Z3563⟩,⟨Z805,Z1555,Z2677,Z3830⟩⟩,⟨⟨⟨Z267,Z3965,Z267,Z267⟩,Z1017,Z1856,Z3095⟩,⟨⟨Z496,Z4043,Z496,Z496⟩,(R u56 Z1191 56),(R u106 Z2161 106),Z3337⟩,⟨⟨(R u7 Z716 7),(R Z4144 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1437,(R Z2456 u64 64),Z3620⟩,⟨Z871,Z1586,(R u101 Z2729 101),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3908,(R u1 Z44 1),(R u1 Z44 1)⟩,Z902,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2784⟩,⟨⟨(R u71 Z330 71),Z3989,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),(R u37 Z1910 37),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z574,Z4068,Z574,Z574⟩,Z1288,(R u106 Z2263 106),Z3434⟩,⟨Z765,Z1527,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3934,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,Z1712,(R u56 Z2813 56)⟩,⟨⟨(R u71 Z367 71),(R Z4009 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1124,(R u37 (R u7 Z1973 7) 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z621 u5 5),Z4099,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1341,Z2344,Z3510⟩,⟨Z791,Z1543,(R u59 Z2614 59),Z3780⟩⟩,⟨⟨⟨Z182,(R Z3952 u107 107),Z182,Z182⟩,(R Z993 u52 52),Z1787,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z478,Z4028,Z478,Z478⟩,(R u71 Z1163 71),(R Z2058 u120 120),Z3318⟩,⟨⟨Z690,Z4121,Z690,Z690⟩,Z1425,Z2383,Z3569⟩,⟨(R u1 Z814 1),Z1559,Z2687,Z3857⟩⟩,⟨⟨⟨Z284,Z3970,Z284,Z284⟩,Z1021,Z1865,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z503,Z4048,Z503,Z503⟩,Z1196,(R u59 Z2189 59),Z3372⟩,⟨⟨(R u7 Z725 7),Z4148,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1441,(R Z2460 u64 64),Z3641⟩,⟨Z877,Z1591,Z2753,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3897,(R u65 Z19 65),(R u65 Z19 65)⟩,Z882,Z1598,Z2760⟩,⟨⟨Z293,Z3977,Z293,Z293⟩,Z1030,Z1870,(R Z3104 u122 122)⟩,⟨⟨Z546,Z4054,Z546,Z546⟩,(R u56 Z1201 56),Z2230,Z3384⟩,⟨⟨(R u71 Z740 71),Z4155,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1447,Z2475,Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3918,(R u65 Z66 65),(R u65 Z66 65)⟩,Z907,Z1642,Z2798⟩,⟨⟨(R u7 Z335 7),Z3996,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1100 u30 30),(R u101 Z1932 101),(R u59 Z3228 59)⟩,⟨⟨Z591,Z4074,Z591,Z591⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2268,Z3452⟩,⟨Z773,Z1532,Z2579,Z3756⟩⟩,⟨⟨⟨Z155,Z3939,Z155,Z155⟩,Z945,(R u106 Z1749 106),(R Z2855 u120 120)⟩,⟨⟨(R u1 Z392 1),Z4015,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1132 7),(R u101 (R u71 Z2000 71) 101),Z3297⟩,⟨⟨Z653,Z4107,Z653,Z653⟩,Z1384,(R u106 Z2367 106),Z3519⟩,⟨Z798,Z1548,(R (R Z2642 u113 113) u123 123),Z3823⟩⟩,⟨⟨⟨Z188,Z3958,Z188,Z188⟩,Z998,Z1831,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z483,Z4034,Z483,Z483⟩,(R u71 Z1172 71),(R u106 (R u105 Z2147 105) 106),Z3324⟩,⟨⟨Z701,Z4128,Z701,Z701⟩,Z1430,Z2408,Z3613⟩,⟨(R u65 Z849 65),Z1579,(R Z2695 u120 120),Z3862⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,Z891,Z1606,(R u56 Z2766 56)⟩,⟨⟨(R u7 Z316 7),Z3981,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1051,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z564,Z4059,Z564,Z564⟩,Z1213,Z2240,Z3390⟩,⟨⟨(R u71 Z748 71),Z4160,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2483,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3925,(R u65 Z70 65),(R u65 Z70 65)⟩,Z912,Z1654,(R Z2802 u120 120)⟩,⟨⟨Z360,Z4000,Z360,Z360⟩,Z1108,(R u101 Z1938 101),Z3246⟩,⟨⟨Z596,Z4079,Z596,Z596⟩,Z1328,(R u37 Z2291 37),Z3469⟩,⟨Z777,Z1536,(R (R Z2589 u113 113) u122 122),Z3761⟩⟩,⟨⟨⟨Z160,Z3943,Z160,Z160⟩,Z958,(R u106 Z1755 106),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z443,Z4019,Z443,Z443⟩,(R u7 Z1145 7),(R u56 Z2028 56),Z3306⟩,⟨⟨(R Z675 u30 30),Z4112,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1391 u89 89) u123 123),Z2371,Z3531⟩,⟨Z802,Z1552,(R (R Z2646 u113 113) u123 123),Z3827⟩⟩,⟨⟨⟨Z192,Z3962,Z192,Z192⟩,Z1004,(R Z1844 u52 52),(R u59 Z3024 59)⟩,⟨⟨(R Z487 u73 73),Z4039,(R Z487 u73 73),(R Z487 u73 73)⟩,(R u56 Z1186 56),(R u106 Z2154 106),Z3331⟩,⟨⟨Z705,(R Z4140 u107 107),Z705,Z705⟩,Z1434,Z2435,Z3617⟩,⟨Z866,Z1583,Z2700,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3905,(R u1 Z40 1),(R u1 Z40 1)⟩,Z897,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2770⟩,⟨⟨(R u71 Z321 71),Z3985,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1060,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3199⟩,⟨⟨(R Z570 u28 28),Z4064,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1225,(R u106 Z2260 106),Z3425⟩,⟨⟨Z759,Z4167,Z759,Z759⟩,(R Z1497 u125 125),Z2487,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3929,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,Z1658,(R u56 Z2807 56)⟩,⟨⟨(R u71 Z364 71),Z4005,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1121,Z1958,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z605,Z4091,Z605,Z605⟩,(R (R Z1337 u89 89) u122 122),Z2333,Z3501⟩,⟨Z787,Z1540,Z2594,Z3775⟩⟩,⟨⟨⟨Z178,Z3948,Z178,Z178⟩,Z970,(R Z1761 u97 97),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z454,Z4024,Z454,Z454⟩,Z1151,Z2048,(R Z3314 u120 120)⟩,⟨⟨Z684,Z4118,Z684,Z684⟩,Z1422,Z2375,Z3564⟩,⟨Z808,Z1556,Z2681,Z3831⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3966,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1018,Z1857,Z3096⟩,⟨⟨Z497,Z4044,Z497,Z497⟩,Z1193,(R (R u106 Z2169 106) u122 122),Z3339⟩,⟨⟨(R u7 Z719 7),(R Z4145 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1438,Z2457,Z3632⟩,⟨Z873,Z1588,(R u101 Z2736 101),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3909,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1634,Z2786⟩,⟨⟨(R u71 Z331 71),(R Z3991 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1073 u69 69),(R u37 Z1911 37),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z576,Z4069,Z576,Z576⟩,(R (R (R Z1309 u25 25) u28 28) u30 30),(R u106 Z2264 106),Z3436⟩,⟨Z768,Z1528,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3935,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z928,Z1724,Z2832⟩,⟨⟨(R u71 Z368 71),Z4010,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1125,(R u37 (R u7 Z1974 7) 37),Z3291⟩,⟨⟨Z628,Z4101,Z628,Z628⟩,Z1358,Z2345,Z3512⟩,⟨Z794,Z1544,(R (R Z2617 u49 49) u52 52),Z3783⟩⟩,⟨⟨⟨Z184,Z3953,Z184,Z184⟩,(R (R Z994 u28 28) u52 52),Z1791,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u106 Z479 106),Z4029,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u71 Z1165 71),(R Z2060 u120 120),Z3319⟩,⟨⟨Z692,Z4122,Z692,Z692⟩,Z1426,Z2388,Z3570⟩,⟨(R u1 Z817 1),Z1560,Z2688,Z3858⟩⟩,⟨⟨⟨Z285,(R Z3972 u107 107),Z285,Z285⟩,Z1022,Z1866,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z519,Z4049,Z519,Z519⟩,(R u56 Z1197 56),(R u59 Z2190 59),Z3373⟩,⟨⟨Z728,Z4150,Z728,Z728⟩,Z1442,(R Z2461 u64 64),Z3642⟩,⟨Z878,Z1592,(R u56 Z2754 56),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3898,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,Z1600,Z2762⟩,⟨⟨(R Z296 u69 69),Z3978,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1032,(R u37 Z1873 37),Z3158⟩,⟨⟨Z557,Z4055,Z557,Z557⟩,(R u56 Z1202 56),Z2231,Z3385⟩,⟨⟨(R u71 Z742 71),Z4156,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1461,Z2477,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3920,(R u65 Z67 65),(R u65 Z67 65)⟩,Z908,Z1647,Z2799⟩,⟨⟨(R u7 Z339 7),Z3997,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1102 u30 30),(R u101 Z1934 101),(R u59 Z3230 59)⟩,⟨⟨Z593,Z4076,Z593,Z593⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2269,Z3456⟩,⟨Z774,Z1533,Z2580,Z3757⟩⟩,⟨⟨⟨Z156,Z3940,Z156,Z156⟩,Z947,(R u106 Z1752 106),(R Z2856 u120 120)⟩,⟨⟨(R u1 Z398 1),Z4016,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),Z2011,Z3300⟩,⟨⟨Z667,Z4108,Z667,Z667⟩,(R Z1388 u89 89),(R u106 Z2368 106),Z3524⟩,⟨Z799,Z1549,(R Z2643 u113 113),Z3824⟩⟩,⟨⟨⟨Z189,Z3959,Z189,Z189⟩,Z999,(R Z1839 u52 52),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u106 Z484 106),Z4035,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u71 Z1174 71),(R u106 (R u105 Z2148 105) 106),Z3325⟩,⟨⟨Z702,Z4129,Z702,Z702⟩,Z1431,Z2418,Z3614⟩,⟨(R (R Z859 u89 89) u113 113),Z1580,(R Z2696 u120 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3902,(R u1 Z36 1),(R u1 Z36 1)⟩,Z892,Z1614,(R u56 Z2767 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3982,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R u101 Z1889 101),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨(R Z567 u28 28),Z4060,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1219,Z2241,Z3397⟩,⟨⟨(R u71 Z749 71),Z4161,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1475,Z2484,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3926,(R u65 Z71 65),(R u65 Z71 65)⟩,Z913,Z1655,(R Z2803 u120 120)⟩,⟨⟨(R u71 Z361 71),Z4001,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1111,(R u101 Z1939 101),Z3247⟩,⟨⟨Z597,Z4082,Z597,Z597⟩,Z1331,(R (R Z2299 u41 41) u61 61),Z3472⟩,⟨Z778,Z1537,(R (R Z2591 u113 113) u122 122),Z3762⟩⟩,⟨⟨⟨Z161,Z3944,Z161,Z161⟩,Z961,(R u106 Z1756 106),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z446,Z4020,Z446,Z446⟩,(R u7 Z1146 7),(R u56 Z2030 56),Z3309⟩,⟨⟨(R Z678 u30 30),Z4113,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1392 u123 123),(R u106 Z2372 106),Z3534⟩,⟨Z803,Z1553,Z2675,Z3828⟩⟩,⟨⟨⟨Z261,Z3963,Z261,Z261⟩,Z1006,Z1850,Z3052⟩,⟨⟨Z493,Z4040,Z493,Z493⟩,Z1187,(R u106 Z2156 106),Z3333⟩,⟨⟨(R u7 Z707 7),(R Z4141 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1435,Z2437,Z3618⟩,⟨Z868,Z1584,(R u37 Z2716 37),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3906,(R u1 Z41 1),(R u1 Z41 1)⟩,Z899,(R (R Z1630 u30 30) u64 64),Z2771⟩,⟨⟨(R u71 Z322 71),Z3987,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1067,(R u37 Z1906 37),Z3200⟩,⟨⟨(R Z571 u28 28),Z4065,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1231 u120 120),(R u106 Z2261 106),Z3427⟩,⟨Z761,(R (R Z1498 u89 89) u125 125),Z2541,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3930,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z922,(R u37 (R u1 Z1666 1) 37),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z365 71),Z4006,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1122,(R u37 (R u7 Z1962 7) 37),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z609,Z4093,Z609,Z609⟩,(R (R Z1338 u89 89) u122 122),Z2339,Z3506⟩,⟨Z788,Z1541,(R u59 Z2612 59),Z3776⟩⟩,⟨⟨⟨Z179,Z3949,Z179,Z179⟩,(R Z991 u28 28),Z1765,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R Z462 u42 42),(R Z4026 u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1158 71),Z2052,(R Z3316 u120 120)⟩,⟨⟨Z685,Z4119,Z685,Z685⟩,Z1423,(R Z2379 u109 109),Z3566⟩,⟨Z809,Z1557,Z2682,Z3832⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3968,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1019,Z1860,Z3097⟩,⟨⟨Z499,Z4045,Z499,Z499⟩,Z1194,(R u59 Z2187 59),Z3351⟩,⟨⟨(R u7 Z722 7),(R Z4146 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1439,(R Z2458 u64 64),Z3633⟩,⟨Z875,Z1589,(R u101 Z2742 101),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3910,(R u65 Z63 65),(R u65 Z63 65)⟩,Z904,Z1636,Z2788⟩,⟨⟨(R u71 Z332 71),Z3992,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1075 u69 69),(R u37 Z1912 37),(R Z3208 u125 125)⟩,⟨⟨Z577,(R Z4071 u107 107),Z577,Z577⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u106 Z2265 106),Z3437⟩,⟨Z770,Z1529,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3936,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z938,Z1728,Z2843⟩,⟨⟨(R u71 Z369 71),Z4011,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1126,(R u101 (R u71 Z1988 71) 101),Z3293⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4103,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,(R (R Z1362 u25 25) u28 28),Z2349,Z3514⟩,⟨Z795,Z1545,Z2627,Z3784⟩⟩,⟨⟨⟨Z185,Z3954,Z185,Z185⟩,(R (R Z995 u28 28) u52 52),(R (R Z1813 u97 97) u107 107),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z480,Z4031,Z480,Z480⟩,(R u71 Z1167 71),(R Z2061 u120 120),Z3321⟩,⟨⟨Z694,Z4123,Z694,Z694⟩,Z1427,Z2389,Z3572⟩,⟨(R u1 Z823 1),Z1562,Z2689,Z3859⟩⟩,⟨⟨⟨Z287,Z3973,Z287,Z287⟩,Z1023,Z1867,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,(R u56 Z1198 56),Z2223,Z3375⟩,⟨⟨(R u71 Z733 71),Z4151,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1444,Z2464,Z3644⟩,⟨Z879,Z1594,(R u56 Z2755 56),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,Z884,Z1603,(R u56 Z2764 56)⟩,⟨⟨(R u7 Z306 7),Z3979,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1046 u5 5),(R u37 Z1879 37),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z559,(R Z4057 u107 107),Z559,Z559⟩,Z1209,Z2232,Z3386⟩,⟨⟨(R u71 Z745 71),Z4157,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2481,Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3923 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,Z909,Z1648,(R Z2800 u120 120)⟩,⟨⟨(R u7 Z343 7),Z3998,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1104,(R u101 Z1936 101),Z3231⟩,⟨⟨Z594,Z4077,Z594,Z594⟩,Z1325,(R Z2274 u107 107),Z3458⟩,⟨Z775,Z1534,Z2586,Z3759⟩⟩,⟨⟨⟨Z158,Z3941,Z158,Z158⟩,Z948,(R u106 Z1753 106),(R u56 Z2862 56)⟩,⟨⟨Z440,Z4017,Z440,Z440⟩,(R u7 Z1137 7),Z2022,Z3302⟩,⟨⟨Z670,Z4109,Z670,Z670⟩,(R (R Z1389 u89 89) u123 123),Z2369,Z3528⟩,⟨Z800,Z1550,(R (R Z2644 u113 113) u123 123),Z3825⟩⟩,⟨⟨⟨Z190,Z3960,Z190,Z190⟩,Z1000,(R Z1842 u52 52),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u106 Z485 106),Z4036,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u71 Z1175 71),(R u106 (R u105 Z2150 105) 106),Z3327⟩,⟨⟨Z703,Z4130,Z703,Z703⟩,Z1432,(R (R Z2430 u107 107) u109 109),Z3615⟩,⟨Z864,Z1581,(R Z2698 u120 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3903,(R u1 Z38 1),(R u1 Z38 1)⟩,Z894,(R (R Z1627 u28 28) u30 30),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z319 71),Z3983,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1056,(R u101 Z1892 101),(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨Z568,Z4062,Z568,Z568⟩,Z1220,Z2242,Z3412⟩,⟨⟨(R u71 Z751 71),Z4165,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1495 u89 89) u125 125),Z2485,Z3665⟩⟩,⟨⟨⟨Z87,Z3927,Z87,Z87⟩,Z916,Z1656,(R Z2805 u120 120)⟩,⟨⟨(R u71 Z362 71),Z4002,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1115,(R u101 Z1941 101),Z3257⟩,⟨⟨Z598,(R Z4087 u107 107),Z598,Z598⟩,(R Z1335 u89 89),Z2329,Z3495⟩,⟨Z780,Z1538,(R (R Z2592 u113 113) u122 122),Z3763⟩⟩,⟨⟨⟨Z163,Z3945,Z163,Z163⟩,Z964,Z1757,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z451,Z4022,Z451,Z451⟩,(R u7 Z1148 7),(R u56 Z2031 56),(R Z3311 u120 120)⟩,⟨⟨Z679,(R Z4116 u107 107),Z679,Z679⟩,(R (R Z1393 u89 89) u123 123),(R u106 Z2373 106),Z3540⟩,⟨Z804,Z1554,Z2676,Z3829⟩⟩,⟨⟨⟨Z264,Z3964,Z264,Z264⟩,Z1016,Z1853,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z494,(R Z4042 u107 107),Z494,Z494⟩,(R u56 Z1189 56),(R u106 Z2158 106),Z3335⟩,⟨⟨(R u7 Z713 7),(R Z4142 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1436,Z2446,Z3619⟩,⟨Z869,Z1585,(R (R Z2722 u49 49) u61 61),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3907,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,(R (R Z1631 u28 28) u64 64),Z2772⟩,⟨⟨(R u71 Z327 71),Z3988,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1070 u69 69),(R u37 Z1909 37),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z572 u28 28),Z4067,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1232 u120 120),(R u106 Z2262 106),Z3433⟩,⟨Z764,(R (R Z1499 u89 89) u125 125),Z2560,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3933,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z924,(R u37 (R u1 Z1672 1) 37),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z366 71),Z4007,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1123,(R u37 (R u7 Z1971 7) 37),(R Z3262 u123 123)⟩,⟨⟨Z615,Z4097,Z615,Z615⟩,(R (R Z1339 u89 89) u122 122),Z2343,Z3509⟩,⟨Z790,Z1542,Z2613,Z3778⟩⟩,⟨⟨⟨Z181,Z3950,Z181,Z181⟩,(R (R Z992 u28 28) u52 52),Z1773,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z477,Z4027,Z477,Z477⟩,(R u71 Z1161 71),Z2055,Z3317⟩,⟨⟨Z686,Z4120,Z686,Z686⟩,Z1424,Z2382,Z3568⟩,⟨Z811,Z1558,Z2683,Z3854⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3969,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1020,Z1864,Z3098⟩,⟨⟨Z500,Z4047,Z500,Z500⟩,(R u56 Z1195 56),Z2188,Z3352⟩,⟨⟨(R u7 Z723 7),Z4147,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1440,(R Z2459 u64 64),Z3635⟩,⟨Z876,Z1590,(R (R Z2748 u113 113) u125 125),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3915,(R u65 Z64 65),(R u65 Z64 65)⟩,Z905,Z1638,Z2796⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3993,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1076,(R u37 Z1913 37),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z579,Z4072,Z579,Z579⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2266,Z3439⟩,⟨Z771,Z1530,(R (R Z2566 u49 49) u58 58),Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3937,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z943,(R Z1734 u42 42),Z2845⟩,⟨⟨(R u71 Z370 71),Z4012,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1127,(R u101 (R u71 Z1997 71) 101),Z3294⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4104,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,Z1372,(R Z2354 u42 42),Z3515⟩,⟨Z796,Z1546,Z2639,Z3805⟩⟩,⟨⟨⟨Z186,Z3955,Z186,Z186⟩,(R (R Z996 u28 28) u52 52),(R (R Z1817 u97 97) u107 107),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u106 Z481 106),Z4032,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u71 Z1169 71),(R u106 (R u105 Z2144 105) 106),Z3322⟩,⟨⟨Z699,Z4126,Z699,Z699⟩,Z1428,Z2392,Z3589⟩,⟨(R u65 Z840 65),Z1563,Z2693,Z3860⟩⟩,⟨⟨⟨Z288,Z3974,Z288,Z288⟩,Z1025,Z1868,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4051,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1199,Z2228,Z3380⟩,⟨⟨(R u71 Z736 71),Z4152,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1445,Z2467,Z3651⟩,⟨Z880,Z1595,(R u56 Z2757 56),Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
