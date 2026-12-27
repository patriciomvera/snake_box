import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1453877 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227913) (lf 286739) (lf 286739)) (lf 15503581351) (lf 119310502125705) (lf 9003074085041039229092)) (node (node (lf 11879587985) (lf 3506497) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 6107619411) (lf 68727060930605)) (node (node (lf 10404369013426501148690) (lf 3457387) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 855787295844155546) (lf 123709622493337) (lf 141303419363561)) (node (node (lf 87046200935750735069642768) (lf 2080894) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11806208975238511067168) (lf 69825498701855) (lf 1711436586065690716))) (node (node (node (lf 882795696314450053) (lf 3522841) (lf 882795696314450053) (lf 882795696314450053)) (lf 32438747504683) (lf 1925339) (lf 128108608413863)) (node (node (lf 3557007385) (lf 3260747) (lf 3557007385) (lf 3557007385)) (lf 106114751783085) (lf 121510330785989) (lf 139104396091565)) (node (node (lf 1946378253) (lf 3506547) (lf 1946378253) (lf 1946378253)) (lf 106115557138589) (lf 14967087323) (lf 1007715)) (node (lf 7084274890716363292816) (lf 46734143692805) (lf 1144036915530088606) (lf 69826975096895))) (node (node (node (lf 900803498022609028) (lf 3309863) (lf 900803498022609028) (lf 900803498022609028)) (lf 1417261) (lf 15906611405) (lf 15638257865)) (node (node (lf 10671562903) (lf 3408215) (lf 10671562903) (lf 10671562903)) (lf 3557187619) (lf 103367511405016791359471638) (lf 62129856897071)) (node (node (lf 2214846491) (lf 3359103) (lf 2214846491) (lf 2214846491)) (lf 35738356244511) (lf 68725987057749) (lf 16980549813)) (node (lf 55528357404707) (lf 125907840311429) (lf 9445746397716005191840) (lf 1153061708313116862))) (node (node (node (lf 148437157003280) (lf 3506485) (lf 148437157003280) (lf 148437157003280)) (lf 8707709976289488437388) (lf 132505178579145) (lf 16040943843)) (node (node (lf 5973155865) (lf 3490145) (lf 5973155865) (lf 5973155865)) (lf 1556646) (lf 48934106603593) (lf 1144046262788374702)) (node (node (lf 12819095703) (lf 1474612) (lf 12819095703) (lf 12819095703)) (lf 12819325087) (lf 139103053766813) (lf 8523833403)) (node (lf 12148056197) (lf 44535120453701) (lf 15772442787) (lf 1157563658807279808)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (lf 11879637129) (lf 119310502109321) (lf 9003074085041038983332)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 14698586323) (lf 59930162339885)) (node (node (lf 102814874558611) (lf 3309935) (lf 102814874558611) (lf 102814874558611)) (lf 1126004372998013082) (lf 1008925627905638552) (lf 141303419347121)) (node (lf 106113677910169) (lf 141300197744829) (lf 12913288357382577635358) (lf 141304224653533))) (node (node (node (lf 1188963496839159812) (lf 3326235) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 10994736874783114616866) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 5704687641) (lf 3211601) (lf 5704687641) (lf 5704687641)) (lf 12953460909) (lf 1098999269854716114) (lf 130307497500845)) (node (node (lf 103914654638235) (lf 3277175) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472861) (lf 14967070875) (lf 811059)) (node (lf 2885984291) (lf 55531042021381) (lf 12986944728738600517712) (lf 14093884496544902398014))) (node (node (node (lf 9887797112474236461060) (lf 3375405) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068532859376786292772) (lf 1712209) (lf 16175145161)) (node (node (lf 14429642899) (lf 3539287) (lf 14429642899) (lf 14429642899)) (lf 1482805) (lf 122610110881943) (lf 13503521126143666995246)) (node (node (lf 6375596059) (lf 3473791) (lf 6375596059) (lf 6375596059)) (lf 69823216705583) (lf 68725987057693) (lf 1135041811574325428)) (node (lf 55528357404677) (lf 1026932878649892996) (lf 1859683) (lf 141304359002305))) (node (node (node (lf 1187857) (lf 3309881) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 132505178579089) (lf 9224444023324234498218)) (node (node (lf 119307280507017) (lf 3424613) (lf 119307280507017) (lf 119307280507017)) (lf 12752044182) (lf 48934106505241) (lf 62129856946225)) (node (node (lf 35736342749213) (lf 1572928) (lf 35736342749213) (lf 35736342749213)) (lf 17114325167) (lf 139103322218701) (lf 16980599019)) (node (lf 125906229502117) (lf 57729796874249) (lf 13134568226422340206628) (lf 3227907)))) (node (node (node (node (lf 2483101701) (lf 3293455) (lf 2483101701) (lf 2483101701)) (lf 96768164659336) (lf 8560262138234951729288) (lf 65428391780423)) (node (node (lf 10403111059) (lf 3375433) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 14698569875) (lf 139104396091627)) (node (node (lf 120409073868947) (lf 3441009) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472891) (lf 1794139) (lf 8892402629997261095088)) (node (lf 106113677893785) (lf 1153027620231151792) (lf 140202833862871) (lf 9445872513900345131228))) (node (node (node (lf 110510650499205) (lf 3211553) (lf 110510650499205) (lf 110510650499205)) (lf 102815948431523) (lf 7315628109) (lf 57731273498697)) (node (node (lf 5704687621) (lf 3277139) (lf 5704687621) (lf 5704687621)) (lf 132504104607917) (lf 1761367) (lf 8855504637150434525356)) (node (node (lf 121508719730829) (lf 3219847) (lf 121508719730829) (lf 121508719730829)) (lf 139100905906333) (lf 1810525) (lf 2007267)) (node (lf 11208532131) (lf 117111747322053) (lf 12986944727638820388896) (lf 141304358887615))) (node (node (node (lf 95118293082253) (lf 3522861) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125925) (lf 62128917192777) (lf 7315742819)) (node (node (lf 2214797335) (lf 3277149) (lf 2214797335) (lf 2214797335)) (lf 1387139475112869924) (lf 122609976533143) (lf 140203907735787)) (node (node (lf 86441664369572614550798358) (lf 125354795368476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691405487) (lf 105180088500219139439820828) (lf 1684415537855905878)) (node (lf 11611185315) (lf 179226167279687) (lf 7181492323) (lf 141304224686305))) (node (node (node (lf 5436088337) (lf 3473723) (lf 5436088337) (lf 5436088337)) (lf 4228243495) (lf 132506252353681) (lf 62129722712109)) (node (node (lf 972865490711134344) (lf 3359079) (lf 972865490711134344) (lf 972865490711134344)) (lf 11585104751532957909034) (lf 53332287234073) (lf 13577312605488510992464)) (node (node (lf 35736342732825) (lf 117661971955796) (lf 35736342732825) (lf 35736342732825)) (lf 35738356228145) (lf 121510330736797) (lf 17114816731)) (node (lf 1368103) (lf 99135754527523827993837576) (lf 13134568226422339960868) (lf 3293443)))) (node (node (node (node (lf 13221568645) (lf 3277079) (lf 13221568645) (lf 13221568645)) (lf 127555161342088) (lf 876635) (lf 108203214755541699262988326)) (node (node (lf 5704458259) (lf 3490121) (lf 5704458259) (lf 5704458259)) (lf 62126769446929) (lf 6241820741) (lf 139104396091621)) (node (node (lf 981886983952621714) (lf 3539313) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399599773) (lf 6241869851) (lf 1007735)) (node (lf 123708011454621) (lf 1613893) (lf 140202699579551) (lf 9335178535360133824700))) (node (node (node (lf 10268844169) (lf 3309861) (lf 10268844169) (lf 10268844169)) (lf 129205167055019) (lf 15906513101) (lf 128108608659657)) (node (node (lf 1252017190694215698) (lf 3424597) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 16174686353) (lf 52232641470487) (lf 1957999)) (node (node (lf 8117414157133615939724) (lf 3441021) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9298023808194401632412) (lf 68725718605909) (lf 1859795)) (node (lf 15235113123) (lf 117111478853765) (lf 141302345441489) (lf 140203773386943))) (node (node (node (lf 112710479093893) (lf 3375413) (lf 112710479093893) (lf 112710479093893)) (lf 8707709976289488486564) (lf 12396644407632368042000) (lf 16040960235)) (node (node (lf 2214797321) (lf 3318163) (lf 2214797321) (lf 2214797321)) (lf 16376045732) (lf 999917878962077846) (lf 140203773485287)) (node (node (lf 14966595743) (lf 117659287601196) (lf 14966595743) (lf 14966595743)) (lf 12953575583) (lf 139103322218715) (lf 8389615707)) (node (lf 125906229436579) (lf 14362935495) (lf 15772459235) (lf 1157564759124345056))) (node (node (node (lf 11879456909) (lf 3375425) (lf 11879456909) (lf 11879456909)) (lf 11879702695) (lf 1080987069898653840) (lf 68727060930661)) (node (node (lf 32437539397651) (lf 3506535) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124557991190806554) (lf 123709622509769) (lf 13577312605488242360368)) (node (node (lf 53330676293661) (lf 1867876) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238511067168) (lf 53332690034775) (lf 2072701)) (node (lf 1433767) (lf 119310502125765) (lf 130307766132933) (lf 3514795))))) (node (node (node (node (node (lf 141839281831940) (lf 3326217) (lf 141839281831940) (lf 141839281831940)) (lf 11879637157) (lf 119311039013061) (lf 8707908163813707907236)) (node (node (lf 14027071633) (lf 3522881) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 5839151123) (lf 62129722466349)) (node (node (lf 87421711769747) (lf 3309933) (lf 87421711769747) (lf 87421711769747)) (lf 1126004373065261226) (lf 119311307448473) (lf 141303419363537)) (node (lf 88521357631641) (lf 1441187618644951072) (lf 69825364451415) (lf 208915598770268))) (node (node (node (lf 1122313) (lf 3195163) (lf 1122313) (lf 1122313)) (lf 32438613270563) (lf 15705260236) (lf 1071984270166999238)) (node (node (lf 5704491033) (lf 3293515) (lf 5704491033) (lf 5704491033)) (lf 132503030849709) (lf 121510599237829) (lf 132507057627309)) (node (node (lf 6241361947) (lf 3539315) (lf 6241361947) (lf 6241361947)) (lf 139101174472885) (lf 16846135515) (lf 1007699)) (node (lf 8265006124671624741008) (lf 55530236715013) (lf 1843297) (lf 69826438225983))) (node (node (node (lf 1155085) (lf 3195179) (lf 1155085) (lf 1155085)) (lf 59926403964965) (lf 14832738445) (lf 132506789388489)) (node (node (lf 118208171548823) (lf 3424599) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 103367511432038939215052822) (lf 69826572574767)) (node (node (lf 6375612447) (lf 3383707) (lf 6375612447) (lf 6375612447)) (lf 69823350956091) (lf 53332555767837) (lf 16443547861)) (node (lf 55528894275619) (lf 125908377182341) (lf 9445746397716005126304) (lf 1148555359906676926))) (node (node (node (lf 1302673) (lf 3522869) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 114912724066449) (lf 16846282987)) (node (node (lf 84628054252200188107210760) (lf 3514795) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1556630) (lf 48934106603545) (lf 1144045712696983726)) (node (node (lf 14966579351) (lf 139650057355316) (lf 14966579351) (lf 14966579351)) (lf 17114325179) (lf 123709890928845) (lf 8255266875)) (node (lf 15369412773) (lf 57729796874311) (lf 1053968771944571042) (lf 3162371)))) (node (node (node (node (lf 10872832132) (lf 3211535) (lf 10872832132) (lf 10872832132)) (lf 15637815463) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 188435) (lf 3227975) (lf 188435) (lf 188435)) (lf 1450033) (lf 14295916691) (lf 68726792233005)) (node (node (lf 120407060603027) (lf 3342703) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187765) (lf 977398781112287384) (lf 132507057660081)) (node (lf 123705863954585) (lf 141300197744817) (lf 123710025195735) (lf 141304224653501))) (node (node (node (lf 1188989885118226436) (lf 3522845) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 10994736881380318601250) (lf 7315529805) (lf 1071983720075411622)) (node (node (lf 3557007365) (lf 3244369) (lf 3557007365) (lf 3557007365)) (lf 11879686289) (lf 1098997070630109380) (lf 139104127393965)) (node (node (lf 103914386186381) (lf 3342711) (lf 103914386186381) (lf 103914386186381)) (lf 103915996946589) (lf 14698569883) (lf 679987)) (node (lf 6644080675) (lf 11953868503918762827780) (lf 12986944728738600517664) (lf 14093884496544365527102))) (node (node (node (lf 86321394720901) (lf 3391789) (lf 86321394720901) (lf 86321394720901)) (lf 11068532859376786292748) (lf 53331750395977) (lf 1080992019110461640)) (node (node (lf 14429708439) (lf 3359067) (lf 14429708439) (lf 14429708439)) (lf 3825639475) (lf 119311441649815) (lf 13503584177088541573166)) (node (node (lf 4228112407) (lf 3506559) (lf 4228112407) (lf 4228112407)) (lf 69823216705567) (lf 68725718556749) (lf 8523800679)) (node (lf 55528894275589) (lf 1026937276964839556) (lf 6913040483) (lf 141304358904033))) (node (node (node (lf 3288473609) (lf 3359035) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 132506252353737) (lf 1941613)) (node (node (lf 87971199107208) (lf 3457381) (lf 87971199107208) (lf 87971199107208)) (lf 35737953542169) (lf 53332287332425) (lf 62129856913457)) (node (node (lf 35736342749209) (lf 116561655005256) (lf 35736342749209) (lf 35736342749209)) (lf 17114325151) (lf 123709890863261) (lf 16980599003)) (node (lf 125905692565637) (lf 99135754527527676485877828) (lf 107598382910851810972958756) (lf 3252619)))) (node (node (node (node (lf 303109) (lf 3326223) (lf 303109) (lf 303109)) (lf 127555161342116) (lf 8560262142083443769480) (lf 108203214782563847118798918)) (node (node (lf 14161207443) (lf 3408201) (lf 14161207443) (lf 14161207443)) (lf 35737416605713) (lf 981902380739747986) (lf 132507057873069)) (node (node (lf 837756402579759250) (lf 3457393) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665325) (lf 6376104027) (lf 9445818464107209818288)) (node (lf 123705863938201) (lf 1153027620231151776) (lf 140202833862815) (lf 9445872513900345131196))) (node (node (node (lf 10268778629) (lf 3359011) (lf 10268778629) (lf 10268778629)) (lf 129204227498147) (lf 6241755149) (lf 62129454243913)) (node (node (lf 1237015) (lf 3342675) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 48934106587207) (lf 9298240007368015970476)) (node (node (lf 846764701413228684) (lf 3375485) (lf 846764701413228684) (lf 846764701413228684)) (lf 7084401006900703232156) (lf 53332555817045) (lf 2007251)) (node (lf 11476967587) (lf 125907840344261) (lf 141302345490649) (lf 141304358756543))) (node (node (node (lf 112710479126669) (lf 3178801) (lf 112710479126669) (lf 112710479126669)) (lf 130304812884139) (lf 53331750363153) (lf 7315742763)) (node (node (lf 3825410071) (lf 3342685) (lf 3825410071) (lf 3825410071)) (lf 12617949348) (lf 999917878962176198) (lf 140203907735783)) (node (node (lf 10805829787) (lf 1277980) (lf 10805829787) (lf 10805829787)) (lf 106115691405471) (lf 105181121531399715726917660) (lf 2056315)) (node (lf 12148056227) (lf 179227241021511) (lf 6913024035) (lf 141304224686273))) (node (node (node (lf 5436219409) (lf 3522875) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 1080987069898653896) (lf 68726792478821)) (node (node (lf 118757994471560) (lf 3408231) (lf 118757994471560) (lf 118757994471560)) (lf 11585104751532957909018) (lf 123709622509781) (lf 13577312605488510992432)) (node (node (lf 53328528777241) (lf 1736788) (lf 53328528777241) (lf 53328528777241)) (lf 35738356228129) (lf 139103053717661) (lf 17114816699)) (node (lf 161631296610338) (lf 99135754527527676485877768) (lf 130307766132963) (lf 3326211)))) (node (node (node (node (lf 11074117765) (lf 3326231) (lf 11074117765) (lf 11074117765)) (lf 127555161325704) (lf 181426532859980) (lf 108203214782563847118569510)) (node (node (lf 3557007379) (lf 3162443) (lf 3557007379) (lf 3557007379)) (lf 11215908654132681342992) (lf 12544200349672429731908) (lf 132507057823949)) (node (node (lf 1286173) (lf 3359091) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 6376087579) (lf 974947)) (node (lf 106113677861009) (lf 46734412161093) (lf 1008928926708973726) (lf 9445872510601273245884))) (node (node (node (lf 110511187435657) (lf 3211559) (lf 110511187435657) (lf 110511187435657)) (lf 1053937981860438178) (lf 14832738501) (lf 15638257893)) (node (node (lf 1252047977422446610) (lf 3473749) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 132504104607889) (lf 103367511432038939215151174) (lf 62129856929895)) (node (node (lf 990895282651873420) (lf 3473789) (lf 990895282651873420) (lf 990895282651873420)) (lf 9298010295745849426076) (lf 51133398294557) (lf 137455329886418)) (node (lf 1017906985415508131) (lf 125907571875973) (lf 123709622460577) (lf 1153061709118554334))) (node (node (node (lf 112711552966797) (lf 3391797) (lf 112711552966797) (lf 112711552966797)) (lf 8707655931444491223180) (lf 12396716465226405969936) (lf 15906726115)) (node (node (lf 3825475609) (lf 3375457) (lf 3825475609) (lf 3825475609)) (lf 134153036538020) (lf 999917328870719638) (lf 140203773485231)) (node (node (lf 10671579287) (lf 125355869110316) (lf 10671579287) (lf 10671579287)) (lf 17114341567) (lf 123709890977949) (lf 8389615675)) (node (lf 12148121765) (lf 15436677319) (lf 15369789603) (lf 1157564759124345024))) (node (node (node (lf 10805715081) (lf 3408193) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 1728595) (lf 62129722662989)) (node (node (lf 50031738724379) (lf 3539303) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559979) (lf 123709622509721) (lf 13577312604388730732592)) (node (node (lf 35736342700049) (lf 1884262) (lf 35736342700049) (lf 35736342700049)) (lf 1441187619047669808) (lf 69825498701915) (lf 1711436586065690716)) (node (lf 15503581351) (lf 110514274869385) (lf 128108474179749) (lf 3547567))))) (node (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (lf 11208532105) (lf 128107132035269) (lf 9003056068993060733092)) (node (node (lf 14027202705) (lf 3547567) (lf 14027202705) (lf 14027202705)) (lf 12819226791) (lf 12470404365078758055954) (lf 68726792429645)) (node (node (lf 102815008792731) (lf 3211631) (lf 102815008792731) (lf 102815008792731)) (lf 1126004373065261210) (lf 123709622395033) (lf 141303419363505)) (node (lf 106113677910173) (lf 106115691421873) (lf 69825364418591) (lf 141304224768237))) (node (node (node (lf 40133852209157) (lf 3244315) (lf 40133852209157) (lf 40133852209157)) (lf 58827831877675) (lf 1679437) (lf 1071984270166999206)) (node (node (lf 3556974597) (lf 3342667) (lf 3556974597) (lf 3556974597)) (lf 12953460911) (lf 9003002018649834406084) (lf 139104127590605)) (node (node (lf 2214830093) (lf 3228023) (lf 2214830093) (lf 2214830093)) (lf 106115557073053) (lf 14832853147) (lf 1007667)) (node (lf 1335331) (lf 55531042086981) (lf 53332690051153) (lf 14093884496544902529118))) (node (node (node (lf 24740957888517) (lf 3244331) (lf 24740957888517) (lf 24740957888517)) (lf 59926672416805) (lf 15906480269) (lf 16175145189)) (node (node (lf 14429659287) (lf 3473751) (lf 14429659287) (lf 14429659287)) (lf 3959840803) (lf 103367511432038389123694614) (lf 69826438324327)) (node (node (lf 2080595991) (lf 3408255) (lf 2080595991) (lf 2080595991)) (lf 69823350956079) (lf 68725987057741) (lf 16443547829)) (node (lf 29140078338053) (lf 1026937276964864197) (lf 9445746397715736690848) (lf 141304359002353))) (node (node (node (lf 1433745) (lf 3211577) (lf 1433745) (lf 1433745)) (lf 3288719403) (lf 132506252353741) (lf 16040943787)) (node (node (lf 88520954929289) (lf 3375461) (lf 88520954929289) (lf 88520954929289)) (lf 1360022) (lf 53332287348809) (lf 1974385)) (node (node (lf 14966841503) (lf 1523770) (lf 14966841503) (lf 14966841503)) (lf 140200551866543) (lf 139103322218709) (lf 8255135803)) (node (lf 15369281669) (lf 44535120453641) (lf 1876069) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (lf 15637815461) (lf 7969930299079227113608) (lf 61029942616163)) (node (node (lf 221203) (lf 3260743) (lf 221203) (lf 221203)) (lf 35737416622125) (lf 14698602707) (lf 110016382146554406048989228)) (node (node (lf 120409073885339) (lf 3375473) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187757) (lf 1008925627905540248) (lf 9445818464107210014928)) (node (lf 123708011454623) (lf 141300197728417) (lf 140202833862875) (lf 141304224522429))) (node (node (node (lf 84122371432581) (lf 3522847) (lf 84122371432581) (lf 84122371432581)) (lf 96218878664867) (lf 7315497029) (lf 1908841)) (node (node (lf 5704491013) (lf 3342673) (lf 5704491013) (lf 5704491013)) (lf 16174686381) (lf 1098999269653364932) (lf 9298240007368016167116)) (node (node (lf 121508719730843) (lf 3449251) (lf 121508719730843) (lf 121508719730843)) (lf 139100905971885) (lf 16846119067) (lf 13651140118577370775602)) (node (lf 2886000675) (lf 11953940561512800755716) (lf 12986944728738600452128) (lf 14093884494345342271550))) (node (node (node (lf 95117487743109) (lf 3440941) (lf 95117487743109) (lf 95117487743109)) (lf 11068532859376786243596) (lf 62127843418185) (lf 1925227)) (node (node (lf 963857191877664914) (lf 3440987) (lf 963857191877664914) (lf 963857191877664914)) (lf 3557187621) (lf 122609976631495) (lf 13503584176538450182190)) (node (node (lf 6375596055) (lf 3539327) (lf 6375596055) (lf 6375596055)) (lf 11732696719070832476190) (lf 51132995575837) (lf 8523800663)) (node (lf 10773132750418740527108) (lf 1630279) (lf 7181475939) (lf 141304358904001))) (node (node (node (lf 5435957257) (lf 3391803) (lf 5435957257) (lf 5435957257)) (lf 4228243499) (lf 123709085524113) (lf 62129722712165)) (node (node (lf 118757994471574) (lf 3506533) (lf 118757994471574) (lf 118757994471574)) (lf 171527639564312) (lf 53332287332377) (lf 62129856716849)) (node (node (lf 53328528793625) (lf 117661166649416) (lf 53328528793625) (lf 53328528793625)) (lf 9371810785588751483038) (lf 139103322218653) (lf 16980598971)) (node (lf 125906229436549) (lf 99135164195684672269221896) (lf 13134550210374361710628) (lf 3260675)))) (node (node (node (node (lf 565253) (lf 3211543) (lf 565253) (lf 565253)) (lf 1044931881714614408) (lf 8560262142083443753096) (lf 108203214782563847118798886)) (node (node (lf 115459056910483) (lf 3424585) (lf 115459056910483) (lf 115459056910483)) (lf 62126769446957) (lf 1744981) (lf 139104127639781)) (node (node (lf 981871590655615122) (lf 3482023) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 6241869907) (lf 9445818464106941382832)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 140202699612375) (lf 9445872513900345000124))) (node (node (node (lf 110511187370117) (lf 3522851) (lf 110511187370117) (lf 110511187370117)) (lf 129205167038635) (lf 14027432133) (lf 62129454227529)) (node (node (lf 47830433718291) (lf 3375445) (lf 47830433718291) (lf 47830433718291)) (lf 12953460881) (lf 52232775721031) (lf 9298226494919463764140)) (node (node (lf 990879889489084556) (lf 3391869) (lf 990879889489084556) (lf 990879889489084556)) (lf 9298023808194401697964) (lf 68725987057755) (lf 2056419)) (node (lf 15235063971) (lf 112713432342661) (lf 123709890961617) (lf 140204578824415))) (node (node (node (lf 112711552868493) (lf 3309873) (lf 112711552868493) (lf 112711552868493)) (lf 130304812884133) (lf 62127843385361) (lf 7449960491)) (node (node (lf 5972893719) (lf 3244383) (lf 5972893719) (lf 5972893719)) (lf 134153036538020) (lf 999917878962176150) (lf 132507192058031)) (node (node (lf 10805829783) (lf 139648446742556) (lf 10805829783) (lf 10805829783)) (lf 140200686117051) (lf 105181121517887267174711324) (lf 8523849851)) (node (lf 15369281699) (lf 179227241136199) (lf 7181459491) (lf 141304224555201))) (node (node (node (lf 9731940489) (lf 3277119) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 1008921229187940496) (lf 59930565189677)) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 11585104751532957843482) (lf 119311441764553) (lf 111225344864161882050265136)) (node (node (lf 35736342732817) (lf 1753174) (lf 35736342732817) (lf 35736342732817)) (lf 35738356162593) (lf 139103053652125) (lf 16846250171)) (node (lf 1368227) (lf 99135754527527676485861384) (lf 130307497681061) (lf 3350935)))) (node (node (node (node (lf 13221601413) (lf 3424537) (lf 13221601413) (lf 13221601413)) (lf 1400875) (lf 1794253) (lf 108203214782563297027211302)) (node (node (lf 5704491027) (lf 3195211) (lf 5704491027) (lf 5704491027)) (lf 11216124826914795126800) (lf 121510599237843) (lf 132507057823917)) (node (node (lf 2214830107) (lf 3391859) (lf 2214830107) (lf 2214830107)) (lf 139100906021021) (lf 6107586587) (lf 974931)) (node (lf 123705863905425) (lf 55530505183301) (lf 1144037465621479582) (lf 2089087))) (node (node (node (lf 13490069641) (lf 3227943) (lf 13490069641) (lf 13490069641)) (lf 1053944579064430763) (lf 15906480325) (lf 132506789404873)) (node (node (lf 87421443301523) (lf 3490133) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320592) (lf 103366625961301253300994070) (lf 69826572574827)) (node (node (lf 990895282853224588) (lf 3506557) (lf 990895282853224588) (lf 990895282853224588)) (lf 1564735) (lf 68725718605853) (lf 16980549861)) (node (lf 1351717) (lf 125908377247941) (lf 9445746397716005191888) (lf 1153061709118554302))) (node (node (node (lf 918828892453707908) (lf 3424565) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488486540) (lf 12396716473473078755344) (lf 16846266603)) (node (node (lf 5972959257) (lf 3408225) (lf 5972959257) (lf 5972959257)) (lf 12819161239) (lf 1777753) (lf 140203773452463)) (node (node (lf 12819095707) (lf 1409068) (lf 12819095707) (lf 12819095707)) (lf 140200686117039) (lf 139103053766869) (lf 8523833451)) (node (lf 11611185285) (lf 15436792007) (lf 15772475619) (lf 1157564759124213952))) (node (node (node (lf 11879456905) (lf 3440961) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 5839167571) (lf 62129722662957)) (node (node (lf 50031738740763) (lf 3228009) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559963) (lf 119311441666201) (lf 132507192107241)) (node (node (lf 53330676293657) (lf 1966192) (lf 53330676293657) (lf 53330676293657)) (lf 1441187619047669792) (lf 69825498701911) (lf 208915598884972)) (node (lf 1892519) (lf 119311039013063) (lf 130307497435301) (lf 3178761))))) (node (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (lf 15637733541) (lf 128107668906181) (lf 9003074083391570215076)) (node (node (lf 7674638256168252833928) (lf 3178821) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 14430150867) (lf 68726792429613)) (node (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (lf 1126003273486385306) (lf 1008925627905638600) (lf 141303419347177)) (node (lf 123705863954589) (lf 106115691421857) (lf 12913153249393756520478) (lf 141304224719085))) (node (node (node (lf 40133852274697) (lf 3277083) (lf 40133852274697) (lf 40133852274697)) (lf 58827831861283) (lf 5436448837) (lf 1044962122311188646)) (node (node (lf 5704458245) (lf 3178833) (lf 5704458245) (lf 5704458245)) (lf 16174686383) (lf 990910679573217476) (lf 139104127590573)) (node (node (lf 10478164982626875817996) (lf 3252619) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 139101174472877) (lf 16846151899) (lf 811091)) (node (lf 2617548835) (lf 55530505150469) (lf 53332690018385) (lf 14093884496544902529086))) (node (node (node (lf 42334217805837) (lf 3309867) (lf 42334217805837) (lf 42334217805837)) (lf 11068262641749675245580) (lf 8707854109071898083468) (lf 15638241481)) (node (node (lf 10671546515) (lf 3490135) (lf 10671546515) (lf 10671546515)) (lf 3959840787) (lf 119311441748119) (lf 69826438291503)) (node (node (lf 4228112411) (lf 3441023) (lf 4228112411) (lf 4228112411)) (lf 69823350956063) (lf 53332555702301) (lf 16443416757)) (node (lf 55528894341157) (lf 954875284611965060) (lf 9445746396616225063072) (lf 141304359002337))) (node (node (node (lf 11678236816) (lf 3277113) (lf 11678236816) (lf 11678236816)) (lf 3288719399) (lf 123709085556881) (lf 15772442795)) (node (node (lf 119307817394327) (lf 3391845) (lf 119307817394327) (lf 119307817394327)) (lf 12752044182) (lf 53332287348761) (lf 62129856946257)) (node (node (lf 1318945) (lf 139650460008506) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 123709890928797) (lf 17114833147)) (node (lf 99517413499013) (lf 44535120437257) (lf 13134568226422340206660) (lf 3195139)))) (node (node (node (node (lf 73733) (lf 3260687) (lf 73733) (lf 73733)) (lf 15637717129) (lf 8560226109437932765320) (lf 61029942616135)) (node (node (lf 1812127763) (lf 3342663) (lf 1812127763) (lf 1812127763)) (lf 62125695688749) (lf 14430134419) (lf 132507057873125)) (node (node (lf 102815008776339) (lf 3408241) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187741) (lf 1008925627771322520) (lf 9445818464107210014896)) (node (lf 88521223381137) (lf 869299194305052832) (lf 123710025195679) (lf 139104127525053))) (node (node (node (lf 9731907717) (lf 3178785) (lf 9731907717) (lf 9731907717)) (lf 102816082665643) (lf 5167947789) (lf 62129454243941)) (node (node (lf 5704687645) (lf 3227987) (lf 5704687645) (lf 5704687645)) (lf 106114751766673) (lf 1098999269854716100) (lf 9298240007368016167084)) (node (node (lf 121508719763613) (lf 3187075) (lf 121508719763613) (lf 121508719763613)) (lf 139100905971869) (lf 9224371956933029675162) (lf 2056437)) (node (lf 87650737709102135901454371) (lf 11953940565911115702276) (lf 12986944728738332016672) (lf 141304358985951))) (node (node (node (lf 112709673787525) (lf 3457325) (lf 112709673787525) (lf 112709673787525)) (lf 130304007577771) (lf 62128917192781) (lf 7449976939)) (node (node (lf 1253401) (lf 3178845) (lf 1253401) (lf 1253401)) (lf 3825639461) (lf 118211661586583) (lf 132507192090855)) (node (node (lf 6375858207) (lf 1245208) (lf 6375858207) (lf 6375858207)) (lf 12953575611) (lf 68725718556701) (lf 7986798679)) (node (lf 10773348923200854310916) (lf 56630687899719) (lf 6778806307) (lf 141304358772929))) (node (node (node (lf 3288604689) (lf 3440955) (lf 3288604689) (lf 3288604689)) (lf 7449468971) (lf 132505178546321) (lf 68727060930667)) (node (node (lf 118757524684936) (lf 3539301) (lf 118757524684936) (lf 118757524684936)) (lf 1531963) (lf 48933972287513) (lf 62129722499121)) (node (node (lf 53330676293663) (lf 1638472) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 139103053717709) (lf 17114816747)) (node (lf 8412526040113556504708) (lf 99135754491495030974873608) (lf 13134568224772871192612) (lf 3285391)))) (node (node (node (node (lf 11074084997) (lf 3227927) (lf 11074084997) (lf 11074084997)) (lf 127554490237064) (lf 745549) (lf 108202919607636519910162470)) (node (node (lf 3556974611) (lf 3457353) (lf 3556974611) (lf 3556974611)) (lf 62125695672337) (lf 5704933445) (lf 139104127639725)) (node (node (lf 981886983952629915) (lf 3506545) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021045) (lf 8255152219) (lf 9445818463007429755056)) (node (lf 123705863938193) (lf 1153027620096835744) (lf 140202699612319) (lf 9445872513899808129212))) (node (node (node (lf 13490004101) (lf 3178789) (lf 13490004101) (lf 13490004101)) (lf 102816082649251) (lf 14832771277) (lf 1621357445551800392)) (node (node (lf 47830836387863) (lf 3391829) (lf 47830836387863) (lf 47830836387863)) (lf 16174817457) (lf 52232641470535) (lf 9298240007367613317292)) (node (node (lf 990895282853224602) (lf 3416479) (lf 990895282853224602) (lf 990895282853224602)) (lf 9298023808194401697948) (lf 53332555816989) (lf 2056403)) (node (lf 11476983971) (lf 125908377215173) (lf 141302345474257) (lf 140204578824383))) (node (node (node (lf 95118293049477) (lf 3326257) (lf 95118293049477) (lf 95118293049477)) (lf 6936768500368374268044) (lf 62128917192721) (lf 109412288176133265261609002)) (node (node (lf 31338296188951) (lf 3277151) (lf 31338296188951) (lf 31338296188951)) (lf 16376103093) (lf 972895731106496662) (lf 140203907735727)) (node (node (lf 12819112095) (lf 102266124582956) (lf 12819112095) (lf 12819112095)) (lf 12953575599) (lf 123709890978005) (lf 8389615723)) (node (lf 99517413499043) (lf 127008023060679) (lf 15504023779) (lf 141303419248833))) (node (node (node (lf 10805715085) (lf 3350935) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 1080978823225868432) (lf 68726792478765)) (node (node (lf 32437673631771) (lf 3457383) (lf 32437673631771) (lf 32437673631771)) (lf 11585104749883086422042) (lf 119311441764505) (lf 13577312605488510795824)) (node (node (lf 53328528777233) (lf 1835104) (lf 53328528777233) (lf 53328528777233)) (lf 35737953509409) (lf 1826911) (lf 16846119099)) (node (lf 15503515811) (lf 114912455614661) (lf 125909316706469) (lf 3449251)))) (node (node (node (node (lf 13221798021) (lf 3490073) (lf 13221798021) (lf 13221798021)) (lf 25841543503907) (lf 1925325) (lf 131407277777123)) (node (node (lf 5704687635) (lf 3244363) (lf 5704687635) (lf 5704687635)) (lf 11879702701) (lf 119311307530437) (lf 139104396091597)) (node (node (lf 18143888236557) (lf 3424627) (lf 18143888236557) (lf 18143888236557)) (lf 106115557138605) (lf 104576584825608357357961242) (lf 974899)) (node (lf 123708011454609) (lf 55531042054213) (lf 1144037465621446814) (lf 69827243663455))) (node (node (node (lf 13490135177) (lf 3260711) (lf 13490135177) (lf 13490135177)) (lf 1053944579064422562) (lf 13758931085) (lf 16175145191)) (node (node (lf 10268893331) (lf 3359063) (lf 10268893331) (lf 10268893331)) (lf 3959857203) (lf 103367511432038939215151126) (lf 69826572574823)) (node (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (lf 35738356244527) (lf 53332555767885) (lf 16980549845)) (node (lf 29140078338083) (lf 117111747289221) (lf 8302034753247350751392) (lf 1153061709118423230))) (node (node (node (lf 253969) (lf 3473717) (lf 253969) (lf 253969)) (lf 8707709974640019669132) (lf 123709085556937) (lf 15906726059)) (node (node (lf 3825410057) (lf 3440993) (lf 3825410057) (lf 3825410057)) (lf 12752044182) (lf 53332287348821) (lf 1080995317913796782)) (node (node (lf 14966579355) (lf 117659824472116) (lf 14966579355) (lf 14966579355)) (lf 12819325103) (lf 121510733455517) (lf 8523833435)) (node (lf 15369347237) (lf 1646665) (lf 15504007331) (lf 1157564758318907584))) (node (node (node (lf 14026940553) (lf 3473729) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 6107603027) (lf 68727060930637)) (node (node (lf 10404368998033204142098) (lf 3359083) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 138001260044443) (lf 123709622493385) (lf 132507192107217)) (node (node (lf 53330676293649) (lf 2064508) (lf 53330676293649) (lf 53330676293649)) (lf 1441187619047604256) (lf 53332690001951) (lf 208915598884956)) (node (lf 15503515811) (lf 128107668906183) (lf 9003074085041039229124) (lf 3211529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12924c1c29506f5 0x15e42d54985876e 0x151c2d849878a6e 0x15d42114989889e) (w 0x7f410c498b8ac2 0x784005498d8c7e 0x61c033498f83a6 0x24bc4294187832e)) (q (w 0x24dc42d49919012 0x11c415c871490b7 0x26563ad877c9327 0x1e423fbc7f710b9) (w 0x249c44f49978aca 0x2666001841b0fd2 0x266e2ac85690845 0xcca45bc937116d))) (q (q (w 0x108a4cec35b06c6 0x26862ae899f8ade 0x23aa441c7fb1105 0x269642f89a3922a) (w 0xc3f4c7eb0fd1 0x1f9c498880a8fd7 0x21f24d3c00300c2 0x6d42f149a9925a)) (q (w 0x86c03f87169357 0x23c24d6c6450572 0x26c647289af9286 0x24d24d9c4710b85) (w 0x26de43d89b5926e 0x21ea4dcc37d0efe 0x26dc1be49bb926e 0x26e60be89b8937b)))) (q (q (q (w 0x98412e81b3047d 0x1fe63fc88bc8367 0x86245ec7f71271 0x19a4dfc2b90072) (w 0xb424e0c18d033e 0x14404349c3838e 0x271e2a485aa938b 0x204e03087f51025)) (q (w 0x14413049c9911e 0x202449787fc9397 0x38a4e6c0610056 0x246c39649cf8046) (w 0x274e0ce806693a3 0x12a24eac54f0efd 0x250c49949d78916 0x1cb43bf891b13b3))) (q (q (w 0x276e335877c9237 0x218a4eec48709a5 0x250c43c48638ff6 0x230e49688c293bf) (w 0x278e25f89e1928e 0x18a42ee82870dc1 0x27960fe82e10c4e 0x7b60ec81ed0015)) (q (w 0x279e2eb863b0c49 0x251a4f4c48b0e75 0x25024f5c8f5125a 0x3d417949ed9286) (w 0x150c0bc85aa93df 0x23d649688f493e3 0x1e9c4a0c9df1281 0x27ce4f6890c93bf))))) (q (q (q (q (w 0x135a4fac9b5121d 0x24dc46e49f7890e 0x27e62d58935926a 0x2204470c8e311c1) (w 0x27f64db838293f7 0x1e4a4ffc5650951 0x15cc3ca4a018ece 0x28162b384a89407)) (q (w 0x281e39c849f0c09 0xe0a504c3990955 0x5840664a0b9106 0x2272506c2e105ca) (w 0x18420d880b1262 0x284636086bb141f 0x452509c9431219 0x17cc39d4a1582be))) (q (q (w 0x28664f688da942f 0x25041bf4a1b8f4a 0x277e4ef837a943b 0x25d241fc907107d) (w 0x24b44744a1f89fa 0x9342f7884d11d3 0x28862458094909b 0xedc2ff87390949)) (q (w 0x140c4b94a238e86 0x289e2828976944b 0x210a514c46b0825 0x140c07748439262) (w 0x28b642d887a9457 0x212a4ddc9bb11cd 0x28be43d884b926e 0x2054411c9311045)))) (q (q (q (w 0x28ce3b489a09463 0x104c20884350795 0x28de24484a8946b 0x7ba1aac3550609) (w 0x28e610d82190362 0x243c473c93711cd 0x28f615280669477 0x24ec427c915109d)) (q (w 0x20ae3fd882a947f 0x290615281f90431 0x9ec0abc15700cd 0x29160fa82de9487) (w 0x291e0fc835705cd 0x292647589151175 0x1ef21a9c35300cd 0x7d41724a4b86b6))) (q (q (w 0x1d0c1db8604949b 0x294648a893a949f 0x28fe1268a3f0ef9 0x1862529c75b0efd) (w 0x1a1c3be4a559362 0x135a52cc75514af 0x1dcc1844a5b87ae 0x2236483888c94bb)) (q (w 0x1e4252fc6d30f79 0xcb416a4a618ece 0x7f410b4a638e82 0x10f421d879094cb) (w 0x29a61b582e294cf 0x29ae0ed82ad0435 0x85a536c6990c01 0x77c10d4a6f83aa)))))) (q (q (q (q (q (w 0x7e40334a71855a 0x29d61a782e294e7 0x16c2478ca1311e1 0x6c410d4a138a82) (w 0x27b44994a778432 0x171a53dc7a914f3 0x16b253ec46b0a0a 0x1e5253fc51b0a32)) (q (w 0x108a540c5730652 0x2a163b48a838ed6 0x12a2543c45f0b8d 0xd7c16f4a898e72) (w 0xb8a545c1f905bf 0x1d044bf4a8d86c6 0x2a4614f8066951f 0xd4a549c57d0f51))) (q (q (w 0x1fd4452435186a2 0xb8a1a9c81b0836 0x121c25447f586c2 0x2a5e2b9873f152b) (w 0x84254cc231060d 0x7440dd4a9b83a2 0x2a7e2c887be953b 0x2a863b687730fb1)) (q (w 0xd961b2836700cd 0xc0a1b3c1e305b1 0x227420d4aa386be 0x2a9e51d86fa954b) (w 0x2882554c5db0c01 0x1f245004aab8212 0x2ab635f86f09403 0x2a8a557c3b70bfd)))) (q (q (q (w 0xd841824aa3845e 0x2ace0338ab1820a 0x1c943bf4ab59546 0x1e5c397879a956f) (w 0x1e6e1548a9a8f2f 0x24e445cc92d1171 0x26964d282d09573 0x2aee39780511569)) (q (w 0x2af638f87250f51 0x1eaa55fc76105e1 0x18523d5c7ad0e32 0x7f44bd85cb0e96) (w 0x1b41f547ad83e2 0x11f425f406d87e2 0x57c294859c9583 0x1a4434f8a829587))) (q (q (w 0xc0a541c7970f2a 0x196437082870506 0x44e0ae8112958b 0x1df2563c92d1271) (w 0x1d543be4ac9917a 0xf7432083d89597 0x2b3e15f82d0959b 0x2b4635f857d0f55)) (q (w 0x1f963f2889b0835 0x226e040827d00cd 0x1292569c46f00cd 0x1d9c52f4ad58762) (w 0xd41dc841094bf 0x2b660fe862695af 0x19a56dc5d90bfd 0x198c39d4add854e))))) (q (q (q (q (w 0x27664ec886a95bf 0x3040334ae19596 0x162c24684d295c7 0x7941e186048b17) (w 0xef42114ae58e86 0x2ba63b4876b15cf 0x18e43024aeb894a 0x2802576c5d7076e)) (q (w 0x12242564a018646 0x2bae39b8aea95df 0x2bc60ac808100cd 0x21d2579c1e5042d) (w 0x1841a6880f120e 0x21d615a8394869b 0xd3c1824af58336 0x22fe4a188be95ef))) (q (q (w 0x1df2577c55d15dd 0x45257cc17d13fa 0xc0c180877702b6 0x1c9438f89de95f7) (w 0x17a4390877c93bf 0x2bfe4db837a95fb 0x18ec1094b018efa 0x29ee53d877c9607)) (q (w 0x274a582c0c505c9 0x641e349d38316 0x85c3008605087a 0x2072583cae503ca) (w 0xeec302481d9352 0x17644cd87909353 0x207a584c73d0e6a 0x56c08c481f91c6)))) (q (q (q (w 0x9fc0db823e9617 0xec427a84a4961b 0x982587c7370e5e 0x1fbc4504b1180b6) (w 0x228646887ef8836 0x1c5a589c1f505c1 0x3941084b158c92 0x71c4d285e6962f)) (q (w 0x2c6631d8600934b 0x180258dc0c505c5 0x2c7639a872f0c8e 0x2c2a58fc33d05c1) (w 0x18d42f84b0b8122 0x1d9c4c04b21873e 0x2c962e585e69647 0xb9244fc89f0835))) (q (q (w 0x11442d84b278192 0x2cae21f86069653 0xb82596c1e305a9 0x9dc11e4b2f83fa) (w 0x229c49788089663 0x2cd622d8b3380c2 0x184a12fc05b04bd 0x2ce61e78b378b96)) (q (w 0x2082405c80b00c1 0x19e43be47fb8ff6 0x2cee2788b289043 0x179c475ca5111d5) (w 0x26464c8806094a3 0xa840334b3d8536 0xf3c30c42a1855e 0x2d060fa8a0c967f))))))) (q (q (q (q (q (q (w 0x2d0e3be89f50df5 0xb92592c39f1649 0x1d145964b4583e2 0x17442e98998965b) (w 0x2d2635d8998968f 0x17a25a5c31505a9 0x1ccc2574b4d91d6 0xc8416944a7894e)) (q (w 0x2d3e19e82e8895f 0x136a5a8c77515ed 0x55a5a9c4d50802 0x55e17282e3050a) (w 0x2d562b384ff094d 0xe0a5abc55d0a5d 0xba240ec0e3103a 0xc4c16d4b5983e2))) (q (q (w 0x2296452841a96b7 0x1d6c5aec5490efd 0x129c243850c96bf 0x1cfc2b98b61895a) (w 0x2d96154839096c7 0x135c26c848d0b39 0x2da62ef873a96cf 0x1302400c9271001)) (q (w 0x1ec41704b6b8166 0x22225b6c1fd0c4a 0x1f8c0014889924e 0x63c09e47e3925e) (w 0x1d543d44b6f80a2 0x2dce49c877a96e3 0x2dd624085790975 0x86256cc73115b1)))) (q (q (q (w 0xf410c4b7785ba 0x18925bdc2b916f3 0x2df639881fb0daa 0x7dc5bfc2310375) (w 0x95a5c0c73103a2 0x18025c1c1d10462 0x8ea5c2c73d03ca 0x2b1c3bf4b878cca)) (q (w 0xdc579485d90ba 0x7ec36e8624958f 0x2bce22886fa83f7 0x180a5c4c47d0981) (w 0x126a304c6090e62 0x21a5c5c77f0e46 0x3140784b8d8072 0xda41b58066971f))) (q (q (w 0xb840fe86de9723 0x2e4e3e087bf0cc6 0x19a51ec2b51479 0x102a5cac35906ae) (w 0x19a5cbc43b086e 0x1ae43d34b9982c2 0x108a5cec33d1737 0x1c5c2208b9f8cb2)) (q (w 0x1d5442e4ba18e2a 0x2e8e0fc82e090bb 0xb8c17080c114e5 0x10ec2208602974b) (w 0x2e9e11282f08c07 0x1c4a5d4c3d709a5 0x2eb63688bab8d26 0x2ebe31e86d30e29))))) (q (q (q (q (w 0x27125d8c6a30e25 0xac6158819508de 0x1dfa407c907101d 0x1ae437c49c58eaa) (w 0x2ed636c87bc9767 0x20ba5dbc1df0c11 0x12ea417c809125e 0x1821f0c5a907c2)) (q (w 0x7c410c482f905e 0x16142c18a0e9773 0x2ef608a83049777 0x1ef25dfc69d0c11) (w 0x8d41814bc18da2 0x2f1618c8bc38eea 0x13625e3c03f01e5 0x7741084bc9818a))) (q (q (w 0x2f362c887c29797 0x9725e7cba31725 0x1efa221c4410886 0xb8a291c5230a42) (w 0x15dc2694bd18196 0x2274498890497a7 0x2092364c41b0d92 0x1fa607f80030fd2)) (q (w 0xc0a44ec2330375 0x8c418149058eea 0xacc151806697ab 0x27464a189d08547) (w 0x164423584f90b79 0x2f6606482e297af 0x290a5edc5db0375 0x250c4354a438102)))) (q (q (q (w 0x21ce442887290d7 0x2f7e49f8bdd85e6 0x25120a6c14d16e1 0x842436c86d126e) (w 0x1f9c0014be1805e 0x2f8e3b987c28fcf 0x188a407c80f00c1 0x16442e04be587ae)) (q (w 0x1afc2e5861497cf 0xd6c3e6839497d3 0x2fb6236806697d7 0xb5a5c3c283170d) (w 0x1cfc5774bef8e8e 0x2bb63a18aec95df 0x2df25f1c36317c5 0x19145384b7d8c7e))) (q (q (w 0x2b5e2818ad694e3 0x2dea5abc48916ad 0xc6455d4b7b8c92 0xf8627283e09577) (w 0xa3f9c7f30005 0x1fc400147ed8fda 0x1fc640680608007 0x182404c80900c1)) (q (w 0x20b40a840619022 0x203641981ae82a3 0x106a0d7c835035d 0x22c4242441b9146) (w 0x20b645984849023 0x147a242c8af0909 0x233428f48339196 0x20d648086568a3f)))))) (q (q (q (q (q (w 0x1cb232bc8ff0cad 0x247c39648a3923a 0x22c6491872c915f 0x1d42396c9210e59) (w 0x24ac3a848b39252 0x1d4649287509197 0x20ca406c9431019 0x250c32b48339286)) (q (w 0x225e48a88968caf 0x244a466c91511ed 0x245441a48f7922a 0x22664718898906b) (w 0x228a463c8e3118d 0x24b444a48a3926e 0x22be49688ae912b 0x542428c88510a1))) (q (q (w 0x22140d74151910a 0x20264978808835f 0x2a923f3c9310fcd 0x249c44548859262) (w 0x205e49388169117 0x23f241ec9271079 0x249c24248e3924e 0x1d464938750890b)) (q (w 0xa3f6c9070fd9 0x2364030400391b2 0x106e46c841a80c3 0x206a401c8771005) (w 0x21dc414481b90ee 0x215e43b88569053 0x2d5a3f9c8770fe5 0xc6455a48778ed6)))) (q (q (q (w 0x227c34281ce91b3 0x73e3f187eb106e 0x12aa41bc1110015 0xc0247ec72f0e6e) (w 0x23fe1a88067020a 0x122c05e810f0129 0x24063a18606821f 0xd52483c5cf13a1)) (q (w 0xbc04343558ee6 0xd8c3b983029227 0x4141b08300922b 0x1ddc41b8304923b) (w 0x110421e84ac923f 0x97421f84ac9243 0x1faa221c9210886 0x2612491c2c10586))) (q (q (w 0x11bc04349258e86 0xd8c52e49278076 0x1d0c2ec873a9253 0x24b63bb852e9257) (w 0x3ac545803900cd 0x842087c0bf021e 0xd7c03380390556 0x7d417282e10182)) (q (w 0xaac548492f83a2 0x24de3988a889263 0x1c5a4a1c3191395 0x283a4c2c4710f96) (w 0x171a52ec2910cde 0x12a2544c4710f96 0x188a552c72f0e6e 0xa5437d46238db2))))) (q (q (q (q (w 0x2d5e4e483d4956b 0x1fa25f8c221134d 0x1aac2114bf38a36 0x1e5c3b4876b17eb) (w 0x27b43d34bf78f2a 0xc423822897f3 0x2ff62278a0e97f7 0x2a5ffc67d1641)) (q (w 0x27cc37d4c018036 0x88c2e9880c9807 0x15ec2c08a0e901b 0x301e39e8978980b) (w 0x4f2604c6831809 0x6d439d4c0b8036 0x303e2e58618981b 0x30463a586bf0f4d))) (q (q (w 0x3012549c74d1525 0x3042609c4530896 0x1d841a1837b1282 0x1e944f084ba982b) (w 0x30663b08c10982f 0x245a60dc7611525 0x1674269491791c2 0x28ec3794c1d8196)) (q (w 0x308632c86de983f 0x308e3b083431525 0x309635286950845 0x22b2613c8e71125) (w 0xd1c3f84c298fe6 0x19c46044c2b868a 0x307660e84d69813 0x12411287e51009)))) (q (q (q (w 0x1ef2616c24d0492 0x28b41684c2f8d72 0x30ce3e389769863 0x30d63b486950f31) (w 0x306461bc9f30de5 0x1d344ba4c398d7e 0x239c2e485e89877 0x30fe1a587a8987b)) (q (w 0x310633685cd0bd1 0x310e35f874b0f49 0xb4a622c3431831 0x22bc4a34c4783ce) (w 0xd2436187a69893 0x160461f4c4b8ec2 0x1cf43cc4c3f8ec2 0xdf2627c6a7189b))) (q (q (w 0x154a628c16b0682 0x16a22a9c7ef11a2 0xeb229fc44f0a7e 0x1fcc44382c5120e) (w 0x16aa1d6c8a50fca 0x5e41be45338a66 0x241e422822a8fcb 0x170a629c46b0b85)) (q (w 0x1a643c84c5588ca 0x5f41be4c578e7a 0x316e2bb87a898b3 0x1bec1398b3308b1) (w 0xd6c17044598de6 0x317e0d287ea98bb 0x181a630c6550451 0x5ec3f84c638bb6)))))))) (q (q (q (q (q (q (q (w 0x319e4e58b9498cb 0x1cea634c1b904ad 0x8b41444c6b891a 0xa260a282f2845b) (w 0x1542636c35b05c5 0x2f4415048a19142 0x51c07f42a1871e 0x240a637c2f705e2)) (q (w 0x38a346c68d0836 0x319c1c749038176 0x177c0ff862498cf 0x227c2e787ea98e3) (w 0x1b443b787ba98e7 0x31de393861898eb 0x1b2263cc6c50c25 0x50417946c984d6))) (q (q (w 0xb142e788a28283 0xd040a0837c98f7 0x31f6213889e8283 0x116a157c2af1395) (w 0x15042d8849b084e 0x22e424d49cb82fa 0x1ccc2ff4c7f9272 0x320e4da877e9903)) (q (w 0x28424dcc5411371 0x1bec3798457089e 0x3242478a5a9423 0x286e50d85a894b7) (w 0x11fc29c8c7f0efd 0x3fc41488a4990b 0x20a617882f30ca6 0x126a643c2f3011e)))) (q (q (q (w 0xb42644c5e70e4e 0x1bc2645c77d117a 0x1e92646c77d13ea 0x1df2647c74d0afa) (w 0x1bca648c9a31276 0x324e56589f593ea 0x27ce3d289f30de1 0x12aa4fec9fd0f05)) (q (w 0x2f0264ac7310e72 0x2f063ba87cb06c6 0x181264bc59113b9 0x32663a183b7192a) (w 0x2ec615984691761 0x269a64dc72b0975 0x27da05ac0b7016a 0x120c4cc4c9d818a))) (q (q (w 0x8045714c9f8902 0x32865ca82e105c6 0x328e47e843b1549 0x32962ab858d0b81) (w 0x17042e3859317d9 0x158c23285c697db 0x32a62358414994f 0x227a4e4c9c907a1)) (q (w 0x2c7a655c3d11116 0x76c5ad4cad83e2 0x32be60f85e696b7 0x8ea56ec2b915b9) (w 0x42418241b7836e 0x6de13f81b69963 0x1df213fc461088d 0xa54340837f136e))))) (q (q (q (q (w 0x1bec47b887e88c3 0xc3c08a4cb386fe 0x29b265ac3090606 0x17f43cc4a6d8c8a) (w 0x2c8c62b4cb7895a 0x32ee2eb86269973 0x1bea505ca0b1191 0x23e248bc5b1122e)) (q (w 0xc8c5964cbd918e 0x13ac0bc8916997f 0x216248bc54308a2 0x292424d4cc193a2) (w 0x330e3b487929493 0x33160ca82b5072d 0x12ec663c723191d 0x23e447a88c7128e))) (q (q (w 0xda436f4cc98c26 0x16bc4fd83809997 0x1eec3de8577067a 0x12fc3918a92999b) (w 0x1c3413e86e2999f 0x26bc3094cd18e2e 0xd32669c8e50b96 0x1c9c2f74cd584da)) (q (w 0x2ff622b8bfc99af 0x336647a89470f49 0x1cea66dc55d0951 0x1c9c3094cdd8bba) (w 0x338601183f299bf 0x30145ab839d07d5 0x1d7c5074b578afa 0x339624384a499c7)))) (q (q (q (w 0x338a673c47d0975 0x132c3134ce38eba 0x2024402804899d3 0x2cc4f187aa99d7) (w 0x278e17082e5067a 0x2f42531c1db14c5 0x136626c8b6702ca 0x1e9a5b3c9fb0b5d)) (q (w 0x2ff63768bfd0eba 0x33b660887210c25 0x1802677c4510b5d 0x130a678c7990e6a) (w 0xe642f34cf3997a 0x15f42bf834c99eb 0x1d3435f8b3899ef 0x2fa63178be89673))) (q (q (w 0x18bc3a586bf166d 0xa140b2836c966f 0x2e267cc4d505ca 0x24d42d44cfb902e) (w 0xf8424d4cfd8ef6 0x22c05c4cff91c2 0x340e4f5861a9a03 0x26d45654d059822)) (q (w 0x19e431a8b429a0f 0x342e143836c9a13 0x26ec1bf4d0d8f62 0x343e0b989c69377) (w 0x98412b865f047d 0x85a688c1dd00ae 0x1dfa689c019003e 0x218c1684d15926a)))))) (q (q (q (q (q (w 0x34664f68b709a2f 0x1d544fcc9f90efd 0x1b0c35e8a0e9a37 0x347e3ab877c9a3b) (w 0x34861488a5d141e 0x283a68fc66f1a3d 0x305a691c345068e 0x160c3a686bf079e)) (q (w 0x20c2064d258902 0x1efc26482e29a4f 0x34ae0aa82e29a53 0x34b640580970fcd) (w 0xb44697c0a51245 0x34ce29884a89a63 0x283a69ac0b305c9 0x230269bc57f0af2))) (q (q (w 0x8c0794d39936a 0x341635f8d049a77 0x1df42188535113d 0x1d643bf4d3d8efe) (w 0x2dd469c877e9a7f 0x309c1f54d398eb2 0x1afc61b4c278bce 0x14e45074d419822)) (q (w 0x26405387e69a87 0x32be33c8cae9a8b 0x16aa61bcc370f4d 0x16aa50cc7a91432) (w 0x351e0be84ed0a82 0x2dc26a4cd330efd 0x19fc52e4d4b8b0a 0x70c1684a5d8532)))) (q (q (q (w 0x1f9c6a7c8631a9b 0x31626a8c80b127e 0x1940204d539282 0x355e4758aca9aab) (w 0xe0a6acc6791595 0x19dc3be4d5b82fa 0x6fc6964d5d8eae 0x35860f882169abf)) (q (w 0x14ba6b1ca790f4d 0x5943de4107820e 0x2aba6b2c6d30f76 0x1f2c3dd4aaf8e86) (w 0x34ac44d4d678b22 0x34ae1ad83930722 0x2b4a6b4c191072d 0x1c52569cbaf1aca))) (q (q (w 0x6140334d6b88d6 0x2c461568b10830b 0x35b636785dd0c49 0x2f9636785dd17c9) (w 0x8fa0c2c1950309 0x1a4e13082570d26 0x17fa6b7c5670959 0x70c3f54d718e7a)) (q (w 0x72c04d87e69ae7 0x1f1452f4d758386 0x9ac133861494bf 0x265e39f89969aef) (w 0xeaa4ffc73f13fd 0x10b62f685e9085a 0x3cc077815515b9 0x35ee0fe82191af3))))) (q (q (q (q (w 0x35f6079815501dd 0xeaa6bfc0c101e1 0x1df21d5c7e3110e 0x71c34382d10e4a) (w 0x14f629e8d3e910f 0x27da69fcb4d14b1 0x28aa6c0c0c509ee 0x3041734d83817e)) (q (w 0xa945ca80671b0b 0x17346394d87856a 0x362606284d498e7 0x16aa6c5c1f10421) (w 0x1df26c6c5370af6 0xb6a6c7c7570ce6 0xe426c8c7470656 0x2caa6c9c7cd06b6))) (q (q (w 0x1dc46354b2b888a 0x36563bb842298d7 0x365e32083d70c51 0x366634f86910845) (w 0x27fe24384f313fd 0x33243908727182d 0xf3c3a684e50afa 0x12ec39187a49993)) (q (w 0x251c47c88c70e9a 0x2eec3d44d9b91ea 0x24cc226845513da 0x1af4361877d1a12) (w 0x1d3433c8635186e 0x1c943c04d9d8eaa 0x367e42d89b505a2 0x7946d0c1d50015)))) (q (q (q (w 0x2b7e56f86e09b47 0x2d726d2c2eb06f9 0x15244fc4b5d8eaa 0x84c03e82169b4f) (w 0x36ae00c83ca9b53 0x13145b881470171 0x1d543a685831066 0x2fe26d6c9ed117e)) (q (w 0x2b2c649893306e2 0xdc63aa874b0d7e 0x1e92310c62107b5 0x18bc35f8aad0b4e) (w 0x24ec47b893313da 0x16343b887be8b4f 0x18941ff862a97f3 0x36c60ad80cc9b5f))) (q (q (w 0xc8c4b2834312d1 0x16409a4db3862e 0x3fc3b182f280b3 0x1d8e4078827141e) (w 0x86a6dac03d0435 0x31c1714db7807e 0x172c31786149b73 0x251c66384be9b77)) (q (w 0x36ec47c88f5118e 0x36ea663c57d0d7e 0x36f635f8933135e 0x27e26dfc9b514b1) (w 0x1b8a6e0c54902e6 0x36e40334dc38cb2 0x371619582d29b73 0x36f26dccb951b71))))))) (q (q (q (q (q (q (w 0x1d543bd8dbd8e96 0x1bbc2d44dc78cf2 0x252c4da88e10ef6 0x1ba467e46ef928a) (w 0x15f43778c8f0dda 0x18bc2f446ef8eaa 0x125c48d4cfd8b96 0x1dec49c88e90bde)) (q (w 0x372633c8cfc892f 0xd761ae86d70f79 0xb841ca81f90309 0xa0411d4dcb86b6) (w 0xb8c19e8ad09b9b 0x331c47a80b3128e 0x373e35f874d1b76 0xc3c6e8c185071d))) (q (q (w 0x19e46ab8dc89ba7 0x375619082d69aaf 0x373c35f81f113c5 0x373e23e874f0afa) (w 0xf2a6ebc6b90c51 0x376620783cb887a 0x236c45f80d31581 0x376e27385410b56)) (q (w 0x376a6eec37313f1 0x23a42f74ddb81b6 0xc5416b4ddf9272 0x378e33c8c929bc3) (w 0x376e3a6857d1bb5 0x1dec2d486e7191d 0x1d5449c88df128e 0x1b9e26f85410afa)))) (q (q (q (w 0x86a6f2c43908f1 0x37a601b8de783ca 0x1e9a6f5c0c714d1 0x37b63a583450d8e) (w 0x8ea6f7c1ad03e5 0x19c47f815b16a2 0x7d46e982a9056a 0xc3c17182e103f2)) (q (w 0x58468648ff869e 0x7f431282e105ca 0x37c601e8b9496a3 0x36c26f9c2e10432) (w 0x1a045654db18122 0x37de0fe82e49beb 0x37e601b83bb081d 0x13026fdc8f10de5))) (q (q (w 0x122c2564c7798ee 0x37fe39c84ac9bfb 0x77410d4e0195ca 0x3816155802f1c07) (w 0x862703c6610e75 0x3722704c213002e 0x1302705c6791922 0x26d4463877d0e46)) (q (w 0x172c30c88f311f2 0x1302706c74f0cf2 0x1c843918619197a 0x6f416c4e0f8e9e) (w 0x7e41b482e09c23 0x84c6d482bc9c27 0x38566d88928857b 0x16c449ac9350f05))))) (q (q (q (q (w 0x38660b985491c2f 0x12ac254843b0791 0x387647587829c37 0x12a41cc85310bce) (w 0xefc0104e1f8956 0x388e2af84229c43 0x38042ec8e258ae2 0x2e2a700cae50786)) (q (w 0x385a5c5c8b7136a 0xb6270bc54902f2 0x38a62458e27931e 0x38762a08e1d1649) (w 0x38ae47482cf1641 0x24e445c88e91911 0x7044cc4c898f02 0x13c42288e189c5b))) (q (q (w 0x5f42288cb29c33 0x38be46388ec9967 0x38c626088c70e59 0x38ce3b983630f79) (w 0xb8271ac7550f49 0x12ea0b0c2e502c2 0x38de2be8a930e46 0x266271cc39f0bd9)) (q (w 0x34f271dc39d0746 0x172c59f4e3d9b1e 0x42409d4b3f8c62 0x114c2d74e3f8632) (w 0x114c0bf85b09c83 0x123c06484da9c87 0x391e0ae836c9c8b 0x303a5a0c0091681)))) (q (q (q (w 0x36fc4a24c0f8c62 0x1d8e11087629b7f 0x3322724ca791831 0x612725c6330d7e) (w 0x39361c88393054a 0xad4727c02f0435 0x2d961938b649ca3 0x394e0e3867d19f9)) (q (w 0x395619485750f2d 0x395e0fc835f05c1 0x39666d48041042d 0x396e5ca8bd100cd) (w 0x397603280411481 0x397e2a48d150b61 0x19f47298a3b1559 0x397400b82129cc3))) (q (q (w 0x290652081f9054a 0x27ca72ece051cb5 0x19e42a285351a3a 0x18ec65d49f38eaa) (w 0x39346628b949977 0xedc3238ada998b 0x19f414786f295b7 0x398e32385fe9c9b)) (q (w 0x37ca732c3890f21 0x2b1a6f9c1fd0c82 0x36a45ca4ac78c8e 0x32aa733cb1303aa) (w 0x2a655c57d0af6 0x39a6704821303a2 0x37c65898df10f35 0x37c400580371795)))))) (q (q (q (q (q (w 0x13525e5c2a9164e 0x13472d4df187fe 0x7e415481dd04c2 0x259462588129cd7) (w 0x3246dc8a7500d2 0x39ac4a3800b0e96 0x23d45e581f903ea 0xc9c6f9897b166e)) (q (w 0x257465588a50552 0x19f433d866d12fe 0x15ec4b7866b0cf2 0x19b62be89750b02) (w 0x2d4c26a83ff0435 0xffe064848f1c8a 0xe4233dcdf109b5 0x19ec16e873b0f0e))) (q (q (w 0x108c2f1876b091a 0x39ac10d86970d56 0xc9c1ff800b006e 0x1694145878312fe) (w 0x1bc437981bd12ba 0x26d44868cfd1ca6 0x36ec47989af11ce 0x25ec3a586bf0c5e)) (q (w 0x17940f881fd03ea 0xffe2be89750aee 0x244459b8e4d1391 0x23944748457135e) (w 0x1afc3178e531cc2 0xad41528e5a9393 0x27244bd8b539be6 0x19b41ff8bcb12ba)))) (q (q (q (w 0x25bc2be858112ea 0xf415a821887ff 0x2726170866d972a 0x1eaa655c1fd0c82) (w 0x26bc4f687ad163e 0x39ac3c3873a9be3 0x178c08a800b091a 0x2f0c47f8bd10122)) (q (w 0xc9c5b28af714ea 0x1d844bf833d12ca 0x1e9471a87ab0ea6 0x7d43d688f5128e) (w 0x25ec3a585e51796 0x1d8453a896496cb 0x23d405989470f4a 0x18bc0f887ad198e))) (q (q (w 0x1e96273874b0d7e 0x1e64256866b19e9 0x1f640b385ab0a62 0x33d62d18391071e) (w 0xc9c4a98d0f12fd 0x2844a94e4d864a 0x199c12e80511cd7 0x2e5439d85e30cb6)) (q (w 0x172c2f286e519ea 0x39345a082a90c5e 0x394c4ae897509ce 0x25fa67ac0cf12f6) (w 0x25cc67a873f1ab2 0x2514451847b08fa 0x25943b082bf191e 0x24cc2e5879d15ee))))) (q (q (q (q (w 0x236c4ba84e71c9a 0x394c4ae8b651b62 0x18bc3a58df111ca 0x33c655897b0d7e) (w 0x1da44cf8dfc99eb 0x17b44bf839910ee 0xf410881bd1b92 0x373c5ca859f12e6)) (q (w 0x1cbc1708161141a 0x168c3ce8db119ea 0x25d427382a90b96 0x2394729895d16ca) (w 0x1afc31780cf1be2 0x1e941728cab12f6 0x394c4ae8b6512ea 0x1afc3178df111ca))) (q (q (w 0x25bc1ff8cab12f6 0x2f821ffc2eb12d2 0x37dc4bd47a583ba 0x1afc66c8dba96cb) (w 0x7c40fe897b0e96 0x29d44b2876105ca 0x336606d8cee94eb 0x33d6278894b11c2)) (q (w 0x29d61758a7512d1 0xe644bf8b6312a5 0x17c452c89730142 0x237c47389b51c56) (w 0x18d41ef80cf11ba 0x168c66c867d038e 0xd3c1704dc989e2 0x37266e483fe9be3)))) (q (q (q (w 0x381417081fd0c95 0x24411880670016 0x2a8457b83031546 0xc341c7839102aa) (w 0x25fa550c2a9069e 0x2cbc4bd4e4d991a 0x25943b08c431cdb 0x168c2f283df1542)) (q (w 0x21ac55f4e6f8dca 0x8741f9c3f31122 0x18ac0dd8023079a 0x2c2ef81d10f36) (w 0x1ae44ba8b270f4a 0xcf45ca87ab1836 0x310c4bd81fd1cde 0x2a844b28761057e))) (q (q (w 0x1b946e4895d0552 0x179417589690b46 0x18d422884f107be 0x18aa53aca7507fe) (w 0x177c1ab848715be 0x2b7e0fe8b131682 0x29d61ff8cf514e9 0x39a40fa8e5d0015)) (q (w 0x3914520895d0552 0x25ec1ed864b1cc2 0xb8267ac5e50dca 0x7f43d28dc9972a) (w 0x18ac1e683f29cbb 0x8c10e82330dc2 0x1e6c19e83570376 0x2c58985df03a2))))))))) (q (q (q (q (q (q (q (q (w 0x2a844b282bf1cba 0x168c372879d05ca 0x7f459384f10bca 0x114431a857719ea) (w 0x15f44ba80cf07be 0x17c404b8e3a8467 0x18d444988e71882 0x23921f9c67d038e)) (q (w 0x173462082250cae 0x1e6e3b0867d0d7a 0x17c404b85cf1c75 0x2a8648788e70bd2) (w 0xe7447385cf0bd5 0x2d5c602889307e6 0x1bc437d86c3052e 0x1144278879b1542))) (q (q (w 0x71c2c0857b0c6a 0xaa411943f38cfa 0x37c44b283f312ba 0x25d467a860b03fa) (w 0x18d453a85770afa 0x33c1ff83df08a2 0x1822119c2eb12d2 0x368c3708d130cb2)) (q (w 0x2c9c52086250016 0x175c5a9863b1cce 0xad45f043f383fa 0x2c9c00581e51b92) (w 0x25344398abe87ff 0x6ec60c821d0bd7 0x2c4c0ea85db067a 0xffe4bd82bf07fe)))) (q (q (q (w 0xbc1ed8e450015 0x2a44b9479b807a 0x393253ac9611127 0x301421284230ed6) (w 0x27b430a8c4b0ba2 0x1974556890d135e 0xf0c39d86070cd6 0x1d8453a8743090e)) (q (w 0x7c44bd86bf0e96 0x25bc228862d00d2 0x191c3108e450016 0xffc0fa879b0436) (w 0x25a415a86e507e6 0x25d4119897905d6 0x1e744b085770afa 0x302414d4621819e))) (q (q (w 0x1be4625880910a6 0x23d44868947155a 0x18842e48615135e 0x18b4323896f08a2) (w 0x1a415a879b0436 0x1afc3a585810aee 0xffc0fa81f112f6 0x33c3ce86e507e6)) (q (w 0x8cc4bc857d12ea 0x396c4b082eb12d2 0x1b941f983ff03f2 0x15f44ba80cf0f3a) (w 0xbac4b4823312f2 0x13d4449429b92c2 0x123c72284d507b6 0xa6c0f2800b0192))))) (q (q (q (q (w 0x25d41f983ff03ea 0x1e7406785770afa 0x25e417589690dca 0x25214dc9610466) (w 0xb8c19e82f301ea 0x79400580c9091e 0xad46da4621857e 0x2a863238e5b10a7)) (q (w 0x2a844b784f119b1 0x252c43988e10c42 0x310c0fc81f5129a 0x33c1f9897b07fe) (w 0xbac4b486e50f3a 0x1d844b0823312f2 0x7f465d43f38536 0x392c310c97b07ff))) (q (q (w 0x2ab64ba896f07b2 0xeec6fc8de50c11 0x7e46dc4b538c8e 0x2c5abcb9505c2) (w 0x33c4298b531682 0xedc4494be18c8e 0xbac5ab89689813 0x2d5e0f281d50016)) (q (w 0x122c50d85310959 0x103c28484490e86 0x30245ab803d0822 0x2f840ea81e50016) (w 0x32ac4bd83dd0d7e 0x1d342738aad0c8e 0x1d8414d83f312ea 0x25a42d186e5019e)))) (q (q (q (w 0x2584119897905d6 0x259447f8e6a8467 0x258417589690466 0x26bc66f84c08467) (w 0xc94633429b917e 0x18cc1e7829a87e7 0x247c6e6830691ff 0x44400480050842)) (q (w 0x25d464e89728223 0x13c427284eb129e 0x18c42f4491f89ba 0x121c4ba4aad8b96) (w 0x2045d04b5792e6 0x2f8623885c50b7a 0x17b2604c43508ed 0x108a633c3a30396))) (q (q (w 0x1e0a64ec5570ac6 0x18cc1f54cab917a 0x1a5c3c94cd988a2 0xc1e11a830699bf) (w 0x17b267ac2cf0bd9 0x78416c4d1391ca 0x2cc01180ee9b93 0x22fc44c84c107e2)) (q (w 0xe7c2f688e511da 0xf3c23e85cb0c62 0x23c430d489989c2 0x37362828ca891e3) (w 0xbe26f2c1090015 0x365217cc75b0446 0x17743114d958eea 0x2fd634b8bf48c47)))))) (q (q (q (q (q (w 0x2f9261ac73d1869 0xc941574be58c7a 0x29b639e8a6c855f 0x37a21aec7cd06b9) (w 0x191c6fc4de98c8e 0x2c963188b249bf3 0x1e9256dc74315b5 0x1ddc08847a58556)) (q (w 0x2036162880c8223 0x33c2642c7591909 0x1a8c5884cf18e7a 0x2ce63178b389623) (w 0xbe2700c7431c01 0x2b1c58342f9858a 0x2c1e3af8d24958f 0x12a2688c0071a21))) (q (q (w 0x7945a94d258e8e 0xa6e3a7829a96a7 0x32da60bc74d182d 0x18c470e4cb78e7a) (w 0x38de3a68e369c3b 0x35ea44cc74f1131 0x1d3c6634d7b8c7e 0x278e3a689e2998f)) (q (w 0x34826d6c4811b59 0x107c35b4d218532 0x1afc22d46af8d5e 0xf4c2138809114e) (w 0x16a403887f11116 0x9d4560814b0b56 0x24f447083e11526 0x12ec49c88b90936)))) (q (q (q (w 0x22fc23e874d0afa 0x24cc4f68c8f09be 0xf4e2a087550efe 0x2f821f0c74b0b4d) (w 0x137c6e745a78f96 0x229e3178e0c8d6f 0x3aa4e5c4ed1395 0x15743c84be18072)) (q (w 0x32026e7cb230e7e 0x4344964c818e72 0x1dd432f8308925b 0x393671284a89c1b) (w 0x2dfe2ef81d116fd 0xdb2417c82f0301 0x58417081bb0502 0x1e9c38f82d09cbb))) (q (q (w 0x21e443d89ed10b6 0x34bc71e4e619b4a 0x34be42d89b505a2 0x1dfc3428535141d) (w 0x399e3aa8d8f1596 0x346662c8d1910f1 0x39be40788190175 0xe4c13d807d1731)) (q (w 0x1a443c94b99872e 0x654025813c9ce3 0x241632f89049ce7 0x39d63bb810d0609) (w 0x3222347c68f0c01 0x39de3438c89873e 0x982484c0611211 0x1b443e04e7980ae))))) (q (q (q (q (w 0xa1c3894e7b8f9a 0x2d843218c809cfb 0x1c3a640c743095a 0x1bca73fc7150872) (w 0x1afc60f4e819222 0x4343bb8a989d07 0x1dac3cc4a998632 0x248a742c3310d4e)) (q (w 0x1f2c4be4e878156 0x1df2744c98112ee 0x11043ca4e8b8e32 0x15c42524e8d8f26) (w 0x19e42f84e8f8762 0x3a4e34b84229d23 0x144211877511b1 0x108a54cca9900b6))) (q (q (w 0x1d545494e958ae2 0x16fa74cc9ed1d2f 0x1cfc5014e9b8ace 0x19e44bf4e9d8eda) (w 0x17a274fc97912fa 0x24c45c14ea1837a 0x7de0fb8b7e9707 0x1ff25bfc0a9129d)) (q (w 0x9f43704ea38fc6 0x1ca447485e89d4b 0x1d344af4ea79272 0x3aa64a287a692bf) (w 0x1dfa755c1ff05c1 0x24e457e4ead8932 0x2bf642f87f71346 0x2e0a741ce8319f9)))) (q (q (q (w 0xc641188a99123a 0xdec4db8a588463 0x244422886f0923b 0x2a66590863511d2) (w 0x2e0e0b08e5700cd 0x19f4729862f183d 0x2a9a757c295183f 0x1ac2553c63508a2)) (q (w 0x283a758c1d503a2 0x29545924eb38526 0x2b3a52ac5cb079e 0x1d1c6ea4eb590c6) (w 0x3ade0ed82d29bab 0xf2273cc1dd1cf1 0x12a42fd801f080e 0xc5c16b45fb895a))) (q (q (w 0x3aee05f82e49d73 0x1dea75ec0b30985 0xe7c33c849b1572 0x3afe245800a9573) (w 0xb5a50eca1d1831 0x6441c74ec18e82 0x3b16340877c9d87 0x1e0a763c32b05ad)) (q (w 0xf3c25d4ec98cfe 0xa543408c929d97 0xc41c81cc9d9b 0x25c05287f2839b) (w 0x5fc14c83829073 0x3b4626e849a9d9f 0x3b02769c83d1855 0xc6c3cc4ed5865e))))))) (q (q (q (q (q (q (w 0x3b661cd849a9daf 0x224a76dca3b0de1 0x148449b4edd8e86 0xf5c27a89dd183a) (w 0xd0c1be4edf8e72 0x10b638d842c9dc3 0x1cfc3b686a10f31 0x25cc4bf895d12fa)) (q (w 0x16ac21485ae9dc7 0x254c2b9897e9dcb 0x30c41c14ee792e6 0x209c07f4ee98e3e) (w 0x16ac28d87ed0b02 0x220443588e105e6 0xd0c770809710f2 0x3bae0be87190e3e))) (q (q (w 0x27e43bf87a11379 0x149c39d4eed8e32 0xf5c76f89dd183a 0x25cc4bf896f0e7e) (w 0x30764bd897516ae 0x102a76fc3bb0015 0x337a22fc3b508be 0x15642118cdf8ed2)) (q (w 0xb92777cbf70ad2 0x12344964ce999d2 0x3bce27a89249de3 0x307242ec85d05a1) (w 0x25d44b784f513fe 0x86277ac97f092a 0x396277bc07f010a 0x2b1e2eb8da3158e)))) (q (q (q (w 0x254a72cc9a30bcd 0x25cc77cc0a1152e 0x3a7277dc74d12ea 0x16047724efd863a) (w 0x233c413855501fe 0x3bac3f187ed0a32 0xbc41798acf0352 0x2204435885b11c2)) (q (w 0x28404b887910f6 0xdf2467cee1014a 0x1e944ae81c71862 0xbac0be89790016) (w 0x25a419e85d70bbe 0x37c45c182e10e76 0x7f4593871f0eda 0x1d344ba874b12f6))) (q (q (w 0x5f41a188ce9863 0x13c438c871f05d6 0x1d2c3a689731dea 0x39cc00548cf8f3a) (w 0xb842658b9515be 0xca40fe8b2705ca 0x33a256fc9531dce 0x39a470481ef0bbe)) (q (w 0x18fc15b8ac70426 0x2b7a739c1fd164e 0x233c4b48e730142 0x25dc77d8c3112ca) (w 0x25ec4ba80cf0592 0x25cc77a83df16ae 0x1e743a5874d0ef2 0x1d344ba897313fe))))) (q (q (q (q (w 0x108c22f800a919f 0x162c31385dd0bbe 0x190427c8a5b07ae 0x18ec563445f83fa) (w 0x233e05488ce958f 0x175c1de8d950e75 0x18d45288aca95bf 0x25fc38d86e51d3e)) (q (w 0x39047334c3192f2 0x31641a283470f42 0x1fdc470887d1272 0x3a7a6cac17d10c2) (w 0x36a45638eeb8c7e 0x352456581bd09ea 0x21ec42d89b505a2 0x2a462c897316ae))) (q (q (w 0x25a45c1833d05d6 0x1c6438f8df105c2 0x233c4bf8977019e 0x1d2c4bd81fd164e) (w 0x73a6a4c74d12ea 0x6a432982430a32 0xbcc16889c51596 0x21ac42d89b505e2)) (q (w 0x29404b887910f6 0xbac0be83431dc2 0x2b1a121c7190e3e 0x39a44ae4ef59de6) (w 0x3a7c52c863f056e 0x2b2c2988ef512f2 0x7f4593897f138a 0x25cc4ba874b12f6)))) (q (q (q (w 0x2b1a77ac74d16ae 0x18fc3ec4efb95da 0xc941548e69198a 0x25e277fc1fd164e) (w 0xb444e181bd1df6 0x39cc7264efb8e3e 0x18fc6b682b71be6 0x257477d823312fa)) (q (w 0x218c05089531dfe 0x25cc5ab8ef5127e 0x2c9c3ce80cf0592 0x25d43a5897b03fa) (w 0x259412189690e9a 0x233c4bf89771a92 0xcf43d542438152 0x233e26a82e90aee))) (q (q (w 0x35260508a0512a5 0x25cc6f9cb5709e6 0x2a43a689750486 0x19041eb8ad88487) (w 0x85400c84a69c9b 0x3244674e7383ba 0x189435c8e730016 0x257431f82ad1702)) (q (w 0x271452c8e9f0a62 0x1fdc4f689391596 0x7f43a6897510b2 0x1ccc398874b12f6) (w 0x233e3a1897912fe 0x2e06121873f1125 0x2b2c6c781c3039d 0x36544da8d2f1386)))))) (q (q (q (q (q (w 0x29404b887b0a6a 0x3b7462c8eed12f2 0x1c6438f82eb02fa 0x25bc27882e1067a) (w 0x1d344ba82431c9a 0x25ec0fe8b8112fe 0x3bfc4ae4d958e96 0x1e745af8a5912a6)) (q (w 0x38ea739c97712fe 0x17bc3f3880b01fa 0x71c1118221044a 0x254c77f895d0d0e) (w 0xbcc05280a1012e 0x24e443588e905e2 0x1c6438f8e731266 0x39344b7879d0e36))) (q (q (w 0x25fc19e874d12ea 0x1a46f889651702 0x25dc6ca8969172a 0x1d2c4bd81fd05c2) (w 0x368c58140fd8486 0x28f407e89791c77 0x2c9c4bb8d9512d2 0x7f40b0874d12ea)) (q (w 0x2a07ec74b12f6 0x2df41b64d958f4a 0x13cc3a188cf1d3e 0x25d43a5897b0f3a) (w 0x24e4565836f0e9a 0x1d22467c97f0fee 0xdec14588cf1c76 0x58416487f710fa)))) (q (q (q (w 0x7f459382e1067a 0x1d2c4bd874d12ea 0x18fc1568e68919f 0x25741cc8c3112fa) (w 0x25e42b389c3094e 0x284279874312a6 0x2e0446780a912e6 0x39344b7871f05d6)) (q (w 0x1d2c4bd81fd164e 0x3f4121874d12ea 0x1e9454e800a919f 0x1d0c52c8978953b) (w 0x3a7c5708abe96fb 0x39a454e863f043a 0x25fc170833d0e3e 0x1d344ba8b271c76))) (q (q (w 0x2a763a5897b03fa 0x17bc570c399094d 0x24e44a988e90ace 0x2df434381c70142) (w 0x1d242798a9d12ba 0x2e044bf8e3b12f2 0x37c45ca8a3d12ca 0x58407e88cf12d2)) (q (w 0x90c3988b2705c2 0x1d344bd897503fa 0x3f6164871b0e96 0x7ae0f583c10c11) (w 0x1052121c3bf094d 0x118e01883b508c6 0x13520f5c6a903d5 0x149408c48cf9586))))) (q (q (q (q (w 0x2ae254ec133027a 0x2df638e87190a82 0x159c5c0c4871de5 0x39360e28d5e9863) (w 0x39ce3b383311405 0x3bb60be8b6706f9 0x2d3a779c2951ab5 0xa4469b4b4f83e2)) (q (w 0x356c7678d1f0a8a 0x21f449c85b119de 0x5f443087f711c2 0x2c8c5014ef588a2) (w 0x3bfe0c38bec9df7 0x2082695cd2b1495 0xf6c2694f018e32 0x3c1636b80669e07))) (q (q (w 0x2e443df87bd0b32 0x34a63978d289e0f 0x1574784c92b0845 0x1f1462b4f0b8ade) (w 0x6f43358c8a9e1b 0x18e42eb8aed155e 0x12aa31cc7190e3e 0x1d3c4ba8b5709ea)) (q (w 0x1d0c1db863912f6 0xef42564639892a 0x3c3e2118c8b8ae2 0x129a788c7730e75) (w 0x35cc71e4f138772 0x25cc6f989749ae7 0x164427984d29be7 0x1d3c78ac97516ae)))) (q (q (q (w 0x3c5e4b9897b07b6 0xb42739c73f1ce5 0x13e45d44f1995fa 0x3c763698d669e37) (w 0x1e54746855d0845 0x15c41214f1f8e7e 0x108a790c00b0487 0x3c8e2b7855d0da2)) (q (w 0xaee15d846f1741 0x2a025d0c32912a5 0x1a945304a818f92 0x294a792c7430ade) (w 0x121c39d4f278a62 0x158c27f8a869e53 0x13cc5738ce49e57 0x121c27a8e8e9e5b))) (q (q (w 0x3cbe07e89809d1f 0x175c57689e91b45 0x3cc618e830495db 0x4ec0aa80770345) (w 0xa547744f33826e 0x36c47994ee9838e 0x3b9c1988f3585d2 0x25fc24a80a112a6)) (q (w 0x6f45674f37819e 0xaac43d821510b6 0x2e446d28965007a 0x257479b833d06c6) (w 0x190457689791dd2 0x7f44bb873f02fa 0x3cbc4b4897f0ece 0xcc43d88f3495db)))))))) (q (q (q (q (q (q (q (w 0x24dc4ae862b1ce6 0x25e44a98ee71dd2 0xf642868cbb0142 0x125406781fd15da) (w 0x25a44bf8f2f02fa 0x267c2544aed92ee 0x190426986230b2a 0x121c39f84f507ae)) (q (w 0x3cd62eb873a933f 0x1e641cc866b184d 0x254c773833116c6 0x1254067871b0142) (w 0x25bc278897f0e7e 0x3ba44ae8c2792ee 0x3cbc4bf876702fa 0x25bc31a897708a2))) (q (q (w 0xf544cf8f3512f2 0x1d9c07e88b3111a 0x182c4bf873f1e5e 0x25a457684870962) (w 0x18a456983d887ab 0x36642ca81fd06d2 0x35943dd8add0e1e 0x18fc3e286d314be)) (q (w 0x25fc3b383d512fa 0x13d477c43d59e5e 0x1d3c4ba897f111b 0x2c2ca8e449167) (w 0x1cec49585db0846 0x179a4cfc3c3077a 0x18443cc866b1db6 0x3ba44ae8c270662)))) (q (q (q (w 0x2d8c1cc899f12f2 0x18cc05089531dce 0x22cc4b783db08a2 0x25dc0be80cf0e36) (w 0x1d3c4ba8b570ece 0x12544bf873f12f6 0x198421148b39e5e 0x3c946e7870f0bfe)) (q (w 0x1cfc34c899f0c8a 0x1d9c3e28f070572 0x257433589a495db 0x2d8c7398a610732) (w 0x18c405089531dce 0x25bc1ed8aed12f2 0x22cc4be87c5111a 0x25ec3a7897516ae))) (q (q (w 0x1c7c4bf873f07aa 0x3cbc07e80cf0e36 0x273a1eac969092a 0x6f40e18215016a) (w 0x218c3fd82d1014a 0x24fc14582910532 0x25e474f8f0115f2 0x1c6438f86390c82)) (q (w 0x7f4273877902fa 0x22364be874f12f6 0x1fc4470857f19dd 0x1fac1488299127a) (w 0x25e40e18d091e02 0x32ec052809705a2 0x25bc1ec84511dea 0x1c6438f897d111a))))) (q (q (q (q (w 0x25ec0fe84e702fa 0x10b2446c9750e9e 0x238c3f586370386 0x268c49c8e3d1112) (w 0x10b638c885f0fee 0x85420083fb1929 0x270c0de895d055a 0x29404b842d05a2)) (q (w 0xf642eb83df12f2 0x18fc36986290c4a 0x25ec0fe888d0dca 0x125438f89750e9e) (w 0xec45cb84a68803 0x134c31185950846 0x121c27a83d70c82 0x2c06482e8885b))) (q (q (w 0x3cd470086250f6e 0x121c31d8edd0bae 0x70c78c462383fa 0x188c4bc8e9f0c6a) (w 0x25c4a987f3034a 0x1c7c46580a50142 0x182c258877901fa 0x10044be842d12de)) (q (w 0x3cbc4b4897707aa 0x188e6a7893e885b 0x29404b8e3d0fe6 0x232c31285d712f2) (w 0x1c6438f81fd0ea2 0x1b4c30584b101fa 0xf54200842d0c7e 0x10b6797896912ee)))) (q (q (q (w 0xf4419e8c2f0c2d 0x2104447837d03e6 0xa4439789af1106 0x24cc49f80030fe6) (w 0x3c040e18af91c3e 0x25e474f862f1c16 0x1c641ef84f50c72 0x12c43bc817d0e36)) (q (w 0x18de4be8401090e 0x267c4958e2516c1 0x2b9c3024751890e 0x1d4439a876f0ee2) (w 0x1c6468a8b289083 0x1dbc3b88422911b 0x2d841de899f111f 0xef624380cf1dba))) (q (q (w 0x382c0e18b491919 0x14d41de89791d3e 0x18cc44685310a8a 0x25bc1ed84f108a2) (w 0x1f8405280970c6e 0x1de40be871912fa 0x25a44bb83d50802 0x18de216897b1e5e)) (q (w 0x1a4174810314e5 0x2c14e80c9012a 0x129c0d288570772 0x14c429a87eb114a) (w 0xcf413484310d0e 0x1df43bf8e3d1b1e 0x21f449c8d5b06fa 0x13d4243817d0e32)))))) (q (q (q (q (q (w 0x1dbc36887c2911b 0x7e436b822c9167 0x32c03380370016 0x1a410d82e30192) (w 0xdf419e8269053a 0x38f449f88831ab6 0xc3f582ad10aa 0x270c0de81c312ba)) (q (w 0x254c44687f705a2 0x25e405280a1012e 0x1c6438f86390c92 0x8b6372840102fa) (w 0xa7402f80271205 0x205c452885700bf 0x25e471e8d8f0d0e 0x10c42988535077a))) (q (q (w 0xdf43be877f04d2 0x207c43e89391ab6 0x5f438c88610fee 0x12c44b7809709e2) (w 0xef64bb8f2f0802 0x33c76e86451081 0xdf4134805e9083 0x24fc44187fb1ab6)) (q (w 0x1fac42a88191c7a 0x270c0e180030fda 0xb440de884112f2 0x28404b8953077a) (w 0x25bc1ed84f1014a 0x10b431b86e5045a 0x5f41ea84010962 0x1c6438f896912ee)))) (q (q (q (w 0x1f143ca40039e5e 0x12a41fc84ac80bf 0x9a6218868c845b 0x38ca1dec76f1255) (w 0x14d40e743d58d72 0x10060fe8c5c87f3 0x18de001842d9e5e 0x25ea420c33d0f85)) (q (w 0x3c2242bc9750e9e 0x1d9c42b84871e4a 0x1cfc5408e6a911b 0x1d0c3a848e38ece) (w 0xf6c0678e6b0ea3 0x215c471897f0c72 0x240e79780030c6e 0x824cfc69b0845))) (q (q (w 0x2c0f2802f009e 0x396c2118ae70192 0x1dbc3b882e31c26 0xd6c58988571206) (w 0x13e00186371e5e 0x254c0c283250541 0x25745e581f90142 0x1c644be8e0b038e)) (q (w 0x1ad2150c97912fe 0x1b4420a82550762 0xf4237871710a6 0x3c1c6c986491496) (w 0x13d415087cd056e 0xaec587490386b6 0x1dc47098e5b0846 0x240c3e686490ede))))) (q (q (q (q (w 0x3382150c35b0542 0xa2c308821b112a 0x342464681bd1272 0x192c2288e0b1d16) (w 0x25fc38c897d1d3e 0x25ec4bc896f0c62 0x18460f886168577 0x1f3478381951cd5)) (q (w 0x96a30bc2b717d6 0x1dc351800b03ba 0xcec11f84230192 0xb8c7098e5b1b96) (w 0x185c3b9876f0ee2 0x1f3415b8beb1b26 0xa844b784f10576 0xd6c58988e3009e))) (q (q (w 0x3cbc164897712f6 0xe31b88570006 0xb8a027c3291989 0xc44942a18166) (w 0x1f243b38d2a8007 0x18de23384228c2f 0x25bc27f803d0829 0x268c2f4862d0c6a)) (q (w 0x25740e382d110be 0x10e453386ab12f2 0x1b742118c2500ce 0x2fe44be85930db2) (w 0x1c7c52f87bf0f7a 0x265c335873f0e36 0x2672471c7c70ece 0x65c2c68a671d26)))) (q (q (q (w 0x11b45f685bd082a 0x265c27f8641007a 0x15943e3873f0f2a 0x240e5c883690ece) (w 0x269636c85dd0c55 0x18d431486d312f9 0x248421149cf8c5a 0x18ac3dd87390b1a)) (q (w 0x1d9c3e3873f132e 0x10e42e14a81934a 0x39ac19881870d62 0x269454086d30f72) (w 0xda448183d91976 0x1cfc4cb879511c6 0x1d9c0fe82c90aca 0x33aa471c0030f8e))) (q (q (w 0x17746d749038442 0x32ec4bc4a818db2 0x3cbc471889295db 0x2d264ff889291c7) (w 0x108a471c00311c6 0x2d5431283b10db2 0x35244a987390912 0x3a6a5b1c4ff0142)) (q (w 0x61c36c84230b1a 0x7ec31283b107ee 0x254c3988ad916aa 0x13fc0fe80a116c6) (w 0x254a0fdc0030c82 0x179c05083991ade 0x3a7c780893911d2 0x18a439c86d312fa))))))) (q (q (q (q (q (q (w 0x25fc001871b0c4e 0x28325b1ccbb12f2 0x159c506c4ad0916 0x179c050839912a6) (w 0x3a7c780893911d2 0x1c6c5b1863f12fa 0x25e44e78003019e 0x7ec4b783d91976)) (q (w 0x38a5b1c1fd12fe 0x1fac05a87f102d6 0x25c0e183e70522 0xb4463385e70de6) (w 0x218c3fd88e911ee 0x24fc49c893b08aa 0x25f474f8f01191a 0x2b64315863f0d72))) (q (q (w 0x25e44e78b630e62 0x25d41ec84e91976 0x7f438d87190e3e 0xf9e4bf81fb12de) (w 0x12c424a8df30005 0x25c0e187f2939f 0x218c47482d118ce 0x18d4780893f1272)) (q (w 0x25f25b1c71b0e3e 0x1d0c4bc8b631e3a 0x12c446589cf0e5e 0x3f40fd896f07ce) (w 0x224c4bf860b0006 0x7ee79788e312d2 0xf9e31f86d30c51 0x232e3158acd0c49)))) (q (q (q (w 0x238e3b387c70f75 0x7ec0018b4910ad 0x2d263b78422939f 0x224c24a86391e2d) (w 0x7ec00180fd1302 0x108a31cc9cf12fe 0x2d544a94b6397f2 0x179c0508399172f)) (q (w 0x18bc780893911d2 0xc38d897d1d3e 0x35aa5e5c97f12f2 0x2f2c3e58add0c92) (w 0x121c78b84d50196 0x215c2c8849509e6 0x25ec00180fd1302 0x224c4e7863903f6))) (q (q (w 0x169c2ab85bc97db 0x1b5c324846b00ce 0x13545e580cb0f96 0x125427984871e2e) (w 0x3f44c088570b22 0x18e40fd897b0006 0x7ee4498bed139e 0xad45f5442d885a)) (q (w 0x384c72d86df1382 0xd6c3df87c10ede 0x1f3c21688570b22 0x7ec00180fd1302) (w 0xbac20089688007 0x7ee07e80031302 0x32455081e50015 0x13d417084d503f2))))) (q (q (q (q (w 0x397a200c4871626 0x12b2216c71902e6 0x1d443b787711d2a 0x2c1e1842d12a6) (w 0xf6c27884511c8a 0x2c4c067840112de 0x215c243897706b6 0x2f6400544018e86)) (q (w 0xb840fc8aa08b4f 0x18e658985a703ca 0x33c20087af0ea1 0x1144216895307b6) (w 0x25bc27887cd12fa 0x25fc1ad88570c72 0x7ec44989770f92 0xbac4b480fd1302))) (q (q (w 0xb3c70544018006 0x25f44bf840112f2 0x260438c87cd0f92 0x25ec175896901fa) (w 0x1efa200c00303f6 0x215c3b3888d0b2a 0x384c3228b928f5f 0x22363df873515ca)) (q (w 0x11443a8842d12a5 0x25dc4b784f1019e 0x19147288f06885b 0x169c0f2842d12fa) (w 0x10b61ad86391626 0x372c21186a90675 0x1cd43b9876f1202 0x166451e8391085a)))) (q (q (q (w 0x1ebc4bf888d0b2a 0x169c0f284010786 0x215c31c83db1626 0x25a407e898106b6) (w 0x7ec00182c905d6 0xca4735442d9126 0xbac4b486170c73 0x185e00180fd1302)) (q (w 0x26bc10883cd0c21 0x112449981bd081a 0x18bc6468e8b1c16 0x1c6c38c897d1d3e) (w 0x108a206c97f12f2 0x3c1c368864908c6 0x166435c8a3d081a 0xdc3df8a4b0b2a))) (q (q (w 0x23f41ad8b130b4e 0x2c4c2d384f50772 0x614735440d86b6 0xadc5f5835d08c7) (w 0x10344b784f10576 0x25dc200842d0c2e 0x3f44c0885712f6 0xc175896903f6)) (q (w 0x774351825a86bb 0x8fc19d842300ee 0x1dc47098e5b1b96 0xe441ae87730ede) (w 0x13c415d82b717d6 0x25ec30b840d12de 0x2c4c0fd88570b4e 0x2604175896906b6)))))) (q (q (q (q (q (w 0xc4bb82c901fa 0xaee449842d0802 0x384c72d89c110e9 0x7ec42b82bb0f9e) (w 0xbac4c0896906b6 0x2712001c0fd0006 0xf346eb40fd98fe 0xaee4da89c483f7)) (q (w 0x3ba1aec39f14a1 0x13ec4bb44018066 0x10b60fe8b04881b 0x1d344bd861192ea) (w 0x26044a786178e96 0x27d43be47518006 0x21d60c780f28f5f 0xb4079403b8076))) (q (q (w 0x25c4272896a805b 0x137c275896c911b 0x13ac5be488d911a 0xd761ae8f0091fb) (w 0x25ae0f2804b0041 0x2e924b6c1f514dd 0x2e445e849719722 0x7fc31349c180ce)) (q (w 0x27d63b88ae6939f 0x129a537c19312a5 0x7740054ae58ae6 0x8444ae85df16fb) (w 0x1ae414582951196 0x23a448886f10df6 0x2f2e42b871b0bd2 0x1e941558a9b0015)))) (q (q (q (w 0x2c2ef8b6c9537 0x299477b8415003e 0x2fb601c81fd0c82 0x25e431a867d1795) (w 0x25bc1ec84511976 0xe946164bcb90ae 0x23a44278c278bde 0x21c638d886f10e2)) (q (w 0xd044d3c223134d 0x21c417982f7067e 0x2c2c28880b1013e 0x4f407a831d12ca) (w 0x1c7c08d898b026a 0x2bc4a948718e32 0x25e433e8871185f 0x39c6d18c9580f2))) (q (q (w 0x299410c8a251502 0xa545e5864117da 0x1a401c8a9b12ba 0x25f46fb80bf12e2) (w 0x253c42b81fd0f8a 0x2040794bed8006 0x25c4320803f0432 0xc4a7885703fa)) (q (w 0x26745338ae4998b 0x12a424482e10846 0x1d9c39f8f1f1342 0x2bc43a895294cf) (w 0xf644d28a6712e6 0x25c466280391536 0x253c16482e5017e 0x299e42b81fd0006))))) (q (q (q (q (w 0x3252662cdf710ad 0x8644be8da30516 0x28945408b7b14ca 0x257403480e70c82) (w 0x7f405f80e91536 0x2632540c003129e 0x2f2c4be8c9595ba 0x25c454d895d1502)) (q (w 0x331406080bf01d2 0x215c0fe8bed14ce 0x25e2533c003129e 0x36a44ae863b038e) (w 0x2fc4b880391536 0x7f417281bd03fa 0xe646ef877c9503 0x1054340897917db))) (q (q (w 0x299477b897d1b46 0x1c6c38c864116f6 0x7f401c8a9b12ba 0x15fc10f880899c3) (w 0x201c40284bd0fd6 0xe942078049079a 0x27c124849b0732 0x22e44bc80b1015e)) (q (w 0x368c2a088bf10a2 0x2894499893f1272 0x1df45328ef709ba 0x1a0451f864119c2) (w 0x32544be82951796 0x1a401c8a9b12ba 0x30405f897f12e2 0x1c646628a670166)))) (w 0x2a040fe89750e3a 0x126001894f10ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,7986389017),(22,972865490711093381),(29,972888030967963793),(36,9408803313339580555317),(39,140754468479133),(44,8117490718327281238149),(47,77078356178967970356887740),(48,222654191878160),(54,99135754527523827993837585),(90,26295833830209098598187012),(126,38388006873162453619458116),(131,75566055071195379098968221),(135,959369535705784467),(136,986391685037916307),(137,860289793879400594),(160,792376530320781444725915140127),(166,115457101809206637178904599),(168,130869688240410236721250326),(171,10805756048),(176,1360031),(194,106114550341789),(195,123706736386205),(215,130869835760325128897200163),(217,584378427639960483573290868876),(219,128654404575399),(230,1918659562392644632580),(231,2535571103424877847793002120101892),(245,1044961021390069893),(246,125906229436562),(251,127006143783075),(253,1044962118283944007),(278,9003002017000365564103),(280,102815948365981),(281,6641399885817031630873),(289,972894631258988677),(303,71334187369105191335133341),(308,33853944816854227898548268),(319,72846488485888830138253452),(324,94905178124557991190716439),(333,1022571721747150195846537592854),(336,1556503),(337,132503030833310),(343,8707732492637753811089),(344,72845197092188885391384712),(349,229256698241116),(350,72544109330914749225156772),(367,102816082608278),(380,94905288805022433112514586),(387,9224430486133851660442),(422,4648863265240255807504),(424,106115691405456),(425,153388986351692),(426,1148524020469555354),(430,2535595864341948092761921012015177),(434,140200551866512),(435,16376438965),(440,314474553079800153585719189561),(469,25390246441303525124358148),(470,4605269960899894192796785007406351595700633604),(478,1148547112965415122),(485,1067478470241067140),(489,572025878663061589),(490,140754602647663),(496,7727912532637671866965966688362585),(499,1148550411634393254),(505,71333744593204226374762653),(508,20771398479258716757117045040199385092),(511,15504023750),(512,118757524684933),(518,119311441272928),(525,222658218901580),(534,15503909017),(545,604179122219715905401853943978),(556,500914421643819637894367853433639535886352),(559,127008694264009),(560,37783433377453643022049312),(561,869290396399083545),(578,14647120165776485146642),(587,20771662180297450013076752981498937380),(595,120960776315076),(599,106115020128413),(620,9371954914522669039766),(655,126941712488478997090025498),(657,1153061707172241598),(665,106389051217826065685323808),(670,208915598630941),(671,106389641527148872540528717),(681,37480611550193828399513628),(709,1013430327178879174),(723,118210251997316),(757,14130777951703012884522),(765,73753072170139758412529829),(769,8560320698775546470564),(772,1062977070777794724),(776,15503401046),(779,10268696695),(784,15369551974),(785,14056873878518925508643),(795,1053966022494265489),(796,1139516821280825369),(811,124826092376219787239112746),(822,1044945627422122150),(829,8597182655677521797270),(838,33853944816854227697106988),(839,73753367385609378811625636),(841,4888526236156368524870305942093964),(855,1135039063399366828),(859,38387564200851428122222677),(868,33854018603831622046941233),(883,126941897095542867908812885),(887,314474553079750607391741894705),(918,15790962431127678763058),(936,17046626357),(945,3501339510450322986512119648637613210408730640),(971,1153060608667254972),(973,8486502191232042803337),(978,95118897062021),(981,1720444884026638398),(982,13208620927740181020773),(983,37783433377478385121165360),(1009,213857293451268),(1010,11806353092076257083421),(1011,216056316706820),(1012,27202085455049552476389380),(1013,218255339962372),(1014,220454363217924),(1015,220459195646028),(1016,217706389553168),(1017,224852409729028),(1018,12550660246),(1019,3449141),(1020,3514709),(1021,3547417),(1024,3252489),(1025,3350793),(1029,215507366297616),(1030,124825391170226766032961571),(1031,220455168622608),(1032,14757800630218742456338),(1033,224853215133712),(1035,3252503),(1037,3350807),(1038,217897094025047192737782349832),(1039,3514649),(1040,1711436586065731685),(1041,3219739),(1044,427414925790639929054041969334664504246290),(1045,3547421),(1046,15052948535398095282194),(1047,29015916919841163728584720),(1049,124826092304153396034289690),(1050,128452869835063674763231274),(1051,986391133604241540),(1052,224853684928537),(1054,3252519),(1055,3285287),(1056,1148555359906676799),(1057,3219755),(1061,3416365),(1062,267425577478455518377904734220),(1063,3481901),(1064,3547437),(1065,1044945627421900945),(1067,15436791927),(1069,3416373),(1070,38388006873144859285667876),(1073,3547445),(1077,3383611),(1078,3137851),(1080,12706288447989449136835778138515425022010184900860499550568464),(1081,3547451),(1082,972863841443651720),(1083,1139532766214004890),(1089,3547457),(1090,216061149134924),(1091,114859316620744659197927469),(1092,3252549),(1093,3252551),(1094,963886881912397913),(1095,17114816716),(1097,14227513369),(1098,3449161),(1099,3481929),(1100,534836342184368728903346888740),(1101,131403519107230),(1102,8670987623278172209315),(1103,217710416576588),(1104,32040076413534074370097180),(1105,15385134061506068627506),(1106,224307486343244),(1107,2535581006038903792679724853280790),(1111,15532708014095745040434),(1112,15938536383717355175986),(1113,1148550411903025342),(1115,3416405),(1116,3449173),(1118,3121461),(1119,3383639),(1121,3449175),(1123,3514711),(1125,1071983720075542694),(1126,3481959),(1127,76775054659769705579110550),(1132,1126002722790940816),(1136,3514721),(1137,1148557009174143198),(1139,3416421),(1140,3449189),(1141,3121509),(1144,111527760786504077349011494),(1146,3449191),(1147,3481969),(1150,37783322697008994323177545),(1151,8376927354313624386563727231098902),(1152,8707894651364685938852),(1153,1541609220404164652870729489031172),(1154,1067482317055295675),(1155,14610298719827390717986),(1156,201763470950416),(1161,7674638256168252833925),(1162,140200350539946),(1163,2292179711696774761222180664901661),(1165,37783433399989785114329138),(1166,314474552636884617939814580269),(1167,108858161438793),(1168,1099008615502201037),(1169,218256615301124),(1170,8449599696438547857609),(1171,72845197015620544632070284),(1172,140200283291802),(1173,1126029114828562642),(1174,8191345281055680061597),(1175,102815948365977),(1176,11879686302),(1178,194072191795292),(1179,124809335472341),(1184,3137857),(1185,71333523232275341860118673),(1199,963869284827586612),(1205,8449491577607333937285),(1206,127558718087304),(1208,17114013840),(1217,11806425149670295011373),(1218,77077913394053208400593041),(1219,106389051204313617468227613),(1220,106389641527145573267013661),(1221,139103926198429),(1222,132506654736520),(1223,12148056210),(1224,167678610489360),(1225,9445818464106941522065),(1226,208915598770235),(1227,9445872513899808170197),(1228,3911115109376611991556),(1229,139103926231261),(1230,9408699769036628918428),(1231,1085497818029531354),(1232,139103926198485),(1233,3481957),(1234,1148547113099509926),(1235,146090828943001078585324863492),(1236,73753035317191153861034117),(1237,1053968771944571045),(1238,9445818463007228067985),(1239,3383655),(1240,2941285),(1241,77380144799411771899379857),(1242,3416445),(1243,3121473),(1244,309521885637894506920878211097),(1245,1607820805260312608),(1246,1715907196317270048),(1247,1085495064686436497),(1248,140202162372752),(1249,11363649243757330972717),(1250,208915733127260),(1251,106390084249006641569333277),(1252,127556839284902),(1253,3925393994790513550715408113581772389744844816),(1254,2656538328690782707716),(1255,1044962122311188643),(1256,15237560108916392214578),(1257,123706736386201),(1258,1711436586065502237),(1259,1098999269854716051),(1260,3121467),(1261,208923115102330),(1262,999917878962200774),(1263,38387453349228756796334128),(1264,3137879),(1265,50175107482449474939969618),(1266,1144046262318588102),(1267,130857387729062),(1268,1126034062429560979),(1269,3137895),(1270,3383679),(1271,11585253403306211369010),(1272,106389051217824416216391709),(1273,1416267480898560146354028689102053381230542864),(1274,9408970009756571443397),(1275,972895731307823254),(1276,37783433305411993916342304),(1277,2892097),(1278,37782916774043986577195040),(1279,139103322169557),(1280,9408979022453853921461),(1281,77380587633871625771253917),(1282,9003024536647971258525),(1283,73753035317186206864400548),(1284,1098997070630109253),(1285,1544770410074472480),(1286,73752592527772243260129432),(1287,3911115109377417396240),(1288,7464206541237527728241128952430622),(1289,106390084249003342833516576),(1290,1004422574141300882),(1291,9224471045471620341970),(1292,2576168112700238546999185020272672),(1293,2576168112700718175857000131002448),(1294,314470925933212750347329994784),(1295,119310501748822),(1296,117108324352147),(1297,71335183677958597983772873),(1298,119310501748820),(1299,119310501748832),(1300,72846340934460285912662152),(1301,959377231817392264),(1302,2629941),(1303,2629933),(1304,2318615),(1305,139105067049173),(1306,574473094970082794893887996036),(1307,1098999270056067285),(1308,70126110063690805182267524),(1309,3023205),(1310,12953460894),(1311,37783433354926297895436300),(1312,1044945077666177176),(1313,12819243169),(1314,12752019606),(1315,12953444502),(1316,13171389648178554486852),(1317,1153061709118554305),(1318,1335446),(1319,8560320698775009566884),(1320,14056905430107817787460),(1321,208915598639163),(1322,2393591759715254546336093397655590),(1323,1711436586065633325),(1324,1711437685778587693),(1325,1040450275608436883),(1326,37783101318059661837344798),(1327,1148557009375518910),(1328,9445881522748867313884),(1329,16980025517),(1330,127558852313224),(1332,17114062998),(1333,1085495065693233288),(1334,1139543212245663908),(1335,123705863905308),(1336,132506520494216),(1337,11208474768),(1338,14228553753),(1339,127555161317512),(1340,3137917),(1341,38388007008286936658591806),(1342,77380144799410671112683673),(1343,12986944727088527310875),(1344,1148544908840575013),(1345,9445872510601608790204),(1346,16980598988),(1347,77379554481080115515695264),(1348,77077913344507014825640081),(1349,12550791318),(1350,17114292374),(1351,16443154556),(1352,97318390186128),(1353,14093884496543493054526),(1354,1098999269854732501),(1355,1139529467410686109),(1356,279807698323486981245152862244),(1357,779214004799283336),(1358,56826376431345803499552908),(1359,9445881521098324631742),(1360,8449577170192731324580),(1361,1126003273486426285),(1362,138003475005653),(1363,107900798851210603804565552),(1364,9003074085041038721187),(1365,959369535504433299),(1366,13134568225872584187940),(1367,8707908163813708046537),(1368,1126003273486295197),(1369,9224218816400736886928),(1370,111225344855152482161532973),(1371,208915598639155),(1372,2535603291981925496576195246571593),(1373,1103484724654088333),(1374,1720444882952634419),(1375,11585127269531094761514),(1376,103367511432038939215175702),(1377,139653010940059),(1378,76776013998561125484429499),(1379,73752998423688710441861266),(1380,169882936098924),(1381,208915733127276),(1382,15638118599),(1383,1387141124581662756),(1384,115457101755155197662519358),(1385,633902378359572664730294550702),(1386,73752592536779443454714057),(1387,8560248627436069265541),(1388,134705745551558),(1389,1062978720045375689),(1390,16174686366),(1391,73752998423695860220600507),(1392,120960776314949),(1393,95667780509840),(1394,1139529467276329117),(1395,1053968221517553861),(1396,1139548709803696325),(1397,76473819455154515420578005),(1398,127006881923172),(1399,139102919499972),(1400,122607426191521),(1401,111225344855152483302449200),(1402,1153027620230865041),(1403,1126006022332702874),(1404,309521886043776919737614073881),(1405,57430913249733199866814610),(1406,11400650846886532259876),(1407,1715907196317270064),(1408,37783433354935644885286960),(1409,1040457419816485028),(1410,14429765785),(1411,38387564200845929960104009),(1412,9445872506202757030113),(1413,119859250946199),(1414,128655344099495),(1415,9261256435132012273865),(1416,8892253984817319018653),(1417,1556643),(1418,9445818463005819084976),(1419,6494001601654664929431),(1420,9003074084491283415204),(1421,14429962393),(1422,1130533264211648676),(1423,1359935),(1424,107598567396306945705582628),(1425,16980598910),(1426,13134568225872584286281),(1427,14429765779),(1428,106389641527147773028802592),(1429,9003042556543501631629),(1430,15369470133),(1431,1892542),(1432,1053944579265757355),(1433,185270796533776),(1434,33852911664062715025145872),(1435,13208440776058035019846),(1436,108203546837467422882717769),(1437,106389641527147772021833753),(1438,2361403943108284235792),(1439,108203214751036999385817126),(1440,14362632344),(1441,37783433377477285340905520),(1442,1228839),(1443,3800475185030400983044),(1444,140204578652364),(1445,1098981125563646109),(1446,14056905430107817787428),(1447,10066845735),(1448,9482671416009020670138),(1449,72543998794580340195328133),(1450,1013427027637207197),(1451,14160674900),(1452,12751912999),(1453,134152969429165),(1454,1711437685778554909),(1455,1711436584387567645),(1456,73752740128746430969446552),(1457,9445881512302231519422),(1458,1228902),(1459,11843246596168339816480),(1460,1126034062765080739),(1461,103368729025234195102449734),(1462,1157565307537907938),(1463,8117414164280441512081),(1464,14093884498194169839678),(1465,1891580571160510556),(1466,103367511445551387431854150),(1467,1044940128722804872),(1468,1044945626281066641),(1469,132504641388689),(1470,95118830092434),(1471,10201243701),(1472,1031445275377049801),(1473,12550717584),(1474,9335115478367811158149),(1475,131403183644834),(1476,103367511405016791560798230),(1477,15385147558010628513860),(1478,7674638256168789745804),(1479,972895727750684808),(1480,17114325136),(1481,9445881515600564961454),(1482,12953575568),(1483,1013427027637207068),(1484,9445602263832204599433),(1485,14094388902452215595070),(1486,14094388937636923261046),(1487,131407546106060),(1488,139101174472732),(1489,1556655),(1490,12751937680),(1491,94905178327221624293965869),(1492,8523395679932775022793),(1493,77380144857965713075601581),(1494,77380661380310575825158317),(1495,77380661380308376802107568),(1496,9445818464105129156753),(1497,13577880060690558484528),(1498,9445881521098995851454),(1499,1062977070777794733),(1500,127555161096231),(1501,38387305910397901178519568),(1502,619035913110468662294100541586),(1503,8892375604548789969060),(1504,1148550411903049915),(1505,1058450378654703789),(1506,1058450378587480221),(1507,118760745992345),(1508,999917878962077849),(1510,9408965508355698909374),(1511,1153061708447334590),(1512,14429962399),(1513,972895731106496607),(1514,9224227824150619988131),(1515,77380661380305079072645321),(1516,14429962387),(1517,1031417784297619619),(1518,15975429841075831193626),(1519,14056968457410037825562),(1520,87971199107217),(1521,140203706269883),(1522,1085496718316462281),(1523,77380661308244735987212448),(1524,108203546859990918712041510),(1525,1148550409084076192),(1526,59544208851537449188081700),(1527,14295728309),(1528,146090526637718666236546646020),(1529,28713242729567838944772100),(1530,139104127500461),(1531,9445872510600199241901),(1532,1153061707440677054),(1533,32038231518424479794610180),(1534,519972560543231194711066258474409803497502),(1535,107598567364772951415431204),(1536,90720582123661),(1537,14130714926600017281072),(1538,38387305919409498479771664),(1539,16980549732),(1540,1080978822957408400),(1541,8117414159882596360325),(1542,1126034061355425955),(1543,108203214751036998446268454),(1544,14093884496544566927422),(1545,38387305919409498815537198),(1546,38387564200831634362531888),(1547,314473646274691918979631038534),(1548,14093884491596093177915),(1549,14093884482798926413883),(1550,628941247772423541159723958344),(1551,34156213151735780800331821),(1552,1080995318115123374),(1553,14093884482798926438459),(1554,139104127590618),(1555,266418230799656022218296645398831957783625747553976324),(1556,185269991129092),(1557,1783495275789672464),(1558,408356786708674301568382375699105685045252),(1559,10469679157),(1560,8449622213886928822429),(1561,141304359002208),(1562,1139539913710731452),(1563,2576168112700828914875934930616368),(1564,314470926117855854010082746416),(1565,14362337399),(1566,15385606933969787199524),(1567,14093884494344469569567),(1568,13134590746069945851940),(1569,14093884496544566927454),(1570,14093884491596093202491),(1571,103366241132677),(1572,14130755464493819117618),(1573,14093884494345543311407),(1574,9335178530961617551548),(1575,9335178527112722612397),(1576,11806208973589243486233),(1577,77380144799411771899715744),(1578,77380144799411771899748512),(1579,9445872513900143747292),(1580,11806353092076257083417),(1581,14094316844858177667134),(1582,17114341542),(1583,218263997005828),(1584,10994759392781251469346),(1585,9003074083389556687011),(1586,14610114065644726239257),(1587,107598235323386771469148165),(1588,68613477031630573636182156),(1589,1148552060566462679),(1590,17114341526),(1591,6369374850604339645513806182055954),(1592,130857454854307),(1593,3726688208735562776580),(1594,1153061708514549982),(1595,59489889687644719326815724927050891286),(1596,886403455877018585041170350150),(1597,126035018231859363464044579),(1598,1783483732595449925),(1599,14056833363716612964420),(1600,596758434008528268658766020760),(1601,229256563998812),(1602,562999987106652228),(1603,427414925790639929054041969334664504246295),(1604,2535603290470878943056946906439753),(1605,9003042549397011931293),(1606,37783433377478385121165392),(1607,14093884496544365551703),(1608,196271215165548),(1609,38388006967750141965828144),(1610,132506654589064),(1611,9408852906269715636422),(1612,8560320693277451428004),(1613,103367511432038939215052851),(1614,128657961754837),(1615,3911101602428839280644),(1616,127006546272400),(1617,138003206545613),(1618,77380661308244186231382176),(1619,77380144799408472895103136),(1620,72846340934460285912645768),(1621,169882935984220),(1622,516135),(1623,309519166034501308108228821040),(1624,9224227824150619857043),(1625,2292179711696774707174586888618009),(1626,619035913221158133936417915026),(1627,626473226191728028211454902437),(1628,9445872508951536042110),(1629,127008962560166),(1630,2941271),(1631,139103590424757),(1632,11400637341584805478450),(1633,9445872510601273368764),(1634,14362525815),(1635,2576145825246207174060566898851862),(1636,38387453524891685003911241),(1637,9408920472909785120959),(1638,348491517940598320471259966793280332890144),(1639,63477573697286618671698735522334097430),(1640,633902075796053851399440351440),(1641,107900983327660189825146950),(1642,4648863265240054480912),(1643,13134568224771864559652),(1644,812122821726079750339444654148),(1645,9335151500017132019922),(1646,1126034063033688274),(1647,9445872510601205874861),(1649,4686026979260921790480),(1650,9003002018649968648388),(1651,103367511432038939215175750),(1652,8560329705974532858022),(1653,22971287808256118655918084),(1654,63477898215840277688793395428265082942),(1655,106389641527148872540430368),(1656,76473265998789108605354148),(1657,108505446165401113207554070),(1658,107598235323386771133636661),(1659,29319956398876568391630864),(1660,628938829884278182806979821718),(1661,1787945546351304722),(1662,13134590746619634556964),(1663,4783975407857349893058365734189857319774994505),(1664,152834129723415),(1665,115759001155155279460483110),(1666,2576168112700828887851586105622566),(1667,229256698241132),(1668,37783433377473435439538224),(1669,9372022455321329352862),(1670,9482702919763586662558),(1671,106390084249006641569308697),(1672,56826376503412194704334981),(1673,15200585546629831491620),(1675,1950089428534181924),(1676,2576175540340474259265989263163417),(1677,38388006895683750761005088),(1678,38387564236874176417480720),(1679,208915598811243),(1680,940872212958121492495670321182),(1681,38387305887873854989656080),(1682,990910679573217461),(1683,65289410742128095838478472),(1684,9445881518349008691390),(1686,16019964363487499526471684),(1687,8458074326608532089283761462870041),(1688,14648101934000496738329),(1689,1098997070630109277),(1690,1359895),(1691,32040113316027771239383056),(1692,309520676712106431784491343942),(1693,118757994471433),(1694,14611532742964030554209),(1695,314474552895314696800511041572),(1696,314473646385435442613838135344),(1697,309517049787042101860742971408),(1698,216059739389977),(1699,106390084249006641368277017),(1701,115457101809206638856880159),(1702,11363649243757330972707),(1704,63306531961291891777710703991194779652),(1705,14130642845363660587033),(1706,900816142943199364),(1707,4686036006804967432228),(1708,1711437685778686053),(1709,11806353092075854364697),(1710,208915598762029),(1711,131235548471549493689240911876),(1712,127554355789863),(1713,14056991008397483425854),(1715,9408965510005838848215),(1716,9445602263833278390425),(1718,1085496718383702182),(1720,9335115478367811158212),(1721,7707625171273420283596062823956484),(1722,1769970182450880541),(1723,108203214755541699262816303),(1724,1085486269331611784),(1725,1085494518286065800),(1726,118757927362696),(1727,972865491113812104),(1728,118211795796121),(1729,959377231817367688),(1730,104464746012825),(1731,106114751709337),(1732,999917878962176153),(1733,96768030212135),(1734,106390158035981287140098077),(1735,208915598762085),(1736,959366238043406493),(1738,779214005873033361),(1739,1071983719337238694),(1740,139104396091610),(1741,108505778278855332619542598),(1742,314474553079768619040465469488),(1743,126035128867282859900444708),(1744,125905155539076),(1745,15369281682),(1746,11806208975238309609497),(1747,37783433305411993647448093),(1748,127554490237073),(1749,1026937276964839561),(1750,68627034106740649407997228771019259922),(1752,117658147291287),(1753,1139514621721305151),(1754,1044945626281050257),(1755,1044945626281050265),(1756,106114550227088),(1757,108203214796077944535818278),(1758,14056991003448674394150),(1759,1724948484660699181),(1760,37783433305411993647423513),(1761,1144045712898310318),(1762,99517413490845),(1763,38388006967746293205270566),(1764,16376045701),(1766,72846340934452039239540872),(1767,9445872506202085826686),(1768,7121298999746992914589),(1769,7121298999197237100701),(1770,117110941851805),(1772,4807505549160268381303404256886916),(1773,38388006895679902000291865),(1774,2535603287145963963700645271691321),(1776,134152969429149),(1777,38388006967750141697368112),(1778,842262201297494148),(1779,1044961019443609733),(1780,125907571703941),(1781,17114062995),(1782,14093884496543895527471),(1783,161631296643111),(1784,12953542822),(1786,1711437685778685997),(1787,1892502),(1788,1031438677367636101),(1789,13245271212161739063344),(1790,1098999269653250195),(1791,1099003118413848772),(1792,1044961021926809733),(1793,1044931882184147077),(1794,127554959843461),(1795,1126034063302156498),(1796,127555161342085),(1797,4612235519711247114276),(1798,1067482317055287450),(1799,304564685535939171768556896278),(1800,16376045605),(1801,2089135),(1802,9408803350727875559575),(1803,37782916796574630708518941),(1804,37783101313559911037378585),(1805,73752887684684622807498884),(1806,37782916823603376439337033),(1808,7859236303493229772933),(1809,1053963823135424669),(1811,16376045714),(1812,134154714505397),(1813,1042379669217645934957019209781),(1814,262473817026202119246169915396),(1815,2924887),(1816,2474746155116704740840080767598614),(1818,14093884498194169970782),(1819,945889557857517473087800000574),(1820,107598235323386772274618404),(1821,1040457419816485010),(1822,14611532742964030513249),(1823,8117409660680814092428),(1824,106389051217824415410814993),(1825,106389051208817216156344337),(1826,122060220711059),(1827,9371810785588751483035),(1828,14056991003448674074683),(1829,4685981958111478079561),(1830,16019964413030944053862416),(1831,1044931881580241029),(1832,1044941227429077125),(1833,13134590743870720876589),(1834,9445872506201146138781),(1835,1532079),(1836,15680218908594258329668),(1837,118210453422224),(1838,76775128338643663489106083),(1840,21103969159423640961140552707095134233),(1841,9003074083391570256068),(1842,626473226745202411863929249981),(1843,940872817863802708718784856080),(1844,1044931882184392850),(1845,10469416985),(1846,1556582),(1847,3173047162755119988752),(1848,77380587633871627650687164),(1850,986392784616775837),(1851,2535603289261842402443279603408941),(1852,8707709976289488380037),(1853,9408924974309583626430),(1854,77380144848943669273034927),(1855,9445818464106941358256),(1856,15495773989154304360496),(1857,314470926117855854012699901988),(1858,76473561133178541206511773),(1859,218256615301149),(1860,141295700803680),(1862,9445872513900344877244),(1863,9002979499001893167261),(1864,107599010140684363212816420),(1867,14093884498192760496190),(1868,15237582630762752696382),(1869,68010268680586249578479773),(1870,9445872493555621519517),(1871,138554573095021),(1872,13134824933800324931682),(1873,145687572529156),(1874,1144046262788374705),(1875,14056905430107817402404),(1876,15348263093557152038974),(1877,15503704227),(1878,1711436586065502277),(1879,34156213151735781605679149),(1880,8855504637148823593123),(1881,262470491963639807555798409246),(1882,1950091078002974756),(1883,12617949357),(1884,139104597008565),(1885,11141324947),(1886,103368729025237493704482886),(1887,117112149655684),(1888,16980082869),(1889,7121298999746992775321),(1890,1711436586065731629),(1891,134152566710429),(1892,1711436585461579853),(1893,846786653983331405525146026057),(1894,38388006967750141697073197),(1895,11806425167262682382353),(1896,12544763301824874299460),(1897,1328631713425252368),(1898,16980025501),(1899,76473782561670216291934381),(1900,102762089264516544363864137),(1903,1031434828808208530),(1904,11806488200064876871712),(1905,66497856896817626956333100),(1906,12986944728738331992096),(1907,121504357056540),(1909,1135035214706016365),(1910,240188780625111997797395529753),(1911,9445872510600534786221),(1912,8191345281056015605917),(1913,96718234970215894076465177),(1915,127557375934609),(1917,77380587606832983898824830),(1918,1153060607123480733),(1919,633902377437140877206304964765),(1920,1711436585864405093),(1921,8486502191785355919560),(1922,1148550412170936464),(1923,9445881521099398373520),(1925,9335178527112789926098),(1926,9408979025752724644060),(1927,73753109104163051458412701),(1928,1148552060566388923),(1929,990910679573143685),(1930,9408852904619306303572),(1932,309517654655852325396332036132),(1933,8523409194030192017609),(1935,9445872513899673854140),(1936,7969952819273970983058),(1937,9408979020804788035797),(1939,208922041360443),(1940,1126034062429577429),(1941,9445746392767196111008),(1942,604185469781335246593536483541),(1944,9335178505670031024282),(1945,554663635604325655115828756631),(1946,1126034062765236434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1453877,get4 s1453877 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1453877 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87e01c819d01e5 0x12f6001894f12e2 0x2bc021887112a5 0x25e433e839f109a) (w 0x25bc1ec8cbb134a 0x12f4280850512e6 0x32544ae897d052a 0x1a401c819d1536)) (q (w 0x331406080bf12e2 0x215c54081fd0e36 0x1244bb8003129e 0xf645ff8aec897b) (w 0x1404282897312de 0x1df449c88e901e6 0x32544ae897d0d02 0x25c401c819d1536))) (q (q (w 0x25fc66280c1017e 0x2a040248977097a 0x253c38c885703fa 0xe407740498006) (w 0x6760ce8976897b 0x30bc402c18f01d5 0xc4a78039100f 0x31427b897312e2)) (q (w 0x2026001894f0092 0x31440484bd12e1 0x25a4001894f0092 0xc6c3c940498ea2) (w 0x1d462af8ae6897b 0x16fa404c18f00cd 0x641e38603086a 0x16543dd40198c12)))) (q (q (q (w 0x1e409a46038ee2 0x66c0c48066909b 0x21c60fe82e68313 0xc4a7874d0c21) (w 0x299e58d89748c23 0x2bb64a789810e9a 0x2e525e5c6111301 0x1dcc6584cc58072)) (q (w 0x175c31d8b6c99c3 0x3aac0054b6d9796 0x34ae1ad8b1a9a2b 0x35263b885950f85) (w 0x34546a7c03301e5 0x35961ad82e3017e 0x18d45408b4d0ef9 0x1c646b28a2512de))) (q (q (w 0xc4a780490e36 0x25c2540c97912fa 0x253c0248a810336 0x1f345b68e9f0006) (w 0x1245e587c912fe 0x7f46c382189503 0x25bc01f8641169b 0x2a045b6897911fa)) (q (w 0x1f244bb897d12fe 0x1245e587cf0f9a 0x260247ec003129e 0x215c4bd874b1a56) (w 0x253c02488fd1503 0x2e5417148fd8006 0x28f25e5c19b16db 0xd6c1ca88710182))))) (q (q (q (q (w 0x359651d86f49a57 0x361a5dac76f1769 0x3045344d6b83fa 0x253c69580489adf) (w 0x18444c088fd0006 0x18440cd8ca08c23 0x1846001894f0092 0x2a0247ecaf500cd)) (q (w 0xc024894f0c22 0x12622483ea8007 0x184636e83690f85 0x2a061f5806d08b9) (w 0xa2695c0330421 0x2526c3c3f100da 0x70c3f34d938212 0xc4af89629b5f))) (q (q (w 0x258e61d898092bf 0x30ee00b801f081d 0x33724e7c5df139d 0x74c72e4dcb8ed2) (w 0x2526ebc1fd0bbe 0x233e24780c9119e 0x386a3d0c7a113f1 0x377e3a382d903c2)) (q (w 0x3912144c289190d 0x123c06480951586 0x321e0c781569587 0xb7a6f9cd990f31) (w 0x2aaa16fcab30402 0x12244964aab817e 0x2ac43cc859f1b32 0x1cfc74e876d0fbe)))) (q (q (q (w 0x2bc4b94ab38ae6 0x369a712c9611c3f 0x26847714e338eaa 0x25046114e5f9786) (w 0x321a3f2c7e51ce7 0x231c67f4e8b81ce 0x11f44a2894b116e 0x28b65168ace99ff)) (q (w 0x3a92749c1791c65 0x3a5631386290bba 0x4f446585dd1315 0x3a2c4f180790d72) (w 0x25fc4b2831d1706 0x230c4a386e71846 0x25f474a83cd0976 0x26042be81fd09ba))) (q (q (w 0x3aa373c97508fa 0x1b9c64a80c10306 0x141c01f86410432 0x2c144b9897703fa) (w 0x38944a946e783fa 0x1ac2373c6e71d2b 0x1cdc3b48e9d9242 0x3b9c5018bf70f2e)) (q (w 0x25fc39f811b092a 0x19f46018c229407 0xc744ae8965052a 0x25e44bf8a030662) (w 0xd1c74c4a0392fa 0x1bbc56589f31266 0x1d5468486790532 0x1f7c22886351406)))))) (q (q (q (q (q (w 0x26042be896912fa 0x3252377c97912ee 0x7f4172816101d2 0x2cc19e8cce93e7) (w 0x22fc4f682e505c2 0x254c0bc8cef11b6 0x32ec4f9897d0dde 0x25d41ec896f0afa)) (q (w 0x260437384f70a06 0x13740fe897712d2 0x1bbe3a08eb88dcf 0xb6432087470a0d) (w 0x2fc074898f14ca 0x1b9c0fe82e5018a 0x280e35087de8dcf 0x308c4ab4c038f32))) (q (q (w 0x15c005495792b2 0x300e601879492b3 0x2e2667ce8705a1 0x15f46734e878586) (w 0x3a6618d8c4e99cf 0x3a960b481750fe1 0x2a4a0bbc1771c81 0x3bea549c1fd163e)) (q (w 0x365258fc73f0662 0x36561728b83017e 0x232a6d3c1791b4d 0x1d047134eab850e) (w 0x3ae60fe82e5017e 0x177c76dcdc90015 0x5740994edd8e62 0x158409b4ee9953a)))) (q (q (q (w 0x280e50187949deb 0x1e643ca86990fbd 0x206405c4ef98e7a 0x33ee67d8c2a9df7) (w 0x141a784cb6f00cd 0x3b8278bc31d1566 0x25064b28c231282 0x16a225ec76d0979)) (q (w 0x5fc4708a0f0896 0x27e469c893d02de 0x16a63aa857d138a 0x3aa269cccc1159d) (w 0x3aa62e886c51146 0x172c1cf8a490bd9 0x1fd63fa80669493 0x3ac78ec0330015))) (q (q (w 0x3a2c56181f51e4b 0xf6c797c0c505ca 0x2a79bc4950a0e 0x1b146024f3983ea) (w 0x2582602c7a71bda 0x1b9c79b8f3b985e 0x1c8c62d84da9e6f 0x29cc1734c5b88f6)) (q (w 0x254c74580ea94e7 0x3cdc01f84951c4a 0x1d743af8d229d17 0x29dc600821a9e7b) (w 0xfc3248add124e 0x310c29f8f3c924f 0x1a4493897d15a2 0x262c605453f8afa))))) (q (q (q (q (w 0x9dc11c800b0422 0x7e41af8303046e 0x1db418e853f00ce 0x236c4a38c2312ca) (w 0x2b044a988bf1186 0x25ec50f857d1c4a 0x2cc05f80c101ce 0x137479b803f1d16)) (q (w 0x202211cc4950dce 0xcf458d42778306 0x316c76c8c048a7f 0x2384721853f16e2) (w 0xf6c4b789ed1172 0x24cc49c893d018a 0xf4c4e28975143e 0x25ec4bf87550a82))) (q (q (w 0x8e637384dd0472 0x1fd229fc0391009 0x3c923fac53f1516 0x14fc5228a730306) (w 0x300636283529013 0x202619e8aab1011 0x1b14507817f1c81 0x3fc51880b882ff)) (q (w 0x130c5ba808f028a 0x252c43988c705e6 0xd0c61182bf129a 0x46c3fa89650ec2) (w 0x5162be84dd019e 0x283c67186c5191d 0x48c0a84a31868a 0x1eac3ae86c7141e)))) (q (q (q (w 0xd1c51841518f52 0x5dc2d58ee502a2 0x232445f88db1b1a 0x5e42be83cf0986) (w 0x28c65a2861882a3 0x18c4388869912f1 0x1124518ca310c5a 0x236c1bf85af0516)) (q (w 0x231445f8883119a 0x38dc39086b91192 0x15f41e787a90f56 0x2aae0bc8e4b12fa) (w 0x2aae555833d05c5 0x1b14605c2670c39 0x205440c8885101e 0x18b45dc4c5b8172))) (q (q (w 0x2ee61e78cc90c3a 0xe45dc86b91461 0xa2c62d813f00ce 0x392c4be83cf019e) (w 0xdfc1a38cfa9463 0x1c9c24184491462 0x12ec0bb85af1dca 0x238446684c316ea)) (q (w 0x252c4a48883118e 0x33c5458aab129a 0x28c60bc857d079e 0x3dc047872718b5) (w 0xbcc26184bb02ee 0x231c47088cd06fe 0x151c29b888310e6 0x28644a6894b1292))))))) (q (q (q (q (q (q (w 0x1d841a18c23057e 0x23e0bc857d079e 0x254c0478a3112c9 0xf3c26e80cf028a) (w 0x1b9c4bd8a2512de 0x5164b984f712ea 0x308c5b8880912c9 0xd0c14441778afa)) (q (w 0x10c439587f512ca 0x27142618b750976 0x21cc4da88c71596 0x5dc4a689451296) (w 0x25fc3aa8e9312a6 0x25bc1e784dd028a 0x15f4373897b144a 0x5164b984f712ea))) (q (q (w 0x130c461894702a1 0x5fa0a8c3cf0afa 0x37b42188535068e 0x2b2c4e28b711c6a) (w 0x254c78b897f0eaa 0x251c611896502a2 0x22fc46189b511b6 0x51405984c31182)) (q (w 0x25bc4ba83cf0afa 0x25ec4b98a2509ee 0x1b9c26e823912c2 0x3ac0c18066828b) (w 0x18620bfc0330a7e 0x1c8c39387a9169e 0x60e45f89af0976 0x346a0a2c14512d1)))) (q (q (q (w 0x1d0426d897f0aee 0x2b0c4c782d90e66 0x25cc4a981790a86 0x8e626e84f71e5e) (w 0x3b544bf8dbf02ed 0x78c4bc81db12ba 0x16a20bbc74705b2 0x326c17942898a92)) (q (w 0x25344a58873118e 0x36cc4b28c1b0ec2 0x254c144897f062e 0x332436286c702ee) (w 0x25e4510863101ea 0xb5c16c81e3131e 0x141c2be83cf0e8e 0xf6c4b7823912ea))) (q (q (w 0x25fa0bbc97b09ba 0xa2676a823987a6 0x308c4b286ef0471 0x254c4f888db13da) (w 0x289450f857d0512 0x25fa0bbc4dd02ee 0x1b9c0bb42399b66 0xf4c4b94177828a)) (q (w 0x1d043a3897f0b53 0x2fc4ba898f05b2 0x25a40a28177018a 0x5de4f68182828b) (w 0x60e3f3883b03e5 0x25ac5a98add1bd1 0x2b7410d46e78776 0x5160a289768feb))))) (q (q (q (q (w 0x339a404c1f90421 0x308c1e7894b118e 0x30ec2378ba49077 0x2b7410c821b05ba) (w 0x8424f8c0c1007e 0x1302545c1d11262 0x2602045c4830116 0x28b47704145828a)) (q (w 0x2d3e457886e9557 0x16ba299c57b0a65 0x1cfc39d4b5380e6 0xcc46014bb98eda) (w 0x2a5c2b98957154a 0xc7455949578e7e 0x11ec1e784c49567 0x1d0c1db8d3312de))) (q (q (w 0xcc4552879898b7 0x55a64dc73f0ae6 0x31407780ed00f6 0x1d0418b82d499cf) (w 0x8a60d2822899f7 0x3142438cf905c5 0x3b944c38a0e99f3 0x34ce67389749a37)) (q (w 0x3a5c4bf42898512 0x259417186ef067a 0x27b425f8c230166 0x11f42d588db117e) (w 0x254c0bc854309be 0x25d42be89730512 0x52c25f428999ce 0x326c5528a029b1b)))) (q (q (q (w 0x280e39f83310ae6 0x136264dc0bf1441 0x11bc20944d9818a 0x2b942fc87989c6f) (w 0x17e63b6831d0ae6 0x27b442d8abd05a1 0x2af61be887910f6 0x27b46dd8cad15a1)) (q (w 0x33ca568c6bf135e 0x32b659f84e5079e 0x5de45f8ebd02ed 0x2a679c2bf1a71) (w 0x86c07881e5017e 0x2b7401c818f14ee 0x395c3b68ab100ce 0x392c4b74d398c8a))) (q (q (w 0x39064ba897b12fa 0x5141ed84d90c8a 0x34e618e8d389c87 0x25bc4b9883b12c9) (w 0x25ec4ba888d1077 0x122c6d08a6c9d17 0x15cc70084a9126e 0xf6c26c8d391d16)) (q (w 0xf6c26c8e431c82 0x3ba69cc979028a 0x35f43734da1817e 0x25b40058ce707ba) (w 0x25e401f8da10c8e 0x28c2373c1451a72 0x254c48f81510166 0x5461ed897b12de)))))) (q (q (q (q (q (w 0x25944a9891f011d 0x23e0a8897b12de 0x25d44b083db019e 0x5460a283db09b2) (w 0x55a518c14519cd 0x2c05f80f10106 0x25b420984110776 0xf744bc803f0c8e)) (q (w 0x1b9c0a88a311a73 0x1a844a14151828a 0x2ac456e895d00ce 0x25f4373c1bd038e) (w 0x226472b876d063a 0x25d44b9883b1c96 0x2584446897b12de 0x71c0bb8d129c83))) (q (q (w 0x247c31883cf0afa 0x25bc4ba895d0b96 0xe6450183db12f6 0x2584720814515ca) (w 0x5440a283db09b2 0x344c04789749a27 0x33c1ed84d912c2 0x63c493408f828a)) (q (w 0x1adc558897d00ce 0x249e72b876d063a 0x1d8415f8c491845 0x172c23e892712ca) (w 0x36844bd897512e6 0x25f2493c961007e 0x220c4ab837f052a 0x17c447288ef13da)))) (q (q (q (w 0x19243358ae50732 0x6f451c86690c5a 0xcf45218281050e 0x395c5d284231cba) (w 0x59c244800b03f2 0x24dc1dc83b100ce 0x35f407984a9154a 0x15cc5728a030076)) (q (w 0x5146d08ce7124e 0x23c01f81510bca 0x249e53b800a8503 0xfc077495793e2) (w 0x2b963248e369407 0x239454d8e5312b9 0x25f46638ad103e2 0x312672b806715ca))) (q (q (w 0x2534439812305e5 0xd0c15f8c231432 0x15f462489650ec2 0x1a5c78f4c4982f2) (w 0x394c4ae831b097a 0x1f7c4be8ad111ca 0x395c3b6806715ca 0x25f43248956897b)) (q (w 0xdfc259828b166e 0x252444188a3119a 0xafc611894d128a 0x12f44b287610686) (w 0x2cc05f80c11892 0x254c2e581791406 0x3a541ee897b12ea 0x23c01f82811462))))) (q (q (q (q (w 0x23e4b0814502a2 0x10440a8c96d1dbd 0x1042140c9790c8e 0xfc259c3b70c8e) (w 0x2b7456b8926897b 0x1afc75749278c92 0x249e01f892692af 0x1b9a501cc8701e1)) (q (w 0x20ec44c8e57063a 0x1adc4be84df12de 0x27c451a46e792e6 0x1b9c01f86491406) (w 0xf744ba86b712fa 0x25e44bd872f19ce 0x3a5439f89730e7a 0x514047873f12c2))) (q (q (w 0x2934200800a811f 0x10060fe80c5164e 0x25945c1803910e9 0x12fc46189471846) (w 0x15f40fe847d09be 0x232c68582e08dcf 0x25cc7738ab3126e 0x25d405980c10dce)) (q (w 0x7f43bc811b05ca 0x1b9e0a2808f0802 0x21d631d8da314c9 0x27b425f87231525) (w 0x25ba4f8c57d117e 0x8644be864119de 0x3aaa501c1fd192a 0x280c01c8067126e)))) (q (q (q (w 0x30419e837f0516 0x16ac29881fd05ca 0x27c443c88db05c2 0x15f40fe82e50166) (w 0x290c07949f192ea 0xfc32082e10432 0x3a544f884e512de 0x7f44ba895302f2)) (q (w 0x1b9c0a2808f0802 0x321c076408f92d2 0xf3c493896e8dcf 0x2b2c2618c5b1d3e) (w 0x25144a589b5118e 0x395c25389651846 0x63c4fc80670a62 0x25cc2be875502ce))) (q (q (w 0x30405f80b307a6 0x3a5a4f8c97f0dce 0xf3c19e84c313c2 0xe401f896f174a) (w 0x2cc2be89f101e6 0x2b2a4f8c97f0dce 0xa0474f897d07c2 0x25bc01f84b3124e)) (q (w 0x2fc06089f109ca 0xf4c4b987550dce 0x192420943e192fe 0x16b401f897d0892) (w 0x27b4470896f1886 0x3a4c499893d09ca 0x254c0bc8b5d0a92 0xf744ba857d07c2)))))))) (q (q (q (q (q (q (q (w 0x25fc3aa897b19ce 0x32ec775862687c3 0x86444d80f28967 0x12cc56683d907f6) (w 0x14c425389371196 0x25144da8acb138a 0x3041e98a9312e6 0x7f420082e512ea)) (q (w 0x5144bf875507c2 0x23e4bb8969011e 0xf866bc898f0435 0x78c1fdc74505b1) (w 0x18543908c428803 0x25f2259c9af13da 0x137c4b944e58d6e 0x10440a88a3489bf))) (q (q (w 0x1d1c71341519b42 0x25dc6d082890d6f 0x2e0a144c08f028a 0x25ec41d800b03ea) (w 0xe4019888d12ea 0xf6c26c8977007e 0x13660a28289007e 0x136405f815701d9)) (q (w 0x13661448039028a 0x74c0f18ebf1c35 0xfc019874705b2 0x2fc6eb800a9077) (w 0x13640fe82e51706 0xa2401980391076 0x23e4b4808f028a 0x51641d8da10d6d)))) (q (q (q (w 0x33ca144c08f1301 0x7c25544d98eb6 0x123c6c946b79c36 0x226e0378b529077) (w 0x22ee45d87211cb1 0x15f42a08cff1d2d 0x27c60868ef4924f 0x280e218851318e5)) (q (w 0x12b200ec01d0791 0x1cdc3b58a3195ce 0x1cfc77c8c351527 0x26f64de89c49567) (w 0x1042568c1230935 0xa72208ca35003e 0x1cc0308bfd10aa 0x2dc4641894490ab))) (q (q (w 0x28d63aa8ddd0eaa 0xc1e08483070845 0x1e9a56bc9e10f55 0x12ca59bcd1d19c6) (w 0xeec30444b38d7e 0x5e42a489bc96a7 0xa545538bfe97fb 0xc744f84aa78cfa)) (q (w 0x2ca44fd837e93e3 0x9ac42a49fb852a 0x19244be4c498b62 0x316e14582950436) (w 0x18d433e84511569 0x25fc1e98974956b 0x320e75b896087a7 0x23a445c8cd70935))))) (q (q (q (q (w 0x335e0e087e6990f 0x333a671cc871271 0x333e40587f11aea 0x33fe16c81e31bbd) (w 0x336a689c7471c51 0x296266dc73f0912 0x20ba45ec9c3117a 0x172c4e84d75815e)) (q (w 0xdf40a08d749af3 0xa64148888310e6 0x1d846228c15129a 0x26bc4f68cec9aeb) (w 0x5a46674ced8d7e 0x270c3438caa82d3 0x364e449894e9957 0x7f44f34ddd8512))) (q (q (w 0x15d435587989bbf 0xa764c8829c9c53 0x250a000c0010175 0x26f2159c8d90566) (w 0x25c0e749438a9e 0x27424c8c1c30396 0x3aca4dec923090a 0x200c4564e379aba)) (q (w 0x390635287989007 0x68a721c289129d 0x4ec09e846f02a6 0x3bc20a9c01b1876) (w 0x37744b04e598ac2 0x109c2158c869d17 0x1db472c8df28857 0x39667608e8a9be7)))) (q (q (q (w 0x2fde5fb8cdf1315 0x257266fc0a312a5 0x1bbc4b24e9394c6 0x2541428e469d57) (w 0x169c064848f164e 0xb640f081d3131e 0x58456e8210850b 0xcbc66f8e429c8f)) (q (w 0x390272cce8b1cb2 0x1d544dc45758aea 0x1a142158b729c83 0xe7c671877a8857) (w 0x10ac507845b0ce6 0x15043aa85330b62 0x25fa215c813115a 0xb4a299c94f1c82))) (q (q (w 0x25744b281db0626 0xc5416948ad8686 0x338e322897896e7 0x25f44c7842b0436) (w 0x7f4034879b0516 0x19c1c18ef30192 0x395c17182e11626 0x15dc5e8888311c2)) (q (w 0xf4c4b2893f127a 0x1d542a089c513f2 0x253c276817d12fe 0xd0c1a38345115a) (w 0x39644b08533067a 0xdfa1e9c2891bba 0x220c47087a71892 0x24cc49f893d13da)))))) (q (q (q (q (q (w 0x7d472e4533938a 0x15ec2c08532915b 0x25fc3aa85411432 0x14ce72184ed02fa) (w 0x11242158ce30e29 0x1ae4145828d0526 0x23843d3837f0b62 0x24fc49e89ed1106)) (q (w 0x27142c0897d1266 0x1d542a08a1908c2 0x390c276817d12fe 0xf42215c7dd0a66) (w 0x174c30e861507c6 0x3461587eb1116 0x2642d8806912f6 0x19c0f881fd0b4e))) (q (q (w 0x2c4c72b89af11c2 0x24cc49e8bd105c2 0x27e44e289750f46 0x25943aa85411bb6) (w 0xdcc4a784ed12fe 0xf4c215833d0686 0x13521b9ce590512 0xb521e8c48f0192)) (q (w 0xdca0f4c31303d2 0xdce3ce836f092a 0xf4e1b7879d1c85 0x25f21f1c63f12f5) (w 0x371c3cd862d0fea 0x19c4d785cb0c2a 0x7f40fc893312f6 0x2c4c5e889c503e2)))) (q (q (q (w 0x15dc19e87a305c2 0x202c0e48cd68857 0x16c4135807310aa 0x23843d3837f0132) (w 0x24fc49e89ed1106 0x15043aa89c51266 0x25e421584ed02fa 0x16042bd8e110e8a)) (q (w 0x13b46ed8a3512ea 0x15041b981bd07a6 0x27341f487ac8393 0x16c407180730022) (w 0x1fec47080b31ab6 0xb8417189af1106 0x24cc49f893d0f46 0x1d544e289f912f2))) (q (q (w 0xd1c1a2833d02fa 0xb643a284ed0a82 0x7241e989b9037a 0x37744b0875506e6) (w 0x461b7879d092a 0x7264bf8cfb12c9 0x10ae1a183d3837a 0x6f44bf874105b1)) (q (w 0x37744b083730022 0x463ce836f092a 0x16c39b8491060d 0x4247998e3f012a) (w 0x12460ec8aa886e7 0x25da299c17b1015 0x2fc17145818022 0x219c034880e8c2b))))) (q (q (q (q (w 0x2e923cdc2ed174a 0x32f430d421f843e 0x1f7627083cf1712 0x2ef23fac6bf1925) (w 0x1e6a42ac4210eea 0x34ac005479b867a 0x2fc4b2892f1262 0x350a433c2e70182)) (q (w 0x26d4565877f0862 0x2e2471888c10ba2 0x25bc61583cf1246 0x2e943cd806912f6) (w 0x3cc05984dd0a0a 0x2c006803301d6 0x7f40fc89d30c2a 0xd142c082e103ea))) (q (q (w 0x25d423e8755068e 0x1e6e4a7833d1636 0x296434388eb1559 0x25ec4b7895d12f2) (w 0x25e4705897c9117 0x1414208864912f6 0x5c0ee81e51116 0x378a00bc1bd0eaa)) (q (w 0x2f1a4e6c6bf0c5e 0x1f7251ac9d30a0a 0x26b2554c6bf0c66 0x2aa44be87d10d32) (w 0x2334607897903ca 0x2cc5c48ba5118a 0x1854005803301d6 0x7e44e981f503e2)))) (q (q (q (w 0x7f44bd83cf09c2 0x7e451a897f12de 0xcf458d89750b02 0x24bc5be8866935b) (w 0x219e17380bf12ca 0xcf44a789ad05c1 0x14e43bf479b8f36 0x19bc4da8885135b)) (q (w 0x30441b889450cfe 0x1e9a554c7550c66 0x22fc4f68b8903f6 0x1d841e941fb9266) (w 0xa5433e8d411d06 0x19c143871487a7 0x2ef6170816115ba 0x312634c8b0914d9))) (q (q (w 0x324e23e84e11d95 0x32f64ae8ec712a5 0x256c66bc1db1b89 0x19e41b8495192a2) (w 0x1d1465e495b8c5e 0x27546fa895b12a2 0x1d546088945136a 0x23a4592897892a3)) (q (w 0x2f2265ec77d1272 0x160c4ba4d2b89f6 0x1b143428d2b0836 0x2dc43d38b250aee) (w 0x24cc49c89ed11d2 0x182c1ef83db0eaa 0x320e1958c828837 0x275452c895312ba))))))) (q (q (q (q (q (q (w 0x25e417688690836 0xb244a7879b0b02 0xf8220dc4010eaa 0x141401f86491b42) (w 0x28a21f0c96f12fa 0x106c1f048698c92 0x253c3cd858112a2 0x26bc63c88848837)) (q (w 0x2924472854d0a76 0xf3c16c81bd0bda 0x18c42e5847d09c2 0x339a29dc979073e) (w 0x100429d454d89f6 0x21944a9854d12ea 0x25fc17687411daa 0x106c164894f0b02))) (q (q (w 0x2196149837e85db 0x30e24a8c79f0c25 0xa0431689650cfa 0xf746d08151062e) (w 0xfc6e482d7052a 0x14144ae83e10a9a 0x25fc4b7874114c6 0x5d443241518c16)) (q (w 0x106c176815082eb 0x253c3cd8581092a 0x19e46488e9082a3 0x31fc4ea42ed873e) (w 0x342c465441b8a9e 0x254c76e82d3062a 0x1e741b787550836 0x263c4ba84e108fa)))) (q (q (q (w 0x219475c897e90cb 0xb841728161017e 0x25ec4bc81fd073e 0x15341ec86210a9a) (w 0x2a432c3df0b02 0xbca0ebc1e703ae 0x47c02287eb058e 0x21441bf824d1d4a)) (q (w 0x36a208fc88310e6 0x19c4b7898f0c82 0x2fc76e88cb050e 0x7f417082e502c2) (w 0x21940f3c54d12f6 0x253c2c081511453 0x2926167889882a3 0xdfc37c80710301))) (q (q (w 0x24cc2c289d51a42 0x19fc4188879121a 0x2c1c5548ced182e 0x1c635f863306e2) (w 0x24cc0c0c2cb13a1 0x2e242c28e869063 0x11f445f817713a2 0x2aa44488a809553)) (q (w 0x1a1444288151152 0xe7c65e8c850ce6 0x25e42e5895b0c62 0x13744b087550b46) (w 0x253c27d8975079e 0x1c2540c1510b02 0x1d543cd85810b46 0x3402038c3cf08fa))))) (q (q (q (q (w 0xe6c60bc885102a 0x126c2a58bba9873 0x16143628c3900da 0x2e246f687a70b06) (w 0x27b40bb88951172 0x1e6c4998939117e 0xf3c23e84dd0eaa 0x16044a784fb12ea)) (q (w 0x3ac10282e49873 0x5c0ea800b017e 0x2c04480b8802f 0x3ac4428033102a) (w 0x161405986c5149a 0x27b40bb8b890f4e 0x31e64a7879b117e 0x117400788030051))) (q (q (w 0x22441f5806d07e2 0x5c304839918f2 0x19ac2a585390326 0x2754565877f12a6) (w 0xf7c1ed85a31872 0x25f432283cf0eaa 0x253c27d897500e2 0x2a0424a84dd0b02)) (q (w 0x152c1a9400f92f6 0xb0c55b80b906a7 0x1b1430689d11062 0x2e243d385830b0a) (w 0x1e6c45f89ed1926 0x11f426e89610eaa 0x253c27d8975079e 0x3402401c1510b02)))) (q (q (q (w 0x38c440a8947029a 0x3aa45a38885115e 0x14e4165809f0162 0x200c499877f0a96) (w 0x11f43aa879b001e 0x253c27d8975079e 0x5444b084dd0b02 0x160c60b400f92f6)) (q (w 0xcd409e414d8b0a 0x20c64e980ec9007 0x3144a3c2e503f2 0x2e2405989469503) (w 0x251e4a78581117e 0x19ac0c980170c11 0x24cc4ea8acb12a6 0x19141e78399128e))) (q (q (w 0x25f43aa8a4912f2 0x2a044ba84e100e2 0x253c1ef83db001e 0x12540a889610b02) (w 0x34ec1f8401792f6 0x64c4a3889100e3 0x1d5400b841b12a6 0x25d41e784e108fa)) (q (w 0x16044a7800f1502 0x18340c0401792f6 0x1d544b089ed0f4e 0x2cc718460d88fa) (w 0x27c0588b4701da 0x152c29c81930596 0x24cc4ea877f12a6 0x11f43cd80170c1a)))))) (q (q (q (q (q (w 0x25d42708755079e 0x16044a7800f1502 0x3e4bd815112c2 0x5e4d78b45181d) (w 0x2e142ff8465078d 0x191434c870d1612 0x1f4400b89790e7a 0x1e9c4be80b30d72)) (q (w 0x22fc4f68ced1712 0x18361e783df092a 0x251e2e5839f19e9 0x2e2430d80b31689) (w 0x252c4a488c7119a 0x17fa524c6bf1822 0x1f4432286991612 0x29244be4ab78e7a))) (q (q (w 0x29261e78399156e 0x22144558b0708b9 0x10a401487ff1002 0xb2c24d8ea90162) (w 0x29241f5806d07e2 0x22d4472894712f2 0x1e6c2d1860d1122 0xf3c23e84dd12c2)) (q (w 0x16044a784fb12ea 0x119466842cb82a2 0x2c245c283c7083e 0x25f43e88699156e) (w 0x18b4318863312f2 0x5da455c97b07be 0x254639089af12a2 0x231c2c28d011711)))) (q (q (q (w 0x1afc30988f91b36 0x2adc442897d102a 0x25fc2c083990736 0x154a583c979079e) (w 0xfac24d80af0852 0x22d44728947160e 0x1d743af89511122 0x25842d182cb0e42)) (q (w 0xf3c23e84dd12fe 0x16044a784fb12ea 0x20fc0f942cb82a2 0x303c6f682c11032) (w 0x26bc4f689d11552 0x20fe2e583cf08fa 0x2aa641f88e5128d 0x8c0578a6f01e5))) (q (q (w 0x18344488a4907e2 0x25e41e784e10b02 0x25844a7879b1552 0x1c2011c4e102a2) (w 0x160472b8b0713a6 0x23944a383cf09c2 0x1d844a889651122 0x8c390875d0ebe)) (q (w 0x2a044ba84e1079e 0x3c4bf88ab0596 0x1e7424a896112f6 0x3e0a8894f0b02) (w 0xb9407881f913a5 0x21a44ad897c8047 0x31405f83dd0502 0x1c601f850512f6))))) (q (q (q (q (w 0x25744b28a9b1705 0x233472982bf0f5a 0x25144a488e71146 0x18bc35f85cb1822) (w 0x259472b8a348597 0x21a44be82cb0ec2 0x25d41ee828108fa 0x258401180c5017e)) (q (w 0xfc2c0850512f6 0x253c3cd800f12de 0x17240c0400f82a2 0x27b43d386b91196) (w 0x232c35c89e28303 0x2c842f685c91406 0x126c04f82cf0162 0x11f40fe88b511ca))) (q (q (w 0xffc4bc8635073e 0x3a02165c3df07b2 0x257414a867d1c56 0x3a45608a9b0f3e) (w 0xb945c180b3017e 0x22fc0c0876112ca 0x25e44be86350596 0xf6423e83ff13e6)) (q (w 0x7f426e84fb12ea 0xb3e1ef858112c2 0x18fc64a89cf1e39 0x1d7e01c80f28c1b) (w 0x259472b8b8313a6 0x25f416581810ec2 0xf6423e84e10c1a 0x31405f80c112ea)))) (q (q (q (w 0x7f41ef82cf05ca 0x3ca0c0c58112c2 0x28d2165c37f02ce 0x190410c82e104f6) (w 0x25bc167c03f03fa 0x1e6c2c0800f0302 0x2c92007c151129e 0x2964343893911d2)) (q (w 0x11f4270841a82a3 0x274c06180f08303 0x85c10d827915ba 0x30e324803f0a0a) (w 0x21a213cc7d11891 0x341c4a2479b87ba 0xbca3cfc7550f4e 0x179c394872715a2))) (q (q (w 0x251e3aa841a8f5b 0x278e31a81bd05d9 0x7343f58ea508c1 0x179c2e780ad013a) (w 0x275449c82ed11d2 0xbb631a8679073e 0x52422a844d1a39 0xbcc3d486fb01f6)) (q (w 0x21fc43589ed11ee 0x3ee3b08c3710f2 0x3b401c80bd00cd 0x330a05ec9d301e6) (w 0x15a42ac84231b32 0x149408b4a039506 0x29be2a689749493 0x21a407780c507b9))))))))) (q (q (q (q (q (q (q (q (w 0x2b462828aa9807e 0x2fc06083d90c19 0x18360fe82e5018a 0x9e2583c5690f21) (w 0xd0c7244b4583c6 0x256c4bc4c0f93aa 0x303c4a94c1792fe 0x25740f4832b12ca)) (q (w 0x78c16a83710d02 0x25843198c170e8a 0x3c4bf875505d6 0x36e06d846083d3) (w 0x254c169832b12ba 0x278c3cf86c305da 0x25fc3aa89791d3e 0x7f4170833d0dca))) (q (q (w 0x7a44bd82eb12c2 0xbac4b08401001e 0x341c46041e9801e 0x2cc1e684e31712) (w 0x117c17289e512ea 0x256c4bd81fd0c82 0x16043ce89791d3e 0x7a44b786e512fe)) (q (w 0xbac4b08401001e 0xcac66f41e9801e 0x5444ae81db05a6 0x25e44bf82eb12c2) (w 0x169a176c00f12f6 0xf7420743719626 0x169e17085a7040a 0x1a41028b8312c9)))) (q (q (q (w 0x160c5dd840f075a 0x1d544ba83dd08fa 0xf421d6c39912de 0x1b142bb83ad09f2) (w 0x169c19e87a70f52 0x27b44b7897b0eaa 0xe941d483990112 0x74c4c781e10bde)) (q (w 0x160416c83ad837a 0x1a1c2e582eb12c2 0x27b46f6893911d2 0x3c4bd8a591266) (w 0x32c44c745a78eaa 0x1e7e4a9831505a6 0xcf41a189650146 0xdfa4adc2eb12c2))) (q (q (w 0x1fac62d87f102f6 0x19a607c00d006e 0x305e3248add1b6a 0x40e06381030129) (w 0x2b7460b81f90425 0xb1c6074c378c92 0x40c4b2800b058a 0x22bc0518953062a)) (q (w 0x303e09f82d308fa 0x25d427c80cb09a9 0x30dc0b081f5181e 0x256c3d48577075a) (w 0x37b42d3872f0e66 0x24e44f6888311d2 0x1a1c52c8933127e 0x1d54175896112ba))))) (q (q (q (q (w 0x11ac32485cb12fe 0x16040f4897d12de 0xb8a1d6c00f12f6 0x2c063809502ba) (w 0x84c01b873303ea 0xab453582d9186e 0x25bc32483ad03b6 0x25f4175896105da)) (q (w 0xbb6007897903d2 0x25d452c84e303f5 0x263c0ed8b2712ba 0xcf40598add0426) (w 0x7f417082e502c2 0x25844bc82ed0c7e 0x25f44bf875505d6 0x2584200800f03d2))) (q (q (w 0x28720f4c00f05d6 0x254c0b881fb8686 0x78c0e482d5065e 0x5c44dd8bfe8393) (w 0x6f40f1895312f2 0xb5c16c8239065e 0x25743a08779052a 0xbb6175896114c6)) (q (w 0x1f44501832f19bd 0x160417683ad92fa 0xbac4b081e90e82 0x10ac1e942ed801e) (w 0x25e433e862f1d06 0x1d043bc81c9052a 0x2584531895d052a 0x31ec08f41c985d6)))) (q (q (q (w 0x25e446488c10cfa 0x2e243b0826312a6 0xdb419781bd03c6 0xb6423e84e312ca) (w 0xcf405986ef05ae 0xb940b083cd12ea 0x19044f2845f05c2 0xa540e4897b03fa)) (q (w 0x16043ce836f12fa 0x7a4531895d0e82 0xbb44b782eb12c2 0x1a44371411f801e) (w 0x80c0e4c7150e2e 0x2dec5de426383f2 0x1e7416c826307a7 0x1d043e8846b0c92))) (q (q (w 0x10ac0fe83d28857 0x47c3e8864908d6 0x25840f482ed12de 0x47e2c0800f05d6) (w 0x4f20f4ced303e5 0xd0c6ba42ed8ad6 0x5c44a143d3857e 0xc1c3ba84228857)) (q (w 0x42409b855b0ad6 0x50c14c882e860f 0x2dc41bd837d0d86 0x24fc4f688830f4e) (w 0x4e22d3c7551266 0x5ac6324943830e 0x50e0a1882e92b7 0x211417a826f18c1)))))) (q (q (q (q (q (w 0x18724f2c7eb0fd2 0x22a422e4a1d96b2 0x30444f58b3888bb 0x7ce41e81f294d7) (w 0x2fa43d381a703d1 0xa6414889af13da 0x2b2c6ab89cd1266 0x69e35f86790eaa)) (q (w 0xdf414c829102d1 0x5a6441886306f6 0x31ca0f4c16b0a65 0x18d42f38099014e) (w 0x2dac00b4533873e 0x178a00bc3cf117e 0x156c4964b598cb6 0x2fa602d813c977b))) (q (q (w 0x18561698615131d 0x1fac51f81a90495 0x251c00a809d024a 0x69c69c40158eaa) (w 0x13840f3896f0c16 0x2144752801509ba 0x1a042a7893f13fa 0x25744a982951bea)) (q (w 0x11f430a8313062a 0x253c4b2854d12ea 0xcf408f858112c2 0x160200ac3450686) (w 0x25844a7809d9452 0x275449989ed1822 0x320c4b041258eaa 0x37d44ae41e792a6)))) (q (q (q (w 0x37d20f3c5a703ce 0xdea4a3c29515fe 0x27b444187a70dd6 0x79a375c933127e) (w 0x16042d18015024a 0x3adc4ae4015823e 0x25e2092c953062a 0x2cbc4bd81a7165a)) (q (w 0x25940518953062a 0x79e1a1833d12c2 0x5202bc05705d9 0x15c21141e783ce) (w 0x8bc11a800b030e 0x8c473a83031962 0x8d6215812480af 0x25844ae8cd712a5))) (q (q (w 0x79c215894705db 0xe0200ac11f002a 0x17120f3c17b0532 0x14142bb81670892) (w 0x25bc62183830dee 0x18cc4f6888311ee 0x3b34499893f1276 0x1d5414a8df50d02)) (q (w 0x2dbc5d243818d7e 0x2f1473a84230ad6 0x28a605789530632 0x2f1473a8be90845) (w 0x254c29881930632 0x2bfe3aa89d5138a 0x25ec1c08a2912b9 0xcf408f8581165e))))) (q (q (q (q (w 0x1f6c5bf834312ca 0xe0600a879d06de 0x25e44bd86b91bbd 0x27b40b48c110f4e) (w 0x1d54499893f0b4e 0xd7c1b08f0882d3 0x27544a9831915fe 0x169e4e285310eaa)) (q (w 0x5845818da91521 0xf4c4bd81fd0c76 0x3a7c0ef85a712ca 0x16042d181691596) (w 0xe044a3895d002a 0x54054894f023e 0xe064bf801592fa 0xf4e3a08db305ad))) (q (q (w 0xf4c3edc0af12c1 0x30943cc49d58702 0x25744ab89790e7a 0x3cc418e810d00ae) (w 0x25ec4ea89530ada 0x1db41e98961165e 0xcf41c0858112ca 0x32c03349d58686)) (q (w 0x15d639e85749453 0x2a464ae8a6312c1 0x365257fc3170fb5 0x1f6a581c92f03fa) (w 0x84257fcaff1d82 0x2bfc1c04be98072 0x2dbe5b788d895ff 0x3ada00ec43f0039)))) (q (q (q (w 0x1d142484c0f863e 0x30e60cd8be08923 0x281a624c5611d09 0x1db47984a078e86) (w 0x17e3b3805e98b7 0x2b9259fc74f167d 0x1d3c6494ae5807a 0x31e61988e2898cb)) (q (w 0x3cb24b5c02f12d5 0xd0c3f24c7f8e86 0x2fde1988bf68fcb 0xc1a501c7d11405) (w 0x1d3c47f43078632 0x29563188a5491ff 0x33b2641c74f1959 0x1d2c2594c918e96))) (q (q (w 0x1f763a787dc8967 0x12a2649c2eb1a61 0xc6794cad8e7e 0x33b63a58ea89987) (w 0x3412679c74719fd 0xc746f94cf58e96 0x98e0fe826299ff 0x398202bc31900ad)) (q (w 0xbac6974d0585d6 0x312639e8c489a0f 0x3cd252ac74f14a9 0xc26c4d0b8e86) (w 0x1d763ae8cec89b3 0x38da131c20704c5 0x1bc0a14ced851a 0x1f6a037c37d06f6))))))) (q (q (q (q (q (q (w 0xdec14a895d14c6 0x1b941c0811f13aa 0x311404e87da8287 0x50c43c89ed12ca) (w 0x2764a786e515fe 0x5020a1c14917e5 0x1d8415f87a910da 0x3132417c82f00de)) (q (w 0x394c37989790cd6 0x6f45ff486d8d7e 0x25bc43a821112f2 0x2e0c51a803900f2) (w 0x33c257fc1fd1cae 0x18b41688c25037a 0x394c43689df12f2 0x42457f897b0d7e))) (q (q (w 0x27c442d88e711ee 0x21ec43f813d026e 0x2dbc4ae82951306 0x64c2b6831d12c2) (w 0x277e3b689531daa 0x277a4f8c75f00cd 0x27541c08581023e 0x277e4a7809d0dca)) (q (w 0x47c1bd829505d9 0x2bfe04e86e513aa 0x7f439a8b051195 0xdf4417896496df) (w 0x168c1bd82990522 0x2bfc4ef809d0b02 0x20be08f86e513aa 0x2bfe4a98ed512c1)))) (q (q (q (w 0x50a5f9c6e50702 0xbc417980b10352 0x1d8415f8acf0f52 0x2fcc08f809f12ca) (w 0x21ec43589ed10b6 0x2744ef882f10f2 0x25ea04ec6e513aa 0x2720a1c963085a)) (q (w 0x20ea04ec94f0c2e 0x2dcc4a9442d8192 0x25bc2778ab90a9e 0x36a431d864112f2) (w 0xd7230bc1fd1706 0x25e474f896f0c5a 0x9ec4f38d971c12 0x375c1b6800b050e))) (q (q (w 0xb840b0898f0c2e 0x258c4bd81fd164e 0x2743ce836f12fe 0x1d2c38e871b0e32) (w 0x14ca13dc6e50702 0x19e42778ab90a96 0xc13d896086bb 0x108a13dc6e50702)) (q (w 0x14ce73a8575186a 0x2722bac3431d55 0xcbc16b46178146 0x3b5430b89528e33) (w 0x6e42f1427b84f6 0xbac4b046178cce 0xa5402b895c8e37 0x2a44b0471d8eda))))) (q (q (q (q (w 0x27613d809d105f 0xe7c41dc40112f1 0xf8427083e10836 0x2742c0841b88fa) (w 0xcf458d897513ab 0x253c1e9897f0eaa 0x254c18a861487a7 0x25844a783d30c2b)) (q (w 0xf4e1a18965067a 0xf4c19e879d15d9 0x25d420d861487a7 0x1d542c0809d1636) (w 0x277e2a685808c2b 0x25d43aa809d0835 0x106e4a7858113be 0x25bc4bc815105d9))) (q (q (w 0x254c6f08a350e8a 0x18541af897b0836 0x106e4a7858112c2 0x182c4328a3512dd) (w 0x160430a835f0836 0x280a20dc94f12c2 0x106c4bf8741062e 0x258404e897d0b02)) (q (w 0x18564ea894e8837 0xf8417681511075 0x258404e85810c2a 0x106c4b28761129e) (w 0x1604537897b12fe 0x80451a42ed929e 0xb6400f8ca88403 0x18940058731006a)))) (q (q (q (w 0x2fc1b6828718e2 0x80417282e102c2 0x21944b7863d0a0a 0x16043ce836f0c16) (w 0x202a100c09d12fa 0xdec0ba828d0a76 0x19d40a6453b823e 0x1eb45c4849b0862)) (q (w 0x21ac45f88b711ce 0x161429d887910f6 0xf3c270847d0ec2 0x31920a6c979073e) (w 0x22ac0a687a913c2 0x12544ba83e1168a 0x2744be85810f3a 0x1d044bd8761129e))) (q (q (w 0xbb457f8a910a9a 0xf4c20d89650402 0x5364a789610b02 0x253a100c55b0845) (w 0x1e740a6874b0286 0x53621888288287 0x23a176c74b034d 0x51427b850112c6)) (q (w 0x1e741b7894f12e6 0x265a047c2c90286 0x15943e88d99154a 0x12d41fa414399b6) (w 0x3a440e5802907de 0x2cdc3f8839d1002 0x160c36186ed0532 0x2dc43d38d9d0b0a)))))) (q (q (q (q (q (w 0x60a0a2c7550006 0x37b42418c67035a 0x274447482f1167e 0x24e443589af13da) (w 0xafc2e580031266 0x2cfc6f68dee835b 0x21ac4d789ed05e2 0x239457085ec87a7)) (q (w 0x3e45ee88b087c3 0xf840e181cf193e 0x20f41e988e518ce 0x172c001853d113e) (w 0x1a146c78a59057e 0x6b44e285311596 0x7409a43d38eaa 0x7ce0f9889e87df))) (q (q (w 0x12921facd030f4d 0x1cdc3ba877715ce 0x120e3b08cc28837 0xfac036888508b9) (w 0x321434286731122 0xe7c65e883f079e 0x13ec4b789750c62 0xa242d184dd0a0a)) (q (w 0x274001879d06de 0x1d54047896112e6 0x73a22ec94f12f2 0x72c0e1809f190a) (w 0x19cc4ba889909c2 0xe7c65e81511502 0x1e741b7828912de 0x23c4b089790006)))) (q (q (q (w 0x1174554894f0eaa 0x1e741b7894f0512 0x25f404789610006 0x11763058973013a) (w 0xf3c0018951107d 0xa40e18ea2894b 0x1b404f8c670bda 0x129444888e507e2)) (q (w 0x25d4455839f079e 0x137428284fb12de 0xc3ce836f0512 0x182c047897312c2) (w 0x3a8a014c94f0b96 0x70c4488d87013e 0x13841e784a50396 0xe7c54089751132))) (q (q (w 0xdbc144896f1156 0x25cc4b080030f3a 0xa44a7860b011e 0x25fc4bc860b15a2) (w 0xdbc4a7828908ba 0x23c4b080030f3a 0xa64b9809d12fa 0x1b544e9899b0b8d)) (q (w 0x2a036c7d10d9e 0x31405f83d9139e 0x27cc6bd80ed0066 0xb9222ec97b0c7e) (w 0x7f422e8d7b01ca 0x27cc6bd803f12f6 0xa44a780e592f6 0xa64b9809d12fa))))) (q (q (q (q (w 0x184a22ec60d12f5 0x24cc75644a58f46 0x16143f68efa896b 0x2e2463282c10586) (w 0xe8425a88bf13a2 0xf3c23e87550006 0x2cc3d18a1c8587 0x22fc4d78b8918ca)) (q (w 0x227a1d0c33d079e 0x25743f584b59aba 0x169c05882c10a96 0x22d449982d10936) (w 0x13ec4ba847d10b2 0x1e741b7894f0512 0x3214001800f013e 0x13744b9808f12c2))) (q (q (w 0x2e41a98b8a8a77 0x1bc2c286c510f6 0x2e246328ded0f4e 0x14ec45f89ed0742) (w 0x2594161809f190a 0x137405787550906 0x25d423e83cf001e 0xa242d1897309f6)) (q (w 0x2584001879d06de 0x34021a9c94f011e 0x2e2463288150b0a 0x14e42a588bf110a) (w 0x1744168885d10b2 0x13741e783530e52 0xa2427d8975001e 0xc3ce836f129e)))) (q (q (q (w 0x11744b9808f12c2 0x25cc04e897d129e 0x12d44ae435392de 0xb442d380b11246) (w 0x253c14488591266 0x25cc007879d06de 0x12d604789610006 0x1e9c2c28c010171)) (q (w 0x27b41d08c651712 0x25942a584b5117e 0x120c04f8c8501fa 0x11f427083cf0586) (w 0xa2422e8a8112ea 0x3c3ce836f129e 0x25cc04e897d0006 0x25bc3aa808f12c2))) (q (q (w 0x81400c40b986a6 0x2cc19e80f105ce 0x31945c4857700de 0x2a044ba84e1079e) (w 0x19ac322845d1bda 0x27b443e89391596 0x21643fb8193117e 0x1ca405782d112a6)) (q (w 0x168c1a980b90b92 0x1e741b7894f0512 0x2744be8003001e 0x23c4b0802912e6) (w 0x2a00cc96f0eaa 0x108c18386070782 0x2f1473a87350e5e 0x259418c82310566)))))))) (q (q (q (q (q (w 0xa240c9833d0686 0xc3ce836f129e 0xa434e808f12c2 0x2e64b9809d12fa) (w 0x35740e281bf1331 0x169c218853912ba 0x24cc04f8acb0efe 0x2c6c4ba84e10742)) (q (w 0x1d5419e834312ca 0x25f400c845d12de 0xdbc1448973013a 0x23c4b080030f3a) (w 0xb3448d42b3929e 0x37b403742c38006 0x22fc4f6888318ca 0x21ea037c933127e))) (q (q (w 0x227c1bd89231146 0xc0e28d5d048a 0x1d7415f8964859b 0xb344ae868d0b4e) (w 0x14e42a5806f1596 0x168c23e80af0586 0x1d5401485e5001e 0x25f400c845d12de)) (q (w 0xdbc1448973013a 0x23c4b080030f3a 0xa2453782b3129e 0xc3ce836f129e) (w 0x227a159c08f12c2 0x1fb41cd88191b5a 0x27c07e89330fd6 0x2e92161c4e1138a)))) (q (q (q (w 0x14e42a58d2300d2 0x7144ba83cf0586 0xcf405c895d1636 0x6ac39381bd12de) (w 0x11742e880af12a6 0x25cc04e897d0032 0xacc4a7808f12c2 0x71404f87ea8173)) (q (w 0x10c429c868d113e 0x2740378acb0efe 0x1d542f28003001e 0x11742e880b914de) (w 0xdbc4a782890b46 0xa404e897d0f3a 0x2bc00c81ab12de 0x25844b980030566))) (q (q (w 0xeec6e6400f811e 0x1e6a00cc643006a 0x141401f8b1b165e 0x2c05f8022806b) (w 0x190c282803f12da 0x25f4014800f0032 0xdbc1448973013a 0x23c4b080030f3a)) (q (w 0x30c1ee400f929e 0x141401f886914ca 0x32ec27d83d88033 0x1c34668820300da) (w 0xf1c20f84650e2e 0x191413c8ab7170a 0xa243e886991612 0xc3ce836f129e))))) (q (q (q (q (w 0x2744be808f12c2 0x3c4bf802912e6 0x29f42b68c2e8047 0x1c5c386827d13a6) (w 0x1a64011864308d6 0xdbc4a782890fa2 0x23c4b080030f3a 0xa44b9809d12fa)) (q (w 0x2a007c00f12fe 0x2b7c1ed4023803e 0x1b66a7800a8053 0xb840fc89d3021e) (w 0xa2400785011626 0x2584001879d06de 0xd0c4b2833d011e 0x140410f406f929e))) (q (q (w 0x25d45ab8d888173 0x2cfc0f888668187 0xbbc597897b1116 0x30c4d7897912de) (w 0x1bc4f68b710aee 0xdbc144850112fe 0x12544b080030f3a 0x43e047894f001e)) (q (w 0x39b40d6c6310359 0x15dc061810f12ca 0x125449989ed16e2 0xdbc144800f0a02) (w 0x23c4b080030f3a 0x1bc4b7897f0eaa 0xf82061c94f12f2 0x25d41e98965021e)))) (q (q (q (w 0x172c31883db1b02 0x3a7c298845d0c1a 0x14040618acb0efe 0x1e741b78289001e) (w 0x23c4b0894f0006 0x1bc4b7897f0eaa 0x37dc1ed40c392f2 0xace6c080c5021f)) (q (w 0xd841af89d313e1 0xdbc14485010587 0x23c4b080030f3a 0x512166c94f001e) (w 0x7f4314897d0c5a 0x25940d6897b08ba 0x23a43d386b9059a 0x24cc49c89ed112a))) (w 0x1bc4b7897f0eaa 0xacc1ec897512f2 0x3c04789610006 0x1ad929e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252047977758048279),(1,974901),(7,116556755902488),(8,8264713367052251471937),(10,76171181644902898663596097),(11,1022574139561886929758213259337),(12,8892375602350102184089),(14,125357748953229),(17,108312969625746),(20,604183958033697352957560398011),(22,972865490711093381),(26,1085491218744852633),(29,972888030967963793),(36,99139628415845147576156228),(39,140754468479133),(43,9224385451237089583261),(44,8117490718327281238149),(47,9408979022454189686972),(48,222654191878160),(54,972866590692548754),(55,69823350956056),(56,4665511342611730438066614663913529),(69,12618104419557713690643),(71,99514325671960),(78,69826572361793),(90,26295833830209098598187012),(92,123709353869465),(94,1013428675092357267),(97,5111731781231436395712418909757464),(109,309521886228100243637433376793),(114,16174489702),(125,3579442487414965968495127191605707652685234205),(126,38388006873162453619458116),(129,115459392512147),(131,75566055071195379098968221),(135,13423403158),(136,986391685037916307),(137,860289793879400594),(143,572022029566877753),(146,102816484261916),(160,792376530320781444725915140127),(161,1139543211977146581),(162,285878858304653025716777162207386537675005138720694296),(166,427414925790647360925518050267516010463250),(168,38388006922709196346040365),(169,2687555615682289229251340577479976733759438981),(171,10805756048),(176,1360031),(180,518611431217536692319091874144870126231576),(186,11806208975237772714001),(187,8376949638745267437001375971205190),(191,783712657094131845),(192,37783433260371048565080093),(193,207187025617633284),(194,106114550341789),(195,123706736386205),(196,106114550341785),(206,88520954880096),(211,38388006990269789034553409),(214,943386480674711613660052594712),(215,130869835760325128897200163),(217,584378427639960483573290868876),(219,128654404575399),(228,5192925808548235067940539735605422),(230,1918659562392644632580),(231,2535571103424877847793002120101892),(235,99517413499026),(243,96718234826099056733003793),(244,1765446791144415257),(245,1044961021390069893),(246,125906229436562),(249,3911115109377417469986),(251,127006143783075),(253,38387564200831634362466336),(256,1053966022695551133),(271,123709555196057),(276,10994993612947357794347),(278,9003002017000365564103),(280,102815948365981),(281,6641399885817031630873),(282,31074375832085221528062032067644719129),(284,851279843899179071),(289,972894631258988677),(303,71334187369105191335133341),(305,77380624540868922469310629),(308,33853944816854227898548268),(315,95668317429913),(316,1139543212245655716),(317,815221359126421569),(319,72846488485888830138253452),(320,7969898772229077925988),(322,9372044985963917033653),(324,1144037463540572278),(333,1022571721747150195846537592854),(334,4132291374184401190928),(336,1556503),(337,132503030833310),(343,8707732492637753811089),(344,72845197092188885391384712),(345,118211795812505),(349,229256698241116),(350,72544109330914749225156772),(353,1013428676233486489),(357,96722035251735690643750960),(358,860290341688320024),(359,127008694149273),(367,75566386968455922052153488),(374,4686036006804967432257),(380,94905288805022433112514586),(387,8301877101418111017107),(422,4648863265240255807504),(424,106115691405456),(426,1148524020469555354),(430,59153181415720738269706981528998322201),(434,140200551866512),(435,16376438965),(440,14429962372),(441,4543804502870635901827303691452563),(448,9298239946887090839617),(469,25390246441303525124358148),(470,76473561115142695038918681),(478,1148547112965415122),(485,1067478470241067140),(488,122060287959187),(489,161649846732513661747288821776611740388369792024092701),(490,140754602647663),(497,16175145062),(499,1148550411634393254),(503,68916889186254533269102746),(505,71333744593204226374762653),(506,2576168112700718207387143848312870),(508,20771398479258716757117045040199385092),(509,15369412772),(511,15504023750),(512,1876149),(518,119311441272928),(520,574473094970082794893888233608),(525,75869098223371226418159803),(533,314474552046588807581108772889),(534,118210050629779),(545,604179122219715905401853943978),(556,500914421643819637894367853433639535886352),(558,132504574173286),(559,127008694264009),(560,37783433377453643022049312),(561,869290396399083545),(578,14647120165776485146642),(584,1062977070777671843),(587,20771662180297450013076752981498937380),(594,7261417110544425563686476643352639),(595,120960776315076),(599,106115020128413),(601,124826276857169123925016614),(606,8449581680389965529241),(620,37782547794123217577615396),(623,116554742833239),(626,72540235113798766175117397),(655,126941712488478997090025498),(657,1153061707172241598),(665,626473226191728015565594779805),(670,208915598630941),(671,86321931665553),(681,37480611550193828399513628),(698,1139510220050407487),(704,1008876143438897217),(709,1013430327178879174),(724,954832948380311639),(757,14130777951703012884522),(764,626471412950613092903484350621),(765,73753072170139758412529829),(769,1153061708313092311),(772,1062977070777794724),(776,1148555359436914863),(779,126459139874987),(784,15369551974),(785,14056873878518925508643),(795,1053966022494265489),(796,1139516821280825369),(811,124826092376219787239112746),(822,1044945627422122150),(829,8597182655677521797270),(839,73753367385609378811625636),(841,4888526236156368524870305942093964),(855,1135039063399366828),(859,73752887684684622807498917),(868,33854018603831622046941233),(883,118757793144982),(885,7727912532637856356925799016153144),(887,16980074677),(908,139104596959389),(909,98960409042969),(910,626465668966360749449228591153),(918,15790962431127678763058),(936,8634107672321068671133),(943,118757994471569),(945,3501339510450322986512119648637613210408730640),(971,1153060608667254972),(975,1126004372998103068),(976,2576175541550211749145505692114976),(978,95118897062021),(981,1720444884026638398),(983,37783433377478385121165360),(1005,12080291869),(1006,272378244514514779922241994774),(1009,213857293451268),(1010,38386973832963681618952221),(1011,216056316706820),(1012,27202085455049552476389380),(1013,218255339962372),(1014,220454363217924),(1015,220459195646028),(1016,217706389553168),(1017,224852409729028),(1018,38388006967749042185756720),(1019,3449141),(1020,3514709),(1021,3547417),(1025,5111711971772808855195784943214732),(1026,707149264204210312),(1027,5645379306222948884533),(1028,96768768639112),(1029,215507366297616),(1030,124825391170226766032961571),(1031,220455168622608),(1032,14757800630218742456338),(1033,224853215133712),(1035,3252503),(1037,3350807),(1038,217897094025047192737782349832),(1039,3514649),(1040,1711436586065731685),(1041,3219739),(1045,3547421),(1046,15052948535398095282194),(1047,12080291865),(1048,1013428675092357270),(1049,124826092304153396034289690),(1050,128452869835063674763231274),(1051,986391133604241540),(1052,224853684928537),(1053,1482852),(1056,1148555359906676799),(1057,3219755),(1061,3416365),(1062,8117364617537714864273),(1063,3481901),(1064,3547437),(1065,1044945627421900945),(1066,71031402511887018530930834),(1067,15436791927),(1069,3416373),(1070,38388006873144859285667876),(1073,3547445),(1076,8892344072204908544136),(1077,3383611),(1078,33618507535663403731057564801993389159899365507117),(1080,15503704214),(1081,3547451),(1082,127008962134152),(1083,1139532766214004890),(1089,3547457),(1090,216061149134924),(1091,114859316620744659197927469),(1092,3252549),(1094,963886881912397913),(1095,17114816716),(1097,14227513369),(1098,3449161),(1099,3481929),(1101,12986944728738331762705),(1102,8670987623278172209315),(1103,217710416576588),(1104,32040076413534074370097180),(1106,224307486343244),(1107,2535581006038903792679724853280790),(1110,9371963908525837811875),(1111,15532708014095745040434),(1112,15938536383717355175986),(1113,1148550411903025342),(1115,3416405),(1116,3449173),(1117,12581233460404688822340),(1118,38388006913677255932002349),(1119,3383639),(1121,3449175),(1123,3514711),(1125,1071983720075542694),(1126,3481959),(1127,1144037465151692947),(1132,1126002722790940816),(1136,3514721),(1137,1148557009174143198),(1139,3416421),(1140,3449189),(1141,3121509),(1144,111527760786504077349011494),(1146,3449191),(1147,3481969),(1150,9445602264932655808665),(1151,1022572628662875835702933266454),(1152,8707894651364685938852),(1153,1541609220404164652870729489031172),(1154,1067482317055295675),(1155,14610298719827390717986),(1156,201763470950416),(1161,7674638256168252833925),(1162,140200350539946),(1163,2292179711696774761222180664901661),(1165,37783433399989785114329138),(1166,314474552636884617939814580269),(1167,108858161438793),(1168,1099008615502201037),(1169,218256615301124),(1170,8449599696438547857609),(1171,2576175540340474232256487670489150),(1172,140200283291802),(1173,1126029114828562642),(1174,8191345281055680061597),(1175,102815948365977),(1176,11879686302),(1178,194072191795292),(1179,124809335472341),(1184,56219736521971975823228960),(1185,68010194767487721274556556),(1187,38388006967725399866802221),(1195,38387564200851425974460461),(1196,779211806514233485),(1197,1783461189653897241),(1199,139652339499127),(1201,17047404663),(1205,1031432077344645253),(1206,127558718087304),(1208,17114013840),(1217,11806425149670295011373),(1218,77077913394053208400593041),(1219,106389051204313617468227613),(1220,106389641527145573267013661),(1221,139103926198429),(1222,132506654736520),(1223,12148056210),(1224,2535571103425283883337003353546777),(1225,9445818464106941522065),(1226,208915598770235),(1227,9445872513899808170197),(1228,3911115109376611991556),(1229,139103926231261),(1230,9408699769036628918428),(1231,1085497818029531354),(1232,139103926198485),(1233,3481957),(1234,1148547113099509926),(1235,146090828943001078585324863492),(1236,73753035317191153861034117),(1237,1053968771944571045),(1238,1711436586065551445),(1239,3383655),(1240,2941285),(1241,77380144799411771899379857),(1242,3416445),(1243,3121473),(1244,309521885637894506920878211097),(1245,1607820805260312608),(1246,562212435567427323208466226216521846374404),(1247,1085495064686436497),(1248,140202162372752),(1249,11363649243757330972717),(1250,208915733127260),(1251,106390084249006641569333277),(1252,127556839284902),(1253,3925393994790513550715408113581772389744844816),(1254,4686036006804967432240),(1255,127558852591779),(1256,15237560108916392214578),(1257,123706736386201),(1259,1098999269854716051),(1260,3121467),(1261,208923115102330),(1262,999917878962200774),(1265,49872802294623164569395273),(1266,3501383072409229263093712433185784909474709508),(1267,130857387729062),(1268,1126034062429560979),(1269,3137895),(1270,3383679),(1271,11585253403306211369010),(1274,9408970009756571443397),(1275,972895731307823254),(1276,37783433305411993916342304),(1277,2292152473388800928571324811812896),(1278,37782916774043986577195040),(1279,139103322169557),(1280,9408979022453853921461),(1281,1139544862318403772),(1282,9003024536647971258525),(1283,8560320693827207323812),(1284,1098997070630109253),(1285,1544770410074472480),(1286,73752592527772243260129432),(1287,3911115109377417396240),(1288,7464206541237527728241128952430622),(1289,106390084249003342833516576),(1290,1004422574141300882),(1291,9224471045471620341970),(1292,2576168112700238546999185020272672),(1293,2576168112700718175857000131002448),(1295,119310501748822),(1296,117108324352147),(1297,71335183677958597983772873),(1298,119310501748820),(1299,119310501748832),(1300,118209178165392),(1301,959377231817392264),(1302,1445687919737479204),(1303,2629933),(1304,73753109104164151305609426),(1305,139105067049173),(1307,1098999270056067285),(1308,70126110063690805182267524),(1309,3023205),(1310,12953460894),(1311,37783433354926297895436300),(1312,1044945077666177176),(1313,12819243169),(1314,12752019606),(1315,12953444502),(1316,995397782834741403),(1317,1153061709118554305),(1318,1335446),(1319,8560320698775009566884),(1320,14056905430107817787460),(1321,208915598639163),(1322,32644797613785568709779494),(1323,1711436586065633325),(1324,1711437685778587693),(1325,1040450275608436883),(1326,37783101318059661837344798),(1327,1148557009375518910),(1328,9445881522748867313884),(1329,16980025517),(1330,127558852313224),(1331,12751937622),(1332,17114062998),(1333,314473646385412922965360189502),(1334,1139543212245663908),(1336,132506520494216),(1337,104464209068176),(1338,14228553753),(1339,127555161317512),(1340,3137917),(1341,38388007008286936658591806),(1343,12986944727088527310875),(1345,9445872510601608790204),(1346,16980598988),(1347,77379554481080115515695264),(1348,77077913344507014825640081),(1349,779214005940240520),(1350,17114292374),(1351,16443154556),(1352,16978968620),(1353,76473819455157264803659989),(1354,1098999269854732501),(1355,1139529467410686109),(1356,279807698323486981245152862244),(1357,779214004799283336),(1358,56826376431345803499552908),(1359,9445881521098324631742),(1360,8449577170192731324580),(1361,1126003273486426285),(1362,138003475005653),(1363,279804977834492407918379769892),(1365,38385793115237226436132896),(1366,13134568225872584187940),(1367,8707908163813708046537),(1368,1126003273486295197),(1369,628950012964681517980135719100),(1370,111225344823623436009480237),(1371,1139543212245655748),(1372,2535603291981925496576195246571593),(1373,1103484724654088333),(1374,314465182133603517159004471328),(1375,11585127269531094761514),(1376,103367511432038939215175702),(1377,1144037465084444819),(1378,76776013998561125484429499),(1379,73752998423688710441861266),(1380,169882936098924),(1381,208915733127276),(1382,15638118599),(1383,1387141124581662756),(1385,633902378359572664730294550702),(1386,73752592536779443454714057),(1387,1544804498559189054),(1388,134705745551558),(1389,1062978720045375689),(1390,16174686366),(1393,95667780509840),(1394,1085486270942593169),(1395,1053968221517553861),(1396,1139548709803696325),(1397,76473819455154515420578005),(1399,139102919499972),(1400,122607426191521),(1401,111225344855152483302449200),(1402,1153027620230865041),(1403,1126006022332702874),(1404,309521886043776919737614073881),(1405,57430913249733199866814610),(1406,11400650846886532259876),(1407,16978968604),(1408,37783433354935644885286960),(1409,127006143783065),(1410,14429765785),(1411,77380587633871627315060941),(1413,119859250946199),(1414,128655344099495),(1415,9261256435132012273865),(1416,8892253984817319018653),(1417,1556643),(1418,9445818463005819084976),(1419,6494001601654664929431),(1420,9003074084491283415204),(1421,14429962393),(1422,1130533264211648676),(1423,9445872493554614640766),(1424,107598567396306945705582628),(1425,16980598910),(1426,13134568225872584286281),(1427,14429765779),(1428,106389641527147773028802592),(1429,9003042556543501631629),(1430,15369470133),(1431,1892542),(1432,1053944579265757355),(1433,185270796533776),(1434,33852911664062715025145872),(1436,108203546837467422882717769),(1437,106389641527147772021833753),(1438,2361403943108284235792),(1439,13208332683068834390054),(1440,14362632344),(1441,37783433377477285340905520),(1442,1139543212245655733),(1443,3800475185030400983044),(1444,140204578652364),(1445,1098981125563646109),(1446,1044962120096227464),(1447,11621998270469320097842),(1448,9482671416009020670138),(1449,8707908163812029923461),(1450,1013427027637207197),(1451,14160674900),(1452,1067479570826682530),(1453,134152969429165),(1454,1711437685778554909),(1455,1711436584387567645),(1456,73752740128746430969446552),(1457,9445881512302231519422),(1458,1228902),(1459,11843246596168339816480),(1460,1126034062765080739),(1461,103368729025234195102449734),(1462,12953239696),(1463,138004683088025),(1464,14093884498194169839678),(1466,103367511445551387431854150),(1467,1044940128722804872),(1468,1044945626281066641),(1469,132504641388689),(1470,95118830092434),(1471,10201243701),(1472,1031445275377049801),(1473,12550717584),(1475,131403183644834),(1476,103367511405016791560798230),(1477,15385147558010628513860),(1478,7674638256168789745804),(1479,972895727750684808),(1480,17114325136),(1481,9445881515600564961454),(1482,12953575568),(1483,1013427027637207068),(1484,9445602263832204599433),(1485,14094388902452215595070),(1486,14094388937636923261046),(1487,131407546106060),(1488,139101174472732),(1489,1556655),(1490,12751937680),(1491,94905178327221624293965869),(1492,8523395679932775022793),(1493,77380144857965713075601581),(1494,77380661380310575825158317),(1495,77380661380308376802107568),(1496,9445818464105129156753),(1497,13577880060690558484528),(1498,1153061708111863998),(1499,1062977070777794733),(1500,1139534964834582715),(1501,38387305910397901178519568),(1502,8302034752697192112285),(1503,8892375604548789969060),(1504,1148550411903049915),(1505,1058450378654703789),(1506,1058450378587480221),(1507,118760745992345),(1508,999917878962077849),(1509,106113677861014),(1510,9408965508355698909374),(1511,1153061708447334590),(1512,14429962399),(1513,972895731106496607),(1514,9224227824150619988131),(1515,77380661380305079072645321),(1516,14429962387),(1517,1031417784297619619),(1519,14056968457410037825562),(1520,87971199107217),(1521,140203706269883),(1522,1085496718316462281),(1523,77380661308244735987212448),(1524,792724804889419921),(1525,1148550409084076192),(1526,59544208851537449188081700),(1527,14295728309),(1528,146090526637718666236546646020),(1530,139104127500461),(1531,1153060609203740829),(1532,1153061707440677054),(1533,32038231518424479794610180),(1534,38388006895667805828874269),(1537,5152358512554269436051270160318637),(1538,519972560624373214339712840870015934119952),(1539,16980549732),(1540,1080978822957408400),(1541,886400735498758529246915076143),(1542,1126034061355425955),(1543,12953493677),(1544,14093884496544566927422),(1545,38387305919409498815537198),(1546,38387564200831634362531888),(1547,1085478022793167006),(1548,14093884491596093177915),(1549,14093884482798926413883),(1550,628941247772423541159723958344),(1551,34156213151735780800331821),(1552,1080995318115123374),(1553,14093884482798926438459),(1554,139104127590618),(1555,266418230799656022218296645398831957783625747553976324),(1556,185269991129092),(1557,1783495275789672464),(1558,408356786708674301568382375699105685045252),(1560,8449622213886928822429),(1561,141304359002208),(1562,1139539913710731452),(1563,132504641372318),(1564,106113140965521),(1565,8560226109437932511365),(1566,15385606933969787199524),(1567,14093884494344469569567),(1568,13134590746069945851940),(1569,14093884496544566927454),(1570,14093884491596093202491),(1571,103366241132677),(1572,1139536614504374429),(1573,14093884494345543311407),(1575,9335178527112722612397),(1576,11806208973589243486233),(1577,77380144799411771899715744),(1578,77380144799411771899748512),(1579,9445872513900143747292),(1580,11806353092076257083417),(1581,1139515171880018074),(1582,17114341542),(1583,218263997005828),(1584,10994759392781251469346),(1585,9003074083389556687011),(1586,12618036868861838139465),(1587,107598235323386771469148165),(1588,68613477031630573636182156),(1589,1148552060566462679),(1590,17114341526),(1591,6369374850604339645513806182055954),(1592,130857454854307),(1593,3726688208735562776580),(1594,1153061708514549982),(1595,59489889687644719326815724927050891286),(1596,9335178535358053064861),(1597,126035018231859363464044579),(1598,1783483732595449925),(1599,70730610069672442763862229),(1600,596758434008528268658766020760),(1601,255046177048825342514161827862),(1602,562999987106652228),(1603,1042378157802076468892043608100),(1604,2535603290470878943056946906439753),(1605,9003042549397011931293),(1606,37783433377478385121165392),(1607,14093884496544365551703),(1608,124826276857169123924820030),(1609,14648101938948299063321),(1610,132506654589064),(1611,9408852906269715636422),(1612,8560320693277451428004),(1613,117108324376723),(1614,128657961754837),(1615,3911101602428839280644),(1616,127006546272400),(1617,138003206545613),(1618,77380661308244186231382176),(1619,77380144799408472895103136),(1621,37782658519622006639837229),(1622,1139531666501050578),(1623,309519166034501308108228821040),(1624,9224227824150619857043),(1625,2292179711696774707174586888618009),(1626,619035913221158133936417915026),(1627,626473226191728028211454902437),(1628,9445872508951536042110),(1631,139103590424757),(1632,11400637341584805478450),(1633,36875853429412245696585764),(1634,106115691126921),(1635,2576145825246207174060566898851862),(1636,38387453524891685003911241),(1637,9408920472909785120959),(1638,348491517940598320471259966793280332890144),(1639,762601591643013571051023212560),(1641,107900983327660189825146950),(1642,4648863265240054480912),(1643,12148121757),(1644,812122821726079750339444654148),(1645,139102919524565),(1646,1126034063033688274),(1647,10469679129),(1648,9408695264887715373203),(1649,16175145060),(1650,9003002018649968648388),(1651,14497276057),(1652,8560329705974532858022),(1653,22971287808256118655918084),(1654,940872212109508208661860032542),(1655,106389641527148872540430368),(1657,972894631594885301),(1658,314473646385417427663358246950),(1659,29319956398876568391630864),(1660,76774759507359825879580825),(1661,139100771754148),(1662,13134590746619634556964),(1663,626471413245729475084603056285),(1666,2576168110281206172012577217052697),(1667,8458074326608532089288709265195033),(1668,37783433377473435439538224),(1669,1126026915805307090),(1670,9482702919763586662558),(1671,106390084249006641569308697),(1672,56826376503412194704334981),(1673,14295916725),(1674,127006344888452),(1675,1950089428534181924),(1676,2576175540340474259265989263163417),(1677,479135186863251997572923077495887130501136),(1679,208915598811243),(1680,940872212958121492495670321182),(1682,990910679573217461),(1683,65289410742128095838478472),(1684,9445881518349008691390),(1686,16019964363487499526471684),(1689,14496768086),(1690,1359895),(1691,32040113316027771239383056),(1694,14611532742964030554209),(1695,314474552895314696800511041572),(1698,216059739389977),(1699,106390084249006641368277017),(1700,1148548761561784510),(1701,115457101809206638856880159),(1702,11363649243757330972707),(1703,118757994471557),(1704,63306531961291891777710703991194779652),(1705,14130642845363660587033),(1706,900816142943199364),(1707,4686036006804967432228),(1708,1711437685778686053),(1709,11806353092075854364697),(1710,208915598762029),(1711,131235548471549493689240911876),(1712,127554355789863),(1713,14056991008397483425854),(1714,107900798860221651819823152),(1715,9408965510005838848215),(1716,9445602263833278390425),(1717,127006546469017),(1718,1085496718383702182),(1719,17114063001),(1720,9335115478367811158212),(1721,7707625171273420283596062823956484),(1723,108203214755541699262816303),(1724,124826092412245835076223026),(1725,1085494518286065800),(1726,118757927362696),(1727,972865491113812104),(1729,959377231817367688),(1730,104464746012825),(1731,6653284013773808845578436851466244),(1733,96768030212135),(1734,846786653651262990050518360095),(1735,208915598762085),(1736,959366238043406493),(1737,14228324405),(1740,139104396091610),(1743,126035128867282859900444708),(1744,118757524660360),(1745,15369281682),(1746,11806208975238309609497),(1747,37783433305411993647718429),(1748,127554490237073),(1749,1026937276964839561),(1751,14499595734637613301764),(1752,117658147291287),(1753,1139514621721305151),(1755,1044945626281050265),(1756,106114550227088),(1757,108203214796077944535818278),(1758,14056991003448674394150),(1759,1724948484660699181),(1760,37783433305411993647423513),(1761,1144045712898310318),(1762,99517413490845),(1764,16376045701),(1765,1139544861915799762),(1766,72846340934452039239540872),(1767,9445872506202085826686),(1768,7121298999746992914589),(1769,7121298999197237100701),(1770,117110941851805),(1772,4807505549160268381303404256886916),(1774,9371954912322101624885),(1776,134152969429149),(1778,842262201297494148),(1779,1044961019443609733),(1780,125907571703941),(1781,17114062995),(1782,14093884496543895527471),(1784,12953542822),(1787,1892502),(1788,1031438677367636101),(1789,13245271212161739063344),(1790,1098999269653250195),(1791,1099003118413848772),(1792,1044961021926809733),(1793,1044931882184147077),(1794,127554959843461),(1795,1126034063302156498),(1796,127555161342085),(1797,4612235519711247114276),(1798,1067482317055287450),(1799,304564685535939171768556896278),(1800,16376045605),(1801,2089135),(1802,9408803350727875559575),(1803,37782916796574630708518941),(1804,37783101313559911037378585),(1805,73752887684684622807498884),(1806,37782916823603376439337033),(1807,14227513373),(1808,7859236303493229772933),(1809,1053963823135424669),(1810,14228553757),(1811,16376045714),(1814,262473817026202119246169915396),(1815,2924887),(1817,38388006895683750492110877),(1818,14093884498194169970782),(1820,107598235323386772274618404),(1821,1040457419816485010),(1822,14611532742964030513249),(1823,8117409660680814092428),(1826,122060220711059),(1827,132502292562056),(1828,14056991003448674074683),(1829,4685981958111478079561),(1830,16019964413030944053862416),(1831,1044931881580241029),(1832,1044941227429077125),(1833,13134590743870720876589),(1834,9445872506201146138781),(1835,1532079),(1837,118210453422224),(1838,76775128338643663489106083),(1839,42041155990417583628211065558913417260),(1841,9003074083391570256068),(1842,626473226745202411863929249981),(1843,940872817863802708718784856080),(1844,1044931882184392850),(1845,10469416985),(1846,1556582),(1847,3173047162755119988752),(1848,77380587633871627650687164),(1849,11843381705806361141307),(1850,986392784616775837),(1851,2535603289261842402443279603408941),(1852,8707709976289488380037),(1853,9408924974309583626430),(1854,77380144848943669273034927),(1855,9445818464106941358256),(1860,141295700803680),(1862,9445872513900344877244),(1863,9002979499001893167261),(1865,16980025388),(1866,14228553884),(1867,14093884498192760496190),(1868,9335178527112722604205),(1869,68010268680586249578479773),(1870,604187283465253110511008628908),(1871,138554573095021),(1872,13134824933800324931682),(1875,14056905430107817402404),(1880,8855504637148823593123),(1882,1950091078002974756),(1885,11141324947),(1888,16980082869),(1889,7121298999746992775321),(1890,1711436586065731629),(1892,1711436585461579853),(1895,11806425167262682382353),(1896,12544763301824874299460),(1898,16980025501),(1899,76473782561670216291934381),(1901,134152566620306),(1902,127008828203154),(1904,11806488200064876871712),(1905,66497856896817626956333100),(1907,121504357056540),(1908,57733144700127760042049676),(1910,240188780625111997797395529753),(1911,9445872510600534786221),(1913,96718234970215894076465177),(1915,127557375934609),(1916,628950013739467289273566757052),(1918,1153060607123480733),(1919,633902377437140877206304964765),(1920,1711436585864405093),(1921,8486502191785355919560),(1922,1148550412170936464),(1923,9445881521099398373520),(1925,9335178527112789926098),(1926,9408979025752724644060),(1927,73753109104163051458412701),(1928,1148552060566388923),(1929,990910679573143685),(1930,9408852904619306303572),(1932,309517654655852325396332036132),(1933,8523409194030192017609),(1935,9445872513899673854140),(1936,7969952819273970983058),(1937,9408979020804788035797),(1939,208922041360443),(1940,1126034062429577429),(1941,9445746392767196111008),(1948,11208376452),(1949,12080873557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1453877 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c41e982c312c9 0x6b45658e9f08ba 0x1bc4b7897f0186 0x1404159897512f2) (w 0xc3ce836f0512 0x253c007808f12c2 0x3a7c0b48aca8187 0x2f403641ad92fa)) (q (w 0x2e4144406d93a6 0x2584001879d06de 0x2f64a7800f011e 0x19c01c8b7701e1) (w 0xd841af8add13a6 0x7e416e883086a7 0x75464d800a8737 0xa2c1cd8e090426))) (q (q (w 0xbcc07a811d06fe 0x19141a98965057e 0x27b44418c1112fa 0x1404499893f10d6) (w 0x1e741b78289001e 0x1d5404789610006 0x11ec5a7411d929e 0x48c2548b4705e6)) (q (w 0x259415f809b0156 0x14f42188531059a 0x2f408e8acb0efe 0x1d0c037897f0eaa) (w 0xacc1ec83ff12f6 0x1e741b782890a02 0x3c04789610006 0x200a055c0c3129e)))) (q (q (q (w 0x39740ea81d1003a 0xcc01c800b1706 0x87c07980bf05ba 0x129c49b81930dce) (w 0xc14485670a02 0x2ac4a980bd92c2 0x3c3ce836f129e 0xbb44bd40ab811e)) (q (w 0xd601a8b2f12fa 0x1e741b78289067a 0x253c04789610006 0xdbc01a82888187) (w 0x23c4b080030f3a 0xb3c0384035929e 0xa24007850101de 0x2584001879d06de))) (q (q (w 0x2ac01f897f011e 0x168c0d64071929e 0x1e741b7894f0512 0x25fc04789610006) (w 0x14041a98034823b 0x1e741b78289001e 0x253c04789610006 0x35ec1ee40358c92)) (q (w 0x474434803519f2 0x3c28089790186 0xc3ce836f0512 0xfc4bf808f12c2) (w 0x2cbc1ee4035929e 0x140425e833d1636 0x1e741b78289001e 0x253c04789610006))))) (q (q (q (q (w 0x25743358bb68187 0x30c0b489471596 0xedc3238dcd12fa 0x168c01f8071006a) (w 0x1e741b7894f0512 0x23c4b0800f0006 0x129a01ac0ab12fe 0x1f4462b40718786)) (q (w 0x30e28081428157 0xa2428082c30171 0x2584001879d06de 0x2e64a7800f011e) (w 0x177c1b682870c55 0x2cba08ec00b1a2a 0x3cc31589d3050e 0x30408e8033126e))) (q (q (w 0x29ac4bd81fd05ca 0x275c05c89650ec2 0x25d44b785650e7e 0xa2428082b307b2) (w 0x2584001879d06de 0x25e44a7800f011e 0xa22091c03500de 0x5a64b080030186)) (q (w 0xdbc0b4812312f9 0x3c4a7808f0f3a 0x2b5c2624123806a 0x16fc0598c9f0aee) (w 0x1124522804502d3 0x1a0c33882fb12a6 0x91c43685f90df2 0x274c15e82950492)))) (q (q (q (w 0x1db4497823712ba 0x212435f821d034a 0x1bc648890d11ca 0x18cc0fa85db0376) (w 0xf641ff897b079e 0x25f44b782b312ea 0x1c400581d504f2 0x1594280873f13ae)) (q (w 0x253c1448123001e 0x2584001879d06de 0x31120c9c035011e 0x64c4b282bf0bd6) (w 0x6ec4be821d00de 0x7d40ea85db04f2 0x1c41ff800b12f6 0x275c15983d90246))) (q (q (w 0xd42b285010e7e 0xc3ce836f0512 0x253c007808f12c2 0x48e0c58d7e80df) (w 0x25744ab82cf12f5 0x2c0fa81231516 0x140439f89d71e26 0x1e741b782890aca)) (q (w 0x3c04789610006 0x29da0c9c94f007e 0x25b20d6c64915ba 0x25f40c989790c8e) (w 0xfc0058123035a 0x1cfc4eb806f1e26 0xa2401a85650a02 0x2584001879d06de)))))) (q (q (q (q (q (w 0xd64a7800f011e 0x512037c76d1d31 0x2c0c4ba89650686 0x27b444a88e90566) (w 0x2b2c4bd89331272 0x3c4bf8e9f05da 0x25bc31a86e5129e 0xd44bc81c712ba)) (q (w 0x108a091c08f12c2 0x1cfc3558697146e 0x6b63b68ed6828b 0x844033827d1195) (w 0x47401987a5126e 0x25ec0fe82e50182 0xacc4ba83d914d6 0x25943b0896f0f3a))) (q (q (w 0x5140d689650686 0x48c39f856513ae 0x14044bc81c712ba 0x1e741b78289001e) (w 0x253c04789610006 0x2a08ec035037a 0x1c63a1807113ae 0x6f43ce836f1159)) (q (w 0x1c42ed8123806a 0x1e741b782890a02 0x3c08e894f0006 0x87e05c808f12c2) (w 0x1804250865d1a15 0x31144bd863b0c0a 0x108c49985d913da 0x14c42ab8563138a)))) (q (q (q (w 0x25fc05c8965043e 0x1e741b7894f0512 0x6f404789610006 0x3c08e8743006a) (w 0x1c419e8b128173 0xa2428080b90aca 0x2584001879d06de 0x4744a7800f011e)) (q (w 0x19c40b48a44843f 0x1bcc17d8449089a 0x2394486886d0df2 0x1afc31983cf1922) (w 0xffc11b897b13a6 0x7d44ba83d90376 0x6944b780030566 0x1404038876d0bb6))) (q (q (w 0x87c2b2806f12ba 0x1bc4ae81c5052a 0x2e42b28035037a 0xc3ce836f0512) (w 0x253c007808f12c2 0x1c42ed8123023a 0x140408e80b90aca 0x1e741b78289001e)) (q (w 0x253c04789610006 0x4763238c988173 0xbb44bd864114c9 0x25fc01f811d12f2) (w 0xdbc144800f0a02 0x23c4b080030f3a 0x2e401a81bd129e 0x4740c989788247))))) (q (q (q (q (w 0x3c28080b90246 0xc3ce836f0512 0x6f44a7808f12c2 0x395c03640b9806a) (w 0x253c1448501125e 0x3c001879d06de 0xd44bc81c712ba 0xf4a036c08f12c2)) (q (w 0x11744ba89530c62 0x3c28082b3017a 0xc3ce836f0512 0x25f44a7808f12c2) (w 0x25e44b7897f0172 0x1b603689650686 0x171a05ec5d90d1d 0x1c243858add0316))) (q (q (w 0x176c30081f50426 0x191405e8c9d00e2 0x3c280806d0e86 0xc3ce836f0512) (w 0x6f44a7808f12c2 0x1b605c897d006a 0x253c14486490031 0x6f4001879d06de)) (q (w 0x258405c897d006a 0x25f4061806d011e 0xc144800f0172 0xdbc0478961129e) (w 0x1a1c69f400f8f3a 0x324c4918cc08033 0x120425d40358006 0x15f468c406d8a26)))) (q (q (q (w 0x23e2be8da680e3 0x23a05cc4871409 0x344c679408f8eaa 0x4766898a048187) (w 0x2282091c31517dd 0xc03841698cfe 0x3a9c78c407185d6 0x64e33c86351596)) (q (w 0x87e14c84551a11 0x1ea436185851a59 0x2b2c49989ed0f4e 0x1d540018679043e) (w 0x227c04b87ea846f 0x9e644d829c848f 0x24fc3f888631925 0x34b2144ca590526))) (q (q (w 0x39ba159c347068a 0x11a422342c3812e 0xb3e27488fe859b 0x121c2c5892b18fd) (w 0x146c04b814c85f7 0x2dc45658a530292 0x21ac4f689b505e6 0xc3aa887910f6)) (q (w 0x184a0a6c2bf0686 0xebc1f643538ba2 0x16bc46f8895014a 0x283c444802708a6) (w 0x357413c439b913e 0x220c4da88e11ab6 0x9e64a689451296 0x323a0a6c0a10299))))))) (q (q (q (q (q (q (w 0x392c1cd86c504f2 0x27e429a8545079e 0x9e63aa817d0afa 0x49217dc41b05f5) (w 0x1d541cf81510302 0x26bc25281768303 0x2d6c4ae8a591266 0xf3c0c089730e8e)) (q (w 0x172c3a5800f09d2 0xcf4597897b0c62 0x54405181248737 0x13cc6794125801e) (w 0x4941d0c97316ae 0x2cbc4bd839b12ea 0xebe4bf896f067a 0xc5431f8ad905ad))) (q (q (w 0x540c0895312f6 0x25fc007811f0856 0x7041ce81f2802b 0x2cfc55686c50bce) (w 0x6062e586311bda 0xb6431685c91d41 0x25ec0fe86290c56 0x1e9c2c186b90302)) (q (w 0x26bc4f688e916e2 0x1a1c52c89331272 0x25cc3a38b5b12ba 0x25d44b183d9002a) (w 0x25fc3aa896f0f3a 0x28a44c78da8802b 0x37dc0fe863f0192 0x54408f82348303)))) (q (q (q (w 0x25f40c0897b0e96 0x7ce72b800f013a 0xebc00a84b10742 0x256a11ac97f12de) (w 0x220c43183831926 0x29640e3893f0512 0xe861a2834705d6 0x7741d7ce3f0015)) (q (w 0x39d42118b1100b6 0xc642b38bc50462 0x69c4be80a112a6 0xcf405489730006) (w 0xf4e00783a112ba 0x108c117805b1285 0x159c5e28e750602 0x36c405089530632))) (q (q (w 0x25741e9897b10e2 0x25cc067833d0742 0x62180c00f0152 0x1a1444f43d3838e) (w 0x216c4738c93155a 0x341443d85830d8a 0xbac3aa8da5157a 0x4e40ee8de487c3)) (q (w 0x8c418c805b1622 0x2f1473a84228837 0x379409c44538632 0x19c23880511226) (w 0x106c229836106be 0x4e61188319055a 0xd7c0de8b1108a5 0x4e40b3818707c2))))) (q (q (q (q (w 0x25f41e9895d0632 0xc2e58631034e 0xc0405089530ace 0x3c4ba80a912e6) (w 0xa244f68d4a834f 0x71c48e8933051a 0xf86175800314b2 0x4e431486d5030d)) (q (w 0x8da09cc1fd0c7e 0x8de0c981cb0386 0xf844ae813912fa 0x254c2b381a712f6) (w 0x2a44b983010142 0x25fc4b7897507b2 0x3c11a896105d6 0x69e054800e8273))) (q (q (w 0x254c1188f2108a5 0x13cc26b80c90142 0xf6c0d3897316ae 0xcf409c84b10c16) (w 0x8d44b083a112ba 0xc06007897f12f2 0x90a1f0c0a1001d 0x2c441c0897309e6)) (q (w 0xf844a9831908a6 0x7dc064800b03ba 0x2574180897b10e2 0x25fc007833d0742) (w 0x4e411a89610006 0x5ac6d241f792f2 0x24fc14682891106 0xbac52c81c7123a)))) (q (q (q (w 0x2a8c0c3813c8513 0xc6405c872f1576 0x13cc2b3828912ba 0x2844a981a712e6) (w 0x8d44b0813903ee 0x2e64bc897f001e 0x324153898f0425 0x37dc0fe863f0302)) (q (w 0x1d2c4b1813992f6 0x1e74175811f12c2 0x7de04e897d001e 0x161404c80a713c9) (w 0x31ec5b887a714b2 0x21ec43589ed136a 0x29e23e875510f2 0xa74363826707e9))) (q (q (w 0x1d543188151079e 0x1d409a4235813a 0x26346d88e090082 0x25ec6fb81fd0c7e) (w 0x59c0bd828b046a 0x29c628837d06f6 0x258c23e80fd0a62 0xd0c067879d12ea)) (q (w 0x254c642809d12fa 0x3c277839f0146 0x29e0fb897f12de 0x296407eccd712b9) (w 0x35da11ac87b136a 0x54414e8ded13d6 0x2743aa85cb0c62 0x26347048d5482a3)))))) (q (q (q (q (q (w 0x25ec0fe863f0302 0xdec0bd828b02a2 0x33c11a8c5106fa 0x254c04e897d0686) (w 0x25fc4b7800f0146 0x4e20a8c0a703ee 0x25f405381510e96 0x29e007882f013a)) (q (w 0x1d1c09cc1db05b1 0x10942e686c882a3 0xf242f78aad0b06 0x1e9c1bf82358732) (w 0x12b40de81e116e2 0xb644f6888311d2 0x24cc49f89391a26 0x1a1c52c84610ace))) (q (q (w 0x25d40a8895d0672 0xd0c3aa896f06de 0x25845f7874712fe 0x29c4b9800f05d6) (w 0x99e4bc80b912ca 0x1d8a153c7470509 0xddc5b882490b06 0x99c0b8816b02f6)) (q (w 0x24cc4f6886b12ea 0x263c044893f10a2 0x1ca40f083c9084a 0xe6416c81bd0bde) (w 0x159c3a38d13095a 0x24e44748bef0672 0x5444ae868714b2 0xbac4b0879d054e)))) (q (q (q (w 0x25941a180a712e6 0x25e41b7800f0172 0x2584153896312fe 0x3c3ce836f05d6) (w 0x2e44b280a712e6 0x8d43d3426792f2 0x12b40de81e116e2 0x344c16c89ed11d2)) (q (w 0x24742b389331272 0xce43438a59128e 0x1d1c0a88bef12ba 0xd0c3aa896f06de) (w 0x2594053897312fe 0x25d413389790172 0x1e9a11ac79d12c6 0xa7413582650bd6))) (q (q (w 0xdec0bd823704cb 0xafc1448ee118a2 0x258c11a8961029a 0x25bc007879d12ea) (w 0x25941a189790eaa 0x8d6133897f0172 0x72e0e581c31a59 0x5ec13281930522)) (q (w 0xa247708c5106f6 0x1d54001814d057e 0xa9c11a41938686 0x29c4b9879d06de) (w 0x2594133819312c2 0x25bc4bf89790172 0x90c1d740a7801e 0x114c118857100b6))))) (q (q (q (q (w 0x25cc1d0895d0173 0xe6c2c0895312c2 0x25d44b1850d011e 0x25fc4bc80cf0f3a) (w 0x25bc053897709e2 0xb6211ac33d001e 0x90e0f082378e8e 0x7dc1b8896112e6)) (q (w 0x25ca133c00f05d6 0x25ec0f08125046e 0x3882092cb2f06e2 0x4140d1807b03ba) (w 0x10b409d813d0016 0xc64229805b0ae2 0x257405089530462 0x25840018ddd0742))) (q (q (w 0xdbc19e8235024a 0x25e44bf80cf0f3a 0x496007896f014e 0x25d400a807112c1) (w 0x25dc4bc897f001e 0x301200ac125014e 0x112c0c0897b0e96 0x24cc70b897d13da)) (q (w 0x2d746d3868708c2 0xc4c034895312ba 0xd845f78067062a 0x99c72b896112e6) (w 0x5f43aa82eb03ee 0x258211ac00f09e2 0x7ce00780a903e6 0x341c6c789911595)))) (q (q (q (w 0x346443d857b136a 0x258400182891b4a 0x254c0f989730246 0x49400a823517fa) (w 0x25fc4bc875512de 0x3c053897702fa 0x25840618972802b 0x258c2868071124e)) (q (w 0x13c4067879d12ea 0x3c4b780a712ee 0x25fc00a89650686 0x3c0fb89b88187) (w 0xa9c4b041258eaa 0x1e741b782eb03e7 0x64c0f94235801e 0x30c0928973046a))) (q (q (w 0xdbc00a89650686 0x25e44b7800f0f3a 0x56053897712fe 0x1d0c672802905f5) (w 0x24aa014c4f3090e 0xa464e80a78eea 0x19dc4524029890e 0xc1c4ac40c38d16)) (q (w 0x64e1188319027a 0x27146ae84311141 0x10044b041f39596 0x8d600a800f05d6) (w 0x9ae0078401105d 0x54153c74306cd 0x120449c81f285f7 0x174c16880350fee)))))))) (q (q (q (q (q (q (q (w 0xd64918755037e 0x940138c2b0566 0xd405a43018142 0xe0c07182931856) (w 0xd61a288830ff6 0x24fc4e2806d03e5 0x29401a41f39192 0xaca01ac0a109d2)) (q (w 0x256c64981c5037e 0x7cc431803502f6 0x13a41a280a10602 0xbfc09d4035879e) (w 0x1aa402d825f00ae 0x254c2b3831908a6 0xd44ae81df0142 0xbec4b0827912ee))) (q (q (w 0x17944bf826b12e6 0x25941a28347067a 0x13a43ce89630686 0x25ec4b7800f12ea) (w 0x8d400a83d907fe 0x716051800e806b 0x20bc3a281e31695 0x259400781c512a6)) (q (w 0x14d406142358686 0x324a12fcacb138a 0x97c49f88631abe 0x940138c2b1026) (w 0xb0a012c345068e 0x1fec6ad80e30526 0x91a013c17d1106 0x33b4052881d0002)))) (q (q (q (w 0x97c21885351036 0x24fc56589c51aba 0xd141a38025004e 0x114a000c4f102fa) (w 0x254c000895d1916 0x25dc15389610142 0x25cc5ab87430052 0xd42588267046a)) (q (w 0x3c19e834312ca 0x600a897f12de 0x5413582a712e5 0x1fc47268c92804b) (w 0xdec0b5817b051a 0x7cc44188631b4a 0x9e03882eb0142 0x27142c186c504d1))) (q (q (w 0x2dc43d38c111596 0x21e443d89ed136a 0x37b414e40358eaa 0x302c14e41f39822) (w 0x228469086510c9e 0x2b2c4e2843100da 0x25244da88c7119a 0x5ec0f989451296)) (q (w 0xd46d2837b02d6 0xbac03880270142 0x1d54135802512c2 0x258c00085e512fe) (w 0xf3c00784e90f3a 0x541ec83ff12f6 0x2582013c97512de 0x1b6012803587c2))))) (q (q (q (q (w 0x14c44968ae716c1 0x21ec2bb89b5138a 0xa44bb8c591a32 0x2d5c00180cf014e) (w 0xbac03689530e86 0x25840d38973001e 0x401384b1004a 0x2812014c01512fe)) (q (w 0x53462c897709e6 0x7ce3a1800f05d6 0x254c0f9802912c9 0x69c4b98b5700da) (w 0x5401384b10002 0x64bf802512c2 0x235c061858714f5 0x5ec146880f1026))) (q (q (w 0x26e41be837b02d6 0x6dc17440158eaa 0x1e641818db1120a 0x1db42b9831d18b6) (w 0x9e6a98c22804b 0xa659c86bf1bf5 0x25f413d8bef12e5 0x1d0418b806d9406)) (q (w 0x2741d640c38002 0x43a0800f12e6 0x239c70885e883e7 0xdfc07d887b0e52) (w 0x254c14a867d02e2 0x3c196832f12ba 0x43a0879d12c6 0xd0c4b789790c6a)))) (q (q (q (w 0x25944be8bef01f7 0xdb211ac1f30186 0xb840b08add1cfa 0xf2434f846504c6) (w 0x344c16c84ad03c2 0x8d43e885650e82 0x1e741b780c303e6 0x2dc68d40c38002)) (q (w 0xf3c66484c30d8a 0x2de2be84e90c62 0x18fc0fe89370c4d 0xdfc14680b712f6) (w 0x220c46388e102ea 0x25344a5897d0a62 0x1d8461180fb1432 0xcbc4b2895d12a6))) (q (q (w 0x2fbc11c8317065a 0x440be857d12e6 0x33c06189770a1a 0x1e744b180010ef2) (w 0x3c4ba84e907b2 0x39aa05bc97912de 0x400780c3863a 0x218c667895281f7)) (q (w 0xa447d871d0532 0x36c4438897b1672 0xcf41a38345060a 0x19ac00782eb019e) (w 0x18d43b685650f32 0x1cfc07d8a0312fa 0x2dc4b081a712e6 0x25bc4bc800112ea)))))) (q (q (q (q (q (w 0x7f461e862a8053 0x255c4c1897b10f6 0x7ce00782eb038e 0x108c43b810d1cd5) (w 0x51434b86ab0b66 0x2b1401481f312ba 0x1e5400783d90f3a 0x1db42b287990cd6)) (q (w 0x3ec501897d0c6a 0x25840d389730e7e 0x25bc4bc8001016e 0x71c51689828053) (w 0x254c198895d021b 0x3c17580010142 0x1a2464f41458686 0x18c45568cc318ce))) (q (q (w 0x2b3c42f89a30b96 0x61c1f741f3838e 0x189c36a8739095a 0x25ec31f81fd0c52) (w 0x89411180f503e6 0x216443582f105e6 0x257419981c7159e 0xafc17583d906de)) (q (w 0x25844b280a912e6 0x7ce4b7897512f2 0x7cc11ac3311cd5 0x1d841a1814512fa) (w 0x2a44b985650e7e 0x2dc4b0802912ca 0x516000800f12f2 0x17c2086c3430219)))) (q (q (q (w 0x1ba42c188a5073a 0x268c3d387a91882 0x2b3c42c885f13da 0x72c31a87610686) (w 0x31441bd82911026 0x72e175834303ce 0x25c05281c317f5 0x312c3d38acf0d7a)) (q (w 0x21ac4f6885b05e2 0x4340e5887910f6 0x1cfc0a28a0312fa 0x1d8415f80a912e6) (w 0x401489650686 0x1e744b1897512de 0x2dc4b0800f05d6 0x944a9402992f2))) (q (q (w 0x377439f82410142 0xa43ce896306de 0x33c00080b712c2 0x2572012c33d001e) (w 0x25ec72580251cbe 0xcf41828db110e2 0xdbc6ee8779019e 0x1db43ce89630022)) (q (w 0x258401489770186 0x44b78975016e 0x11447764025801e 0x2af20a2c97705d6) (w 0x28477341cb838e 0x5140e58ee303cf 0x43bc80c3004a 0xbac4bc896f09d2))))) (q (q (q (q (w 0x258c00880b712c2 0x15f4007817d0f3a 0x25044ba802912ee 0xbac014897702fa) (w 0x25d400780b712c2 0x4440f68cfa804b 0x15940378799184a 0x280c4be827b12e6)) (q (w 0x1db4012873d062e 0x3ec4b040298002 0x30444bd40b78052 0x24b42d98cda81f7) (w 0x3094244803512a6 0x25cc2b287950f32 0x2dc501897d013a 0x1db4012873d0052))) (q (q (w 0x39ac4b040298002 0x418b831d016f 0x2fbc4b04111801e 0x3be4773800f0142) (w 0x25dc00889730222 0x1de41b7876d0052 0x943ce89630002 0xbac1b389608053)) (q (w 0x4012873d001e 0x25f41ff80fa828b 0xdf443c89ed168a 0x1d841a1802507b2) (w 0x5c40a2802912ca 0x3c000832f12a6 0x4012873d00da 0x3b9c1978ab280db)))) (q (q (q (w 0x443f2897312a6 0x1de41b7806d12ee 0x1e744b189750002 0x5140148965004a) (w 0x2584449800e8023 0x3054310406d8022 0x51401283d9052a 0x2ada07dc02912ca)) (q (w 0x3ec4be80ab15d2 0x15b4012800100da 0x41b782410666 0x2572036c0110052) (w 0x3c03680ab846a 0x1b600889610002 0x111a013c343004d 0x2b9c575805b0b72))) (q (q (w 0x312461a8c4f0846 0x15944a986a71dde 0x3ec4b980a112ba 0x1b4501897d013a) (w 0x444b0802712ee 0x1cf40148965028a 0x40078975004a 0x1e741b782848023)) (q (w 0x418b87410022 0x3c0518972804b 0x2fbc0fb89728053 0x3ee67f87de80db) (w 0x960128ec10001 0x25ea0a2c00f14ea 0x27fc00041f39a16 0x1fa20fbc011028a))))))) (q (q (q (q (q (q (w 0x90411183330236 0x2942bd80970156 0xbcc55f8c3f0f52 0x316443c886b13da) (w 0x1d8415f81f712ee 0xdbc08889650686 0x258417580030002 0x18a2055c00f004a)) (q (w 0xba438389370996 0x178c0db87990fbe 0x199c5c389a11e3e 0x1db439f83030372) (w 0x3bf2088c4871772 0x15dc4a98ee701f6 0x44419e81cb0142 0x1de43ce836f12f2))) (q (q (w 0x5f439f849505d6 0x2ac0a289ff12ee 0x90400780010022 0x233a07dc02512c2) (w 0x7542ff800b0946 0x1f7c536864503ca 0x268461285d90f26 0xdbc07d8ef90aba)) (q (w 0x27fc3b6873f0f3a 0x400880ab028a 0x1de424a81e681f7 0x1cfc3b68c0312c2) (w 0x5144ff80fb12ba 0x400880250156 0x63ce836f001e 0x1fa43f58547113d)))) (q (q (q (w 0x440d48ace8023 0x9bc2bd8c130b62 0x1ea405280970caa 0xbcc55f8c3f0f4e) (w 0x21ac4f6885b11c2 0x316443c887b1102 0x7dc4bb817d09e2 0x25941a18761057e)) (q (w 0x258400182eb0002 0x6007896f004a 0x2afc3d381c318c1 0x1bac43589ed1e32) (w 0xc33c88211266 0x2592008c2bf0eaa 0x1ce46924025804e 0x3ee1d884228157))) (q (q (w 0x4466ad8a2f0491 0x51648d82c51a89 0x3fa0dcc2f91a89 0x7a441181b90132) (w 0x2dc41be8c510b06 0x24fc43589ed1106 0x296448e828d1266 0xcac4b2895d0686)) (q (w 0x28c4a982d7062a 0x258c08f8975001e 0xc544a940998f3a 0x25946d880a3060a) (w 0x33c19e834305c6 0xb7404a41e7801e 0x263c5bd81091962 0xc5455882d300ce))))) (q (q (q (q (w 0xb1c6bc41099cae 0x208c5a880ff12f6 0x1ae40f481b90e2a 0x1e9c1be8c510b06) (w 0x21ac4f6888316e2 0xa34499893f0516 0x1d541b78a59123a 0x25f4324897508fa)) (q (w 0x3c2158001013a 0x25943ce8963023e 0x10ac4a9810901fa 0x1cc4397873303ce) (w 0x4235800f0132 0x258c08f809d12fa 0x36aa04cc97f0f3a 0x102c209800b076a))) (q (q (w 0xf5c52d863d139e 0x2f440f08c368373 0x2744be833d06e2 0x4220f3c00112e6) (w 0xc5416b872f0e66 0x14e423f81448213 0x220c1be801503d2 0x296448e828d127e)) (q (w 0x3f408f8755001e 0x10ac4a9810912ca 0x25ec3a585cb023e 0x11ac4bc800f0372) (w 0x12c44b9809d12fa 0x2640f3800109f2 0x564b9897912fe 0xcf41a1845312c9)))) (q (q (q (w 0x540d389608133 0x1d543d0401592e6 0x25dc2a084ed02fa 0x25dc0928581001e) (w 0x564b9897f002a 0x12440f68b530015 0x5413589728213 0xe6470885ee802b)) (q (w 0x192449c840b11d2 0x25f43438a5908d6 0xc4c2e582ed12ba 0x99c4b2897b07ba) (w 0x13fc19e8343165e 0x2fbc3a3897f0002 0x11c452411f802a 0x202c4118101024e))) (q (q (w 0x2dc42c185851026 0x11e3ce897512c6 0x11c52d85cb12f5 0x32741cc864d0bde) (w 0x122c25484ab0a62 0x8dc0de898f0112 0x5c40ba837f051a 0x13fc177812312a6)) (q (w 0x1a1c08f87470002 0x20ac441893313da 0x296449c88e9127e 0x11e4bf800f002a) (w 0xce2080c7470239 0x2fbc1b78241008e 0x5400084ff0202 0x11c09c895c808f)))))) (q (q (q (q (q (w 0x2822023c0150e8e 0x6f44c785ef0916 0x2cbc4bd85cb046e 0x1d1c00084ff067a) (w 0x24e44748687002a 0x254a08ec97f14b2 0x4741be81710202 0x400a84ff001e)) (q (w 0x296449f8883008e 0x2d5c5d4404792fe 0x1d344b1857712f6 0x1e743d387ab0e96) (w 0x25740a880148203 0x11e4bc8047023b 0x39aa08fc3a10511 0xcf41a189650172))) (q (q (w 0x400a84ff024b 0x11c4b0811f12ba 0x49e007897912fe 0x2e41af81870325) (w 0x210c00841398ace 0x369408f829103d2 0x3c175814d06f6 0xdec628817b04ca)) (q (w 0x25940a682bf1b4a 0x49c05089530272 0x400a84ff0eaa 0x47c4ae82eb0006) (w 0x25e44bf804712c2 0x78c64c4011801e 0xf845cb40478c8e 0x540008011076e)))) (q (q (q (w 0x176464e8924824f 0x11a0bac4ff0e72 0x44000801509fe 0x2592008c12712c2) (w 0x24cc4f681231846 0x25d4047895314b2 0x25fc00a800109ea 0x11e26e801112ee)) (q (w 0x9c298837312c9 0x1d54067836f13f2 0x254c2be800f02fa 0x444bb897f011e) (w 0x364403681d7024f 0x254c023895d0656 0x427a8975011e 0x1374008897712fe))) (q (q (w 0x139c0474047802a 0x395c0f08c16834f 0x69c4ba837117a2 0x48c176895312fa) (w 0xd0c597896512f6 0x25dc00a8001067a 0x6e6007897f0022 0x25d411b88cf131d)) (q (w 0x24cc4f681b91d2e 0x25dc00a879d14b2 0x474023897f0022 0x248c0de8d16808f) (w 0x399c6158021127e 0x4140d180690062 0x2c09d813d001a 0x26409383b100b6))))) (q (q (q (q (w 0x259429882310632 0x27e41a3834512a6 0x15f4038808f004e 0xdbc26e84f512ea) (w 0x5f43aa8001019e 0x5400889770e36 0x11c4b0811f12ba 0x52018c00f12fe)) (q (w 0x258408f895d024a 0xc4007897f008e 0xb743d28a28811f 0x135405c835f0016) (w 0x15dc4b2823107a2 0x25d45ab814d12a6 0x1c46d28bfd1a32 0x47c4ae8031011e))) (q (q (w 0x11c4b0871b0006 0x5424a897f12f2 0x3c008897702fa 0x11e00a82a70063) (w 0xedc3a18a070959 0x7546fe800a811f 0x1d0c3238e01011e 0x254c298808f876e)) (q (w 0x25d42be81a713f2 0x1d5400084dd09ea 0x444bb817d002a 0x2664bf8031001e) (w 0x388a01ac0470069 0x2d5c5c08e8f014e 0x29e3a1849512ea 0x15f44fc8531094d)))) (q (q (q (w 0xd44a980a709ce 0x5f43aa834312ca 0x25fc007801112ee 0x540008031076e) (w 0x29c4b240358132 0x36945fe814d12a6 0x258438d803500e2 0x5f400a8001008e)) (q (w 0xc4007801112ee 0x54c005401192fe 0x262c561801585b6 0x18f41eb8be5139e) (w 0x1604284874b12f6 0x7144a9832f1406 0x33c3ce836f0e82 0x25f40088001001e))) (q (q (w 0x3c4178973013a 0x15d4008403192e6 0x273c4c58014806b 0x18f452d83d717ca) (w 0x16043a5896312f6 0xa44a9832f1406 0x33c3ce836f0e82 0x25f40088001001e)) (q (w 0x20bc0188973013a 0x1e6200ac973001e 0x2a12014c76d062e 0x159439f873715aa) (w 0xa54749403189fe 0x7f422f88ca808f 0x4044bd86b90156 0x21e43b081fb13da))))))))) (q (q (q (q (q (q (q (w 0x2fbc18b837f12ca 0x5c424a8035008e 0x13fc0088565001e 0x21a01ac001002a) (w 0x2844b04071807a 0xd600780350133 0xd404ec14312f9 0x4400a800109fe)) (q (w 0xdfc7398964806b 0x29e0088db3062e 0x11c007817117de 0x427a89750022) (w 0x7ec60e4101802a 0xf7c18b80a712ca 0x5424a87790002 0x44023800f02e2))) (q (q (w 0x25dc4be879d0202 0x41600a8bef0203 0x19d411286c51069 0x2634442897b0b9a) (w 0x12b422d84091152 0x14dc470848b0b5e 0x25244c785310a8e 0x308c11b8a191296)) (q (w 0x259414582930ec2 0x2fbc6d98317014e 0x5c4008873f07be 0x258c26e86e5001e) (w 0x13d44ba857d0f3a 0x3492053c0150002 0x14c411b898f0916 0x258c273857d1432)))) (q (q (q (w 0x25943b0828512ea 0xdbc5f78db3062e 0x5439f800f0f3a 0x3c0b880a70022) (w 0x44749810512ee 0x25e400780350132 0x29e1978bee806b 0x4400a803512a6)) (q (w 0x2574086809c820b 0x4418e833112ca 0xbac000801509fe 0x1ca42f7409d801e) (w 0x239c5aa82d10732 0x4761c1887b10b6 0x3a6a08fc73f1409 0x3342d082df08da))) (q (q (w 0x47c2458489090e 0x2594558811d02ce 0x71c4ab810d12f6 0x13fc067879d052a) (w 0x280c4be800f05d6 0x258404e87990cd6 0x3b9c4bc8953020a 0x1cfc3bc8495006a)) (q (w 0x4400080150062 0x1a5c66d8422821b 0x1e64086895d18f2 0xc40828961013a) (w 0x25e439f800109fe 0x125401a8ee712a6 0xc60088779002a 0x1c6c4b281c71555))))) (q (q (q (q (w 0x44197831d12c2 0x2764bb800f02fa 0x336c49684f50b3d 0xa43ef8d990912) (w 0x1cfc3b68efd1562 0x25d427a8a968053 0x1b40148965004e 0x4007879d06de)) (q (w 0x1de400a84951dce 0xc404e89770022 0xa64bc803512a6 0x39d42bb833d0395) (w 0x1f7c6cc8489125a 0x25943b68efd0f32 0x258438d81c71556 0x1e741b7809d0052))) (q (q (w 0x3b9c4a989790e7e 0x1de400a8495006a 0x25dc007817d0022 0x16c13f40298062) (w 0x1f7c3c28a850762 0x25741988bf71806 0x254c77380310052 0x43ce836f006a)) (q (w 0x5439f84950ef2 0x309473140298022 0x13fc0ba89250912 0xc61db873f0aca) (w 0x2abc2ec89a11901 0x254c08086990c86 0xa401883b7065e 0x33c0008011002a)))) (q (q (q (w 0x1db40124035801e 0x1e745c08ef912ea 0x54014803112ee 0xdbc00780010022) (w 0x5401a8bee804b 0x9c0618964806b 0xc438d897712ea 0x400880150052)) (q (w 0x9e01a8961001e 0x2e044d0878f15b5 0x4400a8029004e 0x309456d40278002) (w 0x9c012855d1342 0x5401480350e36 0x600780010022 0x1fac49181bf05a1))) (q (q (w 0x4629882ba801f 0x561628223157d 0x3b22012c7591359 0x37844aa40278a96) (w 0x1ef2014c72f0ee6 0x2a7c4ba40359d12 0x2f344ba406d9d12 0xa43cf409d92ee)) (q (w 0x30e5c387bc8053 0xcf400080a30051 0x1fac03487f08203 0x4362948a14820b) (w 0x108c2b580530279 0x1b5c368818700ce 0x47e4c782d2823b 0x88c6a2412597b2)))))) (q (q (q (q (q (w 0x25e4084896e824f 0x1b7c31786330cb2 0x18b45978e1312f6 0x1bcc17180c90213) (w 0xa543be893b11ee 0x1b43e586b90d02 0x168c2588a9f013a 0xa2c038414d92ba)) (q (w 0x1c656e807082a7 0x15ac02985c70a16 0x61c211806708ca 0x2fe436b86d10b26) (w 0x3a244be87bf0f7a 0x1d1439d41a78b46 0x198408489790126 0x1ae436f86f31b76))) (q (q (w 0x215c56085770f86 0x7e40598b2f12f6 0x23dc17082e303e2 0x24cc49d88bf135e) (w 0x1b9434082950efa 0x5344ba84e3034e 0x424a80cf12ba 0x164c08e41098eb6)) (q (w 0x25f43df87bd17f2 0x42208ec5a31d12 0x393a0a6c96519ae 0x69e1b889c103c2) (w 0xf3c1cc840b12dd 0x2cc23e84c10936 0x25d428483dd10ae 0x25ec24a81a705c6)))) (q (q (q (w 0x1c0438286d30dae 0x22fc45c87e10e06 0x24cc49c87bf0f86 0x15044fc877f0aee) (w 0x5344bb817d09da 0x1d6c3bc836f019e 0x199412d414d92ca 0x53466f41b98cb2)) (q (w 0x71633085e2829b 0x406080833d0299 0x61c2b580530269 0x33c6d880a312a6) (w 0x1b4421182e300ce 0x40808980829b 0x1ef42c98f048203 0x39fa0e5c7cb0f7e))) (q (q (w 0x81c10185c30f6a 0x254c16c856b030e 0x25f474484650146 0x1dbc3b8872f0846) (w 0x75e2d182e11c26 0x1cbc0f3c0c91c4d 0x382c4bc41ed85c6 0xb640de81e303ef)) (q (w 0x1cbc0eb8b2f12f6 0xcf408080010ea6 0x25e459f896e83af 0x8140f18411135e) (w 0x1dfc16c8933040e 0x14244ba89770a82 0xf740f8849512f6 0x2cbc17081d703da))))) (q (q (q (q (w 0xcf43a9872f019e 0x15ac4d941018202 0x1b5c0c341d7830e 0x15ac0f6c7c10b86) (w 0xa8c38941fb88ca 0x8d63e585930f6a 0x40600081011301 0x8e62118425141d)) (q (w 0x406054810112c1 0x3352123c1fd12f5 0x25fa12fc16b02f6 0x79c17141018202) (w 0x98e76a8cde83cf 0x9967468b9f0f25 0x99e33282830dbd 0x1ef43ca852304c9))) (q (q (w 0x404131896084cb 0x98e2f1873a8203 0x2a0c3c985611b31 0x2a408042698f8a) (w 0x9ae3e3859a8203 0x3a2213cc0011301 0x348213dc95d052a 0x3152012c027004a)) (q (w 0x1eec36884230ad6 0x9fe2768976804f 0x92142c4410b85 0x21e4499837b18a2) (w 0x5ac01242898202 0x1702151c37d06f6 0x264a159cc530a16 0x1dbc01342bb8c92)))) (q (q (q (w 0x26cc0eb855b0846 0x1a8c11a42c3830e 0x156c4d942db88ca 0x1f2c1614027804e) (w 0xa543408b0085bf 0x16444e082df12fa 0x512176c95312ea 0x1c7c39480ff0a72)) (q (w 0x208c09382f105ea 0xdec628828d03d2 0x24fc435888306fa 0x1d6c080877d1266) (w 0x2244bc8687024f 0x11f416c898f03c6 0xcac4ae8e1305da 0x25943ad89b912ee))) (q (q (w 0x5160808953062a 0x25fa176c20f010d 0xb820a2c2d7028a 0x61c01342f586c6) (w 0x1eec3df86d706ca 0xbe63dc8992804f 0x108c5c8876f0395 0xbfe3e58bd685f7)) (q (w 0x103a0a2c145105d 0x1c640a24301807a 0x166a0a2c96112a6 0xd8c132430386d6) (w 0x1f144be4265863a 0x5160548144860f 0x1b444c284450845 0x142c15d864900e2))))))) (q (q (q (q (q (q (w 0x19c56e84711512 0xace159858d0b26 0xb7e2c882df1381 0x11c415c82ed1325) (w 0xb6421182fb0da2 0xacc2b5855b0262 0x254c709818705be 0xb7c06d897c85bf)) (q (w 0xcac4b2895d0eb6 0x25844a982d7062a 0xbac0808495019e 0x4ac03842df828a) (w 0xf4404a850f0252 0x2704031848f0192 0xf7420542ed9c26 0x25bc2848649175e))) (q (q (w 0x321c1cf82ed0732 0x263c0f189790d0e 0xa2c22482d9037a 0x220c470837f0b62) (w 0x25f449f8939127a 0x27e4230877f0aee 0xcac4b2895d0eb6 0xb5c0be8541062a)) (q (w 0x20bc13f895312ee 0xb7c0808495019e 0xbee57f897e85bf 0xb7e0a282eb05be) (w 0x4042d180db1d11 0x4195895d05be 0xb5c18a89650eb6 0x2bfc4bf896112a6)))) (q (q (q (w 0x272a196c14505d6 0x11f42bf839f1666 0x25e44ba8687190e 0x6f44c781e305da) (w 0xa4c146844905b2 0x22e4470837f0b62 0x24fc49c893d1106 0x15044fc877f0aee)) (q (w 0x9fc4bb86e502fa 0x25743ad832d0fc2 0x25fc18a832b12ca 0x25844a98aff05ae) (w 0x40424a836f019e 0x51616f814505d6 0x19ac3438ce31309 0x1c34521828485bf))) (q (q (w 0x1b4c31f8e7f0f82 0x1a7c583428588ca 0x136c33d83da85db 0x2f041b18b62865b) (w 0xd165c881ca8687 0x19c5c886dd0f79 0x290c03d8218868f 0x242f18c6a86bf)) (q (w 0x14bc3df82fd0226 0x1a446cc848d0b2a 0x44e3ca8a611972 0x26943dd84cd1195) (w 0xbf636c85dd1b96 0x119c39d84c70b79 0x2b1c15e86b10c3e 0x117c59388e3131e))))) (q (q (q (q (w 0x2e446fb8e130b22 0x266c5308a63165e 0x166a17ec1fd05fa 0xb8c3df816303ce) (w 0x11bc58a41e78a46 0x2b7477b871486c3 0x5121b6c6d30c7e 0x1ccc78d41458146)) (q (w 0x75c10089b286e7 0x80666f81d7830e 0x1cbc6b386d71e0e 0x5143e5859118ea) (w 0xd8c18a812486ef 0x26e44a9875b12ca 0xddc08089770146 0x220c49c82a286ef))) (q (q (w 0xa8e08088ef11d2 0x21ec4da84990f05 0x25721c0c10106fa 0x4041bd82951b8a) (w 0x18621cdc0a312a6 0x23dc780802508b2 0x21ec43f89af136a 0x5ac0bd839b10f2)) (q (w 0x33f40de8b250702 0x172c15185e7074a 0x13e426983cd0c5e 0x168c3998b2512de) (w 0x1d0474f89790b22 0xddc4be82a30e8a 0x1c9c1ae4025828a 0x18d464285e70e42)))) (q (q (q (w 0xdcc4b784ef073e 0x25f4151802512f6 0x1d143a089791d3e 0x962c8814506ee) (w 0x15041be89b70f05 0x40474f897702fa 0x1d143a08377004a 0x5143a0897f028a)) (q (w 0x31d41004025905e 0xd76603897e8403 0xd2013c7cb004d 0x168c3728001029a) (w 0x1cbc1a2806300ca 0x5363168992806b 0xb7c2988c8912dd 0x257456e82b30576))) (q (q (w 0x1943e5849519ae 0x1d6c0a6819700c6 0xd43dc836312ca 0x25e43e580cf0b1a) (w 0xd144ba84e30e8a 0x28c4a980250e5e 0x28c4a982c3028a 0x1cbc1a280650f96)) (q (w 0x47a01ac961028a 0x25941b1831519c2 0x26e44a9875b023f 0x20bc08089770146) (w 0x49c0e64035806a 0xa244e882c7058a 0xea408f80a30eb6 0x172c3178cfd0bce)))))) (q (q (q (q (q (w 0xa8c4bc885712f6 0x11f4051895312fa 0x1d1474f802512ea 0x960a280350ef2) (w 0x220c1bd829501f9 0x25943ad8821127e 0x254c0128b2f06c6 0x1d144be89790146)) (q (w 0x258401a81450202 0xd65478960804b 0x960548145004a 0x802054c74512f1) (w 0x1f2c70989750b22 0x376207ec72f068a 0xf41b0864903c2 0x47e15c8063182e))) (q (q (w 0x5c06f889107e1 0x25bc1e78631073e 0x182c3a783dd023e 0x138c23e84b1092a) (w 0x25ec0fe836c802f 0x18c23880fd002e 0x1d1439787cb068a 0x5e38d8e130152)) (q (w 0x25bc46e839f1715 0x13442bb8ae51a8e 0x1cbc17187bf1a52 0x25dc2a0827f0152) (w 0x27041758035002e 0x514012871b1c26 0x3f62878f0281bf 0x187404a871f13dd)))) (q (q (q (w 0x263c0f882dd079a 0x3f460b8b7b023e 0x238435c85b10892 0x24f43dd886b135e) (w 0x27e43bf85771266 0x37c1b189650eb6 0x1cbc0808495019e 0x5f413f87450e66)) (q (w 0xd400b89770a82 0x172c4e0806305d6 0x2a4709818112f6 0x37e0a280250e36) (w 0x25bc4ae86871c39 0x69c09286490656 0xea4614845a823f 0x203464385b1074a))) (q (q (w 0x2244ae866b11c2 0x1c444998939127a 0x6f44c781db03e2 0x2dec324846f0efe) (w 0x3f43ad83df182e 0xd8c3d987b112ca 0x37c0518953023e 0x1a403182b912f6)) (q (w 0x125406789c10302 0x1b9470980a90e66 0x25dc2a0817d04fe 0xbac01a871b002e) (w 0x2cd206fc145004a 0xa4c1d2839f0afe 0x126c6a385b1051a 0x220c45c88e106fe))))) (q (q (q (q (w 0x1e0c49f8939127a 0x254c66b895d0d0e 0x37c4ba847d0146 0x9fc4bb817d0a82) (w 0xd408086e5002e 0x51438d80a905d6 0x4244b24017804a 0x254c66b872f0052)) (q (w 0x417580350146 0xa601281450e36 0xd8c4b2875b01b5 0x254c66b895d0052) (w 0xbac01a81010146 0x51438d801712fa 0x215c6dd4029804a 0x7f416e897b065a))) (q (q (w 0xf4108821b03e2 0x25743df81db1722 0xa542bb86ed12de 0x351c5098b290516) (w 0x26bc44188e106fe 0x1e0c499893f127a 0x25dc3f0817d0a82 0x3a7c4be802904fe)) (q (w 0x1c6c3a280a9002e 0x9417580350ef2 0xdbc0a2872f0e66 0x5e00089810202) (w 0x9601781dd0041 0x32c41558e790015 0x4da014c23111b2 0x1ab206dc13b00ee)))) (q (q (q (w 0x16345de40df982e 0x7e41b482e88203 0x41e2cb81068213 0x47e0d9805100cd) (w 0x382a092c3a51a6d 0x267c4c24127838e 0x2fe40e586d10572 0xe642f7413b8f7a)) (q (w 0x4ec17c8364828b 0x1aca013c773004e 0x2a1c0ba8aaf0db6 0x4ee2b3808f1dfe) (w 0x2a0a6c4f3192d 0x71c55641b393d2 0x3a100c6870397 0x8c644f800f812e))) (w 0x216c2a285350eae 0x21ec4fe8af9014a 0x4ff 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,974901),(7,119997251043332069884370948),(8,229263006490749),(10,11585127269531094720547),(11,5704785945),(12,38388006927212796845596708),(14,125357748953229),(17,108312969625746),(18,882800644452352133),(19,633902378027490737908975362205),(20,75566571444904410171678877),(22,972865490711093381),(24,1139536614907355337),(26,16442687540),(29,972888030967963793),(35,1139510219110883377),(36,99139628415845147576156228),(39,140754468479133),(43,9224385451237089583261),(44,8117490718327281238149),(47,9408979022454189686972),(48,222654191878160),(54,631424986201160440897220640854),(55,1139536614571597997),(56,72845455382627567585599628),(69,12618104419557713690643),(71,8449599696988303597725),(76,12079833113),(78,9408965508353349124182),(83,139102516584605),(84,16443154532),(85,1022438076189417653),(90,26295833830209098598187012),(91,12080873497),(92,7969952811029311627421),(94,9003096604688644874404),(97,77380661420818231043907746),(109,990895282651873425),(111,5111754074429415298683264365265054),(114,16174489702),(125,1053962173867958469),(126,569520126108496104896633307288),(128,9408852907918647320733),(129,115459392512147),(130,5349762965652340097028),(131,77078245363381793302241437),(132,17114194070),(134,122606016749714),(135,13423403158),(136,2190740417209112589831137072021529),(137,348491518001475304276827077341063886897278),(142,631424986201160474985101246576),(143,4787228079226556281432398797979805),(145,117110539198621),(146,2150185511194969110642602017144848),(147,37783433377474536360288301),(156,8302007727799349387421),(157,23386869885351766889959390445091824402486594371741),(160,792376530320781444725915140127),(161,1139543211977146581),(162,13134969048988199436324),(166,1148541614467752134),(168,14295670957),(169,7674750846158937096241),(171,10805756048),(176,1360031),(180,2535581007852477025574502607257628),(186,1031449124338835657),(187,8376949638745267437001375971205190),(191,783712657094131845),(192,1085494518219186350),(193,207187025617633284),(194,106114550341789),(195,123706736386205),(196,106114550341785),(201,8302025727903268077725),(206,88520954880096),(211,77077581258061196756910254),(214,9335151509363249078445),(215,130869835760325128897200163),(217,9224471039422963662980),(219,128654404575399),(220,8818602109914232160396),(226,1076486770081423522),(228,5192925808548235067940539735605422),(229,107598382906348209667743789),(230,1918659562392644632580),(231,2535571103424877847793002120101892),(235,633898146528836140625825079441),(243,633902378359586171682228256949),(244,1765446791144415257),(245,1044961021390069893),(246,5192928280800945839005349472354461),(249,1126025815219912806),(251,8412278314642770288676),(253,633902378027459208861950918813),(256,107599010095646715792498733),(271,37783433377473434969710609),(276,10994993612947357794347),(278,9003002017000365564103),(280,6247244628416678089853111504150532),(281,6641399885817031630873),(282,631425289023118374929354588333),(283,14295670948),(284,70730203705302985696591888),(289,14295670917),(291,1368166),(303,38083561678349066492452889),(305,75566866790991065624756386),(306,77380661434362020106821789),(307,131957436235947),(308,77078356178967970356625565),(309,77682892889250832248914078),(315,95668317429913),(316,2080833),(317,9482401142298292789297),(319,436943330504659543606599730278491941503001),(320,7969898772229077925988),(322,77380661380308377943130317),(333,1022571721747150195846537592854),(334,4132291374184401190928),(336,1556503),(339,15369674933),(343,8707732492637753811089),(344,72845197092188885391384712),(350,72544109330914749225156772),(357,96722035251735690643750960),(358,72846488485888829802291340),(359,1022572628662875835152237535254),(365,77078282351448832303800493),(374,77380587633871627650605261),(378,17114292390),(381,8321925148),(382,2854842515468085692635465223039097852141150360),(383,9408924968811891450057),(384,8560226109437932765329),(385,9408848406518580297919),(387,141304359002224),(417,9445881516150522216635),(418,1148555360108028048),(419,9445881521098726817936),(422,4648863265240255807504),(424,106115691405456),(425,108203214782565496453390406),(426,1148524020469555354),(430,16442687588),(431,1044940128051798161),(432,9445818463005349118097),(435,16376438965),(440,14429962372),(469,25390246441303525124358148),(478,1148547112965415122),(485,1067478470241067140),(489,38388006927212796845662253),(490,140754602647663),(497,16175145062),(499,1148550411634393254),(505,71333744593204226374762653),(508,20771398479258716757117045040199385092),(509,15369412772),(511,15504023750),(518,119311441272928),(520,574473094970082794893888233608),(534,118210050629779),(545,604179122219715905401853943978),(553,918838790138994845),(561,869290396399083545),(578,14647120165776485146642),(587,20771662180297450013076752981498937380),(595,120960776315076),(599,106115020128413),(601,124826276857169123925016614),(620,37782547794123217577615396),(623,116554742833239),(626,72540235113798766175117397),(655,126941712488478997090025498),(665,626473226191728015565594779805),(671,86321931665553),(681,37480611550193828399513628),(724,954832948380311639),(765,73753072170139758412529829),(769,1153061708313092311),(772,1062977070777794724),(776,1148555359436914863),(779,126459139874987),(784,15369551974),(785,14056873878518925508643),(795,1053966022494265489),(796,1139516821280825369),(811,124826092376219787239112746),(822,1044945627422122150),(841,4888526236156368524870305942093964),(855,1135039063399366828),(859,73752887684684622807498917),(887,16980074677),(918,15790962431127678763058),(936,8634107672321068671133),(943,118757994471569),(971,1153060608667254972),(978,95118897062021),(983,37783433377478385121165360),(1005,12080291869),(1006,272378244514514779922241994774),(1009,213857293451268),(1011,216056316706820),(1012,27202085455049552476389380),(1013,218255339962372),(1014,220454363217924),(1015,220459195646028),(1016,217706389553168),(1017,224852409729028),(1018,38388006967749042185756720),(1019,3449141),(1020,3514709),(1021,3547417),(1026,707149264204210312),(1027,5645379306222948884533),(1028,96768768639112),(1029,215507366297616),(1030,124825391170226766032961571),(1031,220455168622608),(1032,14757800630218742456338),(1033,224853215133712),(1035,3252503),(1039,3514649),(1040,1711436586065731685),(1041,3219739),(1046,15052948535398095282194),(1049,124826092304153396034289690),(1051,986391133604241540),(1052,224853684928537),(1053,1482852),(1056,1148555359906676799),(1061,3416365),(1062,8117364617537714864273),(1063,3481901),(1064,3547437),(1065,1044945627421900945),(1066,71031402511887018530930834),(1067,15436791927),(1069,3416373),(1070,38388006873144859285667876),(1073,3547445),(1077,3383611),(1080,15503704214),(1081,3547451),(1082,127008962134152),(1083,1139532766214004890),(1089,3547457),(1090,216061149134924),(1091,114859316620744659197927469),(1094,963886881912397913),(1095,17114816716),(1098,3449161),(1099,3481929),(1101,12986944728738331762705),(1102,8670987623278172209315),(1103,217710416576588),(1104,32040076413534074370097180),(1106,224307486343244),(1107,2535581006038903792679724853280790),(1111,15532708014095745040434),(1112,15938536383717355175986),(1113,1148550411903025342),(1115,3416405),(1116,3449173),(1117,12581233460404688822340),(1118,38388006913677255932002349),(1119,3383639),(1121,3449175),(1123,3514711),(1125,1071983720075542694),(1126,3481959),(1132,1126002722790940816),(1136,3514721),(1137,1148557009174143198),(1139,3416421),(1140,3449189),(1141,3121509),(1144,111527760786504077349011494),(1146,3449191),(1147,3481969),(1150,9445602264932655808665),(1152,8707894651364685938852),(1153,1541609220404164652870729489031172),(1155,14610298719827390717986),(1156,201763470950416),(1161,7674638256168252833925),(1162,140200350539946),(1163,2292179711696774761222180664901661),(1165,37783433399989785114329138),(1167,108858161438793),(1168,1099008615502201037),(1170,8449599696438547857609),(1172,140200283291802),(1173,1126029114828562642),(1176,11879686302),(1178,194072191795292),(1179,124809335472341),(1197,1783461189653897241),(1199,139652339499127),(1201,17047404663),(1205,1031432077344645253),(1208,17114013840),(1217,11806425149670295011373),(1219,106389051204313617468227613),(1220,106389641527145573267013661),(1221,139103926198429),(1222,132506654736520),(1223,12148056210),(1225,9445818464106941522065),(1226,208915598770235),(1227,9445872513899808170197),(1228,3911115109376611991556),(1230,9408699769036628918428),(1232,139103926198485),(1233,3481957),(1234,1148547113099509926),(1235,146090828943001078585324863492),(1236,73753035317191153861034117),(1237,1053968771944571045),(1239,3383655),(1240,2941285),(1241,77380144799411771899379857),(1242,3416445),(1245,1607820805260312608),(1246,562212435567427323208466226216521846374404),(1247,1085495064686436497),(1248,140202162372752),(1249,11363649243757330972717),(1250,208915733127260),(1251,106390084249006641569333277),(1252,127556839284902),(1254,4686036006804967432240),(1255,127558852591779),(1256,15237560108916392214578),(1260,3121467),(1261,208923115102330),(1262,999917878962200774),(1265,49872802294623164569395273),(1267,130857387729062),(1270,3383679),(1274,9408970009756571443397),(1275,972895731307823254),(1276,37783433305411993916342304),(1277,2292152473388800928571324811812896),(1278,37782916774043986577195040),(1280,9408979022453853921461),(1285,1544770410074472480),(1286,73752592527772243260129432),(1287,3911115109377417396240),(1288,7464206541237527728241128952430622),(1291,9224471045471620341970),(1292,2576168112700238546999185020272672),(1293,2576168112700718175857000131002448),(1295,119310501748822),(1296,117108324352147),(1297,71335183677958597983772873),(1298,119310501748820),(1299,119310501748832),(1300,118209178165392),(1301,959377231817392264),(1304,73753109104164151305609426),(1305,139105067049173),(1307,1098999270056067285),(1308,70126110063690805182267524),(1309,3023205),(1310,12953460894),(1311,37783433354926297895436300),(1312,1044945077666177176),(1313,12819243169),(1315,12953444502),(1316,995397782834741403),(1317,1153061709118554305),(1318,1335446),(1319,8560320698775009566884),(1320,14056905430107817787460),(1321,208915598639163),(1322,32644797613785568709779494),(1323,1711436586065633325),(1324,1711437685778587693),(1326,37783101318059661837344798),(1327,1148557009375518910),(1328,9445881522748867313884),(1329,16980025517),(1330,127558852313224),(1331,12751937622),(1332,17114062998),(1334,1139543212245663908),(1336,132506520494216),(1337,104464209068176),(1339,127555161317512),(1340,3137917),(1343,12986944727088527310875),(1345,9445872510601608790204),(1346,16980598988),(1349,779214005940240520),(1350,17114292374),(1352,16978968620),(1353,76473819455157264803659989),(1354,1098999269854732501),(1355,1139529467410686109),(1356,279807698323486981245152862244),(1357,779214004799283336),(1358,56826376431345803499552908),(1359,9445881521098324631742),(1360,8449577170192731324580),(1361,1126003273486426285),(1362,138003475005653),(1363,279804977834492407918379769892),(1366,13134568225872584187940),(1370,111225344823623436009480237),(1372,2535603291981925496576195246571593),(1375,11585127269531094761514),(1376,103367511432038939215175702),(1380,169882936098924),(1381,208915733127276),(1382,15638118599),(1383,1387141124581662756),(1385,633902378359572664730294550702),(1388,134705745551558),(1390,16174686366),(1393,95667780509840),(1394,1085486270942593169),(1395,1053968221517553861),(1399,139102919499972),(1400,122607426191521),(1401,111225344855152483302449200),(1402,1153027620230865041),(1403,1126006022332702874),(1404,309521886043776919737614073881),(1405,57430913249733199866814610),(1406,11400650846886532259876),(1407,16978968604),(1410,14429765785),(1413,119859250946199),(1414,128655344099495),(1415,9261256435132012273865),(1417,1556643),(1419,6494001601654664929431),(1420,9003074084491283415204),(1421,14429962393),(1422,1130533264211648676),(1423,9445872493554614640766),(1424,107598567396306945705582628),(1425,16980598910),(1426,13134568225872584286281),(1427,14429765779),(1428,106389641527147773028802592),(1429,9003042556543501631629),(1430,15369470133),(1431,1892542),(1432,1053944579265757355),(1437,106389641527147772021833753),(1438,2361403943108284235792),(1439,13208332683068834390054),(1440,14362632344),(1441,37783433377477285340905520),(1443,3800475185030400983044),(1444,140204578652364),(1446,1044962120096227464),(1449,8707908163812029923461),(1451,14160674900),(1452,1067479570826682530),(1455,1711436584387567645),(1458,1228902),(1459,11843246596168339816480),(1460,1126034062765080739),(1461,103368729025234195102449734),(1462,12953239696),(1463,138004683088025),(1464,14093884498194169839678),(1466,103367511445551387431854150),(1468,1044945626281066641),(1469,132504641388689),(1470,95118830092434),(1471,10201243701),(1472,1031445275377049801),(1476,103367511405016791560798230),(1478,7674638256168789745804),(1479,972895727750684808),(1480,17114325136),(1481,9445881515600564961454),(1482,12953575568),(1484,9445602263832204599433),(1485,14094388902452215595070),(1486,14094388937636923261046),(1488,139101174472732),(1489,1556655),(1490,12751937680),(1491,94905178327221624293965869),(1493,77380144857965713075601581),(1494,77380661380310575825158317),(1496,9445818464105129156753),(1497,13577880060690558484528),(1498,1153061708111863998),(1501,38387305910397901178519568),(1503,8892375604548789969060),(1505,1058450378654703789),(1506,1058450378587480221),(1507,118760745992345),(1508,999917878962077849),(1509,106113677861014),(1511,1153061708447334590),(1512,14429962399),(1513,972895731106496607),(1514,9224227824150619988131),(1516,14429962387),(1517,1031417784297619619),(1519,14056968457410037825562),(1520,87971199107217),(1521,140203706269883),(1523,77380661308244735987212448),(1524,792724804889419921),(1525,1148550409084076192),(1526,59544208851537449188081700),(1527,14295728309),(1528,146090526637718666236546646020),(1530,139104127500461),(1532,1153061707440677054),(1533,32038231518424479794610180),(1540,1080978822957408400),(1542,1126034061355425955),(1543,12953493677),(1547,1085478022793167006),(1548,14093884491596093177915),(1549,14093884482798926413883),(1551,34156213151735780800331821),(1552,1080995318115123374),(1554,139104127590618),(1555,266418230799656022218296645398831957783625747553976324),(1558,408356786708674301568382375699105685045252),(1560,8449622213886928822429),(1561,141304359002208),(1563,132504641372318),(1564,106113140965521),(1565,8560226109437932511365),(1567,14093884494344469569567),(1569,14093884496544566927454),(1571,103366241132677),(1575,9335178527112722612397),(1579,9445872513900143747292),(1582,17114341542),(1583,218263997005828),(1585,9003074083389556687011),(1586,12618036868861838139465),(1587,107598235323386771469148165),(1588,68613477031630573636182156),(1590,17114341526),(1591,6369374850604339645513806182055954),(1592,130857454854307),(1593,3726688208735562776580),(1594,1153061708514549982),(1595,59489889687644719326815724927050891286),(1596,9335178535358053064861),(1598,1783483732595449925),(1600,596758434008528268658766020760),(1601,255046177048825342514161827862),(1606,37783433377478385121165392),(1609,14648101938948299063321),(1610,132506654589064),(1614,128657961754837),(1615,3911101602428839280644),(1616,127006546272400),(1617,138003206545613),(1618,77380661308244186231382176),(1619,77380144799408472895103136),(1621,37782658519622006639837229),(1622,1139531666501050578),(1623,309519166034501308108228821040),(1625,2292179711696774707174586888618009),(1626,619035913221158133936417915026),(1627,626473226191728028211454902437),(1631,139103590424757),(1634,106115691126921),(1635,2576145825246207174060566898851862),(1637,9408920472909785120959),(1638,348491517940598320471259966793280332890144),(1641,107900983327660189825146950),(1644,812122821726079750339444654148),(1645,139102919524565),(1646,1126034063033688274),(1647,10469679129),(1651,14497276057),(1652,8560329705974532858022),(1653,22971287808256118655918084),(1655,106389641527148872540430368),(1658,314473646385417427663358246950),(1659,29319956398876568391630864),(1662,13134590746619634556964),(1668,37783433377473435439538224),(1669,1126026915805307090),(1670,9482702919763586662558),(1671,106390084249006641569308697),(1672,56826376503412194704334981),(1673,14295916725),(1679,208915598811243),(1682,990910679573217461),(1683,65289410742128095838478472),(1686,16019964363487499526471684),(1689,14496768086),(1690,1359895),(1691,32040113316027771239383056),(1694,14611532742964030554209),(1700,1148548761561784510),(1702,11363649243757330972707),(1703,118757994471557),(1704,63306531961291891777710703991194779652),(1707,4686036006804967432228),(1708,1711437685778686053),(1709,11806353092075854364697),(1710,208915598762029),(1712,127554355789863),(1713,14056991008397483425854),(1714,107900798860221651819823152),(1716,9445602263833278390425),(1717,127006546469017),(1718,1085496718383702182),(1719,17114063001),(1720,9335115478367811158212),(1721,7707625171273420283596062823956484),(1726,118757927362696),(1729,959377231817367688),(1730,104464746012825),(1731,6653284013773808845578436851466244),(1733,96768030212135),(1734,846786653651262990050518360095),(1737,14228324405),(1740,139104396091610),(1743,126035128867282859900444708),(1744,118757524660360),(1745,15369281682),(1746,11806208975238309609497),(1747,37783433305411993647718429),(1748,127554490237073),(1751,14499595734637613301764),(1752,117658147291287),(1755,1044945626281050265),(1756,106114550227088),(1757,108203214796077944535818278),(1758,14056991003448674394150),(1759,1724948484660699181),(1760,37783433305411993647423513),(1761,1144045712898310318),(1764,16376045701),(1765,1139544861915799762),(1767,9445872506202085826686),(1768,7121298999746992914589),(1769,7121298999197237100701),(1770,117110941851805),(1779,1044961019443609733),(1780,125907571703941),(1781,17114062995),(1784,12953542822),(1788,1031438677367636101),(1790,1098999269653250195),(1791,1099003118413848772),(1792,1044961021926809733),(1793,1044931882184147077),(1794,127554959843461),(1795,1126034063302156498),(1796,127555161342085),(1797,4612235519711247114276),(1798,1067482317055287450),(1799,304564685535939171768556896278),(1801,2089135),(1802,9408803350727875559575),(1804,37783101313559911037378585),(1805,73752887684684622807498884),(1807,14227513373),(1808,7859236303493229772933),(1810,14228553757),(1814,262473817026202119246169915396),(1815,2924887),(1817,38388006895683750492110877),(1818,14093884498194169970782),(1820,107598235323386772274618404),(1821,1040457419816485010),(1822,14611532742964030513249),(1826,122060220711059),(1827,132502292562056),(1828,14056991003448674074683),(1829,4685981958111478079561),(1830,16019964413030944053862416),(1832,1044941227429077125),(1833,13134590743870720876589),(1834,9445872506201146138781),(1835,1532079),(1837,118210453422224),(1842,626473226745202411863929249981),(1844,1044931882184392850),(1845,10469416985),(1846,1556582),(1848,77380587633871627650687164),(1850,986392784616775837),(1851,2535603289261842402443279603408941),(1853,9408924974309583626430),(1860,141295700803680),(1866,14228553884),(1867,14093884498192760496190),(1869,68010268680586249578479773),(1870,604187283465253110511008628908),(1871,138554573095021),(1880,8855504637148823593123),(1882,1950091078002974756),(1885,11141324947),(1888,16980082869),(1889,7121298999746992775321),(1890,1711436586065731629),(1895,11806425167262682382353),(1896,12544763301824874299460),(1901,134152566620306),(1902,127008828203154),(1907,121504357056540),(1908,57733144700127760042049676),(1913,96718234970215894076465177),(1915,127557375934609),(1919,633902377437140877206304964765),(1923,9445881521099398373520),(1925,9335178527112789926098),(1926,9408979025752724644060),(1927,73753109104163051458412701),(1928,1148552060566388923),(1930,9408852904619306303572),(1932,309517654655852325396332036132),(1935,9445872513899673854140),(1937,9408979020804788035797),(1939,208922041360443),(1940,1126034062429577429),(1941,9445746392767196111008),(1948,11208376452),(1949,12080873557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1453877 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2be442d87251385 0x1a1c779829510f6 0x1e0c2a282308513 0xa8e3ac82319aba) (w 0x12b2159c7671e19 0xaee4bc81bd17da 0x220c1be859b1081 0x24fc0be86610192)) (q (w 0x1e044bb84231442 0x159c2b8855f025a 0x1cec2e482bb0a62 0xb0e081801712e6) (w 0x7f43db8b271195 0xaec2e5897b165e 0x1dc43b784230ae2 0x25e434382c30e6a))) (q (q (w 0x344c3ad898f03c6 0x48c3a3896505b2 0x48e00b897317de 0x2282013c645004d) (w 0x347c37b87590852 0x21fc4da88f70efa 0xaee4fe838310f6 0x25bc4bd82cf1219)) (q (w 0x191c31d86f30166 0x184a161c62d05c6 0x1ebc488872111ea 0x25ec31983cf0de6) (w 0x4ec4b783d907fe 0xa5415d81670586 0x1ae4013897d0d02 0xd8c54f87bd12ea)))) (q (q (q (w 0xc00b89730236 0x25744bf812312c2 0xf6c4ee402792ee 0x13cc2c88c311a16) (w 0x1ee44d9413b890e 0x191408e81971326 0x4763ce86e5068a 0x2b3c0bd833f1c99)) (q (w 0x218c0a083831306 0x24cc49f886b1106 0x1a0414a82c78efa 0x1d6c15f811d12fa) (w 0xdbc0138965066a 0x25744bf812312c2 0x241c125402792ee 0x25c0df84330fd6))) (q (q (w 0x1d6416888a1014a 0x26d43be8d1f0e4a 0x21ec13a884b10b6 0x5c4fe83830576) (w 0x23c4379411d8d02 0xffc4bd8633079e 0xb3e4ba896f07b2 0x5d452781d50365)) (q (w 0x9c41618e01059e 0x5ac0bd834d04ea 0x2584001811b023a 0x25dc00b89730e86) (w 0x476177868112ea 0x92c422826f0455 0x10a421987eb0dee 0x22840528097037e))))) (q (q (q (q (w 0x347c392875905a2 0x26d447b877d0f06 0x21ec43f884b10b6 0xbbc1b1811d06f6) (w 0x48c4b0811b0f3a 0x5c4b989770276 0xb1a08ec97f0d02 0x4744b2875b057e)) (q (w 0x9c744827b0d02 0x25fc09189610f3a 0x14c166402792ba 0x3c1c2118ae70d36) (w 0x29411840538b2a 0x21ec3ac885b136a 0x1a0414a8ef315f2 0x2c0298e44823b))) (q (q (w 0x1cec49583db0bb6 0x1d0c2438b811a16 0x2b3a029c6451c02 0x220c43181411c9a) (w 0x24fc149828d10d6 0x1d6c3be8af91266 0x10b400541b3857e 0x1d0c2438f110bb6)) (q (w 0x16bc1f2802a8457 0x1fec47084c301c6 0x24cc49f893d117e 0xa8c3be402b89ce) (w 0x1f8c2bf87fd0056 0x25c0df80b51a5a 0xae00182d1014a 0x369467b8d8d0699)))) (q (q (q (w 0x24cc49f88bf1106 0xc392872b0efa 0x363205ac4e702fa 0x1df467b834d0e46) (w 0x22fc43e89391b4a 0x2d401588590fee 0x5f40018293051a 0x9fc6ad402b89ce)) (q (w 0x27e2015c17d0056 0x324c392889f0a6a 0x116a05ac17d05a2 0x22a426180e307ca) (w 0x14d41a688850296 0x21f42d785ab1b4a 0x1fdc45f881f11c2 0x34dc05a885910c2))) (q (q (w 0xc149828d048a 0x19dc273811d02fa 0x1d6469e40b58d16 0x216c4da800f113e) (w 0x2d46ad80a510f6 0x25d401586770d16 0x38043ce82ef0456 0x258408e897d0c8a)) (q (w 0x5c4b9897f0246 0x32042ca8ae6816b 0xf6c2ed800b1c8a 0x2e04685873b1256) (w 0x19147008743090e 0x21f40a08a0e837f 0x21643fb853510d6 0x91469b8acf13f2)))))) (q (q (q (q (q (w 0xafc3ad8293051a 0x34f20a0c68b0cee 0x21ec42d89b5001e 0x139c0a08d5b014a) (w 0x19ac33b81bf12ea 0x2d44b2875b0366 0x168c0be811d12fa 0x5c4b980cf004e)) (q (w 0x25744bf812312c2 0x6f475a893e801f 0x259432280bd14a6 0x108c08e80b512fa) (w 0x159c2b8855f12ee 0x25fc09189610a62 0x9e00b89730e86 0x1cdc3b8876f1461))) (q (q (w 0x25cc3a18027001e 0x19a007c95d002e 0x16fc30886d90c6e 0xaec60f816712f6) (w 0x135413d86b90196 0x2a7c036809d0202 0x12c424384f30b22 0x1a1c4b9811b0f3a)) (q (w 0x9e1b1897712ba 0xf3c059829b11c9 0x25bc1718631155a 0x61c6538f2b09ba) (w 0x1b4c36b834312f6 0xa543de897d0d72 0x25dc4ae879d04f6 0x9b44ad406d86c6)))) (q (q (q (w 0x21441c1837b0492 0x221c649893f1106 0xdea05ac1c70d0e 0x21f4124838304be) (w 0x2d442f87f7109e 0x1e74013897500da 0x71c343801712e6 0xbbc4ae812312c2)) (q (w 0x2b24567402792fe 0x9c4b2875b00db 0x48c4b081c70d0e 0x25ba013c95d12fe) (w 0x13d407185af07d2 0x53c1cc84a709ba 0x36942f785e90296 0x1fec47488e11a5a))) (q (q (w 0x294149828d1106 0xb0449f8939127a 0x270c44380b50e52 0x71c343801712e6) (w 0xfa422d40b582fa 0x129a080c0e30b5e 0xe64454810109ba 0x15140a585ef110a)) (q (w 0xd340a787210eb2 0x35743c18293051a 0x24e46ad8da50efa 0x207c47089a310fa) (w 0x218442f87f715fa 0x6cc0158975016a 0x1e74013817d0512 0x71c343801712e6))))) (q (q (q (q (w 0x48c4b0800f12f2 0x17ba013c95d12fe 0x218c4748c9318fa 0x24fc49c88330b5a) (w 0x1c94394872b1266 0xa341a68147029e 0x369465587830526 0x5f40d9864d1ab6)) (q (w 0x25dc211887b11ba 0x159c2b8855f1b3e 0x1a1c00b89730a62 0x1b44b2402b838e) (w 0xac01387530ee6 0x3c4bc8687038e 0x1e744bf812312c2 0x332c471400f92ba))) (q (q (w 0xf642c68bf907fe 0x4ec0188c250d2a 0xacc3b387c7132e 0xd8c29940278ae6) (w 0x1bea015c767063a 0x25bc4bd84510c66 0xc62438b811a16 0x2bca036c08f0a19)) (q (w 0xedc300896f0c5a 0x336c2538937184a 0x1b439f8acf037a 0xa542b980cf0062) (w 0x21fc47b887b10b6 0x25cc05389611de6 0x1552018c977002e 0x2ca428987ef11a2)))) (q (q (q (w 0x5f400b84f119de 0x23c3238a22816b 0x19c434180b512de 0xac4b280310cd6) (w 0x25dc779888111c2 0x46c159897d004e 0x25cc2b987670ef2 0x16340eb4027802e)) (q (w 0xd146cc869100ca 0x33aa015c7c70ece 0x19c2128069014a 0x2ed436e85930846) (w 0xd043de87bf17f2 0xc608d8379067a 0x1bd421383a319d5 0x2ed2047c6350be2))) (q (q (w 0x329477f842306d2 0x23c4b784ff1e56 0x5ec409890b0d9a 0x884018816702d6) (w 0x934124897b044a 0xac4be829519fa 0x213c4d188f710fa 0x2594567885f0fee)) (q (w 0x1f1c4cb82650cd6 0x1cfc3b3811b0f3a 0x71c00b89730ae6 0x87414a81108057) (w 0xc7402f891512fa 0x5c4b985730e7e 0x25bc1cc83008063 0x19c2e58aad0bde))))))) (q (q (q (q (q (q (w 0x1bf42ca897b07ba 0x1efc52f86d70dfe 0x36643e287670f7a 0x2ab40a9896e80bf) (w 0x21dc4bd812b0252 0x180c2ca86d30dfe 0x1f143c88d9904d2 0x23e3b385730e7e)) (q (w 0x103a05ac50d1959 0x25ec1ee85cb028a 0x1924569803d08de 0x36642448979016a) (w 0x1d9c39f87c50f22 0x2d40478378816b 0x17c19e83691722 0x3664244810715ba))) (q (q (w 0x3bcc4be87c50f22 0x217c3fb89a310fa 0x33c0188965159e 0x71c2b9873f0ece) (w 0x25e4015897702fa 0x25cc0538961004e 0xc1c530402b802e 0x25e4015866b0cfa)) (q (w 0x3c39f8573004e 0x3e00b897312ba 0x3272013cf1512e5 0xae2c882ff18ea) (w 0x180c63a82850845 0x3c7a018c6d30b22 0x84a02fc73f1ce2 0x2ecc666408f83aa)))) (q (q (q (w 0xf6a053c45109e2 0x25cc013802b0062 0x2c4c0e240278962 0x3c440c087bd054e) (w 0xce4709877306c6 0x2642438bef0e8e 0x5c4b9836f12fa 0x20c0d0402b92a6)) (q (w 0x16f426a85c10196 0x15244bb84f30b22 0x21ec4da87830a62 0xac14a86810706) (w 0x5c44ae836f019e 0x5c4b9848712a6 0x81c16c402b92fe 0xd8c15c82e1034e))) (q (q (w 0x1d1c19c8e131382 0xdbc4be809917de 0xc64a9801712e6 0x1e0c2988d250131) (w 0xe0c279887b136a 0x1b9414a86810fc2 0xdbc4bf802b0062 0x121c4a9817112ba)) (q (w 0x2c9a015c01712e6 0x1c3c16c898f040e 0x44c4d0878f0da2 0x17c39f879d0302) (w 0x1d9c78382b900ca 0x1ef479181128063 0x17c018899d14be 0xc639f87670f3a))))) (q (q (q (q (w 0x265c17e8c2111c5 0x384c39f87670b22 0x263c0648a20816b 0x1cfc66d82d9022e) (w 0x5c4b98bef062e 0x40670989c100c6 0x29c4bc863303e5 0x40427a896f156a)) (q (w 0x25dc779887f11ee 0x5c41b780cf016a 0xa543b3848712a6 0x25cc015803112fa) (w 0x2644ae800f002e 0x25e2018c00f12a6 0x13d44b78ab506ce 0x25745f7878d152a))) (q (q (w 0x25dc00b89730e7e 0x2643e2897d0f8e 0x25f4779887f11ee 0xc43e387c512ee) (w 0x3c4a9895d0056 0xc60fe83e68057 0x344c11d86671e21 0x395c5468db11252)) (q (w 0x2fbc3a38b410672 0x25cc1b780cf0132 0xac0078953002e 0x2d627f83c8814f) (w 0x15941768143095a 0xc0c63a41018e7e 0x336c089c9a103ce 0x78c0f081010952)))) (q (q (q (w 0x1d9c689873f05b2 0x8b40188b58823b 0x44a091c73f14c2 0x47428681230aba) (w 0x78c689873b0202 0x1d9c5a082d903c2 0x248405a41018e7e 0x15944cb8d25095a)) (q (w 0x1144cc40b58e7e 0x9344c38989008b 0x88c112884b11c2 0x139c088887b1102) (w 0x19f405a89771de6 0x25e4080897d052a 0x263c0f181e10112 0x259468982d9037a))) (q (q (w 0x5c40678bef062e 0x25cc39f876712ea 0x254c4ae8099002e 0x88c1128044816b) (w 0x25e433e8111049a 0x6f44c781e30112 0x2fbc18b896505b2 0xa5400b89730e7e)) (q (w 0x264779887b1096 0x220447089871312 0x25dc4be84e71de6 0x29c05a87c70f8a) (w 0x254c0b8802b12ea 0x293a007c00f12ba 0x12fa015c64702ea 0xbcc07f851d0a36)))))) (q (q (q (q (q (w 0x159c0c989650eb6 0xedc5df409992a6 0x64a053c64903be 0x4060c380b58ace) (w 0x44600b815112e5 0xc6422986a30051 0x35344bc40298ee6 0x294029885b1a5a)) (q (w 0x108c6ad857110f6 0x1a43688595053a 0x90478387bd0f7e 0x9c4bb86e512e6) (w 0x4444b082bf002e 0xa44b28341067e 0x412029c00f067a 0x1b5c0058a29034a))) (q (q (w 0x10d417187130192 0x29404b84ad077e 0x1dbc21185710d46 0xd04029872f0ee2) (w 0xcf40148965067e 0x3c156811112c2 0x14e00b8973090e 0xfe2014c3630051)) (q (w 0x6a4329808d014a 0xbcc5678a530efa 0x21ac42d89b505e2 0x14c1be887910f6) (w 0x5c013897702fa 0x259415f875b0482 0x3c08889610052 0x4d458582e2804f)))) (q (q (q (w 0x61c5fc805100a7 0x1ef436b83450ace 0x108c02d8134820b 0x44e2cb815f02b2) (w 0x21e407f886b05ed 0x356c57c88270ca6 0x1a414e880f141e 0x14d42a2811300ce)) (q (w 0x25dc27389f90a62 0x1b5c2bb8097020a 0x9043de87bf0da2 0x1d6c372801712e6) (w 0x25d40888961057e 0xd0419f833d004e 0x3c4a9802912ca 0x143411a81ec8227))) (q (q (w 0x2a9425683b1086a 0x1dbc21185710d46 0x44c39787370ee2 0x3c00b8973019e) (w 0x9e19e8953004e 0x73a082c0290209 0x194c0468519014a 0x2b3c529877d0352)) (q (w 0x216c4da82f105e6 0xdf443c887b10d6 0x108a046c2bf0eb6 0x2eb43dc858d1762) (w 0xd140cb84711366 0x4162b382ad020a 0x119438987b703f5 0x1dbc21186a305b6))))) (q (q (q (q (w 0x41615681050ee2 0x25dc0be80270119 0x254c0148965020a 0x258400b89730482) (w 0x2584050800f0222 0x9e4bf800f0222 0x19426488710dbd 0x2e646c80b9178a)) (q (w 0x68c09a8b0b0211 0x195c499410580ce 0x347c33785d5044e 0x188c41041138eb6) (w 0x1b7c3f38d0b12f2 0x41403480651016 0x25f4211857100b6 0x4164b282bf0eb6))) (q (q (w 0x96c0de81df03ed 0x25ec03380510556 0x2ed433286590db6 0x29404b8105023b) (w 0x25943ad833f0682 0x2a7c2ca85990172 0xdbc06787bd0f7e 0xcf44be811112c2)) (q (w 0x41600b8973090e 0x18d44058daf1e31 0x48e4bc8e9f043e 0x29404b84ad15ce) (w 0xd042b88b0f12de 0x259421182bf067e 0x1d4c3b987710ede 0x4444b081050e5e)))) (q (q (q (w 0x25cc243897f12fa 0x4444b08e6b002e 0x39d4080859a820b 0x236418c806500c6) (w 0x6a443982f68283 0x120428c84d91162 0x234c3f385510ba6 0x1d6c00188131016)) (q (w 0x77c12d4143857e 0x8e20a2c66b1d3e 0x174c08989d10902 0xa64499880b0fce) (w 0x25ec0a282bb0efa 0x19c1a3829f0506 0x25fc3ad86b912fa 0x4d45858870828f))) (q (q (w 0x51c03281970dbe 0x46c3de842300b6 0x25cc2b385a312ca 0x4743df859317f2) (w 0x1efc3de897d0b26 0x51e4bf89650eb6 0x202c50781130fcd 0x3b3c22b8b668297)) (q (w 0x27e42a285350296 0x25c0a3897709ce 0xafc19f8341014a 0x25cc0a089650eb6) (w 0x4444b08003002e 0x4144ba897f12fa 0x1efc2bb87bd0d72 0x38540844105867a)))))))) (q (q (q (q (q (q (q (w 0x36c45464147845e 0x414735414b9252 0x25ba082c11112c2 0x12b41d88ae70246) (w 0x29404b89530ae2 0xafc19f83410142 0x1dc43b789650846 0x1cbc39b87530ee6)) (q (w 0x258400b8973020a 0x4164bf897d0222 0x25ea091c4f317cd 0x230c28f88710286) (w 0x4d425f80f51616 0x8e4212805b0902 0x1d6c2b380030846 0x254c4bb80b512ca))) (q (q (w 0x18bc4bc415392e6 0x51412d87af03be 0x25ec03380510556 0x2ed433286590db6) (w 0x3743f5811302a6 0x164c052809701a2 0x1ef43df86b90aee 0x5ac4be811112c2)) (q (w 0xcf45fc837502f6 0xcfc4ad897f0eb6 0x48c4ba80b512ca 0x25dc0b889530ace) (w 0x25cc082816702fa 0x16c0294113802e 0x2fe4089876f0846 0x254c4bb8567016a)))) (q (q (q (w 0x4140b3817102fa 0x14e00b8973067a 0x5c4b980b91cd5 0x39aa05cc3630ee6) (w 0x1ef43df80b90282 0x2344b2877306c6 0x258400b89730482 0x9c029897f0222)) (q (w 0x42436f40b9801e 0x16c09a8b0b10e2 0x1efc2c9811d0846 0x1d6c4be8bf90f7a) (w 0x6ac457410592ca 0xa4452e8d2d0902 0x24cc567837b0efa 0x21bc43587f710f2))) (q (q (w 0x29415f875b0006 0x2fe45a481048227 0x4d4028805b1722 0xafc08982f301ea) (w 0x48c4b289750eb6 0x254c4bb8567016a 0x5c40b5817b02fa 0x25f402980b902ce)) (q (w 0x25fc0888961004e 0x9e00b8973001e 0x9c5318b1f016d 0x5c4b9800f0f3a) (w 0x14e0a38100804f 0xd0414c8d511041 0xaec3ad82bf067e 0x25e474f86b912ca))))) (q (q (q (q (w 0x13cc09d809d0272 0xcf44bf89730962 0x3fa02dc9530b46 0x6a44e882f70902) (w 0x34b4411809d8356 0xe0c16882991016 0x24fc435888310c6 0x2de15f80031266)) (q (w 0xf3c14c8a0b0975 0x13a41ff897b0286 0x1204001896f07b2 0x1df433f88a10a26) (w 0x2dc52980171a3e 0xaa05cc9750eb6 0x1df474f80b903be 0x1d6c19f8341016e))) (q (q (w 0x16c4ba805312ca 0x33c4a980a5012e 0x4444b0801712e6 0x3a2405085a312fe) (w 0x25843ce85a30f96 0x14e00780270222 0x205c28988d50b11 0x35405d889b0b62)) (q (w 0x17345fd405b80e6 0x1fa440882f713a2 0xbda05cc7ed10d6 0x2e420c8a7f17f6) (w 0x25bc05389790386 0x1cc02d80e309e2 0xe0c567829d00d6 0x220c43187fb11c2)))) (q (q (q (w 0x24cc49f893d10d6 0xc00b89730482 0x25c05282bf0dca 0x12140e184d880b7) (w 0x25e471e8c730fd6 0x151429a866b037e 0x16c529877d0a62 0x33c25880a5012e)) (q (w 0x258400b89730f3a 0x25fc3ad89770222 0xa44b28341067e 0xdbc02987e112a6) (w 0x25ea053c00f004e 0x1f0c4e886d3168e 0x15dc2bc84b90a8a 0x1cc44d80e30b62))) (q (q (w 0x23841c1829d00d6 0x24fc49e88830ff6 0x258400182411266 0x1b944bf800f0222) (w 0x24dc300407389ce 0x1b63a1864500da 0x6f40368d7312f1 0x1b63be866b12ee)) (q (w 0x2d1c07184b909b1 0x1f0c369897b00d6 0xe0c14e889b0aee 0x1fdc40f88e110fa) (w 0x14d403682d110c2 0x1cc52985310a8a 0x25d427380a5012e 0xafc19f8341014e)))))) (q (q (q (q (q (w 0x254c01489650eb6 0x5c4b98241019e 0x25fc007811112c2 0x1f843728977067a) (w 0x284013836f00a6 0x14e007811112c2 0x25e441080a1016d 0x12b42798ae712ea)) (q (w 0x3a2405280971946 0x5c4b985a3193a 0x108c3a987370e5e 0x38f462f800a80d7) (w 0x12c4171805b0192 0xec41df89790a1a 0x254c2b884ad15ce 0x28405280971946))) (q (q (w 0xd0403589770fc2 0x1dbc4b28423067e 0x1cdc3a987730ee2 0xdbc06780530e5e) (w 0x258400b89730f3a 0x25fc00780270222 0x34244b74053867a 0x3a6c4bc844907ee)) (q (w 0x13cc2c8813b094e 0x2b3a02dc567029a 0x24fc4358863013a 0x1ae15f80031266) (w 0xac0a183d90c41 0x1df474f867f03be 0x25cc4ba806b14a6 0xae4bf875b12ee)))) (q (q (q (w 0xac2798aa500b5 0x208c05280970fd6 0x1d6c19f895b03d2 0x159c05a87cb12ca) (w 0xdd44a989771d12 0x5c40b5817b02fa 0x25cc3ce805302ce 0x9c0888961002e)) (q (w 0x254a015c97f001e 0x1dcc1b180a100ae 0x2584120808d12ca 0xac4bf800f0222) (w 0x24e444a83ec80a7 0x11241fb882112de 0x129c74d89790732 0x13cc2c8813b079a))) (q (q (w 0x1faa02bc567029a 0x26456788250352 0x24cc49f88bf10c6 0xafc3ad82f10006) (w 0x16e4a980b512ca 0x347c3be851902d1 0x44c179805b14a6 0x29415f875b0b46)) (q (w 0x254c05a8965012e 0x15a02dc01712e6 0x16c4ba84f3154a 0x1d6c06880d901ba) (w 0x254c2b380b512ca 0x59c0b8816b02f6 0x1e742d18e8900a6 0x4444b0801712e6))))) (q (q (q (q (w 0xac4bf800f004e 0x25940148e6a80a7 0x25dc3f0817d011a 0x4444b0802b00a6) (w 0x3c120836f12fe 0xaac6884029804e 0x3a015c1a300ca 0x852029c02914c6)) (q (w 0x20dc514861f005e 0x93c0fe88711a92 0x6b42f18bf504a2 0x2f0c5ea89a100de) (w 0x2a8c48a8f11060a 0x1cfc3b3831b06c6 0x41c0154057890e 0x745fa83c9027a))) (q (q (w 0x12b4627879909ea 0x3b9c1988c79152e 0x121c02b80a112a6 0x1d9c3bc836f019e) (w 0x1f1c00b89730e7e 0x36c4084402b92c2 0x15e0d18067026e 0x42c00581d118d1)) (q (w 0x15c02882ab01b6 0x2bbc28683b90e76 0x2fd4244810719b6 0x254c77383310f32) (w 0x14c4b0802b0142 0x1de43b3873f0f8e 0x33c4b980270052 0x3e007801706de)))) (q (q (q (w 0x9e25587510951 0xa63b980c31251 0xb82015c9090d95 0x191410d40538362) (w 0x122408c405783c6 0x814043405b8916 0xb8c1728b910406 0x98a035c1351616)) (q (w 0x1b62cd85270842 0x14ba037c7e11725 0x22cc21140738ee2 0x7f4036806f00e6) (w 0x101c1d8821905ba 0x68c286808100f6 0x2c51081030192 0x7840e984a9095a))) (q (q (w 0x4bc13b81871a26 0x384c16c832f0252 0x2366ea874705ae 0x2a04cc76f19b9) (w 0x554066409d8206 0x12242af8072814f 0x2fbc0988070816b 0x166c3dd87e108de)) (q (w 0x12ac6ea808d09ea 0x1cec33085670ae6 0x15c42af84230ede 0x1c63a3848b095a) (w 0x4b451080bf0a19 0x2de3a382d70ace 0x324510812d05ad 0x12b42558071016e))))))) (q (q (q (q (q (q (w 0xdac3a3848b1722 0x2de4478c0c80e3 0x2b943f086610f75 0x19c39d83dd00da) (w 0x2884709876f0192 0x7c04e800b0846 0x15cc6ea80b70d6e 0x4b42b8855f0ace)) (q (w 0x2763a384ab17de 0x15c42af83bd0845 0x1cec2f08eda8173 0x2ee3a384230ede) (w 0x1f0c03884a30139 0xb6439d806d0cc2 0x28843b780990192 0x2ec00481030846))) (q (q (w 0x157c2b387470172 0x344c5f7812d0ae2 0xef44fa873a80e3 0x2340354099895a) (w 0x741e4841d086a 0x7c16b831500e2 0x33200ec74705b2 0xb94243849f0076)) (q (w 0x6c405b836b1722 0x1d1c16c800900a6 0x36c4426406b8762 0x1ba04ec2e50432) (w 0x1cc16e84231166 0x1b4043812b1442 0x100c04e81fd0406 0x13d4281840909fe)))) (q (q (q (w 0x40c25485fb00ce 0x8c709808d1a26 0x375400e83b100d6 0xb6416b832f00e2) (w 0x122c04c401d8e8e 0x740ec85f70046 0x763a382d900e2 0x1c400e8d130959)) (q (w 0x7d4545401d8e8e 0x107421086b480d7 0xbc413787a680db 0x2dec5c8406f8692) (w 0x28ec2f8407185c2 0x2366ff890080e7 0xd4a04ec2bf1385 0x5243d440b78d76))) (q (q (w 0x130a05cc34b05e6 0x8f40dd40bb8afa 0x34634087828187 0x38ca06aca510ef5) (w 0x2dac17240d982e6 0x10bc2f840dd88f6 0x232a071c689049a 0x381c3de40ff8362)) (q (w 0x26c455641018ede 0x36fc74b4105967e 0x3dc07c8bf0820f 0x3de3b082f3157e) (w 0xe5c1c8819b06a1 0x2a0c519805e81f3 0x1524068405f8e7e 0x42e0f28e5081a3))))) (q (q (q (q (w 0xc15f876113a1 0x44e3238b528223 0x85a08ec5d71631 0x1df2091c03f0c82) (w 0x25c2094c2f313b2 0x25c2095c0bf0a7e 0x982096c1f517d2 0x8ec20e80fd01be)) (q (w 0x2bec42a8115021a 0x67c5898bd915ee 0x28a45e88a3d071e 0xd6451e40df85c6) (w 0x286207ec3970726 0x1f14530411582e6 0x4c600189bc825f 0x23a09bc1bd10b9))) (q (q (w 0xcc6f3408f83ea 0xc3c1a78ec28273 0x1f3457a89708277 0x1c546e183608283) (w 0x50e23780650c92 0x2e3a0a2c3291ad1 0x39c523414789fa 0x128c07940e78312)) (q (w 0xd6c3e487be8293 0x2f2c0a3414d8ece 0x1b8a0a3c03f018a 0x1d6c7624153850e) (w 0x57e475882082b3 0x1efa0b4c0b71775 0x1d04500416b8f9a 0x5ee185835482eb)))) (q (q (q (w 0x150455c88bb0935 0x25ea0bec39f09d6 0x182c1ed4181931a 0x64e305864a830f) (w 0x25ea0cbc60b07b9 0x182c2f141a18bba 0x69e30589aa8347 0x25ea0d4c6d312f5)) (q (w 0x18a44bd41ab8c4e 0x6c6315897a835b 0x25ea0d9c60b0dbd 0x18ec4bd41bf8c82) (w 0x7162ef897a8387 0x25ea0e7c6d912f5 0x2b644bd41d783fe 0x79e5b4897a83b3))) (q (q (w 0x25ea0f4cc7112f5 0x29944bd41ed9942 0x7ee6b6897a83ef 0x25ea0fecce912f5) (w 0x232c4bd41ff9c76 0x87e5a6897a842b 0x25ea113c9cf12f5 0x32544bd422b934a)) (q (w 0x8c64f3897a845f 0x25ea11ac60b10ad 0x372c4bd423b9ad6 0x91643a897a847b) (w 0x2d62125cedd12f5 0x2dbc4bd424f8c16 0x72630581c884a3 0x3082018c03112f5)))))) (q (q (q (q (q (w 0x48c4bd425f8c16 0x47608e897a8247 0x99a07fc0ff12f5 0x182c30b42638c16) (w 0x37e30580de84cb 0x54a0a1c60b0285 0x1c9c06a41538c16 0xe7c33c817d0e46)) (q (w 0xc0206ac5410c6a 0x3620bec64908de 0xad45c640d98afa 0x22fc4d78c7684cf) (w 0x2e247178b2484d3 0xb82136c3cf0e9e 0x75e0eb81e9173a 0x28f20f4c2470245))) (q (q (w 0x502137c38b1b0a 0x2e541ca414186b6 0x9d66628e6c84e3 0x6240cd83571749) (w 0x9fe5ca8ba484f7 0x9ec07982838072 0xe52142c49d04f7 0x3da143c38f0f1a)) (q (w 0x122c0ff4015802a 0x39da07bc24703e6 0x2e5473641ff8a9e 0xa361238b7b0513) (w 0x26bc0bb844d02d1 0x24cc646828f052e 0x1d5456586bf0fea 0x5a61e786330d02)))) (q (q (q (w 0x5de0df803f043d 0x1d7a148cc3916d9 0x191c4d442938336 0x1f040c381a8852f) (w 0x2c3412d41a989a6 0xa763248db68533 0x2a32151c03912e1 0x2f7c52942a7817e)) (q (w 0x4f4099853101ea 0x962099c2bf0eb6 0xc7c1c8425983be 0x9d40c042b38552) (w 0x7e458b8a468303 0x9e44b442bb8312 0x1f4c15b80f884f3 0x1f1413c40f98622))) (q (q (w 0xb0e27f897684f3 0x25da163c7d512ed 0x1f3c4bb41998332 0xb3e2b28976859b) (w 0x25da168c50112ed 0x15b44bb42db8fae 0xba62b3897685bf 0x25da176c56912ed)) (q (w 0x158c4bb42ef8ad6 0xbe6232897685ef 0x25da17ec59112ed 0x11ac4bb42ff8b1e) (w 0xc0e23689768603 0x25da182c5b912ed 0x119c4bb430788e2 0xc562dd89768623))))) (q (q (q (q (w 0x25da18bc5b512ed 0x13cc4bb43198b6e 0xc762ab89768637 0x25da18fc55912ed) (w 0x62c4bb418d831a 0x67e0cf89768317 0x25da195c5c312ed 0x17144bb432d8b7e)) (q (w 0xcc62d1859a865f 0x11ca19fc5a30b39 0x168c23c43418b46 0xd162d184748687) (w 0x14321a3c5a30fc1 0x168c28443498b46 0xd362d1850e8697 0x1f621a8c5a30a0d))) (q (q (w 0x1d2c4c043538b46 0x9e63e9827886ab 0xa2133c19b04cd 0x1d3405d402986c6) (w 0x2e63b080b88177 0x4a2037c76100dd 0xbb43cb41298eb6 0x2bc412f87c086cb)) (q (w 0xe441c982b7054a 0x5d619187c902ea 0x97e360828f0df1 0xa3e295852d0e75) (w 0x2a4a1b4c76b1849 0x1da44d0873d0ed2 0x99e133827e86d7 0x25a213fc32305a9)))) (q (q (q (w 0x2c8c0008961197e 0x2c8c000896885ab 0x134c1ac833e86db 0x25d4133834d06e2) (w 0x1dac39b82c71c96 0xdce0c3896f0ece 0xdcc72a8e1f12a5 0x47459584350782)) (q (w 0x2a144be8607163a 0x1cf4536836d184a 0xdac591876b0e6a 0xb1c1b2411d85aa) (w 0xd960f1811c85ab 0x36e44a981950279 0x10d41338a41015e 0x35c421f843b0766))) (q (q (w 0x75400583690e6a 0x4741b5897303ca 0x25d2133c36512c2 0x25bc4be8e4b164e) (w 0x70c3238645040e 0x7940ea800b04ce 0xda408e8b2305aa 0x8c61238230823b)) (q (w 0x18841238b2707b1 0xca41b58e9484cf 0xdb41b28a85023a 0x2ae0558f28823b) (w 0xcfa16ac75b12cd 0x1ec4388433f8a52 0xc5413843658e2e 0xc042094315860e))))))))) (q (q (q (q (q (q (q (q (w 0xda608e8c568603 0xdae0c6819f00cd 0xdb620e84210d59 0x91c1f182ad0425) (w 0x67c07e437383b6 0x327c25f4375972a 0x50e15c814286ef 0x9165b280bf0489)) (q (w 0xde639f82cf0f21 0x2fc29f810300cd 0xdf605f829086f7 0x7ee1f1824703f5) (w 0x38b213fc74104fd 0x8ba1c0c6890cea 0x2ab2117c24702c2 0xf8c35c83cf19a6))) (q (q (w 0xc521c1c7170e26 0x2e8c72d431585b6 0xb0c1e44393972a 0x1d1c0028d25095a) (w 0x24c46d182bc872f 0x584245827d15ba 0x7cc11881c301ee 0x24d44e340f7848e)) (q (w 0x111402e41f38a92 0x37c2118c0870e2e 0x71c553427d848e 0xe7616d83748737) (w 0xadc1ce82db0721 0x63451e8390873b 0xe8616380fd06ea 0xe8e01f850301e5)))) (q (q (q (w 0xa5a1c0c0130701 0xa940c4429783ca 0xeb645f80ba8753 0x16821d7ca27178d) (w 0x107417c832b02ca 0x7d41e780dc85f3 0x62c03340dd81ee 0xf0c04643b3833a)) (q (w 0x852046c74303ca 0xed60d086591e52 0x84415d803904e1 0x150c2288a1a84e3) (w 0x25cc4ba87610afa 0x26044a9896f12ca 0x25f21e0c95f111a 0x25ca1e8c23b0302))) (q (q (w 0x12b41a843d785a2 0x1ce439884370622 0x24e46ac898087b7 0x25fc33c85e911d2) (w 0x18b412283d112f2 0xc1418b8791043e 0x6841ed86b10682 0x94410a85c90e62)) (q (w 0x8ec0c0824702ee 0x9460cd80f3048a 0xb4418b81351d29 0x107c21083411616) (w 0x244c07982510dc2 0x8c005801b03ba 0x8ec0c0827d02ee 0x7b40cd8065037a))))) (q (q (q (q (w 0x39b41ad82e5017e 0xb1a128c247160a 0x3a5433e81451532 0x25e44b7897312ba) (w 0x124c0f3874912fa 0x51611d818102ee 0x8f41428e650f31 0x3ca142ce6d0e7e)) (q (w 0x11444b7430585a2 0x24ec47b86790de2 0xb54410431792fe 0x25e418b897f1ab2) (w 0x5dc07982d107a2 0x87c316824504fa 0x19643318145050a 0x3fc35c86e10842))) (q (q (w 0x2fc12881d1038a 0x39b458282e506b6 0x6f411d8181048e 0x7b40cd8065048a) (w 0x3fc1be898e81ff 0x9d410840ff84ea 0x3fe123823b01fe 0x1cec3e184890661)) (q (w 0x236046800a828b 0x1f0a0bbc5210661 0x1cd42ec83530366 0x5243038177050e) (w 0x2361688743011a 0xe2c67a80391b15 0x52607f833d172a 0x9bc17380e90421)))) (q (q (q (w 0x7c415087dc8303 0x18cc35f81490302 0x25cc4bf83cf0eaa 0x25bc4ba898112fa) (w 0xb3416d82d1058e 0x2320a4c0ff081a 0x2cfc4bc864513b6 0x66e51e821b12ea)) (q (w 0x1f34335808d1d3d 0x231c05d89810efa 0x383c3bc819b11f2 0x25d41e782691266) (w 0x28f410d862d046a 0x2340c9419b89ba 0x66c4bf87d30f16 0x86c1c7896f06a2))) (q (q (w 0x2fc06080e9147a 0x7e40fa82e30166 0x3fc58d818103e2 0x30e2046c14901ce) (w 0xe2c01c821105ba 0x492046c08d172a 0x36ec24d86bb0d82 0x22fc4d788b9097e)) (q (w 0x150c06889331272 0x1f244a9895d12fe 0x844c0804b009a 0x1a44bc8407198e) (w 0x19c6f48e5112fa 0x3040058c17147a 0x7d407580b3017e 0x39c26e81f103f2)))))) (q (q (q (q (q (w 0x51c11a8a27007e 0x289450f847d01fe 0x9bc1084125811a 0x236046803f024a) (w 0x49613782830421 0x6241498ae301d9 0x236046812503f2 0x23f2076c3a90575)) (q (w 0x3612092c0c105ba 0x3f41388a3d070a 0x4920a4c08d01da 0x2360a481f9011a) (w 0x49601f8a2701e1 0x3b4046828301d5 0x172c3188e38811b 0xf3c5c48e2f01db))) (q (q (w 0xafc03480148293 0x254c4b2833d172a 0x1f4c02780f9072a 0x21cc473820112fe) (w 0x2ec4be88c91182 0x39c0608a3d1c96 0xb444c78961079e 0x368c4bc814912e6)) (q (w 0x137411a8975017e 0x3fc0de82910166 0x7744ae800d04f6 0x7c40824015811a) (w 0x25f40c9867d1c12 0x257400a89810282 0xf7c0de80ff03ba 0x25e44ba80c1147a)))) (q (q (q (w 0xa4405f808d1b46 0x60c04d8952802b 0x25fc36387d3009e 0x23341008c670c26) (w 0x320c46088c511ce 0x2fac4c0857d0176 0x74453b895d0326 0xb4400a800b034a)) (q (w 0x172c318814912e6 0xf3c4b08da312f2 0x3a44ba8235131e 0x28f413d84dd01ce) (w 0xa4405980bf0182 0xf7c04681bd01fe 0x26e0c480ea802b 0x5600a80c50521))) (q (q (w 0x9ea04dca470135 0x387c00a896f0a06 0xdf44c7896112a6 0x13944c040bb811a) (w 0x2e541ad82dd16f6 0x1d6c343849681cf 0xc944bf895d0a82 0xafc0738ec30652)) (q (w 0x30451e813b12ca 0xfc0de809b075e 0x25bc0a3823512ea 0x172c4c78961002a) (w 0x2341be8da312f2 0x25cc05d819101fe 0x25bc05d81910746 0xc7c2114015802a))))) (q (q (q (q (w 0x244a046c79105da 0xc1c0c9409b8036 0x236163808c8177 0x7d4047816115b9) (w 0x3a60198e02811f 0x1f0c5f1876f1619 0xa7c40440f984c6 0x4ee3a28dc881ff)) (q (w 0x37e20a0c6450271 0xd920a3cde9010a 0x28ec72941818bfa 0x1340124183956a) (w 0x1d6c0af85e68313 0x57e31785cb0cf2 0x107c21e80550531 0x6463a08dc880ab))) (q (q (w 0x45a0cdc01512d1 0x574294833f151a 0x123c1bd80951c8a 0x576673840d018a) (w 0x3c202ac0550789 0x2f22078c039033a 0x19c0928165030e 0x7e412380f102ae)) (q (w 0x25d4062840d160a 0x3cec5ab40f194ce 0x2c0fc8dc902fe 0x2934399848f160a) (w 0x369a092c975018a 0xb246e480350eb6 0x259440289531c4a 0x44c08a8d1722)))) (q (q (q (w 0x1374078819b018a 0x15dc4ba8d3309ee 0x49426d803314ce 0x29340058975018a) (w 0x57201ac975018a 0x299c01a8b2703f2 0x34cc27e810f12ea 0xbca01ac975018a)) (q (w 0x602062c7290e42 0x5f460b846f15ba 0xf0c0f2802081e3 0x5f400f8c16821f) (w 0x7546d48970803f 0x84403c8970824b 0x55e01981e5021e 0x57601f8a270601))) (q (q (w 0x7d40dd8e4704c5 0x2ee18180ba82cb 0x21a0bfc19d0ebd 0xaac702804d0176) (w 0x21c1cc80488177 0x2fc005804d004a 0x1374031806b0556 0x9a444880eb0093)) (q (w 0x18cc01a83cf09ba 0x8440f88a7112fa 0x3aa0c0c2ab03be 0x25bc00181810166) (w 0x2fc0754181944e 0x1ac0c080bb0016 0x3aec54d40bb80c6 0x258407980bb048e))))))) (q (q (q (q (q (q (w 0x1ac5be80fe8177 0x1ae05f80c100ce 0x2ec00089711301 0x29cc5c889808177) (w 0x6740c5800100d6 0x34d45c4406b8176 0x2a6c4b840bb879a 0x920c0c00903ea)) (q (w 0x1347028b8d080a 0x44c089710556 0x2242012c01512d2 0x3ac059804904d2) (w 0x38143168033005a 0xd41e784b1046a 0xf64019806b123e 0x25a4000898112e2))) (q (q (w 0x25bc01a84b1002a 0xc4c12180548093 0x124623813b0312 0x2a6c15581f1048e) (w 0x25a4000898112e2 0x2c0ee8033002a 0x602012c00b004a 0x25a400089810546)) (q (w 0x2f844b84049802a 0x44c08025017e 0x96024801512d2 0x382c48d82c50399) (w 0x2a444bf875b015a 0x25f44bc85cb015e 0x90410d8c170c8e 0x8d41558a690112)))) (q (q (q (w 0x25942588ebb048e 0x25cc2a1803508fa 0x254c0ce80391456 0x9405f810904ee) (w 0x44c082a712e2 0x1f6a02ac01512d2 0x28ac4b9805503b6 0x9dc4a989710072)) (q (w 0x25a400089810212 0x15601280bf002a 0x2fc01c835101dd 0x26040128971033a) (w 0x12c400a89690002 0x285c12d40ad806a 0x6060ef87430436 0x23cc4bf89b516bd))) (q (q (w 0x25e41e48b3f15de 0x10843b8823f0302 0x122c5108117083a 0x254c02a896f015a) (w 0xe4155819d00ee 0x25940f8824704ee 0x3aec084897114d2 0xd400280bf054e)) (q (w 0x544b480011302 0x108a02ac0250092 0x1f143508bad1b9e 0x8434983bf066e) (w 0x64c4b88083009a 0x9dc10880e9048e 0x90c01981dd01fe 0x3a61558970815b))))) (q (q (q (q (w 0x25a40008981015a 0x17940128049002a 0x40748980815b 0x25fa074c01512d2) (w 0x258424d8a630a9e 0x2cfc47980af116e 0x3a410881f1048e 0x25cc23e84e1073e)) (q (w 0x3fc13b8953006a 0x1c045f140e9804a 0x320c0c985770f7e 0x2cc0f882471c0a) (w 0xbd41b1806b12e2 0x2b41218a8d0ee6 0x260401a85e501d2 0xcc00a89690002))) (q (q (w 0x25c2035c96f03ba 0x44c0810f009a 0x387c019801512d2 0x1ac4bc813b12c2) (w 0x77407f827712a6 0xd0a035c0250066 0x37e45388a2703d6 0x25e41408647028e)) (q (w 0x1ac0f481970066 0x12c4024800b03ba 0x57c4b240ad806a 0x6244bf83130732) (w 0x2bc4b08a63188e 0x25a4000898112e2 0x3fc13b8953002a 0x1ac0f480250066)))) (q (q (q (w 0x2b4024800b03ba 0xab414e402592e6 0x840268066815b 0x9428183b91afa) (w 0x3fc03580ad12fa 0x154005803303ba 0x349c01640258092 0x32ba024c5030772)) (q (w 0xce41a3839907aa 0x64401082d312fe 0x1dc4a980af12c2 0x1b940008981031e) (w 0x25a4019895d052a 0x13631785cb002a 0x12fc24d85a50df5 0x2cc45f87f91222))) (q (q (w 0x3ac47288ed11d2 0x15623e83990bce 0xd1c014810d179d 0x25840c882d30672) (w 0x254c10882dd015e 0x3ac010804b00f2 0x544b480011302 0xcc00380050dca)) (q (w 0x137c0268055009a 0x172c317804912e6 0xa540a389790cfa 0x65c11a803312ba) (w 0x25a401a84b103d2 0x44c08971002a 0x3ca003c01512d2 0x1c5138971033a)))))) (q (q (q (q (q (w 0x544b480011302 0x174c39640078066 0x22143f385170582 0xfac6c3844d0ffe) (w 0x25ac1cc849b013e 0x394c4bc80af12a6 0xf3c2588235001a 0x9b202ac47d0c66)) (q (w 0x4ec0c889791d3e 0x1544b0406b806a 0x225c46680b700d6 0x231446388b711ce) (w 0x2cc4b98b891182 0x3cc07584dd05a2 0xcc372895d019e 0xd41e784b1046a))) (q (q (w 0x94003896f0c66 0x19c45074055833a 0x261c579825f029e 0x24341bf85af1312) (w 0x5e4134887911b6 0x12c07589530166 0x55c08781f100ee 0x90c4b0818312f2)) (q (w 0xa54000898112e6 0x12c411a80690066 0x25a43198035079e 0x1f6a035c451002a) (w 0x1344a989790276 0x12541a88d4f031e 0x257402a891f00d6 0x9400383d912de)))) (q (q (q (w 0xbea026c0350962 0xa541cd80d5122e 0x257433e801512d2 0x1ae43d74055804a) (w 0x25fc10a89650eb6 0x12c40c8824b05ea 0x25a40008981006a 0x18b41238005002a)) (q (w 0x162035c03303ee 0x1540358e9505de 0x18b44b78295092a 0xcc108808103ee) (w 0x257431089790cfa 0x1c1ec822b0846 0x46401a84b1004a 0x2604026824705ea))) (q (q (w 0x18c00a89690002 0x38844b94055800a 0xf64115842300aa 0xd42588025000e) (w 0x544b480011302 0x134123821100f2 0x1cc55a40558066 0x25841688399038e)) (q (w 0x25cc121802d0042 0x19f4019801512d2 0x12541e28020805b 0x1e402a841d005a) (w 0x8444bc862d0102 0x134123862103ee 0xf644b7803312ba 0xd42588025000e))))) (q (q (q (q (w 0x19f46b08a54800f 0x25bc37289790326 0x260400389708043 0x1e00a89690002) (w 0xd7404c85f30f31 0x86c2a4897912fe 0x2044fd87710306 0x149426e82d102ce)) (q (w 0xccc4b0833d022e 0x3bc075896f12a6 0x4ac11b82e31442 0x2fc1538d830916) (w 0x25740fa82470016 0x26044b8803900c6 0x25cc00a89690002 0xe6444b8cd8805b))) (q (q (w 0x197c06e8607118a 0xf3c598876f077a 0x176c5ed8743046a 0x247c17a8211048a) (w 0x25c401c8217159a 0x30a026c0350962 0xc1202ac1c50456 0x1b944b78193009a)) (q (w 0x2b3402a82110102 0x12c44b88039042e 0x260470982f5006a 0xe8c00a89690002) (w 0x84475d80810016 0x25c401c8973005a 0x544b480011302 0x10cc768803a805b)))) (q (q (q (w 0x1d946168953074a 0xafc4e880b1015e 0x1fe447285cb00d2 0x23bc428824d11da) (w 0xee33e81c71ca6 0x26041538f3905e9 0x13600a89690002 0xb6416987410671)) (q (w 0x44c0800b0256 0x166026801512d2 0x2cc43dd84210661 0x1d040dd8165068e) (w 0xb641d787310e5e 0xe403180350962 0x25c4096808103ea 0x8401d896100b2))) (q (q (w 0xe414a86e50bca 0x11f4000898112e2 0x25a40268965005a 0x12c411a895d002a) (w 0x26d40ac406b806a 0x2e2463188c106ba 0x197c1e784e1078e 0x191c598896f083e)) (q (w 0x4b40928bdb0166 0x44c081f5149a 0x12544ae801512d2 0x8d40268965005a) (w 0x1ac4bc80350962 0x2fc403896080d7 0xe4035800b00b2 0xb4000898112e2)))))))) (q (q (q (q (w 0x2a016c01512d2 0x48c75d83d900aa 0x384c026802d048e 0x260401a84b1000e) (w 0x9400a89690002 0xccc78f8e94800f 0x1e441888eb0805b 0x1b9401682df0656)) (q (w 0x1663ad87ae80ab 0x25cc2248d651641 0x15416f873f0656 0x19f44b48295033a) (w 0x25e44b7863512ba 0x4d202ac1bd005a 0x79c126805b0086 0x25cc48c873f10a2))) (q (q (w 0x63c4c5839b156a 0x1644bf802d00aa 0x6f414a896f0c6a 0x19f4031896912ca) (w 0x387a016c95d12f2 0x10e4a983331e3e 0x214447380c5184d 0x144446488c110e6)) (q (w 0x3d458580b10176 0xe8c09a897309be 0x10c08d898b0656 0xc03481bd052a) (w 0x25744bc867d12ca 0xd7c77b8a4d067a 0x6ac01c821900f2 0x73c3dc802d037e)))) (q (q (w 0x1ae458987b10f6e 0x25c46d18961042a 0x26040fa80350962 0x6d400a89690002) (w 0x48454e89528087 0xcd43ad8129147e 0xd7c03c804312fe 0x1ee401681bf0432)) (q (w 0x1ae43d887b7039e 0xa5401a84b1042a 0x25c401c8063037a 0x19f44b28961057e) (w 0x7d44ae8da312f2 0x2604589833d036a 0xb600a89690002 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040449),(1,974901),(3,11007107185),(7,140192095076377),(8,229263006490749),(10,1581209),(11,5704785945),(12,38388006927212796845596708),(14,140202028212381),(15,72845197114707433351159941),(16,4624884615219271636321166684758061),(17,108312969625746),(18,1417369),(19,73753109104161951946784925),(20,9445881486460151152794),(21,38085295888491165784457232),(22,3772973896683251838897392788054118),(24,140203907399782),(26,1253462),(29,18361820523360536721853585900573573830842052378669),(34,262470491963549727315772719117),(35,1139510219110883377),(36,64382716377393483383636101),(38,12550611076),(39,140754468479133),(41,12752036003),(43,1085493416425816200),(47,1153060609002741948),(48,222654191878160),(54,1135037413527871660),(55,115464000900497403604779055),(56,140203907424422),(69,12618104419557713690643),(70,76473782561670217231507552),(71,132506722279587),(77,7674638258918038577285),(78,11363649245406799765549),(83,963858841145106578),(84,16443154532),(85,75566866727932973387784373),(90,9408839397119966290074),(92,115464000900497403604779039),(93,103370500128854546074755157),(94,9003096604688644874404),(104,14020088508101597437981),(108,38388006895680451890094105),(109,990895282651873425),(111,12656169764709910736628087195541683420816703282238594959376487),(113,881503981245039526144649830436),(114,16174489702),(115,4077242232920929179234605413883989),(118,13134545706773861965860),(120,42374031000832070149453341779939278993),(123,1126025815219765350),(124,77077876437491572830167143),(125,1053962173867958469),(126,140750441906336),(128,9445881517800460796094),(129,115459392512147),(130,32644797613785567904186404),(131,38388006913699798202171437),(133,1044961020584534149),(134,122606016749714),(135,1031441422052556933),(136,15237582615918338859061),(137,1062975419631042693),(138,21103969179240354177017323686073704473),(142,16980599013),(143,4787228079226556281432398797979805),(147,37783433377474536360288301),(151,9408979022454189818076),(152,68629447701095923240831981054618386436),(153,465513817596995780345328001077),(155,49872876095098710397460530),(156,1044961019443748997),(160,1085493416090083461),(161,9445877012549283749991),(162,42374213572231784962839690193640079457),(164,2393579379407613862448666138411030),(165,1148535565274398872),(166,140204712902849),(168,14295670957),(169,1144045712696664167),(172,1711436585461309485),(174,8892375589155761234016),(176,1360031),(180,2576175540341064595621390676729901),(181,9408965510004764844222),(186,9408978994413220307047),(187,1004424227301081185),(189,1148524020402397338),(190,1085478024404041873),(191,118757524643936),(193,279805582445030211018172047405),(194,106114550341789),(195,13423403111),(198,106113677910112),(201,1080992018976014439),(203,14362927207),(204,106113677893728),(206,88520954880096),(207,106113677795424),(208,15772442726),(209,1053967672365301863),(211,1053967672365326439),(212,5192928280800835131516560806052030),(213,1044959371652808806),(214,1071984267951915110),(215,130869835760325128897200163),(216,1071980969417031782),(217,1080995317913337959),(219,128654404575399),(220,8818602109914232160396),(223,15638012006),(225,15638241382),(226,15235047526),(228,5192925808548235067928442960199783),(229,107598382906348209667743789),(235,115460975796603853854392422),(236,134705745281126),(249,37782916796577929780002845),(253,16175161446),(254,8560307183028459061350),(255,2535603289261842384427231020949533),(266,1071980970490773606),(275,127556637712486),(276,10994993612947357794347),(278,9003002017000365564103),(279,16174350438),(280,348489191426448071479779545414693718917252),(281,6641399885817031630873),(282,14362271847),(283,14295670948),(284,70730203705302985696591888),(286,1139544861915627622),(289,14295670917),(291,1368166),(295,1067478471247413351),(300,8707894630471481794730),(306,125359560679527),(307,125907504357478),(308,8376927351593282970459234346778646),(309,77682892889250832248914078),(310,267426182052135883570458206230),(316,17249050865),(318,12953542758),(319,139101174407332),(320,7969898772229077925988),(324,12953190502),(326,132504641609830),(327,134155586986139),(331,1099004218328031365),(333,1022571721747150195846537592854),(339,140200283152531),(343,8707732492637753811089),(344,72845197092188885391384712),(345,1153027620231094445),(350,72544109330914749225156772),(353,119311307448416),(355,141304224292960),(357,96722035251735690643750960),(358,141304358510688),(359,139103053717600),(360,119311307055200),(365,141303418986592),(372,121510330343520),(378,17114292390),(379,121510330736736),(380,5192925804920682764767018081321056),(382,140202699579488),(383,122610244640864),(387,132505178087520),(394,8892308039559061831776),(396,141302076940384),(397,119311441764448),(398,121510733455456),(399,139103053766752),(405,9445732885816805687392),(406,8191345279406278180960),(407,9445732883617782431840),(408,1004422578033639521),(415,1144036911503073377),(417,1080978823225409633),(418,941364485729419361),(420,977398780306587745),(421,977398781111894113),(422,977397680794959969),(424,977398781112287329),(425,1157564759124344929),(426,17046626407),(431,1044940128051798161),(432,9445818463005349118097),(434,77077913394053207259865264),(435,16376438965),(436,1153060609002873052),(437,106114550341728),(438,1135039063399366875),(440,14429962372),(441,132503299268710),(442,1153027620298260576),(443,56826890406610085796028151591042465796),(444,9445872513899808071776),(448,4021845121112090124306),(449,2854823456830076599438489555228681942690504740),(457,14429986960),(459,564567156693471053442960220256),(462,132504104697952),(464,139101174464608),(469,25390246441303525124358148),(470,124826276785102732720128022),(471,110511657263200),(473,95668317397088),(474,75566866804504612278943846),(478,1148547112965415122),(480,42207329826773290233148096014011187297),(485,1067478470241067140),(489,38388006927212796845662253),(491,119307280056404),(497,16175145062),(505,71333744593204226374762653),(509,15369412772),(520,574473094970082794893888233608),(545,604179122219715905401853943978),(561,869290396399083545),(599,106115020128413),(601,124826276857169123925016614),(681,37480611550193828399513628),(724,954832948380311639),(765,73753072170139758412529829),(772,1062977070777794724),(784,15369551974),(796,1139516821280825369),(822,1044945627422122150),(855,1135039063399366828),(859,73752887684684622807498917),(887,16980074677),(978,95118897062021),(983,37783433377478385121165360),(1006,272378244514514779922241994774),(1013,218255339962372),(1016,217706389553168),(1017,224852409729028),(1018,38388006967749042185756720),(1020,3514709),(1026,707149264204210312),(1030,124825391170226766032961571),(1046,15052948535398095282194),(1052,224853684928537),(1053,1482852),(1061,3416365),(1064,3547437),(1065,1044945627421900945),(1070,38388006873144859285667876),(1077,3383611),(1081,3547451),(1083,1139532766214004890),(1089,3547457),(1101,12986944728738331762705),(1102,8670987623278172209315),(1106,224307486343244),(1107,2535581006038903792679724853280790),(1115,3416405),(1118,38388006913677255932002349),(1119,3383639),(1123,3514711),(1136,3514721),(1139,3416421),(1140,3449189),(1141,3121509),(1147,3481969),(1153,1541609220404164652870729489031172),(1167,108858161438793),(1168,1099008615502201037),(1170,8449599696438547857609),(1172,140200283291802),(1176,11879686302),(1201,17047404663),(1208,17114013840),(1219,106389051204313617468227613),(1223,12148056210),(1226,208915598770235),(1228,3911115109376611991556),(1230,9408699769036628918428),(1232,139103926198485),(1235,146090828943001078585324863492),(1239,3383655),(1242,3416445),(1245,1607820805260312608),(1247,1085495064686436497),(1250,208915733127260),(1252,127556839284902),(1254,4686036006804967432240),(1256,15237560108916392214578),(1265,49872802294623164569395273),(1270,3383679),(1275,972895731307823254),(1276,37783433305411993916342304),(1286,73752592527772243260129432),(1287,3911115109377417396240),(1288,7464206541237527728241128952430622),(1292,2576168112700238546999185020272672),(1296,117108324352147),(1298,119310501748820),(1300,118209178165392),(1307,1098999270056067285),(1308,70126110063690805182267524),(1310,12953460894),(1313,12819243169),(1316,995397782834741403),(1317,1153061709118554305),(1318,1335446),(1321,208915598639163),(1322,32644797613785568709779494),(1323,1711436586065633325),(1324,1711437685778587693),(1329,16980025517),(1340,3137917),(1350,17114292374),(1357,779214004799283336),(1360,8449577170192731324580),(1366,13134568225872584187940),(1370,111225344823623436009480237),(1376,103367511432038939215175702),(1381,208915733127276),(1390,16174686366),(1399,139102919499972),(1401,111225344855152483302449200),(1403,1126006022332702874),(1407,16978968604),(1414,128655344099495),(1417,1556643),(1424,107598567396306945705582628),(1427,14429765779),(1430,15369470133),(1437,106389641527147772021833753),(1438,2361403943108284235792),(1439,13208332683068834390054),(1440,14362632344),(1441,37783433377477285340905520),(1451,14160674900),(1455,1711436584387567645),(1458,1228902),(1464,14093884498194169839678),(1466,103367511445551387431854150),(1468,1044945626281066641),(1469,132504641388689),(1471,10201243701),(1480,17114325136),(1481,9445881515600564961454),(1482,12953575568),(1484,9445602263832204599433),(1485,14094388902452215595070),(1488,139101174472732),(1491,94905178327221624293965869),(1493,77380144857965713075601581),(1512,14429962399),(1513,972895731106496607),(1516,14429962387),(1521,140203706269883),(1525,1148550409084076192),(1527,14295728309),(1530,139104127500461),(1540,1080978822957408400),(1543,12953493677),(1547,1085478022793167006),(1548,14093884491596093177915),(1549,14093884482798926413883),(1551,34156213151735780800331821),(1554,139104127590618),(1561,141304359002208),(1563,132504641372318),(1565,8560226109437932511365),(1567,14093884494344469569567),(1569,14093884496544566927454),(1582,17114341542),(1586,12618036868861838139465),(1587,107598235323386771469148165),(1590,17114341526),(1591,6369374850604339645513806182055954),(1601,255046177048825342514161827862),(1625,2292179711696774707174586888618009),(1626,619035913221158133936417915026),(1627,626473226191728028211454902437),(1631,139103590424757),(1647,10469679129),(1658,314473646385417427663358246950),(1662,13134590746619634556964),(1670,9482702919763586662558),(1671,106390084249006641569308697),(1673,14295916725),(1691,32040113316027771239383056),(1707,4686036006804967432228),(1708,1711437685778686053),(1713,14056991008397483425854),(1719,17114063001),(1737,14228324405),(1744,118757524660360),(1745,15369281682),(1748,127554490237073),(1752,117658147291287),(1756,106114550227088),(1757,108203214796077944535818278),(1758,14056991003448674394150),(1760,37783433305411993647423513),(1767,9445872506202085826686),(1768,7121298999746992914589),(1769,7121298999197237100701),(1770,117110941851805),(1780,125907571703941),(1781,17114062995),(1784,12953542822),(1788,1031438677367636101),(1790,1098999269653250195),(1792,1044961021926809733),(1796,127555161342085),(1797,4612235519711247114276),(1798,1067482317055287450),(1799,304564685535939171768556896278),(1801,2089135),(1804,37783101313559911037378585),(1805,73752887684684622807498884),(1818,14093884498194169970782),(1822,14611532742964030513249),(1826,122060220711059),(1827,132502292562056),(1828,14056991003448674074683),(1829,4685981958111478079561),(1833,13134590743870720876589),(1835,1532079),(1844,1044931882184392850),(1845,10469416985),(1846,1556582),(1853,9408924974309583626430),(1860,141295700803680),(1866,14228553884),(1867,14093884498192760496190),(1870,604187283465253110511008628908),(1871,138554573095021),(1885,11141324947),(1888,16980082869),(1907,121504357056540),(1908,57733144700127760042049676),(1915,127557375934609),(1925,9335178527112789926098),(1927,73753109104163051458412701),(1928,1148552060566388923),(1939,208922041360443)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1453877 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x19f4136818307ad 0x11f401d404389ba 0xa54021896f144a 0x220c165803b8006) (w 0x2cc0168cfd11de 0xd45898a4d067a 0xe44b281bd052a 0x2584000898112e2)) (q (w 0x25e433e801512d2 0x25ca016c95d1b46 0x60c057896f0092 0x63c4a9819d032e) (w 0x21fc47b8ab48087 0xcf40df837f12de 0x10c1238e6d06be 0xd42588167033a))) (q (q (w 0x26044b88039052a 0x10e00a89690002 0x9340bc816f1205 0x239c1bf80e30492) (w 0x2464487888310a2 0x19f414a8635156a 0x27c11089a68093 0x21441bf824902de)) (q (w 0x103c05d88c91106 0x25bc0df8a251dee 0x1a414a80350092 0x44c089710072) (w 0x19f4001801512d2 0x39b419e824709ba 0x89421985528093 0x924126849b0a26)))) (q (q (q (w 0x21443fc87791582 0x23bc4768335117e 0xe7c08d8ee911ca 0x25cc74a847d1642) (w 0x1241d782d112de 0x2cc26e803b1cda 0x6c02180eb01e6 0xb40058023001a)) (q (w 0x25844bc80030cfa 0xa5401a898f1b46 0x25744b28007037a 0x26044b88039004a) (w 0x6e00a89690002 0x38c4c386bb0089 0x239c4708dbb049a 0x22044d7880d1096))) (q (q (w 0x6741bf887910f6 0x368407584dd02ce 0x6f414a867d0c5e 0x3aec0f8808912ba) (w 0x8d405f880512a6 0x292465b40238962 0x25fc2458a210ece 0x26d405780d112e6)) (q (w 0x26040bc837f10f6 0xb64a982950002 0xccc016819d01d5 0x8c4bc81e312c2) (w 0xb8c4028247067a 0xe400d80bf1d76 0x260401a897100c6 0x25a44b280070002))))) (q (q (q (q (w 0x6e012895d002a 0x25bc61d84490df5 0x19f447481051222 0x25e40cb862f1ca6) (w 0x7c4123820712c2 0xbd4026898f1b46 0x1c0de801b054e 0x260401a84b1052a)) (q (w 0x257400a89690002 0x11bc61d4007804a 0x1f1452b897e8037 0x9a42bb89330f7e) (w 0x260448f8c831c1e 0x12c40cb82350002 0x432011c631079e 0x1efc01480870096))) (q (q (w 0x25f47448307033a 0xa64c083630ee6 0xa4011814112f1 0xae40cb801f12de) (w 0x7c40fa82470066 0x1344b880b30182 0x1dcc15382f506c6 0xd42588a8d1cae)) (q (w 0x544b480011302 0x86a00fc97d12ba 0xe415c80bf1b46 0x44c0897105c6) (w 0x8e322801512d2 0x20c14785f506c9 0x28843a180eb022e 0x20146d180ef06a2)))) (q (q (q (w 0xe415c82dd0436 0x12c44b8802300c6 0x25a40008981006a 0x391a014c645002a) (w 0x3aec6d1800b0066 0x3c2016c645011e 0x26044b8802300c6 0x191400a89690002)) (q (w 0x172019c02d03f2 0xd9404388050d36 0xae418382dd0272 0x26044b880230072) (w 0x191400a89690002 0xa401681f90766 0x2662011c02d0066 0x22c00981c10a26))) (q (q (w 0x319434486750936 0x11f452a839f01da 0x5fc26e82d112e6 0x22dc47388c712e2) (w 0xf3c59f88f311f2 0x544b480011302 0xd4258823512ba 0x572009c1f112f2)) (q (w 0x26fc4b840298c92 0x544b480011302 0xb440a48972805b 0x391c0bf81bd09ba) (w 0x25c417280390166 0x2604014896f0026 0x8d400a89690002 0x12c40cb802312f2)))))) (q (q (q (q (q (w 0x4e4be801f006a 0x1c8c2bf8ba70055 0xa6c26084c304e6 0x72c472886b117e) (w 0xafc31883cf020a 0x26743e2805e8053 0x25fc39f812f0ae6 0x25cc014866b0d0e)) (q (w 0x6f44c7814912c2 0xe4059833d1c8e 0x25c417282e100d2 0x25e411a895d12ca) (w 0x247c4be801f0046 0x65c01280070026 0x260475d80350962 0xa600a89690002))) (q (q (w 0x22943f98223035d 0x319c34486750116 0x172c0e382bf0396 0x239c47d8631079e) (w 0x2cfc47c88c711e6 0x1cec21081a68057 0x2fc5108767022e 0x344c11b800b0672)) (q (w 0x741218bef0e8e 0x25a400089811ade 0x22c1c04033802a 0xcc4b98a5501da) (w 0x231c5ba802b12c2 0x2cfc47988f911ce 0xf3c01481f103ea 0x8d44ae8965123e)))) (q (q (q (w 0x12c40cb802312f2 0x4c4be801f006a 0xb8a009c025000e 0x5f405f83cb06ca) (w 0x19c4c781e108de 0x35bc61b803315ba 0x544b480011302 0xd425881970046)) (q (w 0x7d40fc8025003e 0x4c4b78649005a 0x28e2014c00712fa 0x2b7460b80670036) (w 0x7e40148d6f0c92 0x25bc01f8649005a 0x12c40cb80230026 0x25f40008981006a))) (q (q (w 0x544b48007003e 0x1c4be80e5004a 0x4e6c98960800f 0x89c77b84d1065d) (w 0xe1c00582e50726 0xe745938e091cda 0xf8c12382b705b6 0xbac0078980802b)) (q (w 0xc6c00a400f8002 0xf6431081ee802b 0x29e40eb401b9682 0x1fac39f897f1c7a) (w 0x7f405280970d6e 0x2c4bc81a5036a 0x121c59380151b46 0xd6c4c087610036))))) (q (q (q (q (w 0x25941098e091cda 0x25a413e828d056e 0x25840018013001e 0xf8c1238007129e) (w 0x110417c401392fa 0x25fc38b81070d6a 0x76416b83230712 0xf6403d8ef71302)) (q (w 0x7ec1468b9506b6 0x39b419e822f12ba 0x2b7410981e312f2 0x25d412383e302c2) (w 0xc403883d8802b 0x544b480011302 0x2b74109898f164e 0xf8c123801302c2))) (q (q (w 0x95438b401392fa 0x5615682db073a 0x541a486b71b25 0x3bdc1ec809303b2) (w 0x104593826705ca 0x39a410c82131c12 0x25840078969051a 0xf8c0098373055a)) (q (w 0x91c003894f12fa 0x6b40d086e08027 0xd5c01e83d90356 0x2c9c1708b9506b6) (w 0xaa41238e690432 0x6e0dc86e0802b 0x254c051892112e5 0x95c19383250d5a)))) (q (q (q (w 0x1cc40d0823f04b6 0x83c03a801b042a 0x6e03281c30552 0xf242118aef0d59) (w 0x274423e89730886 0x19ac12a85e911ca 0x265200fc1bd12f2 0x25fc74f85e911d6)) (q (w 0x452011c9790dca 0x1e642be89530a62 0x8c193808d023e 0x1cd40d0823f003e) (w 0x1d8437285c90e62 0xafc4b784e91302 0xf0200fc1bd12ca 0xc9c12e83a100a2))) (q (q (w 0x2652012c2a90e7e 0x944bf8e9f1ac6 0x199432c86630e76 0x7c10a86b90dc2) (w 0x303c4b0801b0422 0x2d0400589630126 0x18b4154894f12ea 0x1b9400a81c3037e)) (q (w 0xcf4172806300ca 0xb841ad89810ec2 0x9f44b282470f4a 0x3a7c70c832e8037) (w 0x254c193838912fe 0x7e37282af04c2 0x1ab41a984410659 0x1e1c147852e804b))))))) (q (q (q (q (q (q (w 0x945fa87850f12 0x132c00f82531732 0x1b840d884cf09a2 0x1ec03a807f0376) (w 0x2a6c0e881c5113a 0xd6c00d8b270016 0x1943d282e505c2 0x70c1548247129e)) (q (w 0x1b9400a81bf12de 0x278c4bf40158512 0x28c4a98aff095e 0x39b41ad89810ec2) (w 0x9f44b28d9312c2 0x1c4a789730026 0x2e546d18da88037 0x91c73681c304ce))) (q (q (w 0x1bc05c87f0803f 0x25c43589ed0fd6 0x2b2c2e78933014a 0xc4c0897f0046) (w 0x25e44b08965057e 0x1da40d086688047 0x15dc28d88770472 0x87411280f50d72)) (q (w 0x1bc05c87a70f52 0x21ac4f682f105e6 0x2e841d040258ec2 0x258404e82330142) (w 0xa401288588053 0x258400182bf0046 0xcf44bc86350cfa 0xd6c4c08b9500d2)))) (q (q (q (w 0x852011c27d12ca 0x24cc2e489ed1736 0x25fc4b18acb0032 0x2fbc4c78323164e) (w 0xd6c4c087610046 0x2594123894f067a 0x544ae867d04fa 0x25e400d80130c6a)) (q (w 0x6f400383df003e 0x8c73640199cda 0x25e44a78961038e 0x544ae83df003e) (w 0x25e400d8019046e 0x1c00983df003e 0x6fc3368e6c8033 0x58451e4023848e))) (q (q (w 0xa621e8a0c804b 0x1abc39f89a10d62 0x196432d82148057 0x8f2015c2470056) (w 0xac2438e9d0e7e 0x25e4357801b0e7e 0x8c4b7801f0032 0x4c3728007002a)) (q (w 0xac18d80aa802b 0x32cc61982cf06f2 0x3dc4bc867d0c6a 0x298c023876712ba) (w 0x1d1c00089810dca 0x5c4b98e6d067a 0xce200cc94f12d2 0xbd400e801902a2))))) (q (q (q (q (w 0x2fbc0008981048e 0x253c4b4801712e6 0x25bc0df8b788033 0x39b45c882470032) (w 0x664b480011302 0x3ec68686b11b9d 0x8b46fe81ad0762 0x263c049823d1342)) (q (w 0x25a400081bf057a 0xbf4014401b8e8e 0xde419583b50d62 0x18d46598c33059e) (w 0x25e433e801b12de 0x257419c876701ee 0xa2c4988a43010a 0xbd419e8b910032))) (q (q (w 0x2fbc3a381611c26 0x258400e8b651cda 0x5c007898112e6 0x1b9400a89690002) (w 0x1c4a782470026 0xde449083968027 0x263c61982cf0126 0x64c33e82bd1966)) (q (w 0x384c3a383df12f2 0xb9400986330dca 0x1d9c4ae82e1067a 0x25cc00e8bef0672) (w 0x3c4b082f5002e 0x44c08007129e 0x584498836712d2 0x3c4b087470516)))) (q (q (q (w 0x253c4b4801712e6 0x80c11b4015800e 0x5456e897c8033 0x25cc4b0801902c2) (w 0x253c4b48017001e 0xfec0104015800e 0x824101801912e6 0xf7c5e8897502c2)) (q (w 0x28f41ac82a912ba 0x4c00a82b712fa 0x243457982cc8037 0x2cc0b182691726) (w 0x1a043fa898118da 0xc4be863312fe 0xd645e88975079e 0x31b40b1814c803f))) (q (q (w 0xcac16789728043 0xb8c05981630fba 0x1822011cbd112ea 0x8c60484770d4a) (w 0x23cc4738e5312f2 0x1afc163818d0c36 0x7c01089811c96 0x2f444ba84e9079e)) (q (w 0x25f4319835907be 0x7c4101820b0006 0xa9451e828b129e 0xadc154895d056a) (w 0x28f400d896102c2 0x560098007002a 0x1acc706815912c9 0x1bdc48789b50872)))))) (q (q (q (q (q (w 0x25e46fc81130892 0x7d4101800b139a 0x32c0ad819702c2 0x28f41ac828b018e) (w 0x1afc154895d0d02 0x6e4bf82b712fa 0x28f400d835905c5 0x2e4c1a182cc8037)) (q (w 0xb8c20781630872 0x2a841dd8113032e 0x2c4c6dc800b006e 0x34dc1bb401f86b2) (w 0x115c22781c1117e 0x382c49986c10d76 0x1d6c0ac87af1686 0x24a4166896509ce))) (q (q (w 0x25d411a80f91726 0x2cc065816302b6 0x25f4317868106b2 0x82c00f897918da) (w 0x257415b828b0406 0x2c006897f0552 0x2c4c15a82a51b72 0x26040b08a3d06b2)) (q (w 0x3651e894f0036 0x9fa00dc6bf183d 0x56c297401f931e 0xd0c17f82e3063e) (w 0x103c3528c250e72 0xeec0898297032e 0xd64550811d0e7a 0x292c35c8dba8043)))) (q (q (q (w 0x23943e48767135e 0xc00d8e531302 0x846dc800a8037 0x9fc4b0801b12f2) (w 0x7d410482030416 0x2574006802503e2 0x28f415282b512fa 0x4c00382b70552)) (q (w 0x3600a896f0516 0x6e32381e30579 0x103c1cc89bb0be1 0x8344c78b27032e) (w 0x19f431782d9037a 0x1f4042801b12f2 0x19c19e817112ba 0xb844a9897d1262))) (q (q (w 0x740388e1302c2 0x25cc4b087470032 0x400b800f1302 0x544b7800d12d2) (w 0x4c003894f0516 0x1e3419887ba801b 0x108433085fb059e 0x1d9c39d81a7083e)) (q (w 0x263c19c8b270916 0x84410c81db03c6 0xbd40b08067007a 0x743a3800d0026) (w 0x384c00b897317de 0x3c4b080011302 0x56003894f12d2 0x324080826b0f85))))) (q (q (q (q (w 0x198408b8a2105ba 0x1bbc39d81a70842 0x122c00e87470ece 0x24413289288033) (w 0x6419c8a8d1e22 0x4c0f1898f0916 0x44c0801d0e8e 0x25cc007896117de)) (q (w 0x1c4a78969002e 0xb640058deb03b6 0x44c081f50486 0x258400b89730e8e) (w 0x1c4a78969001e 0x30cc12783788033 0x386c3b383490e76 0x74c19c8b270916))) (q (q (w 0x76c0f1898f03c2 0x2fbc00e87470026 0x258417a801712e6 0x2604003894f001e) (w 0x6400a89690002 0x3c4b98961046e 0x1c4a78969002e 0x3e27781fe8003)) (q (w 0x3c5ca803d12dd 0x2574054895305c2 0x25cc60782d9095e 0x18b44bf8755046e) (w 0x253c109827f0422 0x31744c0800d000e 0xc8c1d0400f8002 0x25f46ab801592fe)))) (q (q (q (w 0x5244b78b7b01ce 0xb841728b950166 0x4c62e83551302 0x138c0f18979037a) (w 0x3c4c78b2712ea 0x5e003894f0002 0x10f44b786310705 0xb6c1cb82c3062a)) (q (w 0x14c42a484a9095a 0x37544a9848b0e8e 0x25e45f7832312fe 0x25bc31689c88033) (w 0x24e44748aad0bd2 0x355c4be80190f02 0x25944bf87610d0e 0x25cc5f7830b0646))) (q (q (w 0x2c9c2e58975002e 0x78c4c7895d12f2 0xd5400781bd03b6 0x340098c5d1302) (w 0x66419d400f8002 0x25f200bc3950722 0xb3416d89811aae 0x84461b80408033)) (q (w 0x554002800903de 0xb9c1ca80a7033e 0xe0c03685a0800b 0x25bc17486310656) (w 0xe1c5bd83070676 0x141ac8b95069e 0x26046ab897d073a 0x179412087790006)))))))) (q (q (q (q (q (q (q (w 0x71c00c84b10d0e 0xbd400b400592c2 0x1de400c800506b6 0x164b081c70482) (w 0xcf41ad81071301 0x130c3078e348013 0x2b2c49988bf13da 0x172c001857d07a6)) (q (w 0x2417040178d0e 0x14c0f74005800a 0x18b41098e090cda 0x9040e585e912de) (w 0x25840e385cb0bca 0x20e41118c6e8013 0x1454098882d104a 0x1e0405080a5012e))) (q (q (w 0x23a443589d11272 0xafc3ad800911ca 0x1a1c0028df112ca 0x1254001894f0b96) (w 0x30644c0400592c2 0xb84004c33d06b6 0x1a044ca893313da 0x2594109864512fa)) (q (w 0x6e5938df11b46 0x54a00ec4e902d1 0xc1c38a87170cb2 0x39240ac40218c8a) (w 0x8616d80208047 0x122c4da8f270951 0xd2474b8da3128a 0x19145bd80210426)))) (q (q (q (w 0xd6c4c0802312fa 0x2594170833d172a 0x25e400d89750e86 0x362002cdf1000a) (w 0x8a4005401b89ce 0x25d40308b27108e 0x306c03787a70caa 0x21ac4f680b905e2)) (q (w 0x1d540018a531266 0x8e4b282bf1302 0x1ae416d83071755 0x27b400487a712fa) (w 0xc742118a531266 0x2e5419e800305ee 0x26043aa834f12ca 0x14c4011853106b6))) (q (q (w 0x2e543d28069067a 0x961a7835b12ba 0x25743d280690045 0x654028813c8047) (w 0x8c2a48953064a 0x96474f402392ba 0xbc43be821d0cd6 0x25344a28873136a)) (q (w 0xe2416d897d0012 0xd3c4b2833d0ef2 0xa61ad89810eaa 0xdd4015c3251cd5) (w 0xafc01280230052 0x2e541ad834f12ca 0x144ae82e1067a 0x340098007129e))))) (q (q (q (q (w 0x1600789610002 0x254c773832901b5 0x125417980f50142 0x1d845ca833d12fe) (w 0x259415f835b1302 0x244a68873069e 0x25841a7896512fa 0x9e40278e6a8047)) (q (w 0xb844bf89610046 0x4c003894f000a 0x254a002c00f0002 0x18c41e94025864a) (w 0x25840028d928053 0x2572002c007001e 0x2dfc4b0400f804a 0x214c1198136804b))) (q (q (w 0x12b4033853105d2 0xedc005848b0206 0xafc3a186471bd2 0x36f46ac402d92c2) (w 0xd4c18d84d28063 0xf3c1ca897516ae 0x12cc30d80090aee 0x1afc4b989af13da)) (q (w 0x25f431989810ef2 0x25740ef83f28013 0x24cc3be81590cd6 0xb44b781870012) (w 0x1d544b98003030a 0x25f44b0803112f2 0x253c4b28e6b1302 0xd4c1b5400992c2)))) (q (q (q (w 0x12ca016c38f0722 0x25d45ab831b17a6 0x18cc0c3801d1c32 0x1df4499897307be) (w 0x102a00ec7550d02 0xb0c1ca89250632 0x25d40cb857d06d6 0xedc00583710916)) (q (w 0x310c4b786471bd2 0x1df449989ed003a 0xb4186895d0d02 0x374c4a9803112f2) (w 0x1de43aa8009069e 0x25cc4b08003129e 0x253a004c97d1302 0xb64b0801d9cd6))) (q (q (w 0x8c01683291ba1 0x244bf8973129e 0x7c40fc81f5004a 0x4c0068001000a) (w 0x9e402f4009800e 0x14409989648047 0xe3c19e8b95069e 0x25740508953030a)) (q (w 0xb62e5896f0052 0x11bc04d82b103dd 0xd645ca8c37007a 0xb47358185071e) (w 0x7d40fc802312fe 0x25844bc898112e6 0x6c1c989748047 0x20b420b83aa805b)))))) (q (q (q (q (q (w 0x25c41c80170bde 0x34c08888e9014a 0x24cc49c880d01c2 0x296434381c7117a) (w 0xc944b2895d057e 0x26a00bc5cb061e 0x214c2378371071a 0x25d4324802d0286)) (q (w 0x50a016c9810036 0x254a019cb950712 0xf7c4c08017005a 0xdac1ca40178066) (w 0x5c01ac2db005b 0xa400740178066 0x7c400b896f0142 0x5e2e5898103f2))) (q (q (w 0x8c00b863912fd 0x36e200bc96112f2 0x7e41b8819702fa 0x2c0128973076e) (w 0x65a011c1f51bd2 0x11bc0be841509ea 0xedc0118b95007a 0x8e322802512e6)) (q (w 0x2dc44a280110951 0xcf43a1800312fe 0xda2008c9810afa 0xa613c811d1e16) (w 0x464fb801112e9 0xd2426d833f0129 0x2c24580290022 0xb745ca80210216)))) (q (q (q (w 0x25cc4b081f506b2 0x5c01181870c8a 0xeb2008c94f004a 0x27e442e893301ae) (w 0x14c415f81bd138a 0x9c2548965017a 0x15f400d89531ba6 0x25d427487430692)) (q (w 0x25fc3aa896f129e 0xe5404181c88043 0x25d41e7802104f2 0x42c00583710916) (w 0xd44b786451302 0x7242b78344804f 0x2a014c27906d2 0x844a9848b1c02))) (q (q (w 0xe4c4ba83cf0036 0xd4013802912fe 0x1914011896f0022 0x253c4c08009002e) (w 0x25cc4b081f503f2 0x340008005004a 0x72004c0070026 0x25840fc8beb030a)) (q (w 0x258423183948023 0x394c140401786b6 0x25bc26884c911d2 0x34470c8a8d1272) (w 0x1a044b089530676 0x49a00dc95d12fe 0x43c4b289790eb6 0x760178dd30096))))) (q (q (q (q (w 0x3e40d984211969 0xcec00d877317c6 0x1f24166897f003a 0x25840fc895d002e) (w 0xbc0318bd912fa 0x2584015835b06e2 0x6e231838e802f 0xd6c4b081f9002e)) (q (w 0x135427a8186802f 0x19c514859909b6 0x5e0fc8487002e 0x2844360889b1679) (w 0x23846dd8481096e 0x71c4d789d111ee 0x382c499893b127a 0x259415f875b132a))) (q (q (w 0x2cc6d888a71252 0x3e44bf8e9f18da 0xc0f8836f029a 0x25cc00b897506b6) (w 0x25842e5894f004a 0x444be89790c5e 0x3400080050012 0x31b2010c0070026)) (q (w 0x139c010402382c6 0x37a40118b93059a 0x4400b897506b6 0x253c006802512e6) (w 0x19c09f8013000e 0x7e40048db90016 0x9e00281f50002 0x25940ac8b5f001d)))) (q (q (q (w 0x9a4494838f1266 0xd6c0598db1014e 0x25fc1668c6d12ea 0x7c40a68b9301f2) (w 0x36e41ad89610006 0x13a44be863303f2 0x25d4013896f079e 0x25cc0048011002e)) (q (w 0x340008005004a 0x8c0098007129e 0x1400481f900ce 0xedc1a440038002) (w 0x51451b8dfd0346 0x3e06687710842 0x257468782af12a5 0x24f40de81c711c2))) (q (q (w 0x8e3ad89951c16 0x2bdc184830d036d 0x3a7c1b6802312ca 0x31b4007874312f2) (w 0x6cc52587c912fe 0xcc421087710a52 0x7e44a784e702ee 0x25d44be835b03ea)) (q (w 0xb2007c57700c6 0x1abc0114027859a 0x254c494832512ca 0x15fc63681f31b62) (w 0x25e40108e9f02da 0x3e44ba84e712fa 0x9c007814d12fe 0x25cc4a780170006))))))) (q (q (q (q (q (w 0x7e41ad8961004a 0x400280090022 0xa60038013001a 0x2441de80b51e1d) (w 0x740058c6d0916 0x25841ad895d0676 0x2e3a1814d12fe 0x2cec4b7864710a5)) (q (w 0x15245af893d11c2 0xc940ef895302e6 0xd6c01389650016 0xd6c00d814d12fe) (w 0x1dc12b400b92c2 0x8c1c781bd0d5e 0x3a7c0148e0b0afe 0x1d6c00589790042))) (q (q (w 0x3e44bf814b12ca 0x9c273800f029a 0x25f400b89750006 0x25cc004835b0022) (w 0x1c4a78961004a 0x7e4000800d0026 0x25ca001c00503ea 0x8dc257800999be)) (q (w 0x20ec70581bd0017 0x253c0a589650eb6 0xd6c0ba897f000e 0x3e00080030026) (w 0x465ec898f0015 0x253c4be80f9001e 0x4c1ad8005000e 0x6a200bc0010006)))) (q (q (q (w 0x263c11b8c37069a 0x9c001800717b2 0x18c006800503f2 0x5c0b587370f9a) (w 0xd8200dc00106b6 0x2cfc4b9896f1242 0x26bc00d89750146 0x25e434387811266)) (q (w 0x15c4ae84230a92 0x1cdc3a9877112a6 0x61403d82b30e5e 0x2fac3e68e7b02d6) (w 0x7c4003894f002e 0x3400281f9004e 0x4c1ad817512fe 0x2200bc0010006))) (q (q (w 0xe3c004c2370642 0x19c6dc8155131e 0x7e46368007129e 0xc1ad800d000a) (w 0xd844b7401b8002 0x15c4bc806d1906 0x25f45f587cd00f6 0x303c2108b0d001e)) (q (w 0x25d46d8833102f6 0x4c0ba81f1000e 0x140fc835b004e 0xc63680b3001a) (w 0x5c2bb80630002 0x253c1ad80110036 0x3e0018001000e 0x1cbc399807701bd))))) (q (q (q (q (w 0x2fbc377838f131e 0x374c5ec8b2d05ae 0x4c003834f0616 0xe4c00281f9001a) (w 0x1faa008c0030002 0x1b143f88a0f074e 0x1e9c2f7857b0d8e 0x20344748c3f16e2)) (q (w 0xcf4499893913da 0x2f6452c85cb0d0e 0x263c4ae89790112 0x2c0de81db03c6) (w 0x140f88007129e 0xe4c034801306aa 0x25943b080030002 0x2e00789810022))) (q (q (w 0x33d200bc7d30391 0xf3400b897d0c5e 0x1354722834d07fa 0xd544c08a190aee) (w 0x25cc27680c9091e 0x25cc19e8543129e 0x25e41038bef17b2 0x9fc191801f02e6)) (q (w 0x2c4bf8aff197e 0x253c00889650ec2 0x40068013000e 0xb2400281f903e2) (w 0x2e00789810006 0x1042008c3231d81 0x37044a940178696 0x4144b780171baa)))) (q (q (q (w 0x78c4ae89790d0e 0x6f40ed8205040e 0x25d4273819703e2 0x5e008897f129e) (w 0x1d5400b82370b51 0x25d42be801112fe 0x400980070016 0x3c4c08003000a)) (q (w 0x25e4018897c8017 0x25fc0048b2d073a 0x4c003894f04fe 0x3c4c0800303e2) (w 0x1e00080050016 0x2e5419083070461 0x355c1ca80fd12fa 0x7844bc80150032))) (q (w 0x76c102820703c6 0x2c1b58007037a 0x7e4001800f1302 0x4c0068001000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h20 h30 h58 h60 h64 h89 h91 h92 h123 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s1453877 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z961 91),Z1853,Z2589⟩,⟨⟨(R u71 Z368 71),Z3618,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),(R u57 Z2076 57),Z2768⟩,⟨⟨(R Z625 u5 5),Z3806,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1494 u89 89),Z2262,Z2890⟩,⟨⟨Z780,(R (R Z4166 u60 60) u124 124),Z780,Z780⟩,(R Z1631 u64 64),Z2392,(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3439,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1025,(R u101 Z1901 101),Z2630⟩,⟨⟨(R u10 Z452 10),Z3666,(R u10 Z452 10),(R u10 Z452 10)⟩,Z1210,Z2148,Z2794⟩,⟨⟨(R u10 Z657 10),Z3840,(R u10 Z657 10),(R u10 Z657 10)⟩,Z1538,(R u101 Z2304 101),(R u57 Z2923 57)⟩,⟨Z805,Z1727,(R Z2434 u103 103),Z3230⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3505,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1076,(R u101 Z1939 101),(R u84 Z2683 84)⟩,⟨⟨(R u91 Z525 91),Z3718,(R u91 Z525 91),(R u91 Z525 91)⟩,(R u57 Z1244 57),Z2194,Z2813⟩,⟨⟨(R u7 Z707 7),Z3880,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1556,Z2341,(R u121 Z2979 121)⟩,⟨Z871,Z1757,Z2484,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3569,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1128,Z2049,(R u101 Z2738 101)⟩,⟨⟨(R u10 Z562 10),Z3762,(R u10 Z562 10),(R u10 Z562 10)⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2225,(R Z2856 u103 103)⟩,⟨⟨(R u71 Z748 71),(R (R Z4031 u60 60) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u91 Z1591 91),Z2365,(R u57 Z3118 57)⟩,⟨(R u84 Z904 84),Z1819,(R u121 Z2532 121),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1002 84),Z1859,Z2593⟩,⟨⟨Z387,Z3635,Z387,Z387⟩,Z1177,(R u121 Z2096 121),Z2772⟩,⟨⟨Z631,Z3824,Z631,Z631⟩,(R Z1499 u89 89),(R Z2272 u124 124),Z2900⟩,⟨Z790,Z1636,(R Z2408 u39 39),Z3198⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3449,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R Z1046 u5 5),(R u37 Z1907 37),(R Z2645 u123 123)⟩,⟨⟨(R u10 Z456 10),Z3690,(R u10 Z456 10),(R u10 Z456 10)⟩,(R u84 Z1219 84),(R Z2166 u74 74),Z2798⟩,⟨⟨Z681,Z3855,Z681,Z681⟩,Z1542,(R u101 Z2317 101),(R u57 Z2927 57)⟩,⟨(R u1 Z817 1),Z1732,(R Z2456 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3527,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1098 u30 30),Z2011,(R u84 Z2692 84)⟩,⟨⟨(R u91 Z535 91),Z3724,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1288,Z2203,(R Z2829 u39 39)⟩,⟨⟨(R u7 Z720 7),Z3884,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1568,Z2345,(R Z2998 u124 124)⟩,⟨Z883,(R Z1761 u97 97),Z2488,Z3294⟩⟩,⟨⟨⟨Z334,Z3586,Z334,Z334⟩,(R u7 Z1137 7),Z2053,Z2748⟩,⟨⟨Z581,Z3778,Z581,Z581⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2232,Z2863⟩,⟨⟨Z761,(R (R Z4076 u60 60) u124 124),Z761,Z761⟩,(R u91 Z1597 91),Z2369,(R u121 Z3136 121)⟩,⟨Z908,Z1837,(R Z2563 u58 58),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3388,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u84 Z1017 84) u92 92),Z1868,Z2611⟩,⟨⟨(R u65 Z424 65),Z3652,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1191,(R u121 Z2109 121),Z2781⟩,⟨⟨Z644,Z3828,Z644,Z644⟩,Z1530,Z2276,Z2908⟩,⟨Z796,(R Z1654 u92 92),Z2414,Z3205⟩⟩,⟨⟨⟨Z180,Z3470,Z180,Z180⟩,Z1054,(R u37 Z1913 37),Z2650⟩,⟨⟨(R u10 Z460 10),Z3703,(R u10 Z460 10),(R u10 Z460 10)⟩,Z1223,Z2170,Z2802⟩,⟨⟨Z698,Z3868,Z698,Z698⟩,Z1546,Z2329,(R u121 Z2932 121)⟩,⟨(R u65 Z840 65),Z1749,(R Z2461 u64 64),Z3246⟩⟩,⟨⟨⟨Z287,Z3534,Z287,Z287⟩,Z1109,Z2028,(R u37 Z2706 37)⟩,⟨⟨(R u10 Z547 10),Z3746,(R u10 Z547 10),(R u10 Z547 10)⟩,(R (R Z1310 u30 30) u58 58),Z2214,Z2834⟩,⟨⟨Z728,Z3974,Z728,Z728⟩,Z1581,Z2351,(R (R Z3024 u27 27) u60 60)⟩,⟨(R u84 Z891 84),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2499 57),Z3304⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3594,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1146 7),Z2057,Z2757⟩,⟨⟨(R Z597 u92 92),Z3784,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1469 u30 30),Z2241,(R Z2880 u64 64)⟩,⟨⟨Z770,Z4132,Z770,Z770⟩,Z1611,Z2373,(R u121 Z3143 121)⟩,⟨Z917,Z1842,(R Z2567 u58 58),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3427,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1885 37),Z2618⟩,⟨⟨(R u10 Z444 10),Z3658,(R u10 Z444 10),(R u10 Z444 10)⟩,Z1202,(R u10 Z2135 10),Z2790⟩,⟨⟨(R Z651 u69 69),Z3832,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1534,(R u37 Z2285 37),(R u57 Z2919 57)⟩,⟨Z800,Z1712,Z2427,Z3209⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3495,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1064,(R u101 Z1934 101),Z2676⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z3710,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R u84 Z1227 84),Z2183,Z2806⟩,⟨⟨Z702,Z3876,Z702,Z702⟩,Z1550,Z2335,(R u121 Z2942 121)⟩,⟨(R u65 Z856 65),Z1753,Z2478,Z3257⟩⟩,⟨⟨⟨Z291,Z3563,Z291,Z291⟩,Z1124,(R Z2033 u39 39),(R u101 Z2729 101)⟩,⟨⟨(R u10 Z557 10),Z3756,(R u10 Z557 10),(R u10 Z557 10)⟩,(R (R (R Z1338 u74 74) u89 89) u92 92),(R Z2221 u123 123),Z2843⟩,⟨⟨(R u71 Z740 71),Z4009,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u91 Z1585 91),Z2358,(R u57 Z3111 57)⟩,⟨Z899,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2519 121),(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3614,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1161 71),(R Z2061 u103 103),Z2764⟩,⟨⟨Z605,Z3791,Z605,Z605⟩,Z1473,Z2254,(R Z2884 u64 64)⟩,⟨⟨Z774,(R (R Z4155 u60 60) u124 124),Z774,Z774⟩,(R Z1627 u30 30),Z2383,Z3158⟩,⟨(R u91 (R u84 Z948 84) 91),Z1846,Z2579,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3359,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u84 Z997 84),Z1855,Z2590⟩,⟨⟨(R u71 Z369 71),Z3619,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),(R u57 Z2080 57),Z2769⟩,⟨⟨Z626,Z3816,Z626,Z626⟩,(R Z1495 u89 89),Z2264,Z2893⟩,⟨Z785,(R (R Z1632 u30 30) u64 64),Z2394,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z141,Z3443,Z141,Z141⟩,Z1028,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2641 u123 123)⟩,⟨⟨(R u10 Z453 10),Z3668,(R u10 Z453 10),(R u10 Z453 10)⟩,Z1212,Z2154,Z2795⟩,⟨⟨(R u10 Z659 10),Z3841,(R u10 Z659 10),(R u10 Z659 10)⟩,Z1539,(R u101 Z2310 101),(R u57 Z2924 57)⟩,⟨Z809,Z1728,Z2435,Z3231⟩⟩,⟨⟨⟨Z247,Z3519,Z247,Z247⟩,Z1083,(R u101 Z1940 101),Z2685⟩,⟨⟨Z526,Z3719,Z526,Z526⟩,(R u57 Z1245 57),Z2195,Z2815⟩,⟨⟨(R u7 Z714 7),Z3881,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1557,Z2342,(R u121 Z2980 121)⟩,⟨Z873,Z1758,Z2485,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3570,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1129,Z2050,(R u101 Z2740 101)⟩,⟨⟨Z571,Z3763,Z571,Z571⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2227,(R Z2858 u103 103)⟩,⟨⟨(R u71 Z749 71),Z4033,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u91 Z1592 91),Z2366,(R u57 Z3123 57)⟩,⟨(R u84 Z905 84),Z1824,(R Z2537 u97 97),Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3384,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u84 Z1003 84),Z1865,Z2594⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z3645,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,Z1182,(R u121 Z2100 121),Z2773⟩,⟨⟨Z632,Z3825,Z632,Z632⟩,Z1527,(R Z2273 u124 124),Z2901⟩,⟨Z791,Z1641,Z2409,Z3199⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3458,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R Z1049 u5 5),(R u37 Z1908 37),(R Z2646 u123 123)⟩,⟨⟨(R u10 Z457 10),Z3691,(R u10 Z457 10),(R u10 Z457 10)⟩,(R u84 Z1220 84),(R Z2167 u74 74),Z2799⟩,⟨⟨Z686,Z3857,Z686,Z686⟩,Z1543,(R u101 Z2320 101),(R u57 Z2928 57)⟩,⟨(R u1 Z821 1),(R Z1734 u33 33),(R Z2458 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z284,Z3528,Z284,Z284⟩,(R Z1100 u30 30),Z2022,(R Z2694 u124 124)⟩,⟨⟨(R u91 Z538 91),Z3733,(R u91 Z538 91),(R u91 Z538 91)⟩,(R u10 Z1291 10),Z2205,(R Z2830 u39 39)⟩,⟨⟨(R u7 Z722 7),Z3885,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1569,Z2346,(R u57 Z3010 57)⟩,⟨Z884,(R Z1763 u97 97),(R u57 Z2490 57),Z3298⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3589,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),Z2054,Z2753⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z3780,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,Z1406,Z2234,Z2866⟩,⟨⟨Z764,Z4105,Z764,Z764⟩,(R u91 Z1598 91),Z2370,(R u121 Z3137 121)⟩,⟨Z909,Z1839,Z2564,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3390,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R (R u84 Z1018 84) u92 92),Z1869,Z2615⟩,⟨⟨(R u65 Z428 65),Z3653,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1196,(R Z2112 u97 97),Z2783⟩,⟨⟨(R Z646 u69 69),Z3829,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1531,(R u37 Z2278 37),Z2909⟩,⟨Z797,(R Z1655 u92 92),Z2418,Z3206⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3477,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1056,(R u37 Z1914 37),Z2653⟩,⟨⟨Z493,Z3706,Z493,Z493⟩,Z1224,Z2172,Z2803⟩,⟨⟨(R Z699 u74 74),Z3873,(R Z699 u74 74),(R Z699 u74 74)⟩,Z1547,Z2330,(R u121 Z2933 121)⟩,⟨(R u65 Z843 65),Z1750,Z2467,Z3247⟩⟩,⟨⟨⟨Z288,Z3545,Z288,Z288⟩,Z1111,Z2029,(R u37 Z2710 37)⟩,⟨⟨(R u10 Z549 10),Z3749,(R u10 Z549 10),(R u10 Z549 10)⟩,(R (R (R Z1335 u74 74) u89 89) u92 92),(R Z2217 u123 123),Z2837⟩,⟨⟨(R u71 Z733 71),(R (R Z3977 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1582,Z2353,Z3105⟩,⟨(R u84 Z892 84),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2503 57),Z3305⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3596,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),(R Z2058 u103 103),Z2758⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z3786,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,(R Z1470 u30 30),Z2250,(R Z2881 u64 64)⟩,⟨⟨Z771,(R (R Z4137 u60 60) u124 124),Z771,Z771⟩,Z1612,Z2374,(R u121 Z3144 121)⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z1843,Z2568,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3430,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u84 Z1022 84) u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2619⟩,⟨⟨(R u10 Z446 10),Z3661,(R u10 Z446 10),(R u10 Z446 10)⟩,(R Z1203 u20 20),(R Z2138 u58 58),Z2791⟩,⟨⟨Z652,Z3833,Z652,Z652⟩,Z1535,(R u37 Z2291 37),(R u57 Z2920 57)⟩,⟨Z801,Z1723,(R Z2430 u103 103),Z3210⟩⟩,⟨⟨⟨Z185,Z3500,Z185,Z185⟩,(R Z1072 u69 69),(R u101 Z1936 101),(R u84 Z2677 84)⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z3712,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,Z1228,Z2191,Z2807⟩,⟨⟨(R Z703 u74 74),Z3877,(R Z703 u74 74),(R Z703 u74 74)⟩,Z1551,Z2336,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨(R Z859 u89 89),Z1754,Z2479,(R Z3258 u123 123)⟩⟩,⟨⟨⟨Z293,Z3564,Z293,Z293⟩,Z1125,(R Z2034 u39 39),(R u101 Z2732 101)⟩,⟨⟨(R u10 Z558 10),Z3758,(R u10 Z558 10),(R u10 Z558 10)⟩,(R (R Z1339 u74 74) u89 89),(R Z2222 u123 123),Z2847⟩,⟨⟨(R u71 Z742 71),Z4011,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u91 Z1586 91),Z2359,(R u57 Z3112 57)⟩,⟨(R u84 Z901 84),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2523 121),(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3615,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2064,Z2765⟩,⟨⟨Z609,Z3792,Z609,Z609⟩,Z1475,Z2256,(R Z2885 u64 64)⟩,⟨⟨Z775,(R (R Z4159 u60 60) u124 124),Z775,Z775⟩,(R (R Z1628 u30 30) u64 64),Z2385,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u84 Z950 84),Z1848,Z2583,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z999 84),Z1856,Z2591⟩,⟨⟨(R u71 Z370 71),Z3620,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1172 71),(R Z2086 u33 33),Z2770⟩,⟨⟨Z628,Z3820,Z628,Z628⟩,(R Z1496 u89 89),Z2267,Z2894⟩,⟨Z787,Z1634,Z2401,Z3186⟩⟩,⟨⟨⟨Z156,Z3445,Z156,Z156⟩,Z1032,Z1905,(R Z2642 u123 123)⟩,⟨⟨(R u10 Z454 10),Z3670,(R u10 Z454 10),(R u10 Z454 10)⟩,(R u84 Z1213 84),Z2164,Z2796⟩,⟨⟨(R u10 Z663 10),Z3853,(R u10 Z663 10),(R u10 Z663 10)⟩,Z1540,(R u101 Z2311 101),(R u57 Z2925 57)⟩,⟨Z811,Z1729,Z2437,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z264,Z3521,Z264,Z264⟩,Z1089,(R u101 Z1941 101),(R u84 Z2686 84)⟩,⟨⟨(R u91 Z529 91),Z3721,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u57 Z1253 57),Z2196,Z2817⟩,⟨⟨(R u7 Z716 7),Z3882,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1562,Z2343,(R u121 Z2981 121)⟩,⟨Z881,(R Z1759 u97 97),Z2486,Z3292⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3582,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1132 7),Z2051,(R u101 Z2742 101)⟩,⟨⟨Z577,Z3775,Z577,Z577⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2228,Z2859⟩,⟨⟨(R u71 Z751 71),(R (R Z4062 u60 60) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1594,Z2367,(R u57 Z3124 57)⟩,⟨(R u84 Z906 84),Z1825,Z2541,Z3318⟩⟩⟩,⟨⟨⟨⟨Z35,Z3385,Z35,Z35⟩,(R u84 Z1009 84),Z1866,Z2595⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z3647,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,Z1184,(R u121 Z2102 121),Z2776⟩,⟨⟨Z635,Z3826,Z635,Z635⟩,Z1528,(R Z2274 u124 124),Z2906⟩,⟨Z794,Z1648,Z2411,Z3200⟩⟩,⟨⟨⟨Z178,Z3467,Z178,Z178⟩,Z1050,(R u37 Z1911 37),Z2647⟩,⟨⟨(R u10 Z458 10),Z3696,(R u10 Z458 10),(R u10 Z458 10)⟩,(R u84 Z1221 84),(R Z2168 u74 74),Z2800⟩,⟨⟨Z688,Z3861,Z688,Z688⟩,Z1544,(R u101 Z2322 101),(R (R u57 Z2929 57) u58 58)⟩,⟨(R u1 Z823 1),(R Z1735 u33 33),(R Z2459 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z285,Z3530,Z285,Z285⟩,(R Z1102 u30 30),Z2023,Z2700⟩,⟨⟨(R Z541 u67 67),Z3737,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u10 Z1296 10),Z2207,(R Z2832 u39 39)⟩,⟨⟨(R u7 Z723 7),Z3886,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1579 u27 27),Z2347,(R u57 Z3011 57)⟩,⟨(R Z885 u20 20),Z1765,(R u57 Z2493 57),Z3299⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3591,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1143 7),Z2055,Z2754⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z3782,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,(R (R (R Z1418 u20 20) u27 27) u60 60),Z2236,Z2869⟩,⟨⟨Z765,Z4106,Z765,Z765⟩,Z1603,Z2371,(R u121 Z3138 121)⟩,⟨Z910,Z1840,(R Z2565 u58 58),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3424,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u84 Z1019 84),Z1870,Z2616⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z3654,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,Z1197,Z2117,Z2784⟩,⟨⟨(R Z647 u69 69),Z3830,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1532,(R u37 Z2281 37),Z2910⟩,⟨Z798,(R Z1657 u92 92),Z2420,Z3207⟩⟩,⟨⟨⟨Z182,Z3486,Z182,Z182⟩,Z1058,(R u101 Z1932 101),Z2659⟩,⟨⟨Z497,Z3707,Z497,Z497⟩,(R u84 Z1225 84),Z2175,Z2804⟩,⟨⟨(R Z700 u74 74),Z3874,(R Z700 u74 74),(R Z700 u74 74)⟩,Z1548,Z2332,(R u121 Z2939 121)⟩,⟨(R u65 Z847 65),Z1751,Z2472,Z3251⟩⟩,⟨⟨⟨Z289,Z3550,Z289,Z289⟩,Z1120,Z2030,(R u37 Z2716 37)⟩,⟨⟨(R u10 Z550 10),Z3753,(R u10 Z550 10),(R u10 Z550 10)⟩,(R (R Z1336 u89 89) u92 92),(R Z2219 u123 123),Z2839⟩,⟨⟨(R u71 Z736 71),Z3979,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1583,Z2354,(R u57 Z3106 57)⟩,⟨(R u84 Z894 84),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2506 57),Z3306⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3610,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),(R Z2059 u103 103),Z2760⟩,⟨⟨Z599,Z3787,Z599,Z599⟩,(R Z1471 u30 30),Z2251,Z2882⟩,⟨⟨Z772,(R (R Z4144 u60 60) u124 124),Z772,Z772⟩,Z1614,Z2375,(R u121 Z3149 121)⟩,⟨(R u91 (R u84 Z945 84) 91),Z1844,Z2574,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3434,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,(R u101 Z1891 101),Z2620⟩,⟨⟨(R u10 Z447 10),Z3663,(R u10 Z447 10),(R u10 Z447 10)⟩,(R Z1205 u20 20),Z2144,Z2792⟩,⟨⟨(R u10 Z653 10),Z3835,(R u10 Z653 10),(R u10 Z653 10)⟩,Z1536,(R u37 Z2294 37),(R u57 Z2921 57)⟩,⟨Z802,Z1724,(R Z2432 u103 103),Z3211⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3501,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1073 u69 69),(R u101 Z1937 101),Z2679⟩,⟨⟨Z520,Z3713,Z520,Z520⟩,Z1232,Z2192,Z2808⟩,⟨⟨(R Z704 u74 74),Z3878,(R Z704 u74 74),(R Z704 u74 74)⟩,Z1553,Z2339,(R u121 Z2977 121)⟩,⟨Z864,Z1755,Z2482,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3566,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1126,(R Z2035 u39 39),(R u101 Z2734 101)⟩,⟨⟨(R u10 Z559 10),Z3759,(R u10 Z559 10),(R u10 Z559 10)⟩,(R u91 Z1384 91),Z2223,Z2850⟩,⟨⟨(R u71 Z745 71),(R (R Z4014 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1588,Z2361,(R u57 Z3116 57)⟩,⟨(R u84 Z902 84),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2525 121),(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3616,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),(R u57 Z2067 57),Z2766⟩,⟨⟨Z615,Z3795,Z615,Z615⟩,Z1476,Z2258,Z2886⟩,⟨⟨Z777,(R (R Z4162 u60 60) u124 124),Z777,Z777⟩,(R (R Z1629 u30 30) u64 64),Z2388,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u91 (R u84 Z952 84) 91),Z1849,Z2586,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1000 84),Z1858,Z2592⟩,⟨⟨Z386,Z3632,Z386,Z386⟩,(R u71 Z1175 71),(R u121 Z2093 121),Z2771⟩,⟨⟨Z629,Z3823,Z629,Z629⟩,(R Z1498 u89 89),(R Z2270 u124 124),Z2896⟩,⟨Z788,Z1635,(R Z2404 u39 39),Z3195⟩⟩,⟨⟨⟨Z159,Z3446,Z159,Z159⟩,Z1041,(R u37 Z1906 37),(R Z2644 u123 123)⟩,⟨⟨(R u10 Z455 10),Z3689,(R u10 Z455 10),(R u10 Z455 10)⟩,(R u84 Z1215 84),(R Z2165 u74 74),Z2797⟩,⟨⟨(R Z676 u30 30),Z3854,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1541,(R u101 Z2316 101),(R u57 Z2926 57)⟩,⟨(R u1 Z814 1),Z1731,Z2440,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z267,Z3524,Z267,Z267⟩,(R Z1097 u30 30),Z1957,(R u84 Z2689 84)⟩,⟨⟨(R u91 Z531 91),Z3722,(R u91 Z531 91),(R u91 Z531 91)⟩,(R u57 Z1254 57),Z2200,Z2824⟩,⟨⟨(R u7 Z719 7),Z3883,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1563,Z2344,(R u121 Z2982 121)⟩,⟨Z882,(R Z1760 u97 97),Z2487,Z3293⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3585,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u7 Z1135 7),Z2052,(R u101 Z2745 101)⟩,⟨⟨Z579,Z3776,Z579,Z579⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2230,Z2862⟩,⟨⟨Z758,Z4064,Z758,Z758⟩,Z1595,Z2368,(R u121 Z3132 121)⟩,⟨Z907,Z1831,(R Z2562 u58 58),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3386,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u84 Z1012 84),Z1867,Z2600⟩,⟨⟨(R u1 Z398 1),Z3651,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1186,(R u121 Z2106 121),Z2780⟩,⟨⟨Z637,Z3827,Z637,Z637⟩,Z1529,(R Z2275 u124 124),Z2907⟩,⟨Z795,(R Z1653 u92 92),Z2412,Z3204⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3469,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1051,(R u37 Z1912 37),Z2648⟩,⟨⟨(R u10 Z459 10),Z3701,(R u10 Z459 10),(R u10 Z459 10)⟩,Z1222,(R Z2169 u74 74),Z2801⟩,⟨⟨Z694,Z3866,Z694,Z694⟩,Z1545,Z2325,(R u121 Z2931 121)⟩,⟨Z833,(R Z1737 u33 33),(R Z2460 u64 64),Z3240⟩⟩,⟨⟨⟨Z286,Z3531,Z286,Z286⟩,Z1106,Z2025,(R u37 Z2703 37)⟩,⟨⟨Z546,Z3742,Z546,Z546⟩,(R u10 Z1302 10),Z2211,Z2833⟩,⟨⟨(R u7 Z725 7),(R (R Z3957 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u91 Z1580 91),Z2348,(R u57 Z3013 57)⟩,⟨(R Z887 u20 20),Z1773,(R u57 Z2497 57),Z3300⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3593,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1145 7),Z2056,Z2755⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z3783,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,Z1447,Z2238,Z2875⟩,⟨⟨Z768,(R (R Z4111 u60 60) u124 124),Z768,Z768⟩,Z1606,Z2372,(R u121 Z3142 121)⟩,⟨Z915,Z1841,(R Z2566 u58 58),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3425,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1875 37),Z2617⟩,⟨⟨(R u10 Z443 10),Z3656,(R u10 Z443 10),(R u10 Z443 10)⟩,Z1198,(R u10 Z2126 10),Z2788⟩,⟨⟨(R Z649 u69 69),Z3831,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1533,(R u37 Z2284 37),Z2911⟩,⟨Z799,(R Z1658 u92 92),Z2424,Z3208⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3488,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1060,(R u101 Z1933 101),(R (R Z2672 u20 20) u60 60)⟩,⟨⟨Z500,Z3708,Z500,Z500⟩,(R u84 Z1226 84),Z2181,Z2805⟩,⟨⟨(R Z701 u74 74),Z3875,(R Z701 u74 74),(R Z701 u74 74)⟩,Z1549,Z2333,(R u121 Z2940 121)⟩,⟨(R u65 Z849 65),Z1752,Z2475,Z3252⟩⟩,⟨⟨⟨Z290,Z3551,Z290,Z290⟩,Z1123,Z2031,Z2722⟩,⟨⟨Z552,Z3754,Z552,Z552⟩,(R (R (R Z1337 u74 74) u89 89) u92 92),(R Z2220 u123 123),Z2841⟩,⟨⟨(R u71 Z739 71),Z4001,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u91 Z1584 91),Z2356,(R u57 Z3110 57)⟩,⟨Z895,Z1799,(R u121 Z2516 121),Z3310⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3613,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),(R Z2060 u103 103),Z2762⟩,⟨⟨Z602,Z3789,Z602,Z602⟩,(R Z1472 u30 30),Z2253,(R Z2883 u64 64)⟩,⟨⟨Z773,(R (R Z4150 u60 60) u124 124),Z773,Z773⟩,Z1623,Z2382,(R u121 Z3150 121)⟩,⟨(R u84 Z947 84),Z1845,Z2577,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3437,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1024,(R u101 Z1892 101),Z2621⟩,⟨⟨(R u10 Z450 10),Z3665,(R u10 Z450 10),(R u10 Z450 10)⟩,(R u84 Z1209 84),Z2145,Z2793⟩,⟨⟨Z654,Z3837,Z654,Z654⟩,Z1537,Z2299,(R u57 Z2922 57)⟩,⟨Z804,Z1726,(R Z2433 u103 103),Z3225⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3503,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1075 u69 69),(R u101 Z1938 101),(R u84 Z2680 84)⟩,⟨⟨(R u91 Z522 91),Z3716,(R u91 Z522 91),(R u91 Z522 91)⟩,(R u57 Z1242 57),Z2193,Z2811⟩,⟨⟨Z705,Z3879,Z705,Z705⟩,Z1555,Z2340,(R u121 Z2978 121)⟩,⟨Z869,Z1756,Z2483,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3568,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1127,Z2048,(R u101 Z2736 101)⟩,⟨⟨(R u10 Z560 10),Z3760,(R u10 Z560 10),(R u10 Z560 10)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2224,(R Z2855 u103 103)⟩,⟨⟨(R u71 Z746 71),Z4026,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u91 Z1590 91),Z2362,(R u57 Z3117 57)⟩,⟨(R u84 Z903 84),Z1818,(R u121 Z2529 121),(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3617,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),(R u57 Z2070 57),Z2767⟩,⟨⟨(R Z621 u5 5),Z3801,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1493,Z2260,Z2888⟩,⟨⟨Z778,(R (R Z4165 u60 60) u124 124),Z778,Z778⟩,(R (R Z1630 u30 30) u64 64),Z2389,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u91 Z958 91),Z1852,Z2588,Z3352⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
