import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2460968 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116559775957036) (lf 155653) (lf 155653)) (lf 15637815433) (lf 1925315) (lf 1007715)) (node (node (lf 5436219409) (lf 12885934144) (lf 5436219409) (lf 5436219409)) (lf 62126769446959) (lf 52232641372183) (lf 3277079)) (node (node (lf 720660063086346376) (lf 15033417824) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738222026797) (lf 53332690051153) (lf 3277149)) (node (lf 35736342700049) (lf 35738356260921) (lf 62129722712109) (lf 13422878792))) (node (node (node (lf 4630814725) (lf 12080300084) (lf 4630814725) (lf 4630814725)) (lf 102815948431523) (lf 14832738445) (lf 2072701)) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (lf 16174686353) (lf 6376087635) (lf 3227943)) (node (lf 981871590655615122) (lf 68723570810925) (lf 6778806307) (lf 3359083)) (node (lf 123708011454617) (lf 1153027620231151776) (lf 139104127639781) (lf 16912539772))) (node (node (node (lf 1122313) (lf 15033172022) (lf 1122313) (lf 1122313)) (lf 90673421238059478307602444) (lf 62127843385361) (lf 1720444884832075838)) (node (node (lf 83418980732527781374738436) (lf 14228774996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464596172608667668) (lf 105180088500219139439820828) (lf 3408183)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 1062977070777794724) (lf 3252619)) (node (lf 55528357404707) (lf 117111747322053) (lf 1957999) (lf 123155503644696))) (node (node (node (lf 918820095555379332) (lf 12483084346) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449485359) (lf 102157552558725185994768402) (lf 3252619)) (node (node (lf 117110136283269) (lf 123159530176596) (lf 117110136283269) (lf 117110136283269)) (lf 35737953558581) (lf 139103053652125) (lf 3211591)) (node (lf 10805829783) (lf 35738356211759) (lf 15638241481) (lf 3539327)) (node (lf 15369347237) (lf 128107132035269) (lf 13577312605488510992432) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 11543560236) (lf 1335429) (lf 1335429)) (lf 127554490237064) (lf 5436448837) (lf 811059)) (node (node (lf 14026940553) (lf 1695939) (lf 14026940553) (lf 14026940553)) (lf 62126769446929) (lf 5839167513) (lf 3162395)) (node (node (lf 87971199090824) (lf 15301853284) (lf 87971199090824) (lf 87971199090824)) (lf 33539064504349) (lf 12986944728738600452128) (lf 3490145)) (node (lf 106113677910173) (lf 35737953509409) (lf 62129722662989) (lf 14228185172))) (node (node (node (lf 11074117765) (lf 131953475846196) (lf 11074117765) (lf 11074117765)) (lf 129205167022243) (lf 647239) (lf 14020088513050138345532)) (node (node (lf 29138736029715) (lf 1597566) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 122060556427418) (lf 3195179)) (node (lf 85835946946058649289785356) (lf 106115557187757) (lf 13134568226422340206660) (lf 3342703)) (node (lf 8265006124671624773776) (lf 581699) (lf 132507057823949) (lf 94568200896536))) (node (node (node (lf 10268844169) (lf 16912449590) (lf 10268844169) (lf 10268844169)) (lf 103915728511141) (lf 132506252353737) (lf 17249050865)) (node (node (lf 99516339626131) (lf 15034081376) (lf 99516339626131) (lf 99516339626131)) (lf 12148048020) (lf 139103053766869) (lf 3359035)) (node (lf 1302559) (lf 139100905971885) (lf 13208337187768711561254) (lf 3375485)) (node (lf 55528357404677) (lf 125907571875973) (lf 62129856897071) (lf 138548666662936))) (node (node (node (lf 1302673) (lf 12885450816) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 6241820741) (lf 3350935)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 1826911) (lf 3244363)) (node (lf 12819095707) (lf 69823350956063) (lf 1908937) (lf 10470088732)) (node (lf 125906229502117) (lf 1044949476249747652) (lf 13577312604388730732592) (lf 10469818396)))) (node (node (node (node (lf 1335443) (lf 12080037940) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 7315628109) (lf 2097384)) (node (node (lf 7674638256168252833928) (lf 1597526) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 6510256201) (lf 3490077)) (node (node (lf 50029725442067) (lf 138554572243056) (lf 50029725442067) (lf 50029725442067)) (lf 68723570860061) (lf 141302345474209) (lf 3424613)) (node (lf 123708011454623) (lf 11806208975238779502624) (lf 62129722466349) (lf 15033491552))) (node (node (node (lf 13221798021) (lf 12885426230) (lf 13221798021) (lf 13221798021)) (lf 26941055131685) (lf 1695943) (lf 141304224653501)) (node (node (lf 29139004497941) (lf 13422477384) (lf 29139004497941) (lf 29139004497941)) (lf 3959840787) (lf 68725718605853) (lf 3178801)) (node (lf 103914386186389) (lf 103916399665309) (lf 13134568226422339960868) (lf 3457393)) (node (lf 2886000675) (lf 1630403) (lf 132507057627309) (lf 105563317338136))) (node (node (node (lf 7379382255801213173892) (lf 13087752250) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488486564) (lf 8265082710607389065360) (lf 141304224555201)) (node (node (lf 99516339658901) (lf 1695846) (lf 99516339658901) (lf 99516339658901)) (lf 31339772698647) (lf 139103322218709) (lf 3350935)) (node (lf 6375612447) (lf 9298023808194401697948) (lf 57731273498697) (lf 3473789)) (node (lf 11611185315) (lf 8412634141899923931268) (lf 110620845065368920025317422) (lf 10469425180))) (node (node (node (lf 1433759) (lf 13893107776) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 14765695172) (lf 3547567)) (node (node (lf 47832446984211) (lf 835670) (lf 47832446984211) (lf 47832446984211)) (lf 105015911211163) (lf 69825498701855) (lf 3342673)) (node (lf 1318945) (lf 69823216705567) (lf 7449960491) (lf 442375)) (node (lf 56628540203047) (lf 745549) (lf 141303419347121) (lf 98967589650476)))) (node (node (node (node (lf 1089541) (lf 109963242962996) (lf 1089541) (lf 1089541)) (lf 10994520702001000833058) (lf 14832738501) (lf 8389615675)) (node (node (lf 1812127763) (lf 15302418532) (lf 1812127763) (lf 1812127763)) (lf 16174686381) (lf 1549291054011318296) (lf 3178789)) (node (lf 102814874558611) (lf 35738221912093) (lf 1153045214564941984) (lf 3408231)) (node (lf 106113677893777) (lf 141300197728433) (lf 68726792233005) (lf 1106022))) (node (node (node (lf 1122439) (lf 647222) (lf 1122439) (lf 1122439)) (lf 33538393350181) (lf 62127843418185) (lf 140754468700348)) (node (node (lf 29139004465157) (lf 131954818023496) (lf 29139004465157) (lf 29139004465157)) (lf 11363464596172608782372) (lf 68725718556749) (lf 3473717)) (node (lf 121506840682637) (lf 139100906021021) (lf 130307497435301) (lf 3391859)) (node (lf 11476983971) (lf 55530236715013) (lf 139104127393965) (lf 10201194520))) (node (node (node (lf 24740957888517) (lf 116560715481146) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488437388) (lf 6107603027) (lf 1157563658807279808)) (node (node (lf 117110136316053) (lf 16913129596) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579666835947542) (lf 139103322218653) (lf 3473729)) (node (lf 6375596055) (lf 1564735) (lf 132506789388489) (lf 3408255)) (node (lf 125905692565667) (lf 98530627489893313900199942) (lf 62129856913457) (lf 13087506460))) (node (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 120960574849172) (lf 3244303)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 103366643761306) (lf 123710025195679) (lf 3424597)) (node (lf 53330676293663) (lf 106115691405471) (lf 130857723322538) (lf 12885426183)) (node (lf 95668720124038) (lf 1925325) (lf 9445818464107210014896) (lf 11543273516))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543429164) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96768164659336) (lf 1925339) (lf 1007699)) (node (node (lf 10805715085) (lf 13422362691) (lf 10805715085) (lf 10805715085)) (lf 35737416605713) (lf 12617996332616565440534) (lf 3408153)) (node (node (lf 87971199107220) (lf 15301656676) (lf 87971199107220) (lf 87971199107220)) (lf 35738222026781) (lf 6510338129) (lf 3211615)) (node (lf 53330676293657) (lf 35738356228145) (lf 68726792478821) (lf 1695751))) (node (node (node (lf 10000343173) (lf 123157382692916) (lf 10000343173) (lf 10000343173)) (lf 129204227498147) (lf 15906480269) (lf 1711436586065690716)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 6376087579) (lf 3260711)) (node (lf 981886983952621714) (lf 68723570810909) (lf 7181492323) (lf 3391851)) (node (lf 123708011454609) (lf 1153027620231053472) (lf 130307900350637) (lf 1032199))) (node (node (node (lf 10268778629) (lf 15301640246) (lf 10268778629) (lf 10268778629)) (lf 103915728511147) (lf 62128917192721) (lf 1720444884831944766)) (node (node (lf 86321931657363) (lf 704591) (lf 86321931657363) (lf 86321931657363)) (lf 103915996881045) (lf 123709890978005) (lf 3424567)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 61029808365607) (lf 3449251)) (node (lf 55528894275619) (lf 125907840344261) (lf 62129856929895) (lf 125354526933016))) (node (node (node (lf 918828891648401540) (lf 131953878499386) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468971) (lf 1744981) (lf 3285391)) (node (node (lf 6641530511650192507012) (lf 125358553464916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339772813337) (lf 8265136760400524181660) (lf 3227975)) (node (lf 12819112095) (lf 35738356211743) (lf 16175145161) (lf 10200743943)) (node (lf 12148056197) (lf 114912455598217) (lf 111225344864161882050265136) (lf 10469687324)))) (node (node (node (node (lf 1597573) (lf 131952938975276) (lf 1597573) (lf 1597573)) (lf 127555161342088) (lf 5436448781) (lf 679987)) (node (node (lf 11879587985) (lf 14227767363) (lf 11879587985) (lf 11879587985)) (lf 11215908654132681342992) (lf 6510272585) (lf 3277083)) (node (node (lf 1269787) (lf 16107044966) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 123710025212065) (lf 3514795)) (node (lf 123705863954589) (lf 96716463925156082222497824) (lf 62129722662957) (lf 704519))) (node (node (node (lf 13221601413) (lf 138550545711156) (lf 13221601413) (lf 13221601413)) (lf 1053937981860438178) (lf 778319) (lf 14020088513050138345532)) (node (node (lf 29139004465171) (lf 13422420040) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 1810525) (lf 3309867)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 13134568226422340206628) (lf 3375473)) (node (lf 1335331) (lf 680003) (lf 132507057823917) (lf 98966247473176))) (node (node (node (lf 110511187435657) (lf 1032246) (lf 110511187435657) (lf 110511187435657)) (lf 130304812916909) (lf 123709085524113) (lf 17249050849)) (node (node (lf 117108525670547) (lf 15301640271) (lf 117108525670547) (lf 117108525670547)) (lf 103366241058964) (lf 121510733455517) (lf 3391803)) (node (lf 2214846491) (lf 139100905971869) (lf 13208364209916567142438) (lf 3391869)) (node (lf 55528894275589) (lf 125908377247941) (lf 69826572574767) (lf 10201579544))) (node (node (node (lf 1433745) (lf 13087801408) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 6241820693) (lf 3416479)) (node (node (lf 30238247673875) (lf 14228111444) (lf 30238247673875) (lf 30238247673875)) (lf 94905178124558541550665770) (lf 53332690034775) (lf 3260747)) (node (lf 12819095703) (lf 34638576148511) (lf 7449976939) (lf 11543830572)) (node (lf 8412526040113556504708) (lf 1044945627757707400) (lf 141303419363537) (lf 131951865233436)))) (node (node (node (node (lf 1597587) (lf 102266661453876) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 14027432133) (lf 8523849851)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 12953460911) (lf 6510256153) (lf 3522845)) (node (node (lf 50031738724379) (lf 16107159664) (lf 50031738724379) (lf 50031738724379)) (lf 35738221977645) (lf 141302345375905) (lf 3457381)) (node (lf 88521223381137) (lf 11806208975238511067168) (lf 68726792429645) (lf 15301640199))) (node (node (node (lf 188423) (lf 548918) (lf 188423) (lf 188423)) (lf 33538393350187) (lf 1827023) (lf 141304224522429)) (node (node (lf 46731190542357) (lf 123158724870216) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 68725987057749) (lf 3375413)) (node (lf 121506572230805) (lf 139100906021045) (lf 130307766132933) (lf 3482023)) (node (lf 3422904355) (lf 1613893) (lf 139104127590605) (lf 10201096216))) (node (node (node (lf 1155085) (lf 109963645616186) (lf 1155085) (lf 1155085)) (lf 8707655931444491223180) (lf 8855378520966094717072) (lf 17248952545)) (node (node (lf 117108525703317) (lf 16107044943) (lf 117108525703317) (lf 117108525703317)) (lf 34638307680279) (lf 123709890928797) (lf 3375425)) (node (lf 2080595991) (lf 9298023808194401632412) (lf 62129454243913) (lf 3539325)) (node (lf 12148056227) (lf 8412670172895966150788) (lf 131957436039342) (lf 102265050841116))) (node (node (node (lf 1695903) (lf 116561118134336) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 14765695124) (lf 3383707)) (node (node (lf 84023517546408279781031942) (lf 16107044950) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 104466222637226) (lf 69825364451415) (lf 3195219)) (node (lf 35736342749213) (lf 69823216672815) (lf 109412288176133265261609002) (lf 1105974)) (node (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 132506789224625) (lf 11543167020)))) (node (node (node (node (lf 2483101701) (lf 12080242740) (lf 2483101701) (lf 2483101701)) (lf 10994736874783114616866) (lf 15906480325) (lf 8523833451)) (node (node (lf 5570224147) (lf 835651) (lf 5570224147) (lf 5570224147)) (lf 106114751766673) (lf 6376104027) (lf 3309861)) (node (lf 120409073885339) (lf 68723839311917) (lf 1153045214564843680) (lf 3424615)) (node (lf 123708011454621) (lf 141300197728417) (lf 132507057873125) (lf 16107044871))) (node (node (node (lf 1237127) (lf 1695798) (lf 1237127) (lf 1237127)) (lf 59926672416781) (lf 62128917192781) (lf 139104060407996)) (node (node (lf 46731190509573) (lf 138551887888456) (lf 46731190509573) (lf 46731190509573)) (lf 11363464596172608782356) (lf 51132995575837) (lf 3506485)) (node (lf 121508719763613) (lf 106115557138605) (lf 129757943210180) (lf 3424627)) (node (lf 93469629776035) (lf 55531042086981) (lf 8855504637150434525356) (lf 13892780056))) (node (node (node (lf 42334217805837) (lf 12482953274) (lf 42334217805837) (lf 42334217805837)) (lf 1433647) (lf 5704933395) (lf 3162371)) (node (node (lf 99516339626117) (lf 1032271) (lf 99516339626117) (lf 99516339626117)) (lf 11437233557518980268054) (lf 139103053717709) (lf 3522881)) (node (lf 6375858207) (lf 35738356244535) (lf 16175145189) (lf 3441023)) (node (lf 125906229436579) (lf 113263053914246) (lf 62129856716849) (lf 109961632350236))) (node (node (node (lf 3288473613) (lf 12885737536) (lf 3288473613) (lf 3288473613)) (lf 1450033) (lf 5839151127) (lf 3293455)) (node (node (lf 1677910037) (lf 15033221216) (lf 1677910037) (lf 1677910037)) (lf 104466155389082) (lf 122610177917086) (lf 3539285)) (node (lf 35736342732825) (lf 105565935485086) (lf 1941613) (lf 12886007872)) (node (lf 11208532105) (lf 1794255) (lf 8892402629997261095088) (lf 13087637548))))) (node (node (node (node (node (lf 1106053) (lf 123156845821996) (lf 1106053) (lf 1106053)) (lf 127555161342116) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 10805715081) (lf 13423370312) (lf 10805715081) (lf 10805715081)) (lf 62126769446957) (lf 6510272597) (lf 3424537)) (node (node (lf 84122707067016) (lf 131956697071716) (lf 84122707067016) (lf 84122707067016)) (lf 68723839311931) (lf 6510338081) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 35738356228129) (lf 68726792478765) (lf 1695879))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 129205167038635) (lf 1695823) (lf 1711436586065690684)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 14967087323) (lf 3309863)) (node (lf 1286173) (lf 68723570745373) (lf 6913024035) (lf 3457387)) (node (lf 7084274890716363292816) (lf 1153027620096835744) (lf 139104127639725) (lf 1106046))) (node (node (node (lf 110511187370117) (lf 835638) (lf 110511187370117) (lf 110511187370117)) (lf 130304007577771) (lf 101553310987325458780586000) (lf 1720444884026638398)) (node (node (lf 99516071190675) (lf 1695830) (lf 99516071190675) (lf 99516071190675)) (lf 12617949348) (lf 139103322218715) (lf 3473719)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 13208364209916567371846) (lf 3187075)) (node (lf 29140078338053) (lf 125908377215173) (lf 69826572574827) (lf 10201382936))) (node (node (node (lf 9961593105864873607174) (lf 138550948364346) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 5704933397) (lf 3293443)) (node (node (lf 7822230218758660702340) (lf 14227914836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737953558553) (lf 9298167940976811278492) (lf 3342663)) (node (lf 14966595743) (lf 69823350956087) (lf 1974505) (lf 10201653272)) (node (lf 15369412773) (lf 128106595131529) (lf 13577312605488510795824) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 138550008840236) (lf 1204359) (lf 1204359)) (lf 127555161325704) (lf 6241755205) (lf 1666398938913718322)) (node (node (lf 14027071633) (lf 14228676692) (lf 14027071633) (lf 14027071633)) (lf 11216124826914795126800) (lf 6510272537) (lf 3326235)) (node (node (lf 32437673631771) (lf 16912449638) (lf 32437673631771) (lf 32437673631771)) (lf 33539064438813) (lf 141302345490641) (lf 3375461)) (node (lf 106113677910169) (lf 11806208975238779568176) (lf 68727060930637) (lf 1106006))) (node (node (node (lf 11074183301) (lf 12080627764) (lf 11074183301) (lf 11074183301)) (lf 1053944579064422562) (lf 909391) (lf 1711436585126035516)) (node (node (lf 46731190509587) (lf 13893173320) (lf 46731190509587) (lf 46731190509587)) (lf 3959873587) (lf 68725987057755) (lf 3457325)) (node (lf 85837127663781805736230924) (lf 139101174472891) (lf 13134550210374361710628) (lf 3408241)) (node (lf 2617548835) (lf 811075) (lf 139104396091597) (lf 10200989720))) (node (node (node (lf 13490069641) (lf 105565599039546) (lf 13490069641) (lf 13490069641)) (lf 130304812884133) (lf 132505178546321) (lf 17249050817)) (node (node (lf 117110136283283) (lf 15302516836) (lf 117110136283283) (lf 117110136283283)) (lf 34638441930791) (lf 139103053766813) (lf 3440955)) (node (lf 2214846487) (lf 139100905906333) (lf 1908841) (lf 3416479)) (node (lf 10773132750418740527108) (lf 125908377182341) (lf 69826438324327) (lf 94568469331996))) (node (node (node (lf 1695889) (lf 109964048269376) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 12544200348022960848916) (lf 3449251)) (node (node (lf 30238650343447) (lf 15033172054) (lf 30238650343447) (lf 30238650343447)) (lf 94905178124558541550665754) (lf 69825498701915) (lf 3342667)) (node (lf 14966579351) (lf 69823216705591) (lf 7315742763) (lf 12080021511)) (node (lf 1368103) (lf 1044949476249747592) (lf 132507057856721) (lf 138548935098396)))) (node (node (node (node (lf 1597603) (lf 105565196386356) (lf 1597603) (lf 1597603)) (lf 58826892337187) (lf 14832771277) (lf 8389615723)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (lf 12953460909) (lf 5704851481) (lf 3522847)) (node (node (lf 10404368998033204142098) (lf 16912466044) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221977629) (lf 1153045214564942032) (lf 3539301)) (node (lf 106113677893785) (lf 11806208974138999439392) (lf 68726792429613) (lf 15301927012))) (node (node (node (lf 319495) (lf 1597494) (lf 319495) (lf 319495)) (lf 59926672416811) (lf 1958095) (lf 140754468831452)) (node (node (lf 29138736029701) (lf 125357748158536) (lf 29138736029701) (lf 29138736029701)) (lf 31339638464533) (lf 68725987057741) (lf 3391797)) (node (lf 88521223348365) (lf 103916399599773) (lf 130307766132901) (lf 3539313)) (node (lf 11208532131) (lf 55530505183301) (lf 139104127590573) (lf 13087473688))) (node (node (node (lf 24740957921293) (lf 12482895930) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488486540) (lf 8855446076609906966672) (lf 17248952513)) (node (node (lf 99516071190661) (lf 16107823216) (lf 99516071190661) (lf 99516071190661)) (lf 34638307581975) (lf 139103322218701) (lf 3408193)) (node (lf 4228112411) (lf 9298010295745849426076) (lf 62129454227529) (lf 3359103)) (node (lf 15369281699) (lf 1630279) (lf 131407344681134) (lf 105563585773596))) (node (node (node (lf 1695919) (lf 12885606464) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 14295793812) (lf 3162383)) (node (node (lf 87421443301523) (lf 16912449622) (lf 87421443301523) (lf 87421443301523)) (lf 104466222637210) (lf 69825364418591) (lf 3277139)) (node (lf 35736342749209) (lf 69823216672799) (lf 16040960235) (lf 12482723847)) (node (lf 10847144907794593103878) (lf 1695949) (lf 141303419117745) (lf 102266124582956)))) (node (node (node (node (lf 2483134469) (lf 13893009460) (lf 2483134469) (lf 2483134469)) (lf 96218878664867) (lf 13758931085) (lf 8523833435)) (node (node (lf 3422773267) (lf 1597542) (lf 3422773267) (lf 3422773267)) (lf 12953460881) (lf 6241869907) (lf 3326245)) (node (lf 120409073901723) (lf 68723839311901) (lf 1153045214430625952) (lf 3457383)) (node (lf 106113677861009) (lf 869299194305052832) (lf 139104396091627) (lf 16107233392))) (node (node (node (lf 1368199) (lf 14227767350) (lf 1368199) (lf 1368199)) (lf 59927477723173) (lf 62127843418129) (lf 1153060608667254972)) (node (node (lf 46732801187861) (lf 13422805064) (lf 46732801187861) (lf 46732801187861)) (lf 11363446580124630417428) (lf 68725718556701) (lf 3522869)) (node (lf 121508719730837) (lf 106115557138589) (lf 129757943210148) (lf 3473779)) (node (lf 1351717) (lf 55531042021381) (lf 9298240007368015970476) (lf 116558433779736))) (node (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 6107619411) (lf 3195139)) (node (node (lf 117108525670533) (lf 1695870) (lf 117108525670533) (lf 117108525670533)) (lf 11437260579666835849238) (lf 121510330736797) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 35738356244511) (lf 15638241481) (lf 3473791)) (node (lf 12148121765) (lf 1646665) (lf 62129722499121) (lf 10469629980))) (node (node (node (lf 5435957261) (lf 131954281152576) (lf 5435957261) (lf 5435957261)) (lf 35737416622125) (lf 5839052823) (lf 3326223)) (node (node (lf 84626873552489231146975240) (lf 131956428636256) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1548349) (lf 1843297) (lf 3408215)) (node (lf 35736342732817) (lf 105015844126878) (lf 62129722712165) (lf 1597575)) (node (lf 11879637129) (lf 1925327) (lf 9445818464106941382832) (lf 109962706092076))))) (node (node (node (node (node (lf 1204357) (lf 125355869110316) (lf 1204357) (lf 1204357)) (lf 1044931881714614408) (lf 1679437) (lf 811091)) (node (node (lf 11879456905) (lf 1695811) (lf 11879456905) (lf 11879456905)) (lf 62125695672337) (lf 5839167561) (lf 3522841)) (node (node (lf 87971199107208) (lf 138553766936676) (lf 87971199107208) (lf 87971199107208)) (lf 33539064504365) (lf 6510321745) (lf 3342687)) (node (lf 88521357631641) (lf 35738222010417) (lf 68727060930661) (lf 14227767303))) (node (node (node (lf 10000375941) (lf 12080431156) (lf 10000375941) (lf 10000375941)) (lf 102816082649251) (lf 663631) (lf 1711436586065559612)) (node (node (lf 1220629) (lf 1032259) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 14832853147) (lf 3326247)) (node (lf 51129237069845) (lf 106115557187765) (lf 1876069) (lf 3285391)) (node (lf 8264866511433774596240) (lf 565315) (lf 139104396091621) (lf 85772107743256))) (node (node (node (lf 13490004101) (lf 16107044918) (lf 13490004101) (lf 13490004101)) (lf 130303739125925) (lf 132506252353741) (lf 14093884496544365527102)) (node (node (lf 117108257235091) (lf 15033172047) (lf 117108257235091) (lf 117108257235091)) (lf 12617949332) (lf 123709890977949) (lf 3522871)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 13208364209916567371814) (lf 3219847)) (node (lf 55528894341157) (lf 117111478853765) (lf 69826572574823) (lf 131951596797976))) (node (node (node (lf 1187975) (lf 12483280954) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 46734814781461) (lf 3326211)) (node (node (lf 7822230220957683957892) (lf 131955623329876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953542169) (lf 9298154428528259072156) (lf 3195211)) (node (lf 10671579287) (lf 69823350956079) (lf 16175145161) (lf 10469212167)) (node (lf 15369281669) (lf 128107132035209) (lf 13577312605488242360368) (lf 125354795368476)))) (node (node (node (node (lf 1335431) (lf 11543756844) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 5167947789) (lf 2105577)) (node (node (lf 14027202705) (lf 704579) (lf 14027202705) (lf 14027202705)) (lf 11879702701) (lf 5839069209) (lf 3391773)) (node (node (lf 32437539397651) (lf 1032294) (lf 32437539397651) (lf 32437539397651)) (lf 68723570860077) (lf 141302345474257) (lf 3391845)) (node (lf 123705863954585) (lf 11806208975238779568160) (lf 68727060930605) (lf 15033171975))) (node (node (node (lf 13221666949) (lf 12482723894) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 1712335) (lf 141304224653533)) (node (node (lf 46732801122323) (lf 116561655005256) (lf 46732801122323) (lf 46732801122323)) (lf 3959840803) (lf 68725718605909) (lf 3522861)) (node (lf 88521223397517) (lf 103916399665325) (lf 13134568224772871192612) (lf 3441009)) (node (lf 2885984291) (lf 1614019) (lf 139104396091565) (lf 102264782405656))) (node (node (node (lf 13490135177) (lf 12482797626) (lf 13490135177) (lf 13490135177)) (lf 6936768500368374268044) (lf 132506252353681) (lf 141304224686273)) (node (node (lf 86321931657349) (lf 835663) (lf 86321931657349) (lf 86321931657349)) (lf 34638441930775) (lf 123709890928845) (lf 3522875)) (node (lf 4228128799) (lf 9298023808194401697964) (lf 62129454243941) (lf 3441021)) (node (lf 10773348923200854310916) (lf 7822338331541218279556) (lf 69826438291503) (lf 98966515908636))) (node (node (node (lf 1302663) (lf 12885549120) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 121510330671253) (lf 3514795)) (node (node (lf 47832447000599) (lf 15301640278) (lf 47832447000599) (lf 47832447000599)) (lf 94905178115550791936065562) (lf 69825498701911) (lf 3244369)) (node (lf 14966841503) (lf 69823216705583) (lf 7449960547) (lf 12080701492)) (node (lf 56628540137507) (lf 1044949476249731208) (lf 141303419347153) (lf 10470015004)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831877675) (lf 15906513101) (lf 8389615707)) (node (node (lf 1812111379) (lf 15301640259) (lf 1812111379) (lf 1812111379)) (lf 11879686289) (lf 6510157849) (lf 3178785)) (node (lf 102815008792731) (lf 68723839311925) (lf 1013431976714698912) (lf 3359079)) (node (lf 123705863938201) (lf 141300197744801) (lf 59930162339885) (lf 835591))) (node (node (node (lf 581639) (lf 13422362678) (lf 581639) (lf 581639)) (lf 59926403964965) (lf 1712209) (lf 140754468831420)) (node (node (lf 46732801155093) (lf 13422608456) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 68725987057693) (lf 3424565)) (node (lf 103914654638229) (lf 139100906021037) (lf 128108474179749) (lf 3359091)) (node (lf 11476967587) (lf 55531042054213) (lf 130307497500845) (lf 109961363914776))) (node (node (node (lf 42334217707533) (lf 13893058618) (lf 42334217707533) (lf 42334217707533)) (lf 8707709974640019669132) (lf 5839167571) (lf 17248821441)) (node (node (lf 117108257235077) (lf 16912449615) (lf 117108257235077) (lf 117108257235077)) (lf 11437260579666835947558) (lf 123709890863261) (lf 3440961)) (node (lf 6375596059) (lf 9298023808193998979228) (lf 16175145189) (lf 3383707)) (node (lf 99517413499043) (lf 56630687899719) (lf 1974385) (lf 10469531676))) (node (node (node (lf 927837191354318982) (lf 123158187999296) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 120960574849172) (lf 3211535)) (node (node (lf 86871553228934) (lf 1032278) (lf 86871553228934) (lf 86871553228934)) (lf 855787295844155546) (lf 105784551419033653416149022) (lf 3342675)) (node (lf 53328528793625) (lf 106115691405487) (lf 15906726059) (lf 12483354682)) (node (lf 11745419427) (lf 1794253) (lf 9445818464107210014928) (lf 105564659515436)))) (node (node (node (node (lf 2483200005) (lf 116560312827956) (lf 2483200005) (lf 2483200005)) (lf 102816082665643) (lf 15906611405) (lf 8523833403)) (node (node (lf 5570256915) (lf 16107044931) (lf 5570256915) (lf 5570256915)) (lf 16174817457) (lf 6241869851) (lf 3211559)) (node (lf 120409073868947) (lf 33538661785629) (lf 6913040483) (lf 3539303)) (node (lf 123705863905425) (lf 1153027620231151792) (lf 132507057873069) (lf 16912449543))) (node (node (node (lf 1630343) (lf 704566) (lf 1630343) (lf 1630343)) (lf 90673421238059478307651620) (lf 62128917192777) (lf 1720444884832075870)) (node (node (lf 46732801122309) (lf 14227767375) (lf 46732801122309) (lf 46732801122309)) (lf 11363464594523139899412) (lf 68725718491165) (lf 3359031)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 127558718357668) (lf 3539315)) (node (lf 29140078338083) (lf 97926090784102505085681668) (lf 9298226494919463764140) (lf 10201251864))) (node (node (node (lf 95118293049477) (lf 125356808634426) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 5839151123) (lf 3227907)) (node (node (lf 117110136348821) (lf 14227783764) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 139103053717661) (lf 3227973)) (node (lf 10805829787) (lf 69823350956091) (lf 1908965) (lf 3506559)) (node (lf 11611185285) (lf 44535120453701) (lf 13577312605488510992464) (lf 13892812828))) (node (node (node (lf 3288604689) (lf 138551351017536) (lf 3288604689) (lf 3288604689)) (lf 62125695688749) (lf 52232641470487) (lf 3178773)) (node (node (lf 88520954912905) (lf 138553498501216) (lf 88520954912905) (lf 88520954912905)) (lf 35738222026805) (lf 6510338141) (lf 3227993)) (node (lf 53330676293661) (lf 1581121) (lf 68727060930667) (lf 13422362631)) (node (lf 15637733513) (lf 1794243) (lf 9445818463007429755056) (lf 13892943916))))))
set_option maxRecDepth 524288 in
private def p2460968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a3c2ba43d3875e0f4a07ac0c301ea040a35bc6130d6d15d62fe85ff083e15d42024a93809e041a548c419082a0fa2547c3af07620fa24dbc29d136d2a360248108951710d421785fc951316542c789048cff011c33f4a0f85761ade35b8a0f0c4d2a1e027820c950b0744110824e95070a9c18582be9503184c321465b8e8a196c00146df8e821b7a1f7c569009e0fba53fc295073d03fe042802301fe014253ec9390e91266e2b2899a8ddb12dc31343f38dda0fca53dca7b0f951a0e15d868301f929ee24688f694f30a9c17f82ba94ef0a9416d4a7589be11ca4e7c30b139d29ce1c7835b10cd29c635f852a94df0cc41624a6d8ad2013c1f549358a461494494438b85ca0d6c156838b126a2972535c5630c2129a61528a2694cf03b4075866094730c1451c494586162512532c2e70581298e1ca817b0fdd29261db8a48939315942af89c9122529863128a5f92da17a252ec0ef05b127262c38908923f0f5c2a4471385360a4403b428b8516247c03246bf93921c4a343c5870c491a163a186848ce319c434346778cee0192339c6bf0ce61b4c1c74a5b87ae296628f854494af24bc15f4a5586b20e8a529c0d308e5294606f82c6949f07941624a4d8c962402525c30314951ba637483f2949705ec1c74a498a3e14a2523c3b70aaa14c2522c4930f95290e0c1838e9483078429e4a3f8686193431e47018b7218f2375c7010cc70fcc33186ea845b09cc0dc822c833f286c0f382090a7a14fc20d8025079d063e0c7819e947b0a142c78a38947701ac14d837d074528e630c835b0c4a28de49f838c946b00cc01a82da9467184c27784b31463190c517c9e30c4d28b629586010c491c2e15283130e1528ae49a838c945302dc1604a2786420ae2512c0a31447129c0904a21864e0b1250fc55f0cff079c10440c18006030432d87450cfd287619f86389437079c1e6853e94330d941c6495d92ba1b2250bc94714211d563aa87570d65011602283c707d5022e045827100ed28562e384ef0c89284e15382ff057128463098624941f1d0c3a7456f8ad615bc2944a0d8c3e0baa505c6050c85282649782b8940f06540cb88768df31d0c37c41a982c206a24fdc31513f528161b682d88d1f0c743474a038c0a189a500c293073a09dc10549ff88b212bc23649fd8b8e177a373c56913251a4637383f28cdf19bc34849fb85c219aa180c30110c927e60f681ba93ef0db444049f5844e0bca4ddc377137527ce277864293e3057c4edc2f505f2058c4ed49ef867218e2098c2f302620bea4f6c5690c211a3e347812893d7032416349e989be279e1a2863893cb190c4f1c9650e9125ee10581b504191c5e4bd871693c3245c3d649df81a604124eec313062e20324edc27500ed276601f83da93af16d429e49d592820b020d2c20f0af1059628a851d02ca06924e9c41b083218d235ac349058919ae160866b0d6925be4dc83eb07da0f0c22a468f8d1e0e52335c66b12dd274630985950c49273e30c8626938327044d449cd8c2217d41f783ed075e0f6a0d4c5130351272e19d82c48d5b0904356862493931ccc3a849c7878a14fa4e2c41d00c1270e38a86bd057927061f683eb078211524dfc9af002d26f6497852c8847093c128842300c126ee1bc8076937310bc21883ec8d2719c434946ad8ea21ccc35649b7852601da4dac72d0e1f1d3438749b3841a082c0da81ea9363074c16249af875e0ec41f549ad8e1e19ac39685e893570cfc16249a987da0fac20983d2934f0c8c25b812c934b0c8c25e862a93470cfc16349a1818a0b1a4cfc99f052a0a6443e499f8fee0a7c405494192461b52354c7470d5113e627c84a88d1f2504347499d8a3e14ba4cdc6490c2122364468016933311241f649978c9618424cac55f132719343084991878a14ea4c7c4490a3926361e2856107d51c463a1871090a321443bb80169317068408349898ca214724c3c29f0bf1261614f820a93072054326882a8e4f15840f282088a87150c32046a38e4e1a8a4c0c55f0c2125fe4af839092fb0364163497b8eae1caa4bcc36d0c8525de03283f30cee1d1c37344e5880613924bac3b308e925ce269847292e3137c31c493789a211ca385c365126e0e32384c70b0e1125be36a839492db1d2c396496b92ca1caa4b4c0cd058d257e4af87548e371d0c38d46c78ce21b1a4b3c55f0a7925963ab875492c71c6c3a1875a92c31d6c361c7430d85257e3ab86d28d7b19c435e46838d6a1d3434147378c1a189c39b895d8eae1d224adc0c708e5256625e862692af06f4106419f833e01da4aac7370c1919f602e82588cd30194334867c92a70c844a8c1c70571253e0dc81f89297155c4a5494d83d214f24a5c5ab0a792526153862b0576251e336874e928b0a9c15d4943927e0e3a4a0c74d0da924fe36a874b8e9a1d2a49ec1ed037a081249dc70d12731d5c38b493785ae24d636989338eae1afa330c00300ca19743a386768cbf000c330865e926314ac497c6b9125b1ccc389492b854a0aea36dc6710db524a600183f30cbe1d04374492789a218d2492c33f0c6d19b633686b6889f186431242a1889e0a842fe4667800619a433349238e9a1ad2490c065051a247e33a87450d6124760ee82c48803100400b45c983e217242a3491b878a11c248cc2850719245e17082e50f55) (q (ReplayFast.packedGroup 6 0x18fc4b585de968728444b685e096830bf418b831b063a204c3fa87d3058a075c580cb01058d2cfe49687510c492cf6277863e967718944b685de931f194c4c7409985da026459cc2eb05da15b459bc1150d1a0fca59ac55d0c212cce40283410fc92cc63e689eb0e092cae3f480db16552cbe3e880db0e812b4e1b682ad15a6258452e4b2d92c22b4258fc8c7163d2cae3f480c90e7119f614d867c86bb13a4540414b86ba052c1c74b2981b603243ab42b18562116c37a4b278c320c444ac414b82960bb21b5c2ad01da0daa577c691160a2bbc4bb49cb83d2272a592c56b12ed2c8e182830b10292c861b68640963f1e3c4498976963b1fac1a3880a8dd71f941a3880489831bac2604b1b82a60bb258cc7e50192036c3a34b17897216343114a35946a1dc258ac427085a177a589c5c30a892c460c08664843715c410d436b86d60b62587c8d9002a002c0098744961b259428c84e90c851e2646087889617169c31a4b098b5e16e446a80150016004c00b4b07854e299a582c37506e619da581c7fb0dd12c0606480db10a10c0e1818aff82fe0e3a57ec0c901b61d0a57dc33f06961f5257cc35915952bde0ba835d071d053e0a781510c852bd6216842b0c7d2bce1d583ad12a92b9630f84f115c92bc630f836f15df172c32046a38dee1d6a345c61f06b60ab41c786d312661b244b28a0505ae28341768aeb0c86190407580ed04ce06c4251811503ea1a8c3454aed816e29e617f8a788b1316243744aeb86be2b42574c7230d712b9e2e3863e95cb0dc43214ae38b8e2b44570c96b0bc12b7e4a082b88f13002c3c44a4b86be292a54bc871152d29e653c835f15bd229600588a495bf25041c74add86ce0da43324adb8c3e0d7c4f94ac1903a2b0256cc18302f61f9256bc83b002a002c009874095ab26d42f04ad38c3e27ca568c61f15952b3e1db852c959b187c1af838d12be2b2e2e386409593147c2a4463d868616bc31e4ac789da13c44bb4ac5868618e2561c64d11012b0600a801300161cf254bc0150026002c39f4a67816e0aea4ecc1d7058927364f58746938310ec4bb49af8ae225be00186ab0435253e52e88209153259432048a5802a004c3994789802a1e22450c64d0c9621da44ec2110cc1226629f853d08360f3a0b3c167014a03da44ac33500ba093a448c893118e1e3c330488d850215fc4bb488983da2a5c16d48858cd21c1a435c295073920d615287950576205e49186c08ff70aa4155865e8fb3107c20d8476823f047c17a44f9823a130c27c467b89da13bc1f986630cf6199c29089548f6b129c17c4795854a0b621ffc2a505ad047e08f83fe8f13004c3ab4699875e11da015c02b00c1196e32d865f0d321ba42c981ce8f0b21c4112800b10e2088411280130e7d1df64b789ae8ed7158c4e6470b85c21c2a3b4c06f13b10ec621883b0802f1e7400b47478f221d1a3a2c7a10e891d0e3b287428e831dcc3a0473f8ef61cfa39ec76f0e791d5e3c4888c8e771e3439d47398f321ce2399c7690e651cc63ca87308e4b1e9439247058ed61c1237fc7810dfd10163c284048e9b00f44a743db88620f6a368c7850da10f6621483a907b110163be8404802b0054202400b80161012009c0130809005e45080168e8f225400b4745914a005a3a1c7b5002d1d0641a80168e7f21ac00b473d902e005a39dc891002d1ce644e80168e671f6400b47319132005a392c8a9002d1c163fd80168dff221400b46d19112005a1ffc3ff002d0ebe1d780168d4f1b44353469d8da21a72346c6d10d190196382806480071c1400146e38e821bfa350c7410d411b763a086e28cf31d1c33c46918e8e1a4232ec7470cb919d63a286748d131d14344415d8dba0572357c6dd0d5d1bde3a186f68deb1d3437a46958e9a1a52365c74d0d951bce39986f28e471ccc398471d8e661c722b9c7570ae5183639e860c8e431cfc30646f78e76183237ac7390c1915ce39085728de71c942b946958e4615ca230c6f708c119ee37a84608cf31bcc230415d8d2a0572032c67b00c919d633a80648ccb19e403240038cca000a4d7c9af138127364dc89cc8aeb2a2c2ba4a3d8066299a0cfc00b033d28ee0348a3a926b0eb449a49f1863628f24ecc07313e126a64d789a887630ec44ec40f5830e03d20d4c08d035128161568a048e4f013c39341f3806a07ca0fac03503e911861d584608ba310b42e844f7885613da1dfc3a7077d0f6601b83d8888b109c22240f3806603ca512c65314d5022e21a808a879f0ebc1e7405180720142229c42f08a51146217845088ab10bc22a40f7807603da4a7c273129d07e601e81f887a30ebc1e845d3886a174a27dc43309f50f6e1d883da8bab10d42ea40ff807203fa099c13314492ade219842f156d2afe2e38abd8a3e151a507c4bd141d2aee0f680ef05b5197632e80029573083c2bd8250956f145c4644ab5939e042c3a982ed0d9f1b7436746c98eae1b22315c74f0c5525563ab8954956708841794ab1852e01da557c45711e52ab63138aab928e0b02554c22505e52a9e191830b0fa52a9614a83a489eb13d42798976954707b41054aa180ca19d43a286968a8307842a04a9f80d601a41be4a0f864602f45074a9d886610bc28d4a9b86da244a54cc6130c4d2a5e0748102952b217443384ef10b52a3e02e813e8aeb) (ReplayFast.packedGroup 6 0x218c5f2c56517c319543084bd78a1221943098bd70c452f7e3a4875112721c8c5f24bd78a1221945a0884d0c2612ac5eb885d0cae068428e86110a3210dc2a6856517b613a45a2886297af12ac28488651682213417e84b3096e21643e980d917ba06540b3814296ff219c409888916fe21325c2c8670a1221943098b850c7e2f845d7c611174715942af8ba310c52e165ed86110caa2f5a592c411003e184c1ff8795150219040d68095093615ac4944889902620bc28488650c261dd4427885516d60d941c6838f111215942af8bdb10c6217c5d78640911305c403f827b054a184c5c28627142210445ef86b305720aec0de80a7040a2224361875b150219040a7849b04c22c925efc4110c2624cc4b283ff150219040a7826709362c925c2c2a50e921d4c49986bd07fe24f415c4b7f954a184432b8b7e954b219c2b2855f10c6217c552865710ba2e1442d4aa58aca218c433850910ca2a945bc885a839f1b4c36c893912ca1c8c0e7881317be21344338be590c2216c1eb8be50c2226042b2885f14b2218a5f2c6550cae218c42e843f0aa6272c4fe4be38a1221944338613150219045ed861117c3195c54a4bdf905e142443288670c262ed61b28a810c822f6c3088861152a171c5da4bdb8aca2f5e43085c710c5073e41782a50daa1b4c49987af039e0ffc16d80e917ae2f7c5ed884c97bf1b543a5850910ca195c433885d0c26124442c8bdd0fa62a9c3764bdd832a034c0814bd797ba2134491882f054a14244328aa50576029c15c81bd0e1e1844082855f03fe217c5eb89530fe92f765ed882e839f20bc15286d50e961c3c491850910ca073c55282bb014e260442f86110a9a159443088630a3e161c294862d14920ecc255847910b12f5e2848865052a2ee4102885f0a9a159443088630a3e161c2948a49076611d442c4aa585660bf45b58321154e21343fa81951549073e0f6882f054a1b543a586d312ca1424432884f10aa2f5c42686550cae219c431885d0c26073c17e8321154e1fd40ca829510d62ee41ac885f1502161c27f8622839f184c3a5892305720aec5088bc30c4e007c0d684ad039d2f5e41782a505661b54491850910ca2dac15c82bb003e06b45eb8bdb86ca219a34ec6170c4d073e2c3858f0b1a073c34e83f297af1b4c499882f0a1221943ba884f10aa0b6404a866717ae219a5ecc6270c4a104425686e897af1b543a586d312ca184c54086411422189c24d856b08220fca5eac6530aae18425d6c5c717592f4e05384ab08e5299653282b9016a1fea5e8c4d30a312f3e33b86650cba1fec05482ba94bf297c3164bcd8aca18425e5c2ab0cb92de62a6850916f221925e4ca110af6161c4c8885e978f0d9c1b48976978715fc5e14bc5850222344bb8bc38c2a18925e0c867152a184c5734bbf8b9617144bb4bbd804600b41044bbb804a00c41044b858a1221942c3854d0ad22184429851f087e0f5c5c24bb98abe07841024bb7887e154c4fe49cb8a1221942c785870fea272c42f4bb58ca6218a2a5c1ed0a952ece2c3855514c12ebe2c38bae97631d2c5084baf93c628425bcc86117522de25d6cacb1757258c2a54ba98b0e296c5d3ca7d14212e2625584b7171129662a785c714b12afe2a78abe974b03640f482c894b7171c52d4ba38b0e217a5d0c6bf0c592e7e06f8472973b28441b2894283170c6c1c6408b8bee17fc0c5808a971f2e3c5214b9b8916216a5cccacb0c021512428c0d510a12e5e1eb854a972b077435a4b93820e042405080f696ff216c245885c92af186c4ab458986ce0a041c9457d8afa16225b9c0e9020d27062e38acb0c8a186c56349578c3a25da29dc0d1058d14265b98b7f109a1424324853a8eef035c23a802502091d7e30e863e8e13110c4e0453b90ce218c42e88570eee0f6c307882f10c2216c1b28a150eb21c3c24687af090a122c42c885314da013c02283b3078a0fb43be885f011e153c28f89570a5909c62ab853b082617fc2fb82710ba91426284899b10c5142628489ed10a514264308b7310ba10fc2a98b7310ba216c430886716fe21344178365142a1d74391875f0e122a545c982850fea27f42bd86370c6a0d3425587d302fe14225c9cb7310ba2dfc42689ed10a610fc430855310ce20bc42d85c706ca179c4b58a1497230f5c2a24b8f92820aea5c6c58b0bc12e2e0c1817f0f5e2e2652987d2970f132431c4b858b8e27f438bc7170a892e0e42d848d10b92e062b2899296ff216c4c98b7310ba15a4245885296fb066414e83a496f70bf41d043e189a2192c0d0851d132618d42388937082e14cc1f08b4e96e72dcc4cb4b75816e20d25b9cb7510b22dcc42d4b798abe217a5bacb7509a211c449b8533083600bc5bbc56907a12dd63258b75124e21625bac85b132e2dce2b4848710a52dc62d3863696df1344325863896db2b8459e46338ad2184431982c692db18a44b685e482f30d8c0bc838e96d70c5c182881296830c145a04391850a163c1c8893f0c492da60e582bc96cf046417a4b658ad2125445d4b63862a0d9441a4b61854a0d9416c4b5f95aa14a25aec1dd065e0b125adc4e902e214625acc3d90dba1ba25abc55f120d2d562698a5296a7152c5a8c71d0d892d3e01783d0888f111c28e4b4d8c0a19025a5c45d08be24a25a4c22903752d1e19e87d2968b))) (q (ReplayFast.packedGroup 6 0x258c5e0c51f0a9e151a517c569111b18a45c588730f62122443a46298c521b8e37188e1091a237a371c4930d6b122447646298f7a1f04281c4850f7d12c628186228933205417187b087132e2c32a845484771eb44188b8b02932104089c48d107d011e2b4861104f608340238205007a2f041c1838707122f6c5f18be717d20b24053823b039e1264172848d1072212c41e883b0ee220cc42288410c3e037c06686530c961f443a08847109207dc1448acb00ee1d843ac81490d261d2c08984b1097e2f12089c289025618a4089888c8933073c2b4861104f608340238205007a2f041ee87b90ec61eec3de87cb01be033430f87a70e8607dc03b81490d6a1f2424c87c70ca61f044f984b7145d12661bf85d705120a0432c866509fa1b8c24c46b593361ad43e382850f5108ee5f482c504760ccc3e482e510912fa648b881084770e241c383830c222f9c11d82e5091a20444208b5d0ca629be3f98285108d08ee3d587cb16ba29bc16486130f521e9c05382850f8e194c3e089f3096e1d843ac86930e9604b411d862897c715a41c1838717b60e243088be7090a12243e087ab0ca6192c3e387c9050a2f8c3d48b5d039d2f9e41f82e50f7d2f8e30c8611090a12243e087ab0ca61f2c3e383910f520b143e2834715961e9c3ac874b164d2f6e17382e10f592f262b48a86978315a4384c04d0419176e38485db0ae5140e3a887230e9225942a785c713fa140c31f48a98c26171c5088b430e920e0c4544b83804a0f4a043c205010e0822592c49111752c0605e80b10f792af6191831510fd1bb630986ec95470b9c1c748a58fbe22924e5c27504ee06ea427c1db0589185630a85830c49204e53889d08d3b12c434e41618212058408246b189a219d62398471014e0ecc4de82c08c2f1a8433240ab8386072c3fd865d01560aea2d6c4e10b5a18ea284c199031201da210c143027e108403144b5832a0e920e7c1cf0a12219a0e7c82f039e213c171881305fa12d448e87f4896b0bf441781cf109e0b8c40984b505891426417884f0c2e0b3428487190cea15342af8bdb10c22af442f46758a121d6441781cf109e0b9442686110caa218c59288608a1320bc0e7884f05c6204c172884d0a1221943a586748c2f20bc0e7884f05c6204c172884d0a12219430b86759396284230bc82f039e213c172884d0e9225945f144b585fa1424432832506421f4c40981d3160112b635e8bce86c706b415c428d86c20d8c33486750d62185c25684b5178a0fcc14685858c2a161431246178cea1ac4313862d0c2a185c44689770b320a3242dcaa305b5213e42d8b830a1221945e0884d1682213c0e7882f0912123c42c88530ad2219c1b28a25071a218c36a874b17912f7e2a787749783073c5e0885d171615a4429848f10b52f5e32b819b07492de62c38a1090ab1afc508484f90b6213c24481ce909f2f0442e827b0a122194433885b109e0bf45a0884d0cae2e2c1cf854d0aca157c2b4886106b2218c42f885317c6258c52d484f90ba216c42a8b8b109e213242ac5650ad2218c5bc8852909f20bc0e7885910ba216c077850910ca184c13d884f10aa0d9424d881317ae24cc4b282dd0c8207b45ed82050c22077432987f5050a218a5ebc1cf0a1221943698749071e189c0bd84ab173e1f4a1aec96506b9126e152861301de297441a86c10d8602c43a5875b1422189c5408641093610442b584c0978313f45c1cb83039d2ed65408baf92be290a5d1c289111b16344464b8b8cae18425c4c4d312e6066c238851d01ba2e1620983d096bf0aec5e98626964b1424432865717812b865a88548954b2b843204a318eb21c3c2944a018b0e2d7a4a6c4af12ed222606f89728eeb2b2c2e38ae0839f1ebc0e788530a1221942b489ed0eea21744a6888910ce218442d86131402272c32a862310c61d242e389651679280642d886710ba20bc2848865109a19645a08365146228cc42c488990ce2804409894d0f5e20bc28488650c26188c3a4875312ca1b6c44481cf10a627b432a88630a122194309877510ba21842e38b3d10b52806409894d039e214c3d7804f0ad2142443288670c262a9431382fd16820c84553884d0fea06544358107140205ac1be4aa58f5e219c409882f0e921d4c4b286db170a222642682e1111125363ba885d0f5e142443284b3171221623bac1cf10a61ebc4f68569105e14244328775109e21545c5865710ce21343098b4106ca25344098889054a1b4c36a893312ca248c3a582b90576189c5928624929b073c42989ed10ce20bc32b884d06ca14244328b410c26289443185691299073e3d781cf154a216a5cdc96515952a965cd885d1716157c42f856510c621842a6882f1746204c1708aa510992e8e284886510ce2f5c5d44b8b905e142443286110cae194c433884d10c6184c1708b4106ca204c4a6c94d10c22dfe3128a9593c62b2a518c4fd105e142443286110caa2e244338a95109a184c1b28b411461073e3d781cf105e142443288670c262dfc5eb8b8b14221d245ef8965176a21325c5c86716fe2f5c28488650c2620bc4e5884d06ca0e3c5d78ba310b62534431865310ba27cc517850910ca12ac2598b8b10b125362bd858f0b0e1fd44a6885e974714245d18864975f14245d7886497af14244328b41109a2f7c5eb89cb9396) (q (ReplayFast.packedGroup 6 0x22343d6891709322f6c3e387650f861f2c02387bf13da19343e486130b0e1f145b6c54f0b8e2db25e0c9bb178201da5edc88d0ad21eb448b8be10931173e1b385cf0c812f063b483a08ecb1efc44687650ad20f6c3d68917093212143de83890c212a9620b8454911b22343df80470ad21f2c55287c9132e1f045e082c713620b140f18743019a18a25e0c33f0f620d2c620817f0f4d2a9644687cb17ee011c2b48613154a1f045c587b10f5a0d943e28acb0eb21d2c5d387c303ca14f4162857b17c52e9e309858717bd2a9644687cb0c2618843df876517ee175c023856909fa12143de861107b619643d683890f8a0dfc3e185c70a9e2f6c2c382cd15492ca617e82c4911b2234622856917e92236622856904762fbc6228bf70566011c2b48c4b189e2ca45f9888d0c22271c1628399040a07b45e0848d174e23ba5f9c56917152ca60ee81e503c6074c0de8bf3058e3074594896901be1ccc1928704965320045948c53864a1f8260ecc1d019a239442a88e2983b1cc442a873897e715a417e81dd03ca078c0e981bd0c222e2c60e8bf310aa314624688ee989f15a4439887b189e06f40e981e303ca1cfc43c896905fa2152627c5c7138e0b1443c82fd1847153c6244c1981b630625f7cc45184615a45f74c47988e16ea611c56911ea21fc3088b8b1845313624488f4989715a462284631119311e20184e2988b2fdc023856905ca31145f3884b107a21142e38611188e271c16282c910860bf406f854f0fa205ec62488490c9631044204c498b0e2d0a623c773037a074c0f181e5183e1d0442180cd12d218cc17e8855109131162448be698870cc41634c4185fa0ccc0e78adb06be25fa61cc33305e930660f182ca965f1f444f582c5058e074c5974bf78ad22fdc30846a3855a1a8a5fbc569183230e432a8bf70f6130e660c856917ee1f1a60ccc191226306461c8a2518771f2c2468900983330ec60c87c70c921f2260ccc3b05ca30644234c3d91fe192447e4c3b987230ec61e8c4105ca2104329884698831f1c51287c0987b121424686130f7a1eb41b289f30eb21d2c61e81dd0f5230fe18d89d0987b0b1416482fd01be189c25b87a6987730e42b48c3b0f8e1f0c51281e50f8212144e387bc98770b9461c8847144a12344204c3997ce119a61bc041041930d620d83d2986721d41428802986321cc1428800985f21ec616c285101130ae43c8285100d21562c38855182d30a619585090739309661286550c9a2442612c87d0c9221fa608cc09110129be329865710f9119e43a865511e5011e233804713da2fec32b8c131467123460046bf90960b8c41643898ad20e22023c467008e077435f82e514de2894420848d17cd1afe519804703ba07940f181d313da15a413d8c1108ce06f435f8c27184a1cfc3268744984f21cc32688e8984b307c066863311ea21fc32b8c23891a305235fcc230ca6195c39f88790fee21cc43e89690b2a307c17e887b095618b435f8c169847307424688df11e223bc401887511ee307c2ca86550c2612ac25888f298431cfc32a8016983f11cc23880cd075d307647088050e8e23e4603890111f625a460b82fd0e221d3c4e84a33808e07744f684670ad2118c446838705ca29bc51286491466212260cc6491091305645088fe94df0b945374c1390460b8c4204a3387060b945f3883d108228cc4254c11807200f410544678f96011c2b489ed0f5a30543e486130f8a1efc233875918221f045c58653182530464f98b3d0706171c3d886550f8d119e23387bd0f8a15a43b283db008e27b43d68c150f9206f4387874b18221ec432a87c7182e1f0c1c4c3c513220fa41f5841701120e2260bc587183530461c3891703ca0774582c7c313a21ea2233c04713da1eb460a87c908ce1f1c51286550f821ec41c1838714662f9a233c56913da011c3d68c150f92184c60887b10cae1f0425984670f5207843e185870c461d244b28c1688cf011c4f687ad182a1f2460887b10cae1f0425986130f661d8c3dc81bd0b1e09fc14386230e921d4c4b286bd18321eac1528321057e02f405f80af0f4e2c1432e81ab183a0d641b681cf06562d9c3a181e70f8614842334c1d95961f12582cb050cee13c432144678c461d3c388852f08ce1cda60dc51f0a9e14aa60cc56903ca305e3e28bdb059a2b2a60ac64d0c92304e3d887c71823245c14281dd0f51303e196839f13760ddc0268c0d8416302e4bd81f8981319544894c0790ee195447e4c0590e619544734c038b1e1fca5f8c0ef06da2fc44b089f2980320fc171882094fb29f43114bff903a0b8c41d4bfd868e0b2a5fdcbe9093220c25f4c2e717d12fe642382e310512f0647d88f91046171c1628bc105fa0cfc19d871911fe20143a589d0945f171c3a489391781011e13d8569040a07b43088047047628bc4e38bdb17ea2fdc5d3887911de2e2c24688f897ef2fdc43a887d091a194c43b4bf79716195447e848d11e52fd647b8881091a2fae5c58900974f2fbc1718ba717162fac3a48939157e2fce478848d11f52fc6156836d05bd2e9e43f887b0932161c2e382c517820bf45d34bef8c22264c4508bed891a21d25f5cbed091a23fc5f5882297db208447a8beb858a161c5f1c2fd14212f6e30887b10f961efc3e287c3171619544c987c10f8e1f242e38613167a) (ReplayFast.packedGroup 6 0x4744cb8914843b242410e89150c96134431a899708e2106c5bb421d909623dc0e982c901b21f2c07780a7121e087463542238aca194c308421d8f96147c512856917e6223448986111102153c2c38c6d02f60ecc29487150db619c41ca80fd04f630da0ecc1a50f4a0f6c47b821d044622f452287ef11ba076423989370a5a245415980111096157c0ea8b8b010e184429e8881101e0d5c32985110aee0b84489810313e203dc0b582f3039d07660538981121e23dc1eb884b054a183c32b86530c96220455e8913122a0b842a982bb0d6619b449c874f03b2189430086190a92073c0f681d5010e06ec113849883b315ec2c7853d03b2203a111c3c5123615741f4850f1669087642582a50566069400887ef11ee2374484821d04461f2c07180ef0d7e02c42398937095614b448a8323106a0aec1ac86bb17e619bc440817b06b604ac0e7810b04520bea111c84b054a1e941ed890f17e6220418a82e10ad2013c5128a63132e25ec1f68913014e245413d84370a9e161c15d8ae90bd1087615981a500221fbc5f780e3043a0c54191888107c2245210ec0111096087417088810cae2e2c0d085650446130c26783cf08a6146c27d816d02de262c203c20107450f3e034804901ee041a111c471170a147210ecbef014e243c48488bd0aa223dc1eb851f10960a940d587a511ba236c3d188a705761acc35c8939125a2b242a281ed0b820b6c1e781bd038e06ec407821d0442088c433852d08e20ecc1e8856f080e104c5a58955031e147430c864b122914b626184cf00290f3e46e86750a561ac426184cf0af6245400a85790b2a088c40742db8772072c29641a58fde23dc39281a512120f3c5d2882d05b622f45f780c714890b6e42582a5121e147c3d283db11ee15a45f9888105c2298c05380a3018e0aec3e586b30d7203bc0bd8933125a20d434182db06b20d6c02081ed039e0fb41f582f505f611241d989130a9e316c296880f037a090c1034a63926e2454487851f144a244c2c38a62974b243c484851f0e4a1e9460f80cd059213445f781dd122a289440789130b16298e2a78bf4879f0bf4531882d062a0c8c44089150cae0f3a531c2fd147325a439241a5834a1c921e7c4d10c7106962af8b8b11021fbc48788dd1096265c30889150ca6021c18e8913101e047463a82850f96031c23a8473078a0f2c25584c30a2222f431680130206154c3a9875102ce1abc39185e10b82069429e82c90aee20b41ab82e105f228e443341a5837a14e40d2823e823b157c3088653122631d4043880f171622041428a1b109603e45e083cf03aa0794392882d054a047436a8a63019625ca1e7c55f048a23da043c55f11ee078429f853d0836021c41682c50592092c01783cf138e2e9445e8a45891e1f2a1e7c8eb079e2f2463e4245938e31aa08ec9230e96299c15d862d17a623aa043c84b148a22041708c7b0abe078429e85ab1226291444085a30a7e106c2bd87a511ba212c6398bb9010e2eec51c828f048a092c5f581cf023a01da63dc84b0abe078429e8a4511020b842d1853f083615ec31087a511ba1d3463d827b04da0a5c1258a3900ee07e40e78015023b047417c4c7b8abe078429e85a30a7e106c15988f7041a00945f58c7b078a2f244758c7d89121f2a63dc0250e9a23dc3d288dd117a0f3c24787cb00922d542118351098613e42398077018e07dc3924beb91ba00540098724948b157c0f0853f11ee0a545228bea98f31e9446e82fd06160c8c12781cf0fde01744dd82f2948b291463bc48b117929161e28bc9148a23aa63ac57b0b1e14f40f0880e98e709ec1428bb9101d31c662e88188bbb22d424588ee8bb717742ed4c6f93d626c460c872498db11d423880d90a1e1f2c3d2860f07b623dc1f48c6b891e22f2634c41308a5319e28f85510a5508ae1bb82f9036e08aa384c29d0e112d6627784ed16b119fe2b0867e98cb162c13f85e098c71c6c3ad8ad098c3162c62d89b513f9317e043805104113176245882098b7071c2c58c1a94ff0d0c53f4c59873e0e841498508988b0b24017853e9783011c5e0848f1889315e4f18ad09883125c4504929808e2f945e6865312522f0424b8c40959315445644c01980222ba62ac49711752b3e2a8851f159d247e2a8851f123d2f9e10685f10a7924a60238be50f622f3432987c10f6e122c5f343b5876a0ee44944bfb90e21eec172883a922f2fec48b4c4b98961f22627c5f90bfa105c046845098970b8c4244c4590ea0b9441f4c4190820b9443b4c1d907a0b944394ae195c20b7a607c58b038e295c60d4c01892e23825ffc321038e0afa38bc7170bbd2fde5a0831b16ba1ea25fac47508e60ecc2558ba10a512fbe23a847308320f425f4c3110fa92f8e06482c897c32124172887e978321b417288368933081404382a28477161c59f8c16808f011c24c888d0d7d011e24c823b111a15a402386131056265c4f0c82307131234410423b89320b8c023861f039e184c24c888d0ad22fec5ff8773109219341968c0f053a0a4c5e04047893222342b48be9008e0b8c11d4047893222345fd8be913c2011c2b4876f1802122440f83db0c2219544c18389104e2fe44128bdf8b0e2db25edc58f1421278624c888d0ad2304c5c58bfa893322342b484990f822e2c48bc9e10f611d9627e86288933)))) (q (q (ReplayFast.packedGroup 6 0x161c29843c7878e037423a4a65816205ec3354a63854a2b7c50c4a5b8c6e107c31c4a4986da0b5a501c9230e96280c15d44e587f21392522c4c909b62b5a05cc0b90ff528e60928b2e943f0ddc17b4a178b8e2b5220bc5fd082e17e24d3c655134d08de11b862493f7285c16049f1854e2ffa4efc2770405272602f8258938b078c3a049a7853e0e924bac83f091e20da45ec4dd09962b5a453c21f049d22362bb82f28d03167431b40f38d0203ca433c90f10b70d94422484b92120d9442147a3862e29923becaa10309167e2d8859f161d1a2e08d84a88cf72bcc33d45a985ca1a2a138c5a904e11dae1718b7487230c6c1c8476985c22d8a338c3a90ce119ee215867a8d7f0a245e246b195ea2bba2edc4270bb51a0e2ad8be68cff0b9c5c743b5874e0ed233ec42d177d13d621584f48ceb10ac563467393721df2338c42b16b1199e30f8bf087570eac5a5464f85ce2bb20cfc67f033d18f62a78a5a8c67154452445e981f22f022b7c3410cf914b603487688a2329bc60343f381a22bf21edc5a5161106a6327863c80571074015411f88b2116c33386e507e60f645894087891223da020c04111d623dc24487cb00821e941ed81a9023e22f44f68a6d009e0fb4288890117e6192c111844b0a2624540848107005e028407b89a90e4a01c404382a312f51446475848511ed10660508106835323dc02088eb0ad206a21f1c04f13510a360218a1f041a09b40fc424592aa1c3210ec9a903b303540f182c88353121c45e411f808223ac24388f6808301043d283db11ee04743e5811f005e008c24788bd0ad20faa08fc8f7008204743e58475078e31aa08ec00701ae010c3bb816101ed022e2ae89c680f7089417c4041823a23dc03d83dd00822fbc0698a4480f70474484804111ee243c42588bd00f6029c06f80d3019620b43e580470e4a0a94077808b037a06dc0e882bd101e1acc35c8933125a1e5462d83590262219c1ad83e08117212c47b804100f6034c3e580ef023a242406f882d054a032c39288bd008e029c2b4890f0a3e1e940d484d3171611c444083b3023e073c0ec880f038e0c4c15e86750d72153c49689130a5e194c224898f0af6022a0ecc221066a0be40dd82f3022e07dc1bd411f85fe047a0d4c8f7008201ec0698c3a80f722f4487811d1212147c020847508e625cc20c84df099624545f581d9059220b40d4854f0b0e01ec5fa81c706160c5c40781cf1102089414a8c788353137c48a8901117a23dc48983e3110206a40e3880f05322f2410e41d9823a242402088bd08e6137c48a8973120212ac0de807b12260f8c44081a9105a31bc0ee82fd101e16542b741a9917a15a447b87a510960a9418b821d05c20ae402786b313be1dac49980e910b501ee08e8909008211cc26f891508ea10642658beb12e612ac487851f0f4a0f6c47b88dd1096175c2a78587182e01ec5fa870d0e221f2c02382fd12661d3c0778c6f0c4620b430c83210f2a073c40783591551047e1ad8834823b157c02088f7023a034c06587cb0e4a0754122411d808225cc48088f708ea0f1463b40418f4a0f6c47b811d1202010408f89130aca29ec30883e318ee0696027810907da06a4082411f823a240447b821d0bae010408e89010f4a0f6c47b88dd18ee01ee2b4804f02121df404683ec8083212c0ec882d054a1fbc0d2811d120223dc053804100f6047c17088810a22264c48a828d057d047e42588f70fde04740d281d9105a029c020890100f60b0408f8881051a24544c985118ad231da146c66d0e9e1ae4496890f096e305c3168909139231d208fc84b11ee1fbc08e8901014e076441681a500820b0424687cb0cda1d3c36b807b11b61e8c453817f13f60e3c142828906b20d6c40781cf023e0a3448a407b9226240446d87a3114e0f8c44082e102fe0b0435d866d0cde1b5c3a7899b122a269c4fd838f00f60a321f1c91318122f321f0c91318222f32020c1d9105a06f408e890111ee010440781c70a222422020c1d900821afc3e5884b105a0b8444081bd023a240447b8295179231da103c5a50c6d01060de81d9105a047448087a507b623dc2968909038e203c020848d0f9629b463b40418fde047448081a5014e212c0ec882d054a0aec29689090cda1d3c36b86b9125a1e941ed88f7076611bc63b8041121e147c425854f0a5215ec2c389150c6a18ec561833702fe29ca020c913008215ec2d783e08083244c14c8569054a1fbc10383ed0bfe01040278c110f9605fc0778682840f0a641f1844d040e27143a682528a5b23dc288c55f138e31da1f0c915096e18b208fc7a5066e0bcc11082250e4a047c5f580c709b611ca18cc67307fd07660ec87ef034a047448088f710960c6448a8349067e0ccc407888110ce05fc4cd8913050a0e2c3e580d905920794239863317dd0c6608e890111ee0f844078319059214b447b87ef023a24040d28319059206f425b85110adf243c4ba851f174214ba296c5950a23079448443e191ee0774164831981b2087624687ca83b326c451c41a585fa076441681a51471076617e831506460c7c48a880f158618e431b85a50992136c5f541a585fa0b1c16281d7036e203c1928319061a245444081cf158618e417c82f306f204ca08ec7ef034a0764416811d05fa26c208ec21d03b60b2406c87cb0abe) (q (ReplayFast.packedGroup 6 0xd6c30c86250e9225941fa41cd80061a6c0e643f580da1c2c02040758f0608a40f2883b00da0dfc310855f0592010429e88d10c260d945658075058a1d843ac8b5d068e092c363874b10ae1f7c5dc8b27055a07b446082d701b22fea03ac55f00da175c03a83fd07ea16f424c8b2f03f11e0e5a08317063620745ae87fe8da3171c5a14425850a163c5a1422991ba08a446e861300da1094368870b95962342368c81d0ec21b6c368838e884b207441d817111ba184c38584250c4e12ac55b442585c2184c03687490ea624cc4b286db0d7a0ffc3208a19162624ac133828908491c2e036837f0c42175c27e865913da22b424588c4884b007c17088870f0610941c7879507fe02540a68661835a1982358c3750d6117ee2c684bf0c5917de2c78624845708ac17a40b981720b0221ac97f15a109e606a82ca80db235421a842f00da09e443886550aca17da13cc8d50aca235421a842f00da17dc46e86531192192446c85fb0e16233414c87ff187e1d244b2827911891c2e46a806d0aae1c2c341881c8e171c2c46a8435085e01b42ab85f70caa21c432488d90bf60a643ff831b11ba09ec29e883b037a28644a08a688e17235421a842f00da155c2fb865510e21a0c40e86d185c220ea341c1e50a7916fe18a8afe8b570ccc163459f83be27221fdc1dd05950fbe1568a4887b7134428a437b83422a720bcc70f0c65026e18b8a1080db15ec46a83fb00da16ac1ed859f119a23740bc82fd14221d244b2837b013620721bdc2990aca2a2c32a887111ba194c4648b5d10ae2b6c46241798136247440e409b8532159454588dd0caa21c432988c911a220ec1708613062e28443a489650b9e147c3a986bd0db624cc3a788870f0610944d682a50be22e74589817916c21bdc0f7807f0396026c33041fd809e26e2036c37b11aa01b44cd88d880db0ff41fa86210b7e0fbc43883fd07ea18842df80750da220740f281f900120b240368683130101b646281e50aca01b4217843503fa17f432988c9090a230404580d900a11b4646e87ff063607b42bd8a110e9224cc41d85f185c20a941b282d686f71ffc46a83fd07ea24fc46c837b0b7d156e24288c486f70dec2f8855b086201b42178653118a23240cf820b040a12140ea853911821b441f48475018e01421bdc37b10e20c6c2ad8a8b04f60dec438857b008220ec4d6881d03ca1c2a4d6c2e1083524fe4cd88d490cf0ccc162470b8aae08142f889808837286449f8a1087df19541bd43d3864e213a1bdc55b053e2a2a13cc9f304530d9441d40738e1601cc19c85d316b2175c007804104f22ac41f7887710f61fdc40a887504520d6450a87590e1e316c43c81d5165e272c2d985a106f60f4c54b43ef8c9a2d2a13cc3390ba621c446488c509161b9c45640738e160ce42e98b5906fe010413c807300ea207446888c9107623141bd836505c2285455987610ffe1b6c1428313143109e61bf85d7045209e40ea8b2f139616cc2d0837b002a0f4e0b784cd0d1508a6558833905ea0bcc08d81b7037208a4113801514b6183c24c427995620ec41bf83390ba62d642eb800906b209e431d86390af6183c1e9847108e6106c05380d30b7608a417c811706f6272c0de8a63170a219a1e9c57b06fe175c1e989ad15a90f4e61a83e91352022455242798bae09e41ac8ab106fe0ce42e98b590012137c27084cd07a6005411482f90af2045c2bd837b00d6272c55281bd14c62ddc1f78b8511ca23ec24987c4970b0dfc2e38c1b0a9e1c3438889650e5e19142f08285186613bc40245d38c96136431c427984f2174a531c37f100e30ac41288430626298a5bbc37f135b26b42a785c716ee0a1461887fd0c661c443978805087e27f25bbc54f0bc21cb43878b771456200431987fc96ef207c3198818935b20244138c2f11ca23ec45b81c7148e155421f89ac96eb0a145154b639006122c3fe48679012209c47d8867108a1f1418982a50cfd2b562ee88f894130c4c15282e113eb316c0e38a088e172d6446c890d156220ac4fa832b10fe010440682850bae171c515890703aa157c29e853f083616f45a481ed0e162122515c58b15a927d65ac882b11b22ac440685d713ea241c0ea855f0a7a14fc20d85bd111a2d241ac81ed10922d8c43f828506260b8451583fe96c7236400789f5120e07542af853d1562175c29f841b0b7a22344e5822905f2045c03b8709136e22ec5eb88f5091623fa4facb5910562364558880d121a316c28f858b0a9e1c34388893912ca1cbc5b1887f008221242e38ad50b9227d25b1c90d16b220ac46c8ab1101a316c38a86bd038e0c4c589884896b30cc44d84ad598b6153c56a4b4b86562df44dd8c58965f07544b349f586562364558880d001e09ec1438bd711fe2cbc4fa8c28965f228c46b879f06b224544fe843b13812c4e15282e10571298e1708a629613124c3e4418b8636062c49f89d0942f285c60d4afd91c602dc3e14aef928224aa576c75b159528b635c866d125a1d3c5164ae98eb2190256fc31710612ac619a8ab115652b262e38c48958f0954127857b037a14aa558c00f158e09bc5648169156127ce30989f29593088419a82f89543168c5504ac78442003c19a81d1112a0be44e5816900ed2b0e43b848b10d92aa62dc85a500292a862db801494f720a4565882694e7) (ReplayFast.packedGroup 6 0x19dc33280ab0171012e02585050182207c55b89ed009e15a4605865881831414439883d06ca012c474888b0f0e03e418b82a505c2321446f89f30ec21af4363892b05720b5c0608b608a0b1414645c48510e914160258ab713da013c2b486590a0a12144108c0b876207641f689a90bde1a0a282c04b090a20fc242836505c223d4259831715321d243a989650db6141454044358f9e26c403a89a10e6501263d08919170a0414081804300921d1410f811905f1012e6458c0b10e60d944cd88e711ca012c13c834b06660d2417e84348097302c4cd88e711ca322c4398365103e0b84648899b1816012c3f044358fc2073c618817f086932462df86d312ca285446f4c7b85fa21cc19c834d039e30c45664c0b98f6266c43a83b115861eee027856914da0fb4209808f88aa01ac0478c0b0f7531ee6458365192a0bf4242899b192205fc63d882106660d240e788f311e230cc21a4c9599160d942428c9102fe31ec649c8211362268403a873a992312143f1899b00972adc1d8804a98f70b8463d404b809e15a453683ed0826012c22a4279936226843ab8beb04f1323e5f382ca991b284c3aa8ada951710b42158644945707b454541938b8e28aa025c1930096030c1e7425783ce095a645c83d090a20fa0b0c16101ee04125a7c1df03a21d024e2c55f13ad229e14788a689bb074c4e2425783aa1d02078c31d1682310c3f240c1835a03c4060422592320cd43b780d308e611d425584dd09962d3c31182250af601ec1d7805f0062095a090c2f302420be2644c55d1321321e0bf831d071d32160bf84b71285320e40683050fe9075e06a81d6824305a40904c818b560bcc16280c501aa06de0db874098ff187c1f789610c8531f631c8a5b0c6e13342ce878880f7046403d8012988703446214b718c922dc263dc315017a2bbe577838e879b13241e641d783ae1cfa4a1c31d128531e605e892a9287250c54c4a9d819e2a7263bc613162e19f263ac4110a6131ce2d2801300161bfa637c807076e1ff2636c36506be20ba635c48710e9316624388ec96eb171c5ba4c3b809e263261bc0d314e911362b3844c91a3122c37f46018c0a18044684c35871e1b4c36a89651246282c15c4c2989161f6a226c44d07d9307e24588de936f13244db4c11841e06ea5e2c32f1019045e08b8bc48ab30f142ac83e88a0b14141c74b8f971e07f2603c55f0aca23e431e88fc8c1b18f438e860c97f7208418a87e297eb074c0f187468d3f0e3c1c6807f04fa1df2080c0cf17e9012602481008cbb197434f81f28183007c0604bf581861d1a5f8c1d303c61cfa5f5c1d303c61d5a5f3c1d303c61cea0c3c0d5059104060c38076809301240804ae98a46173437a8ae897a729e40e74bc5830e04fa547c00d02322a3c03b4123824605a409f4bc1819e1cf25dfc17302fa199205cc0b905712eee02f875696ef034c5bb49dd93ba20ac18d87f0974b2dac466882a971f25045094b858186033c3a24b778186033c3ab495f8606257c56d4b1b823204fa04ccb1b01312d6616481e317dd2d3e26584dd15812d2e2628ad6964720341a087ec95ab002c00a8ad48203064c0804a5f8b1e297a587c043009e2fba538ca710c492bfe021810895bf06740c6807693af07844eb4ad580261d0a1b0c36105020e32564c3370c6d2ade5548ab1890a12444584aa991be2a8624588ae8097012c0c98108953b030c39f44c3898615d2545c1bd04f60812466c2b311992926524831505fe1f4a531c8e906162162526c873062e23a2524c84d06121f521e6c4db079910ce231842f086528b6265801293b70c243f644058016004c00a873a879b004c00580150e8d0f2e1e683cb080a004c00a83ae9397004c00a800b0e71272651682b8937722044dcc657120124565268914936f136c54b49b589a2215a4d6c8b7091e23c2299c5330c6901b60368b4a92ff01b44db493f80da2aa2498c06d154124660368ab091bb01b462c450980da1422005c06d0015004e03680128e2701b4389401580da00520c7c06d031d236603689da91ab01b44dd407780da01da468c931057123360e782ff164621fa464c90d062e21ea253cadf1091048e09f8147094e048a462c9dd10fe0c843fb48a5957a1fb418b87d48ba718e452d86370ba6131445285a50f9923062c984c0915b1d2c5af4887867225c2438c471005e11ca42bc47108e6274c5a7483b97e6207624a88b68fff124c47247bb8112023c10546b78d6e0ae2219c8e90fda13742658b0e885f137c26484db114907f61af81fc87b7159448541fd85fe0e3a036c06d11b210bc21987ff1192192c0fe83db118107f646287ff119207f4036899711b107f60fe87bb0ad2125445641fd80da2364325842f086607f428a88ad09a2121c46047ff918a122c45681fd091a1eea3efc633136a177a3c1c70f18b51c2e326869b865a18da2adc6a115b9126618989188863171437943fd85120e521bdc19510d501d60f1827880db01d443888dd00da232432b8bf306f622b4462848f0f750fd631e893b0c6501b603688d1086210bc30985c7118a122c59e88ad0eb215a4387855b11820fa41d983c5119a161c28f854f0a5108a6077876a83fb15a40fe407580da08a43ff82850f0601d446688d10a9e2b2446e42298f0608a441d8075119a01b42c38b5d10ae))) (q (ReplayFast.packedGroup 6 0x6cc0c7804f106e21141c0838306ca04442a9884b11520784601418f841604240c7819704d60a3c1ab82f28367118c05286210486041612b81e10146030c1ab82f4814b04ac1048043051902761b287730c420d641bf809d03f606cc0848105031e065c13982fb05e602945a78356836706d401687410e9a028c17d409d86ca118c04e8223108e06cc10a81ff051b013c44c82439086044442242158446211c3b98109031e09b4106812b908a157c09541b38446211c0048845051a04ae0888842813b0d94111884710661dc4309836906b2118c1bf80a7013a04ac0ff804f106e22644218587176615541db8a11088210e4624874f0cfa1be44ff412b86ca088c423862106b20dfc422874d0222212c2af853d041a04c4179824b06ad04462e38c22813b029c31080cf00461f4425e86270ea61d3c34987110256042c04e85690abe20dc42188450b0e18ca04ec20d05ea0bec121835680b7209c3f88be3105101661b2835900b231b43d688490666320202ccb5f07020e0c1b28b030c262e646368771107220cc04e81bd03ca13744218093018a27442ca87530d5a1abc029823f00b21f44198819716350166309836906ce12f402c805b00aa2b7432f8521042a06cc4bb84590e6d02761c083850592184c1b28c6d18861f4425e86270ea61a4c41988390ee20da41b380a701aa0314095812d0e82016402d805503562b7432f845b022202744bb87370a4621125fdc1e30e652f8e2c788a8978b0ccc5e24b9986ca1eb25afc36518da2d743f9470583ba074c0f18704846b184c365874b141a08d43124b31837a0b12581c37f08c61672574c7ed17c60b2c4d88ab7956e1fb2561c3651091030617e831b063a03045a082c5005a2d744d88b30956f036c3a249cd936230644e645b389c216ca442c88509ed28b60f181d3002d271606480db002d16d62af85b50a8126ce0e981e30e850fce1f987a691b30d2c163834b13620fca456c58d0cf9151e13285468f7716e454b472198b621ea2d9c5b30c751a7e56588e48d0712f44a1466b9246280c15d84af1605198618b8613016e0b9c514866b0cda06043a78a99162e2f0c4a645f1867231f22d6c76b108116760228628881b19242d686390c6e13342ce8ad48297103463a40f181a22ff2024c01f0f2a02540244045808a0102024c2e1071a0e3c1ff807f04ba1982022c04501e2052c41180d9027611cc1d880488bdf16545ce414b81e201140a588ff0c2621dc42082a505c20c5c47d88ed0a0b2a2c23fc2e10c260d9449989650a861e5423f8a8081e301140a588ff0c2621dc420836511c217c4411813b11da115c078874912ca23ec1d88acb11fa159430881d90a0a121c459804f07da06944d485ef058614f2282c0d118860b2442e81e5055a1412078c13b01e22a6450884bd0af61bac2c78c3f11fa23e42b286828d03002414645f1808a210443b814b11fe23843c78893118e03e42f8814f11f517d613d8bc88be3115c476414f85c2184c1528a0f062e0d9457485430d661b4c3a48b131256053c04d8a99003e02bc25784b90cb624d40d687210d8e17c22a1c2a506ca24cc4b289550a8617c2235c6b30e9224ac2358a98829f0d941c7869f029a053c4b08b60829701140a585f51046266c1d8808f0db117d60a5804510ee21041b2878f1126231c170899b076223ec47e808f11da22cc2a983d705fe1acc3698499100a271447c85f5186e1f922fac2e1062a0e341c7836100fe17ae0b980aa85ff171c49c89651731052e4cd83b10f7617aa025c61f05fe2bac566876105120a0436d86bd0d9e0e3c15d814b009517ae02288b318b223822bcc0c50591141647c851f12a90a362af828c8997188447e8c3d0d0104ee4d889a103b21d1a025c0bd0ef9012609d85be808b012402583b1099627b40278569011e29b41f680450bae0f042f585f50bde25ec1058c210e9a031c2bc8473145a0692265c049086b2b0c43a404980960124112c0d907620b1c2df8473027727b40278569034a04ec08440c185fa0b1a024c50500960ec4024882b10222084309836513e61d643a580c118e227b40278569011e0fb402285f512f62a6439e84ab12b5030641582fd063a2dac4ee8225086901260258505076203041b282a505c201244d98c8511b2132c32c85e70c22034c08e855f17dd132e3098565023a132c3f189f30ec21d6435e88ac8997034c5f7847308ea12ac26586b7079606f42cd853c93670ec445e88d993da013c2b4808f07da17d45e4820b037a07b458988170be122f647a848b117501261d882fd062e229446288cd00921e8447a80d302ce122c45d804f011e113446c8108818322f44f680c0917b012c28283b10cb2159408e80c1009e0fb44c685eb0bea17bc5e4820b13662d3c3a680c70af211cc45e81a495171acc3a48b5e8a0b012c282899b0762023c63886d981b216fa181c61f0606257c36988f1173623ca2f3cc290fc516fe16481e516b11416025899b0762023c060836505c2141461b8ab702fe16fc18c86d312ca179c24588b7142a22e22f3c36505c216fc369896515161b6439186d5124600d44cd888f11e223cc45881f10b8e10fc2a986450bce13c46198289138a02ac4774ab7985230dc3f1450585660c5461b8c2917f5030641f848b106d023e027856914da0fb41e0808e8157) (q (ReplayFast.packedGroup 6 0x209c5148a670396070c3fd8bcf075a0ff20e6c5870c26153c28f80f1062e073453d87590e1e1d2c29484690c45073618b83651021008602c8b0306fe07343cf88a311ae1f24415890d16ea20345618021114a05cc3f6402192322e140cb83350212010c010874482e702f42e786fb0ec22b2c30286030c36187415d866d0dae0e341c78289050205cc4bb83bb097611b22e7c6db0d7a0e341c78289050217aa0e6cb0301e60734290c317104d0736309858714221d244b28af500b22c0c27e8797104e073442d80fc884b23c41c1c487116d073650782a5108903ce07882fd062e0c744ee87ab0f9e24640cb8383021203cc02185210e7903c62a785c70b0e184c508885502222cec3a482890502109c49c8965157e190401a81ad06ca073204ec09d01e2090a1c3c9b1138a0b1a121c48911e503c604e805901e2073c12189071682240c46588970f262bac3b087590db61d2c2ad884284870164105890d039e0d7c30f8059168205f43a4875312661b6c1c6827b185a077424a88b70ad208140f683ef1089082e0e7861f0b8e2bac2a787610eb21d7436d874b0e46292c1c3817d101a1fb40ee834715d105f62c38b410c4903c61bf8b5d01e2241c4038c2b0182163c20d884281e32d741bf80f1121a30bc42285870182106a078cb5d189a0dfc0608111091230ca04ec05908c619ac0e7861f06be0274488879b11a624143e38b41043a22e448589591016077407887eb164e12f43a487531286259436d817d02e6173c490838c813b082c481820b06be187c1598059160613f423187c5043a22dc48688cf0f2e226c21285870d0a2844140809d01f9082e30f846315d61d643a5820b04860874341420b920e1f0c0da8b270415090e57587590e96187c34186a911762c9c12146a98c3e2bac3ac870f06be1984319858711e91a0e3e48bf70d0d19ae2318b5d0cd608743e487c70f861ea43e28bf70d5119ae5ae866b18861a0c48888b9120a242c4ac880a8d070dfc34187e9121a240c617831d0b0e1a12341c683117622d43fe80c10d530a1408846838d061fb43f389590f991a16486841b10891a0e2e385530d06241c14688068d07171c33b880d0c2606cc2c388528cef154c356466b8f921edc3e187a912b21f12331c6c714b9198656589630c7917960e783f90fb5174e3fe893f18e5163626a87008aff16e456b45758c960bf418a83130ba50fe626c89ee84e30fe413845738db6158e1c7856302e2131c4c745638892158c329838d071e09ec0b88575131d0fc60a8877c875b05d458843a78fda032455b439185d606c60d881f484330e9c1d6852881fb184c3a4875312ca1b6c3208a81071a0e3c2e5815105121df2079c919028e050c02f81190e79008608c85210285006e58b84af050205d401040018c260d9c1b4800105122b74334870700362e8c04d874912ca122427b8ae680432e8c14486770d520a1435f86910e921d4c29185730d7a08641548a66803702dc2578021155900061b48367016e171c309800107e212e42c68a0312da12243ac843d110a2b9a000c36906ce198405b857f03020e5436a86d70e960e4450186851786000400d84af0cc6122407980fc8aff0da41b386610b8e184c56e86690de200845e3857f17862d0c3a885530e4611142f24021816e12bc31387530e9e1af437c8a6713fe00843fd455b8c262c5c1b28a1906c20e3c3138bc3051205d44a64521898e135c03d41e98fd207a41a382cb109e2caa212c31d1682310c3f443918e962f0c335438182f61a0a146c31b0849012e153835f009507362ad81f280b30dfc2f48058831f2ef462f40bb8e362bb2056c9290f8d02762aa8587076e06cc25e831d0e9e0e0437c87110a52181c290846d017602b40e6865f177e0e4202cc09d00b22c0c111828d070a063c413872785c221121c2c82905c2211a0c7c059013a0a34581822306fe063c2af861107620e14351804f14da0fb41e4844b0a26143c2868107021200ec0b380a101ee26fc2548071165e25ec49882a2831f2c0c22c818f07c6265c1c285690d4720dc1708818870b121c1c24459904a0b8442143e390560b84424438590420b8441f428d9606088c231837f070a09b410e88b7051a22e210ec569009e0ec410e426d844607942af845b179214f41d8804f0e4e09b452783ed0496112c151428d870a2c0c22c81d983b2118c1d88a7308ae0f8c41b88bb116a0a3428f861f0d462b421f1c56907c529ce45888f5133315a44cb43859606121c1c2445b83ca157c622845a88b3184c22c4959987e1654429c74f0e2218ca356c3870b1605e4396445995961d643a5818f036606d4105438587ba0acc1118463192623cc478855303b2116c22c872b070a2594199856795a2073a22dc1e50abe226222cc8f30b8e23bc1c38385172a200a04ec047013a1eda1c3c28517190e1647a88ef031e23ca1c1c0c317810e061db8587167e29ca146c853066626844d886fe84d7162c5714243916a1f6c61f81fb0ff908562b38998831f153c2c3818e84171f9c40381fb83ba03c20dac31b17b506ce18e8958831f184c45483870ee904ae24388f2814b0ea41d6854480b32c0c1b280591092265c2b48837090e20fa04ec4870f7d01661af8059039e0e041c1838506ca0d64581846306fe188448b87730446211c04e812b014a) (ReplayFast.packedGroup 6 0x154c5d645f190ce16ac06689b28ba3037c53a454989161eda15bc411167100de01b80350a91099e15689330d9225941f78a0d0c82099c2b882b70ba21a9c39445cf8b2614a2072c11905e20394016889487e30eb449986c907231a8415b42f3926625945a68a5c836f0d641b28c6d18720ccc43385ab05e600b405181b6856f0ab430f839107dd054e4b2893302ae054c50582d880ff0e3c1c6807f07e1012615b8048823f115c08f422985c608a224dc3150b9d0c66170831883cf079c34043fd85ce0ff2024c2b5009108a6114849a8bd7154c5d445e58a9e285a181c35f060517662a987de894f0b9c3d1446b86da31fa226c335151d0ff618a8a6487f7153c63043cd910e17c21e4c35f12bd0bee026844c80f70cd403d4257867a28e2104c2e116c107a61bf8ba4836b13441e64151867e26c20a7c33b07f504a619e853a81730aac15d401d8d7a1a4c05c82bb025200743fd410583020a241c940fd9596147c51840598e921d4c4b286db0c8217641c6402186360a1451b81b480370a140c540019606088c00d8b0305ba0004486802100b2000418b884506ca08a447840598042000400d8059108a0d941bf890d1216209c1c081e503d22ca44048c2f0b1e1a12010c001121a118c581801b000221141bf8021054a0d9402c8613141e0c5c2af84fd119e1e5c48580fd036a026c404804b8af62902010c82704da1f12000cb0304462c0c00d82dd0096008402c8b0300020ff4488400189fa1224000404b829e008458184fd00961e6c469889f12220544423404b9606006c01082b30abe0ec4082805909fa118c104846b0f3e235c3e488bb009627b40278a6d039e0fb41e48513020e0424050874500e6039a104c2b30abe0ec4082837f0f5a20dc42484a713da013c30983ed1596144c3b0810702121b6c050838d04ae17d2082c55f06fe0d641b28c6d0f5a20dc4f6804f14da0fb41e48513020e04240b3810501420bec10481b90e8114861b28613062e2b2c3aa892a829f12540a7400191ea1e2c461888f0001053e0108b0309fa17ac2f285210f36234c44f88f31222115c0a745218036157c1ee802100b2118c2a9846b11ea1f241eb82ff0da61264290880c88d7016430983171596259423545e587ba006c2af84630bca211a2f5c365108e0d941ee801b0abe118c2f2c5c70aa621243d6828d0fe614860f0868111310086581801b17aa006c581802105bb192c4c040219606006c010805905ba122429042dd8762157c231837f0bca0d942f5882b10521eac40c861313da013c5368a7b07da0f0c1e487610eb2143428785130d8e1d2c0838109036a03a40b380a10fe2281416e84a90e7a07840e781ed16922b022f5c55f08c60dfc0f2826d0f921f1c3098bf7159614f43ac857b176117963d6826d1021067e2af81e5033e317a2adc553051a1fca290c82111ea1e2c47988c3111e20fc0f2861306ca2ca456587610eb21b6c3a5855a804312541ee801b0abe0164581846306fe00841eb852104da20ac41488110c26171c2a98365175a0a340f687f1033e078444c45218f921eac3e387ad0c262fdc0f2855306ca2eb417f81ed0da6081413d8a188043208413687be80370084581801b133207321fcc1c7100508562d78ac880432c0c111802083b3159432582148043006c010852082e7192c4f688b68043006c0ec85eb160601642f2851f0aea192c01081cf0c3e0a9c58386b312ca25545758aae8043016458183f902e60084301c84716ea1fcc56483370b4a16e45a5863882e71e2c41f88f31186223c3f1836502e517962ba864b09fa27b445c883711561dfc4418365009605cc2f245eb83b2006c24a8b0300b2121c2ba864b09fa23cc461878b111e20fc0258365039e05cc1fc87e283b3006c0ec85219606266421241d99606006c0ec84950912148210ac449042a0fa44e98b828a43266445841d99606088c581801b133218842318521090e17ac1b287b71032076445c45eb8f5a204410e88368a4318843df88f31042324c2e3834914e619dc401402186ca08a200dc02104462c0a000c31700360d94000401b862e184c00d8acb0eaa2c1a0c2c56912790276309858701361d244b28af50ea60c5c3cb889b108a0d942e780fc804302740108911105206141fec317108e0d9411488f2830b242c4238b03113e234c3cd84fd02a32abc0a74021813a0164581837f00422e940e7861f06be05444838793112e209415381850c9e2c1c0ba81810d6619b436489650e9e0bb43208a81094631da0c2c8cb0f2613f4025890282a301640a8818510562c1c35981b392ca2bac486418581e20ff20a8c059160613f40a8879f11ae20ac025890c82a30d7c30f8059160613f42c380f10c4a1d243a986c912ca1b6c35e8a81071a0e3c0a88289104e251415380af017a0bb40c284a3022a1a2434b4021813a01641748021120e1e4c44b88cb104a06cc4258903003702dc18b86130b8e2b2c3b087590db61d2c501838d00360e3a0d9c3170c26232c3c98059160613f4481884b15961d843ac86db0d8e1d2c1c6838f03660a24140877d029a2d8442141cd91de121c45a402180420734626446994ba23d20e6c021039a14841fec5870c26016450887490ea6259436d86bd15ea11a43208a81071e172c0a883fc89770a94533446986ce0da41fec7971136))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c5e788f50b960d8417986d28bdf052c1f1890700b611a40e3880d00922b0c424849b8f420c5424d87ec8b6b246423e431585ce05ec058831515dd11a602482e70b6a073c1af82a714261acc4998469109116d6173837f10920d9415285b50fda17bc58986b3126611a22f7c7a1093623122dac365062a152a23ec47d08e516c624d81ce8a5f30fc14187530cca1af4253414b8a5e0f8c02d8049029605fc458883711660d942d7414b862e13f40a588ab110622c441b83650451052e247814b038e16d418b88c3111e1e2c40182ab0fc6134c0be88f301e223c20bec6530aca0a64238887107a2104c2d885fe82970c5c17385b50a96123c27e8613062e118c41f88c3111e0a9458986b70d661ae44788543125a15440a5817c8b6b0d94247883e8557070c0e581c7062e0b9c0bd80b1071e1b54491874b0576026c30a869d0556196a2d7c31705ce082a2d3c0cb01ba1d1a2a5c2e702f602c44ea838e87c70f8c45d8907105601241bf88f510922f840db854b091a23fa2a5c223122224341eb8a590cc21c7c30286628a9325a4070874487c70f8c297c0490a4322d424788ee87c701241f180c10a0b0f5440c449d92321dbc240449b92321206269897308fb11c443880cb075d0f8e02489ad00920f8c23e8385870a22c223ec17f00911166240837f0bd21164105847c89030d9463687d10662294223ec8410fca03cc37589cc88b320fc3f180f301be200c1a382c687e320fc476836519090f8e07883e3044622e21f1c0f104460a321eac48f10410e1624688b285ff03840668016851b123c479420b89de2ed20bfc497091e23b202dc37f00b6000447488e3149a05fc47241a58b0e106c5ce8281075905fe00080f111ce0dfc111859c82fb182c4e486b70b061274260405b80b601240008c0081e70c6c2f7405b8446016a056c48f11bd01fe2ca881280b701241bf8001103e1e1c45f88e911c6239c3098587107a30741b28021100207745ae8b29039e082c0be841b173a1d2414083f08097171c2a98544809302b41bf817f00fe01242af83b1008a088c4cb8b551876012c413884512162324486836505c21034499802107fe20240f681e1177214f413d857b0835012e2af837f00b6229402580f3108e23cc0d2891081e7171c0798849117623d41b2855307ae0bfc36984991432203413d8bb903da2d4c1ff40f38c2603cc1b28b9b081903ce2e3855f106e20fc2a983d7051a1fcc0f0853d0af6026c5a1874904f624e42a58bb880970b841c283e30d46171c2a9828d1152012c3f9405b8abe2084408882910561f3c40c83650b8e184c18e855307ae0bfc07986d30e9207b402d8a1904f60a145dc87f080b7184c41485530c4a012c02d43cd89a2246a0d2c47f081903ce5d58640809301fc1bf817f008a01240798225120d03ce02480ad02fe01fc079837f008a08941f1890d10920d941bf8045044624443cf88a311ae2d543f6849b0e3e0f3445281a4879b088c48889ed117609b631e88f4834b0dfc02282231222171c1b2879f1146235c3f6849b0e3e1d8452c864507aa23d431e8481117620d42b480a70349053630f836516262e3c3598171161902764a08b12809302b40bf807f01e60dfc02283170c26088c04e8793112e232c4818905108609b422c852115961d8436d86bd0d8e0e3c5898795029a012204ec0ad02fe01fc079837f008a088c27e83cd12161c9c04e43cd86fe01141118613062e03c44238385054a141447940f386fe209402280f31056089632584d11332215a079c6210446209c41480f101e62daa03fc37f02fe08940228001107a01fc1e682dd11d10f36170836500020dfc02286130446157c47388e500422b2c400875903c20f263a5853d0af6026a03fc00106fe20f41708365111622fc3c3804509fa238c1e488e90aea088c4cc88e711ca22bc46f85c70c7a1c7c38d86db09361d6c1b0807f0c890f2600088e5062e00041bf8045044603c44734225815a0856000881e82ff02b41bf87ab079a1f2448b817f0f8a1efc2af80010f7a1eb41b282150f8208943e385a713221522112c0010f7a122c50a87b70ec20f1436d85b509321ea210ac7bf0abe00043de87ad06ca192c26889d70f52246c58587b70f8e0f5c2a9849905fe1b4a0bfc0ad06fe1eac1e687c9122e1f0c3e287ad06ca14bc3e087bf09de11f43e38649044a1e9c0bf8315079230d43d781c7042a1ea223ec365142a1d843ae86c70e3a1e5423e8a588a5f147c00087bd0f5a15d432584d1126e11c431a80a7076615ec49586b9125a14a4297854f038e1f1c2d787a8881b0a94309831715150f363d5837f122e1eb41528613062e00043de87c50a0a1efa112c64900020f3420687af069a32340e387a8831f032c06e8742815b02b41bf8225031d17c60f282c884db0d9442580f1108906de0db8ac284d72f545128b58831f0004056837f107a0d940228279044609b417e88e711c623942a780f111d20ccc1a481cf100230c413540ad80021ef43d683650f8a02b43e4899b11b217c43e387a70f5e187c0c787c106061efc0238548831f0b744cc87c30f6e19843df40ad8f5a0d945fb818f0f8e02b411187c10f7e27cc3b087590db61d2c64387a701be2944164834703ca2c120c7cbf70c261f1407887c303ca157c164808b0f7e063c3db81ed07ae) (q (ReplayFast.packedGroup 6 0x69417382b309fa0bf41bf82dd0042073c1a78c6d054e04c457b822f071a041414080ab0d0e01643a486ab126628d403240ab908623bc44b822880b30a9c30985870d0e1d2402c86c912ca07a44e4402185fa0b7417380ab00420aaa16ec61315ea232c3ac874b0d0d0aae17e828d066a089c18a854b108620cc3b882aa851b1fcc3fc8229100502ae17e8365109620e43b888330156099c3e883350fe50a26159837f045e0d5c10dc4d31235026e04d857b191107a650686410386086a055c6130d0e1d4c35e86db05ce05ec14183950b120da414480aa8367000447481a50002222c45f804909fa20f411488de834b0e0416e8381003a0bf40d981a503d220a422483b10ab107a617e8381036620ac309801d009203e42eb804710220d944138a7b051a1d840e786c70639069600e838f10562094309876d1036012434383fd0e921d4c49986c90db603c4408836503d20d840d28391039d06ce00e81b3078a022c1618474836f079404541b38092007451283fd036e073c1af835303662c7452586d31266211c1b588f283670d4c0db81cf00920ff420d880d068e1fb452581b30da5106e17e80491112106c52587e701e21fa220dc61f0da61b544b2874b15d61a1c4814353836e0dfc117888906a506de17e801d144a0ff419881b708c21f9c3f687eb0b2a0a1420d87d0836f0cbc17e8049003a28941fe817b036e2f14403880b0b0e2e743f941b7803a28941fe81b7122224140798846836f01241fe8285072a1b4c36a89650e9611ac0db884911ea24342e382f288d7184c4e8884b1596240a1c0c049003a28941c081cf06be0ff400088e7107a0ab446f88e5165a29721c7ca2510510e061c0833304290e061c7838108c21f3c19a87f088c30cc419787cc870308541c783fd00922f141978801081a0d941c0438f871e085419880010fc10e3e23083fd05fa01240bd800111d220f41b2838f0da625945ea883d06ca184c34f88e688c30ff4024840d000223a440f88e3066203cc0bd87e0881b000441e43fd803a012407c8046870b0d7c1c2435d90820c543f242e581de20d20fec821062a1f8a0bacb510c7905363258175055a29740a688f282eb187c49986c30da61d6c53d864316b607f20a6c64b1186223c3c588ef104223c42ba82b715d62b340a685a90ec20a2414081cb038605d425641159022210c3018844815b23bc41082e506ba1f8a00ec049003a02b408a82dd85ba08921f1c0ef0ed10f2e60c89eb13621d5a1e4c57705f10ebe47988fd15a6211a1d6c5a10f110e165d78ada86d70ab452e43678002239a1aec285038e0ff218cc64b13690b9640188ed066e2dba150c36505ca060c3098317054a2a8c04e8b9d176a19fc36981cb0b26160c054867a84fb0c141af86130d8224cc36186cb0e961b4c3ad82ed0c2a284454c8a4b1502128c460418b862e0b9c61f81c703161d4c13e852f0db605d45514283862e0aac2a54271838e01fa133c36706d20c5c1738c3f038e1d4c29786db0d7a0e5425383ac803b007402488bb091e23d2125c22312210076024801d022908d618b81830c2616bc521883f111e1e2c36986d5054a02745ce831912ca1d2c33f801f035a1904054865f0ad62f62114c365062e08a20a5c0e1019a1d1a098c2b7054e184c3698af3049504560bf8384813f1234458405b8a46151200ec05b015a052c18b804905ce13f42318613075e00740e78c6d054e0adc11384d30262103449986c912ca099c23f854306d60bb4540809f09420454346846082630adc153831705ce20e441988470496194c551838d02e20a0c28c87f309d208d43ac8a80803b157c18b82e709fa118c309801d0262089c13882a5081a24cc4b2879514ba2a0407680eb11e2150c25084f70cf21c0a138c4d30ee6211c329827109022cbc2bd859b01362b5c3a4835d0d15089e3e887d70fba08a43f14131862e05ec2a58aa3037a0f2436a401d8abe0d641b28773108e194c141801d09a612044b98471165e04c42cd82270796175427c82a100ed00761b282e70fa205ec058801c850707844a5401d86ca1f443b8883310720d64159837f0fe60d5c17a810b003a0a0c02a868e803b0d9c1b4831715ba00743a9809b0b0a1a742cc8976875f13f402483af062e0f8c42288cf113608a447843e385ce184c5658965081a25d21d7c04906ca25d215bc2e702f602c453c424b854e0d7c18b82e70c261b4c36a86c912ca248c3a582ed1502251404d89cf02ae128c05482b6829702b402d804906fe17a40a581cf168231b412588110c260c7449986c30da61d6c525838f14f62a043e781710ca613a45e8431d855a253a125c55f0bd203e40cf81e503da00f416480e1019a037c29e853f058a11bc1d78353049625ec07f80510112145c274846b12e9052e0a5850482fb0c740be89dc83d30d940f4428d86ca184c56587610db607a650c838f050a05ec3f8817d893a1f3a0a5c55f17aa07945ae8b290a7a15ec0a5828d1171052e4d6861302960d945bf414b8b8e156c41b40ad8092000405688ae80b701240a5805b1176125c47f409d86ca0b9c04e8a4280b7052c1f189070566016c0248469038e072c0e1880d0bde073c0f4884906be228c46b82e7062a1fb4269817d122206062d48175030217d4359893312ca1e545788a3c8beb0d7c3cf88a311ae) (ReplayFast.packedGroup 6 0xb413e81d50e7e031c3d8855f13020ec4051828510da264448d8a910aee18bc2de4285891e21d2051c1bd014e092c40a8073005a09f40ea873f018e1ec443a80a300820be443d88310bd221342e382c106da0bcc359427d8fee01cc1258815037a09f2141cc5b050324ec31e427d814e21e443d8c5b0e2a1af415f82a5106101ce1258815005a09f43fb830706420c7c42687d5019601cc39f427d8496205401681d10e7e028c06588a514920be4123863b0992136c3c2426787ee100c2dd424b819a2fc211ac4d108e108a64508636844f18fc322825f12ad086e065873e842b21dc105c04504132fb43d841fd9102175c2888a6f0dda01143a987b112521af4058892b106107c600d864d0fed026e04d887f0fee0c3c42641e981b204220ecc5a30a7906ce2c388e2834b251c343418b939e251c4a241838ad21ff20c0c51f0aa22e420bec48f115d05ee246880282cb16540a6c1c718cd05260e3823a826307b40cf4113891e200a082c33113d60b145288bea810f006c04340f3891223ba078c7fd0b72174a060c1c7148d02b615282a7105d02ae3298446813b0abc1098a0c8137320c18d830080cb24643f9405992321ce2024c6f908d9008600680050e85007616b82d903e207bc51e401b803a15a401083b100b2006c5b78049078a2dc44c683e9009a2a94644404980ca008402c801b0092026c04e8365015619244b8848d03f902ae04d806500920e2424688f3013a0d9404d80490306019400d8621003a016407c804703fa137c23980ab014e01cc5e940ab878e11f4006873a813b026c41f848d0091026e032801d0042016400d8b6f0c42012407c804711da23ec420882301de0d943ca86c30eb6026c61e84cb036a18e204dc84106ca23e43c8804914122bac1ae8805039e137c2da40658042016400d8b6f00ca012200dc01d00b2012407c80470036026c04e814906ca02b41c48317046a10ac5da409d91fe03cc411409b80920084032c969058a2fd42468be68037007402c83b10ad2006c1e283e91236143c308401b80b2006c27e801d009202ac04d809d00ca289448888f31052227c469822880cb006c27e804910921dcc40888390ee220cc18b82830316089c3f980650b61027600e8365144a211a04dc04909fa016400d80c1013a026a060c8cf121a23c444d88450452209a04dc04909fa006c05580c1013502ae465890701562092060c01b0092030447a882b01de082450486c3101a1d6c24d8566818303c418b817d1681026e42488110136210a04ec36510962124408809b1089006e00e804901f2011c01089b1144a25a40db82c503c6137451687050e621d141b2801a80b3000402480f911ca016431489990039016602480f900b218a400088df111622fc41e8021003a012427e8229042a28941b380c1058a03c40f288e281370c5c07840218136008400e804901f2011c098810513c2044c0a6848d05fa23bc41f836503fa02741a683f8829b23b442088f906ca03bc0a688170f29044e2b481130c21053617e8b131256071c0588805069a1f92098c01d009203e4023809b05fa0ccc1a581cf02620e143f1899b060504c6024802101360d2c56c8333039e0d2400e80f9008e0bf44768841100a0e2c4cd8285075d044e3188c88820b0dfc2ce409b8042012404d88ff015b123447a409b803a04c4024802105fa02b40db89e1013603cc3a981830db62a8c1b28112815b00740988463009203e4023802105fa02b44f080f3020a12343c582a1107d03ce4768893118e08a442040ad803a04c4231804901f2011c01082fd015a060c0828459091a0fc2056c01d009203e4023802111da224c46388f9108203bc0568b5d0662201456c80f2826300843718048822b1bb40588aaa820b212c10588ee815b073c156827d1409016600088e880430074010864b166a016400e80210c960694000804905ce0bf41d880ad09a224dc0538105067204dc636898f108e0b944794105803a012407c837f020a211c47983e30fd5041622482fb02c902b61d881d911cd016600e8021034a000402482e706fe01642ae83cd11ca103446f8c7b0b8e0d943f082f313ae05ec3698c31072501662eb80210c9601240d282e705660164268893708e2249c05383b30af602b40e78c6d0c3e0534421884501fb153c07e40ad8bae192c17382b309fa0bf419c8115015a0d94172405980420694000804905ce0dfc47288e318f62dd43f08801056e0cdc0e74021834a0acc00e837f03660084082856900b20d3a082c10506fe00740d981a50566008442483650092086c24d8356820b0694309801d0366008404d874912ca2bd42b484fd00920a24146805983c2271a010c0210496008448381a5036611a40e3880d0386072c42483651146235c02482e705fa126c18a8181039d008600e8049034a0b9c15982fd06fe184c0108059039e0d44636806515ea234c2b9876080cb0124173801d09fa04c42b1889f108e08a4479405980420694309801d00920b9c17e805900ca2bd441c88d30ec20c5436d85630fb9019602c8021034a007402482e7056613f417e837f01560aac1178c3f038e0d5c3a986db0d7a158c589884680b3008400e81b30ad2069427e804901f20dfc1b2884b108e20e43b8883304ce112432983b1051a0bec14c833509860592010c6130092))) (q (ReplayFast.packedGroup 6 0x7a44138799074a0e844bf829506f22024183886086bb0cb408683a1053a23521a9c30313010cde18189ec8637030c1e688fa86330cac1a0831b10c108ae30c822a85e7030c47d8651018623ec1a182070b1a0c620d2c3530f8a07a4413835d121a0bcc43d83810fd202c4181833703d2209c06188fb04462e2c42280411216157c4958613034a240a1c0c2f310f6030c47d8bf306060e044728b8b0abe2e221c0c7c505e621ec061883b11f50cde0f488270f320c8c18583370fd10c0e06188fb0cae0c0a1aec303018623ec32583530f8a07a4413838111ca1344422835706ba21844788041126e03bc1b680a710690e0606188fb17e60e0218cc3190c710e0640e87c486a71f140f4882705c621121a6c61f0359081e1a18206866f01b4430433192321e6419840c381860d4c3e28337116e0d3427e83698762023a1b3c99300890d860ef88a686bf19f411385e085370e941d0829b11a90d7617e86388187239424288f080b307a4413830b06420c8c43088090fd2030c067805886af0cb41a84337891623c2051c337014618e21a9c48d11e10d463268638869f0a9c18582b8822b0c8c08a434d85e62f9443d433180ba017c46a8b670e710bbe15382ee83d307a4181431d8c3e25e218dc619101208ae18785f683d3243c4788be5121608ac19d8809067e243419e87e9064e2184422836d03d223ec0fb89e313e507a6478831b063a06840f480d9171600c61648475006214dc1f28bee863b23c43e2848d135a2fcc47d4319898a272a115c22b11e223ec18c831b91ca2fcc1c1422b86360c72099c5ab10ce0de409983c904550cbe309890e863b1f144d089b100ea1ce218dc7ff063325a44d88739062f078c18ac0e105950c0e487801b10f50c06176895d0c49051619a81370289028e32680a285f7006c02042f38036243a05cc5870aaa14a2054c0a901710b9e46688c512322a7419a8919028e050c02f81190e7d0b6e2aa81da85a3187c10b843083ff0a9c30f895483ef12dc104410d874a0e7c0ce88d4812f187c1768a0d021a043c44e402597de11d40038024802f0dfc04b82e5002e1954537851108ce0ec404781bb891622e200bc37f07c227b4308811d0a9a15942af83db0db22fbc3ce8847122222e444f88d30f3623cc48283d70a3e20a405380d3018e184c15287eb002e0c8c0d581f703fe0b44179871f0e321af438786f5057e0b6c0de82e7037617342c1820f0d290bce19182a50c26147c1eb86110a9a15142e682f308be11741da824d038e072c32d82e707561c4425f862a85e7147c1eb86110c261bd424586fd180e120c0d084e90a3212ac39b42e788be11741d583b50b9d0b46152851f05a224ac359847b12a907fe152851f07ae247c570871908f61bd20fbc54d03da07dc0ff8ae115be2dca172c37f180a2f344734097812e266c4734263882e313c2fe83a3153e114204bc64d13da264c4cd88f30abe22e418c848b11f9007e131801f141a0bb43208571035e025c4b741ad84c6007c1b68a0507de28343208095035a26ba16ec0cd0b7d0b5e16b8aa713b50b5e41583110f9d09f613e87f68583165c120840f0a610ade4e486010c1229c2157c55f055e265c21a42af878a26444e385a100e626dc23c42ab8c3e2c8214cc5b70b462a5a0edc1db05310a86325859c85332f3443e427d8b4a1eea135c4970f61086e10d87d4849b26f415f424993da21b2105c3310fa9076e537820b0a21075e41885e915a5026e24285108093012443980d9008a026c135887c8137075c04d887883af012412488728137026c43f804910e6161c0eb4025804a058204dc04910e6036449b80448093026c0248c8b10ed026e231821d18d621b2024c46308b6220443a845709fa2cd42ae88a110fe026c2f880a701a2031406a87d50e7e12f40ed8a990a7e1d3c1d9804883af21ec0eb874f0e2203641648475037a0ecc124899d10f1092606c85f083af026c508888081370bf404d81d7109a0c4429d87d481371fdc31083250136310c3ea41d7865e0b1c16289a103ad08262c783250c5907f636f86ee83d724643d441d5855a1b3c36382d705d607b4608415786e20bb40ab864280b7170c02d4181854e071c18382b8826f0cd4284821f143d038e2af85408157006c47580870f9501ce03982fd037a06040ea8879015608542b2887b10fa2204112885510fd02ae0c081d103aa004403982fd0496205401680a7037a07f416086b9125a07ac0718137027a02ac1258073030207440f5820881571fdc43c887701561c8443e40ab931e02ac1e8847083fb245c0f5c0d306ae028c3084181849600b439f80c7122e00b439f80cb00e60bf41258815014e06f4160866d0e9e07ac43f835703c209241268879030221f45bc88808303092c40a80a700e60bf40de82c10cda1d3c359893901961f542b288810dda07f443b85f90bfe11242e0886d10f6060443a41eb814e01cc17e824b102a06f416086b3126600b439f80c70f6207ac19b884d054e2204418836d14ba21d20f5c24b005a1cfc0f5827d1236031c3d8886d0532310431a42998a7211c2131c36f05d6098c320407380e621f414c822300890a66039887d0412088c43b428d891e21b2144c32113f509f626882148147192c0224073837a01cc05181e110f2010443d885510fe089410a40a38bae) (q (ReplayFast.packedGroup 6 0x406887e5097a002417e86210bae061c2af8899179227b41cc8658830f238404e87c1000223e410e858711662e84319414b813a1f040a58579030e1d1a0a5c01903ca23e4000814b037a0bf40dac8551201052e0f288f90002052c2ca81dd1009052e09888ed11fa006453588b307ae154428f81bd0a561c3449c85450b8202743e088fd026229ac2b28045064e0a7c1314131835e144204ec09d0d6a238204ec019026223e4480813d0b8e00042c3801b10ee184c3c788c7013a0bf4193833b0222284411d81cf100a0a1c13f8749038224e44b28abf15960aac57381f302b6185a04ec9b1013904f6480801b11fa14445e64131836e04c40a585f0826323b4480801b10ee006445983d70002184c07c83d3039e157c30888410caa04f41b6855302622eb2000c001036321dc0d7c01b120100060d881af0002208c47f833f0c9a1844162863714b614d44cd8151172a027462341b382de0e820d8c8ff0002208c19f8350835f000441188ff067e273204ec9690e8e2fd418a403d813a00f20d5c06505e9069619680d681d308f411c85e0805f00bc084400191fe03a447081a51142000448a41a581d2238447689ed090e22ca074c8ff0082006c60a80e9036a0694308853308e1069607481b513da215a0cfc0ef140903a6074801b0dce21da074c01b10ee081c40288b3003223b4308801b10ee26544cd8c0711f223f43c18718811f118c47380e911e60dfc020884701de1f1c08b8bdd0eee0db416982d5059e1fac431819f0c222e2c0478510833f0064307855f0ad224145f788b90db2247c05388290e3e1af415d82fd063e04dc405408f876206ec04787c701de211a0b9c3230dd904f609e816d90fa051600d8912827b211c231837f1812144409e80f9022e25f41b6832710c504f642388f30f8e07940cf8a2103da199c4314137821e035c0c680768243004411089190241045e00b87c6800b00141ae410f800a0a6a086c0050289039e002813681af001408640c3800a1a6205ac00515bd01b6002806c812f001446e4091800a142203bc0050e2501be00289be80cf00142004065800a235202cc00500ed00fe002897e807b0c3404b403b8366239a01cc82f00ca1f42016c83117ca211a010c3330c71003e0588323125500362748646800b003c002800d005a15a437f802100721d1a016c00f000a00340108747005a1bfc01cc48b0e7500b601d802100ce00b422a803f00720fb2010c00f000a003401080590e7d008601e803b001e00140068bf317161bfc2af80190e761cc41e88021044a1c943a284710c7a161c30984ab14f900f6016879c8077001401d802d00ce00fc01c806f007a1e02037c03b0f1a003c002800d09161d1a01ec5690ce500ee0078005001a008401d803d0e7d00ee26783f700de195c27d847108261452010c00f001a00143ab8039007601643bd898b17e6008424a878080b3003c0068005007b006c392402d8f4a006c3bd8565007a00e44c24027816a2da200cc019018623c447d802711ca121c0b94027818623ec00c84d108e6030c47d82fb10f6006432881a50342134428c84e905e6202402c81e9104e029c0138041063618e4481832d038e218415382bf0d66259418e8844804f069406b80c311f60bec43d8019034213444c4802d004e2e2a016c019018608d447d4027818623ec17d887b0ca2104c29983d08033016417d887b034a030c47d81e9104e226c3cb890d003223945c58117108a243c5aa82a50c261fa41a9833707b6047448180250d0e029c06387490ea61ce436489650d7a06ac15f8bff03962024194886106da2bc415582ed05d61714087896e803f1b244b286bd128a007c15c4019921a016417d887b018623ec5c5854d005a10dc04888610c32009c00c827b0be6242c53085870279009e30c8117018623ec17d887b171601643128b270fd20c641a0890b1012155c2ca890280330bec43d80c311f606940d0830307460d6404888610c3207a441382a7086e045c5c5854d08c6016444d87970e921d4c49986c90d7a0bb4175820f02da20241a087e9017a043c54181bd035e06c44c581090142039c00c802704a615ec2f6890b1676298413089ae83630bec43d80c311f62e2c1f3842482db0d640f48827054e069417d887b018623ec0d0889b0f2e0844109816d014e02fc0578103000603a4352884503620b7a0b6c1e9104e27c409ec3531205024608b81a5018623ec17d887b17160c0c23181e9104e01640d0879906560ca43f48809097a02f404883a3065e2354313884501121d4c152898b02121af45ff80a11206079c0734091886e153402c827b0be6297c485402d921a069406188fb05f621ec5c5830308c6068428e851b095613a4016840700b20d64197862713ca243a016c303018623ec0d282fb10f6068428e851b094a045c0f48799131604240b680a1027a039c273802d004e107c10083550e260e8c048825304ea01da100c0c311f6069417d887b03420c0c28d898b02da1e6410083a301222352100c2fb10f61e644bf4117834a0bec43d8303018623ec0d08799074a25fc0d083a1074a2e2c0b582011315016617d887b034a030c47d81e9104e1e6417e8381121a01641908323061620243f488610662045c3898bd68703030c47d82fb10f619440d282fb10f60bf406188fb0342) (ReplayFast.packedGroup 6 0x186456887610d7a1b3c4a2812705d9007e15386190e92007c3a94007835e21dc00180071046077451040078126000402887e5064606bc43b800306520a5442082a5000e1f04058892b0d6619b4499874f013201e4048839f06b20432048c001064624ac336874f0d662594449878f026226ec34e85fb1786024430986b0813306bc43b80030652014414a800100ca069c1cf815f026226ec17b8b7911f21d345dc4007800201443f28323035e21dc0018329052a035c0c680b5033a0e5c09889bb043e184c17b80070cda1d3c3438a1111f215ec0f08250800f000c10f81af10ee0ca4152800100a21f94191829518f224ac15c88e1014e06f445384230056001c5118476812706bc43b8003065201443f282950002224c3c789a7074a0e7447e89bb06b2019442080790122029c05881b10f8102463098323125620d4359866d12ca1d3c32186410d3a18940ac88ac80a3000c0d78877052a04941a0805110ba02441d280e5073902460018919068202440738119025e0d843a34051800606bc43b834100a2025c00180510002024c411830b013206f40f0834f11f219b43a78901179a2de447e409980020264049882306b206bc43b80030682210415681010f820a54128857b02961d243a989330d7a0b6407d8944813306bc43b80030682014414a827501220e92028c051037d024e00181af10ee0d040a7812513b22c62028c1010f82000c0d78877052a000418582a701261b34364866d0e92299c4a2834f0296238405381bd0216026402888f88127000c0d78877052a024c09a810b872e042a09ac001026a052c3a487531266259435e8945069e0a9c000830b000606bc11788930f1e26ec1a6884080a3040400181af10ee0d0414a81c50abe0e7450d820d0332014209ac003035e21dc1a08295073a000c0d7887706820a542bd859f020202440cc8135013223e209ac1e104a209cc10282030ac2014204cc0010b0e04c2049c2a700020c2c30c81010f82000c0d788770682049414a88c71126029c4a2818b0cda1d3c0a5857b0822167c04c8169026a096412a81d103c2083c3a388f905d60bbc049858302aa127c59b4169800606bc43b834110d5026620882a700020c2c30c8125118e224c1ac82eb05da15b424f84c1013216b2080c003035e21dc1a08125052a000450381fb06f612d4411835901ca217430c830b054e042c0538101128a0744359866d0d921d3c1758ab90295042e1538001061618641ac8003068208bc449878f03ea01744808841035a12ac0a1810b02d20c0417680590af61b3413a866d04a206f41a741ad854e0c2c30c89cf03161adc3a489330d9225940d641f5854e0c2c30c8147027e12ac55a4123800e033c02f812283d308b412941c5800607840454003800606fe0048822836b10241df81fd088906c60ce8a8c830f0c9c06b40038006210205fc51f048a319a057c55f11f1015e1d88c3a8007000c008c5d70021000e1528001100a0c8447e858f00061f04171805711f2254c336874f1422240202bc7c105c600042c782a50642015c513866d0e9e080202bc7c105c600042c782a5064206f42af804114221d243a989330d7a299c470808b143623b455d8c5e8007000c02b83650081015e000880511fa163c0018359054a0c8431088c70f1e21dc0d888f90082157c1b6861314220dd41b988ed10ba1d243a9874f12ca1af400c85c715ce13cc02b8a27057606f40e281bf014e02fc4708457015e1bdc49a889109720a1c21e896c817f14f423987d90b7a1394195888c80af21dc0d888f9008223b4000861311fa0c842c78a110e92259400c8ae709e6171c3a986af0d7a24e43a7837306ea0a9416681b5057e061c000858f0642231c3c78457017e02bc37b89350a4a22441438057048106d60de8019012b23b4020855f11fa079c2e383b1012a061e47083691166154c5cb409588c6061c44c4003800220141908003012a23f42c7813c8363071c00088fd064206d400c413d8082184c508874912ca2b2c00c409585c22f9443b400383620ffc15282d9100a000c33686d7012a126409e4095900a0a940d882d907fe000c35c892d000221dc04a88f90b2a071c00c8c1b0279025615282d907fe000c336874f0d6625942af80410002184c1908641142217042bd858f11fa04c44c3400383da000419088930f1e254451382bb11f206f40e281bf012a157c00186a505f621dc02082050c260a7c47e858f14221d244b286411596172c0fa41b1836207a442e8001100a0c8436089230e96084c15282bb026201b43f28c790162005c3e0421380020c842c78201942201020f4c001100a0c8415286c11246289c3a586cb0c3208dc17540e58fca01940cc837906ee0cac48c805d01ca04fc22682f10e8e077c44a40e581ca12ac3f2891900022404309806510820d6458c810110461f0415282e3026207a42b7857b0c461d24499896514ba2b2c47841e985c60a9405381bd057a1acc499810d94ba23b2072c7e500ca017448c81990656051c0868b190202169c0724187809e1c24339414b8616113a09dc019000227b430888ed116601042b285eb11f902760008009104604c434387490ea624e44b286bd05760b844dd8acb059a2afa004c09d0f8204ec00c8009027900460988bcc801302743e0814b00222fd416480d911c2)))) (q (q (ReplayFast.packedGroup 6 0xa2c17d87f7101e184c30883b10caa200c5b1880b09de013c2c385c70a9e2d1421b83ec8517201c139880316c6015c242880084e7184404e8271901e006c3fb4263945e2de2130c551032d096618381c70499095e057847284a7315c115413d98d204f2120c4850fc508de1538236847f049c0844237860e303a06ac33f134205443998bfb01aa07ea0fec1b100c907ae48c81fc831f1ebc3d381eb031d082e11b8327041508de5a3884c816b0a4c05a422d90ce089c3d7884d02a207ec4d08850844f0ccc19f884c8447207c3d588191876209210bc8110423095c3e842058b2a0842100c2950abe0784128874d0409043e04e820081070ca4087829514fe01940418085049e1d341014211838e0ada0dac0af0c69053e1f6841307d504162748437029d00f64c0803c80ab04c40738788807b08b41138873020a23a419f803d10b2094c122403d91d6089c4398105044623a419f88e711c606d402a827b073e0d6411b8801050e0f2c3f080190a9e162c3c3888b11be20f415682110e1a14c44f688af077218f401e86cf0e3d08463de89331272297431e8047115d01f64fe896b15a1015630f80190b8e08dc40083cb0fc20c342a7858b0f0e222c03e85e30e561cd439689650d5e1c3c11f82410582085c108805504c101f600c85c70a9e08dc400858b00fa1cd42f0407d8c3e00642e3823710020f2c3f0830d0b161e1c44586af047e090410b8211081601f412c896504c3098433a8ae684c31e1c445823d11be0d6427a864684b3162c3868c1a83930d6411e41b5844e21cc08288e9067e2cc2082c8e3046e2004473858b11d6184c0828859061e08ac3a4874f0ea224e44b287110032147c2a785c710aa1b4452c8ae70a520b4459d81c9050e0f7c20486710369041647388eb044e21cc4718a21037a08dc4008019020a314c42a4253846e23a434d8133143909161cf83a10a5a00fa11ec39f074204dc01f423984b20944041821382c6084a11bc22710e608d619d891c845b2f941064227803623aa112c13702760162111c8e9067e09e210ac6191291084e13a8058841b23ac00d887284030ca4087839f027601920fecb771232050c0a381191775069e09880e7034d07ee19f82ca80f316942bf403d80f200f20fac0790af907a603c8226803b01e400e41d980f2255a08fc079023d075e03c828a83ab01e44e041c580f22ce20dfc0790d2106e603c8668836701e437441af80f219920d6c64d0541069e00d8a9681a313bc5734087810e03440d380c901b606b439f408781a2069c068808701b603243a181ad868e27620d3c7a9010e1fda080c639026204040d984fa834702bc31c41a1962a0d7a01ec30d0079055e30f8156833700d432e4197864209c2060c58b0181064617184ba831b0ba416b417f89fa19620b4c4fd034d057e27e84e282b313f422a40018a3600020aac5190001053e28a8000827b1474000413b8346000209bc191000104d6263800082631314000412783420002091c50f0001043628980008217112c00041018a16000207dc50d000103d626b800081cf135400040e589a60002071c1970001035e26c80008173194c00040af89a2000204ec657000102660cd8000812b192c00040938ca2000203cc01901260254465855f11860bec43780990caa29ac03c40999716000424588ab06d2121445f4095812a10b421484270a3e011446985870a9e1c5a022c22317ca0112049c09901261ee204cc0990f72230c5f9848f11550266437801b11b5025604e809500822e2c04c409591ae027404a88ab0abe08944618487117d027604a88ab0002122c461409591ae024404a4099803621ba04ac8d70f722664049c001091a230a048c569132e0d9a03cc8c31156157c5c5848b0001011617d8214805712343d8401f83ae21d2004c6410c7e0dcc27a4007865204da001c36d03a9000600087c1000e00246094001803e1f940038003045e07ec411804510820b8443b8a0716660e941ce80e5153e048c03c8747000209dc07a80588003000400f87e5000607ec4118045000e21041708a07045e21dc599839d074a039442e830b005626ea03cc001003e1f9400181fb10460114003884105c2281c117887716660e741d280e510ba0c2c4dd807900572ee400c802b11f101e600181d10002007c3f281fb10460114003884105c2281c117887716660e741d280e510ba0c2c1ac8131037209442bd813c808b000c14a804480a30a5c147805880570004309800910460a94098809d056a215200fc1bf003e238401588b300a205fc3e0405180020c8c03c8051026101e6308813b015d014600f88e111da01440008323012223e403c8200812300ac4598019000217ac48040798e92259449c85d7000e0064001800103c2010442080450c262b2c166809480a3000c000857b0b0e23e40f089668057001c02389ed06d2175c098401f80020c8c23184bd017a23b431484871166007c54c8040803f001c00187530d7a210417082a510ee0afc14a81bd179100461db846d0c0e02e2003c011120201443f28001000e21741888003045e224c3c788fd0012208c015801f06da2102015c00100a21f94003885d0622000c0d78877052a273c0a5869d0bf62f0c5bc857b11f2078400c809106e20dbc58f807901c6157c5dc802b03b207a2048c2a70622) (q (ReplayFast.packedGroup 6 0x59c0218420857b027415dc48511e50ae619e8386828b2d74089409b90fa02f40958847054a0ae4612814506461d4c35e82bf013606f4482849117fe22e44cf8bc8857304ac24889ed117105166128173181104ae04e89ed025622e204dc145013623cc2438b351171026e04d88f2856f318c55f421f91ee006c43a864d0009069610f8112800b00140d2424f849e044a083c35b13ed028608380a102110ad601e881e8543193415042a98692044a12bc25705431ec400d87ca84af025412b8639012a02bc3de87bf090e27b43db4257812a0a843e38345067e0cb41a187a70f561ebc089801904ae08dc4c087c284af029c12b8b0085431f2c00d8b810f6109661538258853f0b1403982c683c315840f08a868527082c1634135921203d600d887880f7038c46682e7123204d407a807b0e7d09be1ac836d073e0ca40e742338082006c43a419d81ca11ca017c3b10caa027424588bb005e053c24687c8829f15a4536804f07860fb40ac819d079e10640d8402f917615a411988e904de013c01783ed029e0562137c4890f9108ce45d826504661f22132c56914da013c1e083ed02b206741e780c70361097e4f688ba846722ec2b4861111ea123404e422383c2044a10bc0490f6102ee156836d1419012e025882d0036205405d8201813a26020fac57b0b1e080408941f18966188a0c6c32902250416309874f0e5e1d6c31185df0c7e12ac082404b831a012c1ea87aa82f31d6c3a7836d1502188c27484ab02a9012e02580bb013a07c2025cbcd009620940c683dd1052010400d8815104200640bc8c711056049c5bd85ea8097012c41581f5105a063400d881500322f340bcc821104a0f744148c71053e18f4145871902f2207a0fac2fb1305012e1ac882505f62054025809d017731740c6404b831a006402088210a3e184c1eb8bcd105202ec025418d831a07c617d8814835f15ec2c5808d9592044a017c3ed13520fac046802e831b2f940c641978dba06ba0c6c019104220a40c6882d0b8e0dfc4c18613013a206459e83b10eb21d74387871d0ad2065c2c38c17157e28ac5b64197813a065c24687aa832f03e42428222831b27b440c414987420e9454f816b04de016203fc5870c3218841bf851f0a9e01fc0a4818d0d0e1d243a8893912ca1c8c02085c70c822bc401b83710305052603f8113052a161c30c837f024a0d040a48197054e052c3a487511272259457987230082153c0f8414980fe0a4c0898341052a065c2a7851f0b0e18640a4870d0e9214a431183b3095612cc238881e829320b42e38965029107c65db81f4832f02740f84149905a0aac10b407f8a9e147c2c38619061e05242e3819704a601fc088826316761db4132836d06e2070404081f384be07ca0a4c30f0c32052441640d58fce08cc06a87ed054202744f687db0fc60aa424387e0855327b43ed801904d2010417e85ea854308cc06a87ed0fce09043f7861904d20bf4343874912ca0a841b687d0854327cc3f14269936209a2120c2410fc103561bf864d02a22bec134803d01aa1e9c32689ed092a1f6a119c7e704661fba14fc57b0b1618dc14ec343022508ce3e782930fda0a7400c82a70c3e1f8c28f864d0c7a1c6438786f518b6115c08987e1068608ca14ec64d05390a4e14987ce853b27b43ed411f8a3e0edc1dd811e85270a4c14bc54f00310a4e2c3814b0e9e1c44149811318b60062149c37f0fde08bc2c3814b0ea21c8c3a489650d920c2c153876704e7055c57881830b8e0062135c36d04a509a64b48bfb062a1cca119c639040e10ba0fac51f006e2b9430f85c715e229640d98b3d03060f6436e81f483d30ca41a1886483b30ccc0d141b389da1d7a0c0c2690a8d000e30f800282a70a7c14e829304d6044c14b82730ef221a40ed87b100320abc440887918b61c5435e8181109a221c04a8831054a171c0c98c5b0a3e0fec2a789f5050e09fc119870d0e2a1c4421d893912ca054c3978a5903d207642ed84eb03650a7e14f8292853b0a4c14e829f8c42174440a898313d10a761358297008e0a6e3db82e3106d0a5e61b829384d622bc1498091008d0a4e14b81128367171c1ec86e50dba06cc4fe85e1010210ec0dc837503a906ce2c085910ce21d7c0d9426b84d60a4a14bc873068a18846138be5007a01b400c88e7107a207c42c82a5060e27d447186390b6618dc26683ac852721cc1a28c1f01ae024c04c83a5074200fc0b7815484d709cc1358815069627ac5f882c484d709ac1598c37122d09ae089826b068a0d2c40a8339109a0a9c17e81db055e21e4147c9f5003109ae13582738c9a27a2135c27314ea034c1354273812a25c205ac29d00c9001605a800482ef14042ef415382ee0dd40a94271864e09120aec529125e24aa0a9c0ed02a613c40ae425f8d4206ba0c1c5e10306177a0f8c0990749066e2f085df04be060e04081d682f7024c0d140a98152066c15483628227044c0bd81f0822709c404e86110306044c0f8c7a9101e00640f8855f100e147c2b487fd0aca202c2a6801b0b8e1fdc5b18127013a09cc4008c6f051e20342c38613140203f413d8a54851f1fcc28f80050fea200c156861f08ae1832139c09d100e1ff440186d9004a1fc406987cd04e62034145c0af10ad09ce19185ea83e309cc40781f10c2109ce1398019101a) (ReplayFast.packedGroup 6 0x2fbc06380d3079e051416084e915ce1d643a58627095604f423840d1807e00c4159809d0082018c4f68981003222bc471807f0a3e073c130820a80630274308804b056a0364018823e80c7011400b403f808a018c068803f002d053600d886d0283122c119403f8082006c00c803f0c2205dc2af887881a3018c0228041003600f4473887301a2073c4c0801900fe238a068c01b10e60ad402288e7000e163c1908a110e9e1c4405cc04511ce0ad44c0801918b6238a031c621008201140bf80630172073c06883b111be053c55040d180363014068883d0f0e011430988e3007605043a4874f0ea224e44b287110e4600642e3854f0a3e2b9c62d85c909e2060a0a0c6130d0e05cc31182fd0642022c255819503d50346025832704f102e6020801b00c63014310804502fe02e4025800304f2006419e883d0b8e022c15584b713c6082205cc0631552018c310804502fe0acc020801b180a0064020883d06da01fc129814d11c5018e3108045007e05fa021c32712f900fe02280410c26005c00c85c702ee00fc021858f0006012c031874912ca034405c88ef039e06340fa40638c26189c0b989cf05fa022c0e782bd01a607f2021c6130c46006402280170e921d444b2872301a22edc02283b104ca22c201fc4ab096e07944ad808b01a606545ee81b102c203dc0b3804302d6050401f841d00c505de2e386130b0e147c2a781f90a521c3438889650e9e1cbc31f81770c4507e62c38613076612c40f2c4ab096e11e4069808a817f02fc045415386260c7c0a9808a83c3039404540998132022a0d3c7c911ea0dac43240d18c2603420a6c1dd03c1035613b81f8811708d400c808b0fce01143f580d50fa6069c105858b0fde02744f687db06fe1f8c31e87190e1e0534319804b03ca1f82105c1dd021d069e0d385e683cb082c13441a7803201143f5808b0fce07942c385690fc61fbc30985c7034e2cf413d87590eba1c3c38e8c1b127a2afa0f2c5690451022e11a82010482079404585e683cb079411ac2fb0fa907962af81e50453264c3f641e58fde0794025822300361f5402287eb0c26163c1908a110e92259400c8ae70fc613bc10041a78c262f7a0b6c8ef090a238a0a2c321000e2a9a08bc2071489044e0de81c71356012a083c633159e15ec0de81c704710416185830f01ff000c02540b9967a0aac41f40ab98361794386827b12ca2be41cf409b90da193445d4087877a047a001c1170005007e56981ce8007051404382fb0006085c0e7801f1101021e04d82c4800708d400140818b0e18442a68019058a171c0de81050e22305a001c2fb1062000c17d81db01562204043887f0b0e184c4348217059e27b443682db003205142e381cf0556041c1568761174e03f403e86c701020ee400e40ab800602ac4c081348157026c163800313da000c04d8117047a07741d2822501fe277a043c2a90c72069c12182288007000c0a281ce80070bec04e8831012a027443f888100920b2405c816d020e0b3c16980870156044c06680e1049609bc39f80030ec20b42043cb27010e1f52169c09d020e220405c816d0e922594168cad100310b2608b82c8859f17a410b426f860a2fa2055c0ab10e5044e0728b9e807f00fc08941e183c2044a03dc07b0225099e1378112846b08d4089422f845e099a0a9c22f02a507a60f4811283d707ac089407980f2044a087c10f0225020e0418112847308e40894007800e044a090c121022501460288112826708bc0994207840e044a051c0a302250a6614c8112857b0dec08942bb914e044a15cc93f02250a8e5638112852b2acc089429194fe044a03bc077022506a60d4811284b32b140894255950a044a128ca3b0225091e51f811280bb017408942458522044a121c5a5022508861238112841f08bc2dd405f80be044a0efc2210225077614a811280c708bc03141d1845e0a8a0ddc255022506762dc8112830f0944089416583be044a095c1d10225045e0ee8112817f0d0408940b5866a044a04dc33b0225023e1938187016a0912036ca89142100fe1a0837a802f05b400b812b002e01b43e3837f007e1fac04d882908c6023c10e80978762053a047c017092222e2036c243002f23cc00b809d091a005c17288f3013a1f1c1d882650375005e42382e5002e073c0478829054a01b400c87eb012e1f1c4f68007000a260445c811312222414012831f02ca071c0538a56812f23cc4f6820e811f288419389691459005e4238041012e1fac15682e511e6023c1b68117002e02fc18881031052067452e8047041f123c45c419d86da23cc36086c50d861b2c38e875b017627cc107809d13da006416e8981117216fc5168905123e27e417f410381620b8c41a40bf811e2444081882917f202fa081c151067e25a417f8a2d03f502fe05883091069025e172808f06fe0ae401f882905c601041b68a050d821b0c491875b012e244461289e8812f251405388f313e6067201fc847007e0cac0e780971536045a04bc2bd007e0cac0e7834512220ae441483410226211c15289ed117218644c08611120a2a242a68019038e0edc28f80bf08ca096201fc7c702060aec04e803f012d0aee15d8102807f06545be84b513da00fc45c816f09220b060008155082a114a081c7c7032a0b9408b80d306b206c4081810910d6))) (q (q (ReplayFast.packedGroup 6 0x76c0578095055e21e4081854f0a3e11c423981b5034620c41d980a70af60bf40ae4049820208341578109012a05044368101041a042404a821700922204119804710622b4c0834109849221e410b8881020208340ed801910ea122c31e81d90e3e21343638831059e067a083c227053d040e00085e90f6100ae1198001005501ce080820d0aba0f144e3807308e9040608080010f610406244823281f704940b440f7824a057a030c12500c1022e09f808a81cb050c04540d781ae022a071c1890115017602e808a81bf04e4045405f80be022a06ec0dd0115036e06d808a81b3066404540d589be022a069c32b011503461a2808a819f0cf404540cb8196022a064c0c901150336270808a818f046c04540c5825e022a05cc119011502d630c817881570cb409940a386160852007c2e3001d02861918102812f0c84102409184b20832047c29d1645023617d8c2681130b941064081808a227a019c033006a29dc3b8407f816a022a03dc0d5040501d603a807b0596074c4d0873080f701d406289b10e6101be0a3808a80d3163c144405b899a022a02ac0cd01c21cea028c85f11de067c421404f815e0152017c0450f8d00360288165049d00260b282ba800f037c045400586da094c00c4001808a005c00c802f0082006c07c804f012a0014003804b042e0cfc093810102922a4c0004007800a073c017804f012a00340048041000e016c093802480b7006c43a84870491001e04a851f0036316c11b870d017a07fc045845701ae279c43a4005805e013c04a8041001a006c07c82e9035e001c02d870d0e2a24e435e800506ae21d431e8248800b0034034804b038e025400480410036035c04580bd063e0afc1528005106101a604a8041003603e4047821680b7306c0de81c7045a012a003c09501460234098800704f9013e0068041001200bc027861f039e121410f404f803603e4027804b0006085c19f858b0c9a044c055404f8036013c3ac870f18b6121423181ad10ea0a74048829103ba22c408383a4809f171c59e878b0b8e19041ac801b08c606b402781af0b16073c1b682911061013e2e3863f09e2190459e804f0a9e147c386871112721cbc52c8181176e27f41ec8443032d013e2e3854f0a3e18cc62d8c1b043214a40e581c3009e1cac0cd404f8a9e147c49c8a59023e0f644aa8bcb0dc100be00680090082006c02d804b009e00bc309858703e21d243a787511272259438887230032147c2a785c718b600dc5738acb13fa178427881810886075a017c041009e00240178569164900be00d887f005e1842027c0410012003402d804b0036013c43f8069013a001c0e782a70c3e18442a6812711461e7c02281dd13da00644248251074a0e8c13388bb0a3e171c16082fd16460edc274816f017a191c02c824d0ec21d6412d81cb03861b3c38782b1017618cc2b6896e809f01a40208009001a016c027809d000e073c03f8018809f0104004800d00d2016c025801b00f620c4006804116f21d4c35e8009054a02242b4804f012e06f40958165057e01bc05e80810141025e5e4827b02220062044c041001a2de43a78587001a00243888041003621b4319801880f72294071807b019e2bfa034c00d008201a4004805b00e2012a040c0e3011501c60e3832110aa0062034c041003621fc04e800911ea121c12f405b803603e400182170b16016c093809d003204a4045806911ea27b41fa88ba80d3171c04e86110a9a000c0408325064e31240e7827b14aa094a02dc52708c608745584043846213c42ed40318b8e1762006c00908c6010400d8045001a00c409a855d008627b40bf83b103ce013c1f68123021a03ec0858a93014203dc0b3873f00e212a4597897b03a20a62021c55d035a1842018c00d006200fe04e89ec80630024006803108c605b2018c045012d00360068009039a00240188487040208ca018c041003608044364001813a049c02282c1000201a40448b92801b2ac4004c0090082006c0228017001a23a461388730032024446f88af0916049c4c088e30c7a1c6438780b9004b077414e83a4801b0024020801b001a21fc1578091029a0254145400d80820024018800d004a00fc02189ed03ba22ec1d288f50916049a012c045002e19340bd8a5b0c7218dc2648091130204740028025039e031c02d820705722344202400d808200240188045002e003414e832d039e016e00c864d01222604012828b014e08dc2ee400d808200240188045002e006442485c7007e07a430f836d008618444f6898111ea2d5c45d8025091618f406381270e360f3c3ad800d0581010e004802e807f00bc00c8045002e18444f688f516ae0a0c45d4031808a005c00d80f90096000c10b897d01b2010c018833f039e00642f88849120e2c3c1b6858b0a9e042403e839b087e097a017c02f11e90026020801b007e018c06888730012039452940098082006c02488150c261884452800910f2161c5bc87490e9e1d4449c89650e221c8c00d8049102a1de400c85c70a3e153c5738acb18b6060402bc15b03050026020801b0092205431088a50ef221a430980190abe015c41885c7046621b42a983d701a6284459d8749088210e449c896500b60022069c57b0b1e088c29e40d1808200fc0318613008a0274093803101a2006408e89ed1302) (ReplayFast.packedGroup 6 0x8a05bc041003601cc04e80d701a218e2053c2a5117622bc000801904ae306c17180b71385021e0258087014e0062023c0070efe011a043c0630082012c0028087014b10fc1fd8018810f018c00f80ed0031011e0038883010e006200fc2970009001e0748041003601cc01f8041003601cc06780190002001c2b480471326036c47a87c9003e2122003c04100c600142a7851f0b8e000400383dd0b16012c0e3831f18b60fec0c9870d088610ec13f893912ca00dc52c80a5036603ac1ec80d31679033e06780e9803201043098063000a001c19286870ea21c8c3a787110e92259449c801b00e6162c2e3851f0a9e08ec0888ae7006e2cec0528c650a520a1c11884090de619d401f403d811a00f2067c041003601cc01f80190082001c00d8073019e03a4025800101ee23a462687c881d3010400280630a9e147c2e383dd18b60fec0c9870d088610ec13f893912ca00dc52c80a5036603ac1ec84851079034e0238600819f001c020801b00e6029c02580f7114623a40028007014e012c02080630a9e147c2e383dd003601cc2c58083039e28840de85e5183609fc143870d0e2224e44b2872f006e29640d989fd08760754075837507b213bc0d04083800a018c020836d056e00d404140a780820014031854f0a3e171c18f8c5b0e1a24e401b80a5010f010403182a5000a0fec0c98c5b13ea110c21d827f0e1a24e44b28abf059a0752041c00500c6153c28f82ad0082187c2c58ad1056e03f43ac875d03de1bd438e8086800f010400d8073000e00fa034c00500c6153c02085c70b161c34395874901a5001e0318041014e184c002801b00e601a4041804b000e0a4c00c826b0421020e0e38321010501a602080a7003601cc03480cf000226c408080e9003103260e78293144203245f540e980c6010430980050b16171c2a7849311be2cf43ac875d0e1e1d2c39180d3982e03a4508406980c6010430980050096071c19086870ea61af4000804714d201a441e80b70f59010e02087510e461d3c388874912ca24e40318613000a162c2e3851f0a9e305c57385c90bc2177c0d98042814f010400d8073007e029c020801b00e60004025806307ba001400c83fb0b8e147c2a7819318b6110c21d827b04fe1c3449c8965006e296405281b301d60f6459e861f039e123406980f300c9029e020801b00e6033c4d880f50082006c039864d014d04061f982c681eb0e9c16340f385421f22076c0050096071c0208063003601cc2c583fb0b8e147c60d8193088610ec386827b04fe24e44b28a59006e02940d980eb07b22cf430f81cf090a034c046806481d71b8437281bf0372186c2788ae681b70c9c06382c680cb0e941cf80d900c902d604e8610815703e4023883680b7016c3c440a7867e296c4928045041e05444d180c901b6019a050c0d50c71025662a87c8810708ec00c4075837a306c00c406d808a211a028c48902f9008e12b87c8800b008c03a80411086014400288250106241c022800100da02543e140759086010407a81dd00a200144128083120e027413380010f86028407788ee80a301d404189070082184c028804500c601b43a489650032171c59e88ee80eb0104421805100021f0c03a81e1008a001441282e30106241c190806d0ea61af449580a708e501d6002882500021f0c028804110860b8c1528083120e0c844718a670cda1d3c022806d800a20940418907064201b2028c0010f8631440288041013a03d2028c0ab026a217c04c8843016a00040f087c302aa01d42748041063a258402840b5817e018447180991086020c4838005104a0c2c30c82a7112e0d6402080010f862bf417181910ed6062c359866d01d603b425784b90d92071405a40ab85f6082c43c4083826a193400087c313da148203dc29d010608843da4075800a209417180010f85008601080ab0d3501861cf83a1048a0892002c0050047000462887c2800b001402280030206241c544890500c221e404e89ed003222d42a980410c261b443ba82fd0391001602280030206241c482806110f209ec011832710be01040028842804701140018103120e2414030887900ea26c43e180f302021cc451082cb0046210c42f80e100f6238c1cf8019092609ac4dc40f380ea1f0c4b480f311c5040e0308879067e0544081896902021cc407081fa8207018443c8107020603de326833f0006011450e863714b608bc07b410780c221e419f89a3058a0324080410380c221e4477864d067e068c01e800109121f0a080c1e303a61cc2030c37f026900a60dd818700520182063c327011f26c42a4405d811e017402f8065052a1d1405c81aa815f02e43a2402b86ae00aa04ac7530d7a003a039c0190002025443c8073015e21b2026c3eb07d201340ac4095812a010204bc5870c46153c28385de812b076c2a78095102a00ac43f80c70002011c04b88310b0e147c3bc861300ae052c080884c80af171c3a487511272259439185c915ce015c5654101805621fc3098101041a025440a8a110c462af4255807f10e2086c23940c790da0004057c2850f6101fe03f81df0242031c17c40958202083443a8217012a21e40db828c812b0404106829f05fa010400c802b10fe076c2f5811104c62154436827b0309012611581f7000e0a4a015c02b0032012440a8101041a)) (q (ReplayFast.packedGroup 6 0x2e00c8029009601040288001000e003c326829d170e081c00b801515aa002c00980530e75005e0208051000e067426d8246801f0014031854f0082004428f801b0006001c0078035009e184c0b9858700ad003e0318003001e014c47a40038082014401280070082001400183a91116020400b88a30b0e00642a78a591276086200bc0bf01aa0d42006c7b30022123444740098c9a0152001c0090086001c05f8023000601e43268b86800700bc0048043000e005c006801f004615ec00880031466012c00c804106da0a9c008800515a201f43b084430d7a1b1c013801c80470024003804301aa091a00bc0d506fe00ac0e7400d8022001c010801701aa06a2004c02f01f2004400380410046000c025802d1092312c00481cf15a623d2004c00703ba02fc02e806504aa012400680e301b20e5c02c81a5001202bc17b400d800e077405f8255008e0e74045843306f202e4178800d00cd00b60028007005e008c001804b00820dfc0088033005a161c5198019006220bc185814b10aa00de13181110ea6072c12e86bd015100c600381dd017e0dfc01682e900ca00e4018803701c603641cb8059034a0bdc06280b900121d0201bc0050b0e01043098007017e011c1ce84ab06b22a543114033800e00bc001804b06fe006403180050a3e0b8c2a7805b00662d4401b405b8082171c002854f0b0e147c0088613000e015c31180970e56259427f8ae680a712340084047800e011a017c05300320dfc01180010f921eb40208613000a1d8c28f80070006012c01785870a9e015c311814b0956063c2394053800e02fc021800105420282021c621004a001c0468091040e010a027c0010ec500ee00087ac806b00043e4402588c6008e0108011800e010401a801b00e6004404e802311d20244103804e8047004401a80070006012c020801b00e602240228787000a188401d803f041622bc42c8a630aaa0a9c0a587490ea21b244b2872304e50046003802500060004008804b00460b8c24a80aa8023000400380030096010400d8073004a001430980630b0e014c05e84bd134a1d3c37c8711002200fc14d40258002010400d8073000e0094029c0bf013202740ee83a4804b010400d8073000e082c0e78005004a12f4014804b017a028c2c380628053001c00140258082006c0398007004600a4012805a8053001c020801b00e603fc1848b070d7224b435d866f016600140b88137044a04ec03b805b053a011400b805f0956039c096805300c200a4127857b00e90186020801b00e6024c003829d04ea018202fc041003601cc003805b053a024c31c405b96ca02d202ac247170e01e2023c07f008d00d6020803500a3006c0394035807e00d2007c00500820c8c007894716f100d60008034804b024c01240358082006c0318007006a01cc001804b00aa312c0284055853a05ea028c0070416073c02080051176212400c836d11ea05d40d34049819603743a2403580c6001c02080050b0e01cc0ee80030096043c0e780ad003204140a5854f0b8e098c08887490ea200d412e86c912ca1c8c0ab8182808f01bc072805f0172030a018c0cb01ba1d02010c001010e20f40008021010e00640318041000e1e1c00285870c26006c28f854f0b8e015c04b872b12ca2cf446f40218032018c0008021161223a2010c041003601cc003864d05220094103816300421ef4048804301f6125c020801b0061010e066805a8043010400d8073000e1934148802502c6171c002802101f601ac1be8031035e10fc2ec4031800e1934012808500d60a440b181dd181a0df42b4870b005601ec0784021800e1934012829106b20a74002854f0a3e01040ee806501b2073c1098ad10eb21c3c15180df0c71001e020801b00e6018c00280470042184c003809d0032147c2a780691272259401b8abf15962b9c1ac818102b608f413882fd039e08ec088826b03820a1c0f94007800a00840318041008e006c01880490ea21c8c003858b00862edc00c4043800200f604f87b6806300c4248883d0032018c010803109221e1c44580470082006c039804304d607dc0644031800e22bc41b800500c6162c02080210c2607c400388830efe010c00c4021808e010400d8073000e018c0028021013a000400c80230a3e153c01e803105ba16fc145808f01c2031c16188f510920bf43a281cf0c7a0f5c07782ad06da1c7c57086cf03da304405d403d808e00840008023007a125401080010046001c02888b08043010400d8073000e011c0108031091622f419f815112d20154647403191760cfc0a88969062e1bfa010c047000e00f40188021106d00c6031843f00320014031858b00620102010c0470082006c03980071176220c04d88af0032020c0e7802104e1011e020800500c6012c0388046810f124c28140478096010400d807300c600140438001008e02740118095034602dc19680b1039e08dc00c4095800a071c003804100c6162c45d801918360a0447a40478082011c031804b000a02940038836808f000400380950082021c2318063009600140a980a5008d021e0258087000e20dc00c8005038e0104031858b18361c3449c863d107d021e002804b038e001c031858b010e029c06788e901821c3449c8019008200141368062819f001403182a5016e0c7c14782e30002) (ReplayFast.packedGroup 2 0x2080510002000c002803d0916125c3df4005807e00043b283b1000e0014022804d152211c2001c2010005001e1e28002800b1574001c00300020032001c01100420044014804b0032002c01d806d146600140018848800b010402880070c9a0a7408b800880070014001801100820c8c0b980370229))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460968 : (runProg 6 (evenMask 217) (s2460968,get4 s2460968 0) p2460968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  intro h44 h58 h60 h64 h84 h92 h122 h123 h124
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460968 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4008,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z1015 84),(R u101 Z1899 101),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z344 7),(R Z4078 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1191,Z2188,Z3427⟩,⟨⟨(R Z594 u108 108),(R Z4152 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,Z1502,Z2437,Z3746⟩,⟨Z775,Z1607,Z2757,Z3916⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4026 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1054,(R u101 Z1940 101),Z3158⟩,⟨⟨(R u65 Z415 65),Z4096,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1227 84),(R u37 Z2287 37),Z3501⟩,⟨(R Z647 u69 69),Z1518,(R u57 Z2497 57),Z3801⟩,⟨Z803,(R Z1655 u92 92),Z2784,Z3936⟩⟩,⟨⟨⟨Z141,(R Z4043 u91 91),Z141,Z141⟩,Z1102,Z2030,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z462,Z4115,Z462,Z462⟩,(R Z1314 u58 58),Z2351,Z3574⟩,⟨Z700,Z1540,(R Z2593 u122 122),Z3854⟩,⟨Z871,Z1749,Z2806,Z3953⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4060 u115 115),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1139 7),Z2086,Z3322⟩,⟨⟨Z486,Z4133,Z486,Z486⟩,Z1395,Z2375,Z3644⟩,⟨(R u71 Z736 71),Z1558,(R u84 Z2689 84),Z3886⟩,⟨(R u84 Z903 84),Z1856,(R Z2881 u64 64),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z367 71),Z4084,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1202,(R u44 Z2227 44),Z3441⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4157 u127 127),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1506,(R Z2459 u64 64),Z3762⟩,⟨Z787,Z1623,Z2765,Z3922⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4030,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1067,(R u37 (R u7 Z1971 7) 37),(R Z3182 u64 64)⟩,⟨⟨Z443,(R Z4102 u127 127),Z443,Z443⟩,(R u57 Z1244 57),(R (R Z2325 u105 105) u125 125),Z3519⟩,⟨Z673,Z1528,(R Z2562 u58 58),Z3825⟩,⟨Z808,(R u37 (R u1 Z1672 1) 37),Z2791,Z3941⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4048 u91 91),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1113,Z2054,(R u124 Z3301 124)⟩,⟨⟨Z472,Z4119,Z472,Z472⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2361,Z3589⟩,⟨Z705,Z1544,(R Z2618 u59 59),Z3873⟩,⟨Z883,Z1754,Z2813,Z3958⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4065,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),(R u44 Z2128 44),Z3328⟩,⟨⟨Z493,Z4138,Z493,Z493⟩,Z1447,Z2382,Z3665⟩,⟨(R u71 Z745 71),Z1563,(R u124 (R u84 Z2693 84) 124),Z3898⟩,⟨Z908,(R Z1865 u108 108),(R Z2885 u64 64),(R Z3975 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4017 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R u37 Z1913 37),(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z386,(R Z4088 u107 107),Z386,Z386⟩,Z1210,(R u44 Z2234 44),Z3456⟩,⟨⟨Z606,Z4163,Z606,Z606⟩,Z1510,Z2477,Z3778⟩,⟨Z794,(R Z1630 u64 64),Z2769,Z3926⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4035 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1077,(R u101 (R u71 Z1997 71) 101),Z3199⟩,⟨⟨Z452,(R Z4106 u107 107),Z452,Z452⟩,(R u57 Z1254 57),Z2339,Z3545⟩,⟨Z684,Z1532,(R Z2567 u58 58),Z3829⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1698 65) 101),Z2795,Z3945⟩⟩,⟨⟨⟨Z189,Z4052,Z189,Z189⟩,Z1124,Z2059,Z3306⟩,⟨⟨Z478,(R Z4123 u115 115),Z478,Z478⟩,Z1349,Z2367,Z3613⟩,⟨(R u7 Z714 7),Z1549,Z2650,Z3877⟩,⟨(R u84 Z891 84),Z1761,Z2829,(R Z3963 u91 91)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4069,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3339⟩,⟨⟨Z509,(R (R Z4142 u107 107) u115 115),Z509,Z509⟩,Z1487,Z2392,Z3696⟩,⟨Z758,Z1569,(R u37 Z2716 37),(R Z3905 u91 91)⟩,⟨Z935,(R u37 Z1875 37),Z2900,Z3999⟩⟩⟩,⟨⟨⟨⟨Z35,Z4022,Z35,Z35⟩,(R Z1044 u5 5),(R u101 Z1936 101),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z398 1),Z4092,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1221 84),(R (R u44 Z2249 44) u60 60),Z3488⟩,⟨Z631,Z1514,(R Z2484 u108 108),Z3786⟩,⟨Z798,Z1647,Z2773,(R Z3930 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4039 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1087,Z2023,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z457,Z4110,Z457,Z457⟩,(R Z1310 u58 58),Z2346,Z3568⟩,⟨Z693,Z1536,Z2586,Z3835⟩,⟨(R u65 Z849 65),Z1728,Z2799,Z3949⟩⟩,⟨⟨⟨Z264,Z4056,Z264,Z264⟩,Z1128,(R u57 Z2070 57),(R Z3314 u127 127)⟩,⟨⟨Z482,Z4129,Z482,Z482⟩,(R Z1364 u59 59),Z2371,Z3617⟩,⟨(R u7 Z723 7),Z1553,Z2685,Z3882⟩,⟨Z897,Z1787,Z2866,Z3967⟩⟩,⟨⟨⟨Z334,Z4073,Z334,Z334⟩,(R u71 Z1175 71),(R (R Z2169 u108 108) u122 122),Z3385⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,(R (R Z1498 u89 89) u125 125),Z2412,Z3710⟩,⟨Z768,Z1582,(R (R Z2748 u113 113) u125 125),Z3909⟩,⟨(R (R Z969 u91 91) u115 115),(R u101 Z1892 101),Z2907,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4009 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z362 71),Z4079,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1196,(R Z2196 u59 59),Z3433⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4153 u115 115),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1503,(R u44 Z2440 44),Z3752⟩,⟨Z777,Z1611,Z2758,Z3918⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4027,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1056,(R u101 Z1941 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4099,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1232,(R u37 Z2291 37),Z3503⟩,⟨(R Z651 u69 69),Z1519,(R u57 Z2499 57),Z3803⟩,⟨Z804,(R Z1657 u92 92),Z2786,(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4044 u91 91),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1104,Z2031,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z467,(R Z4116 u107 107),Z467,Z467⟩,Z1331,Z2356,Z3575⟩,⟨Z701,Z1541,Z2607,Z3861⟩,⟨Z873,Z1750,Z2807,Z3954⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4061,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1145 7),Z2117,Z3324⟩,⟨⟨Z487,Z4134,Z487,Z487⟩,Z1397,Z2377,Z3645⟩,⟨(R u71 Z739 71),Z1559,(R u124 Z2690 124),Z3895⟩,⟨(R u84 Z904 84),Z1857,Z2882,(R Z3972 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4013,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1909 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z368 71),Z4085,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1203 u20 20),(R u44 Z2228 44),Z3446⟩,⟨⟨Z599,(R Z4158 u115 115),Z599,Z599⟩,Z1507,Z2465,Z3763⟩,⟨Z788,Z1627,Z2766,(R Z3923 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),(R Z3183 u58 58)⟩,⟨⟨Z446,Z4103,Z446,Z446⟩,(R u57 Z1245 57),Z2329,Z3524⟩,⟨Z675,Z1529,(R Z2563 u58 58),Z3826⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),Z2792,Z3942⟩⟩,⟨⟨⟨Z185,(R (R Z4049 u91 91) u127 127),Z185,Z185⟩,Z1117,Z2055,(R u124 Z3302 124)⟩,⟨⟨Z473,Z4120,Z473,Z473⟩,(R (R Z1340 u92 92) u122 122),Z2362,Z3591⟩,⟨(R u7 Z707 7),Z1545,(R Z2619 u59 59),Z3874⟩,⟨Z884,Z1755,Z2815,(R Z3959 u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4066,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1158 71),(R u44 Z2130 44),Z3331⟩,⟨⟨Z496,(R Z4139 u127 127),Z496,Z496⟩,Z1469,Z2383,Z3666⟩,⟨(R u71 Z748 71),Z1565,(R u37 Z2703 37),Z3902⟩,⟨Z915,(R Z1868 u108 108),Z2893,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,(R u101 Z1932 101),(R u57 Z3106 57)⟩,⟨⟨Z387,Z4089,Z387,Z387⟩,(R u84 Z1213 84),(R u44 Z2236 44),Z3458⟩,⟨⟨Z609,(R Z4164 u127 127),Z609,Z609⟩,Z1511,Z2481,Z3780⟩,⟨Z795,(R Z1631 u64 64),Z2770,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4036 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1078,(R u101 (R u71 Z1999 71) 101),Z3200⟩,⟨⟨Z453,Z4107,Z453,Z453⟩,Z1288,Z2341,Z3563⟩,⟨Z685,Z1533,Z2579,Z3830⟩,⟨(R u1 Z828 1),Z1712,Z2796,Z3946⟩⟩,⟨⟨⟨Z247,Z4053,Z247,Z247⟩,Z1125,Z2060,(R u124 Z3307 124)⟩,⟨⟨Z479,Z4124,Z479,Z479⟩,Z1353,Z2368,Z3614⟩,⟨(R u7 Z716 7),Z1550,Z2653,Z3879⟩,⟨(R u84 Z892 84),Z1763,(R (R Z2857 u115 115) u127 127),Z3964⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4070,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1167 71),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3341⟩,⟨⟨Z519,(R Z4143 u107 107),Z519,Z519⟩,(R (R Z1495 u89 89) u125 125),Z2394,Z3699⟩,⟨Z761,Z1571,Z2722,(R Z3906 u91 91)⟩,⟨(R Z938 u20 20),(R u37 (R Z1888 u5 5) 37),Z2904,(R Z4000 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4023,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1046 u5 5),(R u101 Z1937 101),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z402 1),(R Z4093 u115 115),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1222,(R u37 Z2278 37),Z3495⟩,⟨Z635,Z1515,(R Z2486 u108 108),Z3787⟩,⟨Z800,Z1648,Z2780,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4040 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1092,Z2025,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z458,Z4112,Z458,Z458⟩,(R Z1311 u58 58),Z2347,Z3569⟩,⟨Z694,Z1537,(R (R Z2588 u113 113) u122 122),Z3837⟩,⟨(R (R Z859 u89 89) u113 113),Z1729,Z2802,Z3950⟩⟩,⟨⟨⟨Z267,(R Z4057 u107 107),Z267,Z267⟩,Z1129,(R u57 Z2074 57),Z3317⟩,⟨⟨Z483,(R Z4130 u127 127),Z483,Z483⟩,(R Z1365 u59 59),Z2372,Z3619⟩,⟨(R u7 Z725 7),Z1554,(R u84 Z2686 84),Z3883⟩,⟨Z899,(R (R Z1817 u107 107) u115 115),Z2869,Z3968⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4074 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1182,(R u44 Z2174 44),Z3388⟩,⟨⟨(R u44 Z550 44),(R Z4148 u115 115),(R u44 Z550 44),(R u44 Z550 44)⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2434 u107 107) u127 127),Z3715⟩,⟨Z770,(R (R Z1604 u91 91) u127 127),Z2753,Z3910⟩,⟨(R u84 Z999 84),(R u101 Z1895 101),Z2908,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u84 Z1018 84) u92 92),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z365 71),Z4080,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1197,(R u44 Z2224 44),Z3434⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4154,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1504,(R u44 Z2442 44),Z3756⟩,⟨Z780,Z1612,Z2762,Z3920⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1058,Z1958,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4100,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1239 57),(R u101 Z2304 101),Z3505⟩,⟨Z652,Z1520,(R u57 Z2503 57),Z3806⟩,⟨Z805,(R Z1658 u92 92),Z2788,(R Z3938 u127 127)⟩⟩,⟨⟨⟨Z182,(R (R Z4045 u91 91) u115 115),Z182,Z182⟩,Z1106,Z2033,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z469,(R Z4117 u107 107),Z469,Z469⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2358,Z3577⟩,⟨Z702,Z1542,(R Z2615 u59 59),Z3866⟩,⟨Z881,Z1752,Z2808,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4063,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1146 7),(R u44 Z2121 44),Z3325⟩,⟨⟨Z490,(R Z4135 u115 115),Z490,Z490⟩,Z1400,Z2379,Z3651⟩,⟨(R u71 Z740 71),Z1560,(R u124 (R u84 Z2691 84) 124),Z3896⟩,⟨(R u84 Z905 84),Z1860,(R Z2883 u64 64),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z369 71),Z4086,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1205 u20 20),(R u44 Z2230 44),Z3449⟩,⟨⟨Z602,(R Z4160 u115 115),Z602,Z602⟩,Z1508,Z2469,Z3775⟩,⟨Z790,(R Z1628 u64 64),Z2767,(R Z3924 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4033 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1974 7) 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z447,Z4104,Z447,Z447⟩,(R u57 Z1248 57),Z2332,Z3531⟩,⟨Z678,Z1530,(R Z2565 u58 58),Z3827⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),Z2793,(R Z3943 u91 91)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4050,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1120,Z2056,(R u124 Z3303 124)⟩,⟨⟨Z476,Z4121,Z476,Z476⟩,Z1346,Z2365,Z3593⟩,⟨(R u7 Z710 7),Z1546,Z2647,Z3875⟩,⟨(R Z885 u20 20),Z1758,Z2817,Z3961⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4067,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1161 71),(R Z2142 u58 58),Z3333⟩,⟨⟨Z499,(R Z4140 u107 107),Z499,Z499⟩,Z1470,Z2385,Z3670⟩,⟨(R u71 Z749 71),Z1566,(R u37 Z2710 37),Z3903⟩,⟨Z917,(R Z1869 u108 108),Z2897,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4019,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1030,(R u101 Z1933 101),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z389 1),Z4090,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1219 84),(R u44 Z2238 44),Z3467⟩,⟨⟨(R Z621 u5 5),(R Z4167 u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1512,(R Z2482 u108 108),Z3783⟩,⟨Z796,(R Z1632 u64 64),Z2771,Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4037 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1080,(R u101 (R u71 Z2000 71) 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z454,Z4108,Z454,Z454⟩,Z1302,Z2343,Z3564⟩,⟨Z689,Z1534,Z2580,Z3832⟩,⟨(R u65 Z840 65),Z1724,Z2797,Z3947⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,Z1126,Z2061,(R u124 Z3308 124)⟩,⟨⟨Z480,Z4125,Z480,Z480⟩,Z1358,Z2369,Z3615⟩,⟨(R u7 Z719 7),Z1551,Z2659,Z3880⟩,⟨(R u84 Z894 84),Z1765,(R (R Z2858 u115 115) u127 127),Z3965⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4071 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1169 71),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3382⟩,⟨⟨Z520,(R Z4145 u107 107),Z520,Z520⟩,(R (R Z1496 u89 89) u125 125),Z2401,Z3703⟩,⟨Z764,Z1572,(R u101 Z2729 101),Z3907⟩,⟨(R Z940 u20 20),(R u101 Z1889 101),Z2905,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4024,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1050,(R u101 Z1938 101),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z404 1),(R Z4094 u115 115),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u84 Z1225 84),(R u37 Z2281 37),Z3496⟩,⟨Z641,Z1516,(R Z2487 u108 108),Z3789⟩,⟨Z801,(R Z1653 u92 92),Z2781,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4041 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1094,Z2027,(R Z3210 u122 122)⟩,⟨⟨Z459,(R Z4113 u127 127),Z459,Z459⟩,(R Z1312 u58 58),Z2348,Z3570⟩,⟨Z697,Z1538,(R (R Z2589 u113 113) u122 122),Z3839⟩,⟨Z864,Z1732,Z2803,Z3951⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,(R u7 Z1135 7),(R u57 Z2076 57),Z3319⟩,⟨⟨Z484,(R Z4131 u127 127),Z484,Z484⟩,(R Z1366 u59 59),Z2373,Z3620⟩,⟨Z728,Z1556,(R u124 Z2687 124),Z3884⟩,⟨(R u84 Z901 84),Z1818,Z2875,Z3969⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4075,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1184,(R u44 Z2179 44),Z3390⟩,⟨⟨Z567,Z4149,Z567,Z567⟩,Z1500,Z2435,Z3718⟩,⟨Z772,(R (R Z1605 u91 91) u127 127),Z2754,Z3914⟩,⟨(R u84 Z1002 84),(R u101 Z1896 101),Z2910,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1019 84),Z1905,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z366 71),Z4082,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1198,(R u44 Z2225 44),Z3439⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4156,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1505,(R u44 Z2446 44),Z3757⟩,⟨Z785,Z1617,Z2764,Z3921⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4029 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1060,(R u37 (R u7 Z1962 7) 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z440,(R Z4101 u127 127),Z440,Z440⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3506⟩,⟨Z659,Z1527,Z2541,Z3823⟩,⟨Z806,(R u37 (R u1 Z1666 1) 37),Z2790,Z3939⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4046 u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1109,Z2051,(R Z3237 u59 59)⟩,⟨⟨Z470,Z4118,Z470,Z470⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2359,Z3579⟩,⟨Z704,Z1543,(R Z2616 u59 59),Z3868⟩,⟨Z882,Z1753,Z2811,Z3956⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4064 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),Z2126,Z3327⟩,⟨⟨Z491,Z4136,Z491,Z491⟩,Z1406,Z2380,Z3663⟩,⟨(R u71 Z742 71),Z1562,(R u84 Z2692 84),Z3897⟩,⟨(R u84 Z906 84),Z1863,(R Z2884 u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4016 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u37 Z1912 37),(R u124 (R u123 Z3083 123) 124)⟩,⟨⟨(R u71 Z370 71),(R Z4087 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1209 84),(R u44 Z2232 44),Z3452⟩,⟨⟨Z605,(R (R Z4161 u115 115) u127 127),Z605,Z605⟩,Z1509,Z2475,Z3776⟩,⟨Z791,(R Z1629 u64 64),Z2768,Z3925⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4034 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R u101 (R u71 Z1988 71) 101),Z3198⟩,⟨⟨Z450,Z4105,Z450,Z450⟩,(R u57 Z1253 57),Z2335,Z3534⟩,⟨Z680,Z1531,(R Z2566 u58 58),Z3828⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),Z2794,Z3944⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4051,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1123,Z2057,Z3305⟩,⟨⟨Z477,(R Z4122 u115 115),Z477,Z477⟩,Z1347,Z2366,Z3596⟩,⟨(R u7 Z713 7),Z1548,Z2648,Z3876⟩,⟨(R Z887 u20 20),Z1760,Z2824,Z3962⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4068,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),Z2161,Z3337⟩,⟨⟨Z503,(R Z4141 u107 107),Z503,Z503⟩,Z1472,Z2388,Z3691⟩,⟨(R u71 Z751 71),Z1568,(R u37 Z2712 37),Z3904⟩,⟨Z932,(R Z1870 u108 108),Z2899,(R Z3979 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1032,(R u101 Z1934 101),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z392 1),Z4091,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1220 84),(R u44 Z2241 44),Z3469⟩,⟨Z628,Z1513,(R Z2483 u108 108),Z3784⟩,⟨Z797,Z1642,Z2772,(R Z3929 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4038 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1083,Z2011,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z456,(R Z4109 u115 115),Z456,Z456⟩,Z1305,Z2345,Z3566⟩,⟨Z690,Z1535,Z2583,Z3833⟩,⟨(R u65 Z843 65),Z1726,Z2798,Z3948⟩⟩,⟨⟨⟨Z263,Z4055,Z263,Z263⟩,Z1127,(R u57 Z2067 57),(R u124 Z3309 124)⟩,⟨⟨Z481,Z4128,Z481,Z481⟩,(R Z1363 u59 59),Z2370,Z3616⟩,⟨(R u7 Z720 7),Z1552,(R u124 Z2684 124),Z3881⟩,⟨Z895,Z1773,Z2859,Z3966⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4072,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),(R (R Z2168 u105 105) u122 122),Z3384⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4146 u107 107) u127 127),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,(R Z1497 u125 125),Z2404,Z3706⟩,⟨Z765,Z1581,(R u101 Z2736 101),Z3908⟩,⟨(R u84 Z944 84),(R u101 Z1891 101),Z2906,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1051,(R u101 Z1939 101),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z405 1),Z4095,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u84 Z1226 84),(R u37 Z2285 37),Z3500⟩,⟨Z644,Z1517,(R u57 Z2490 57),Z3792⟩,⟨Z802,(R Z1654 u92 92),Z2783,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4042 u91 91) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1098,Z2028,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,(R Z1313 u58 58),Z2349,Z3572⟩,⟨Z699,Z1539,(R (R Z2591 u113 113) u122 122),Z3841⟩,⟨Z869,Z1734,Z2804,(R Z3952 u107 107)⟩⟩,⟨⟨⟨Z290,Z4059,Z290,Z290⟩,(R u7 Z1137 7),(R u57 Z2080 57),Z3321⟩,⟨⟨Z485,(R Z4132 u107 107),Z485,Z485⟩,(R Z1367 u59 59),Z2374,Z3635⟩,⟨(R u71 Z733 71),Z1557,(R u124 (R u84 Z2688 84) 124),Z3885⟩,⟨(R u84 Z902 84),Z1819,(R Z2880 u64 64),Z3970⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4077,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1186,Z2183,Z3412⟩,⟨⟨Z583,Z4151,Z583,Z583⟩,Z1501,(R u44 Z2436 44),Z3727⟩,⟨Z774,Z1606,Z2755,Z3915⟩,⟨(R u84 Z1006 84),(R u101 Z1898 101),Z2911,Z4007⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460968 ok2460968)
