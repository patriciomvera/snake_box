import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2446668 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 139652204838996) (lf 15100813469) (lf 15100813469)) (lf 102816351084699) (lf 53332555817045)) (node (node (lf 148437157003280) (lf 3375405) (lf 148437157003280) (lf 148437157003280)) (lf 56628540203047) (lf 855787295642878112) (lf 1013430876934635680)) (node (node (lf 99516071190661) (lf 3228003) (lf 99516071190661) (lf 99516071190661)) (lf 59927477755949) (lf 876635) (lf 57731273269289)) (node (node (lf 10404369013426501148690) (lf 126454307012636) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550824099) (lf 990910679573102740) (lf 1007667))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 2064508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570745373) (lf 121510733455517)) (node (node (lf 10805715081) (lf 3424567) (lf 10805715081) (lf 10805715081)) (lf 22542605918217) (lf 117111747322053) (lf 57731139264549)) (node (node (lf 47832447000599) (lf 3309935) (lf 47832447000599) (lf 47832447000599)) (lf 8707709976289488437388) (lf 13758931085) (lf 7449960547)) (node (node (lf 88521223397525) (lf 109962706092076) (lf 88521223397525) (lf 88521223397525)) (lf 103915996881045) (lf 9076770979996205891734) (lf 974903))) (node (node (node (lf 40133852274697) (lf 3227927) (lf 40133852274697) (lf 40133852274697)) (lf 55528357404677) (lf 139100905971885) (lf 1826911)) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (lf 128104447402121) (lf 179227241136199) (lf 1044961022799544484)) (node (node (lf 963870386017198226) (lf 3219847) (lf 963870386017198226) (lf 963870386017198226)) (lf 16040452267) (lf 5704933395) (lf 68726792429613)) (node (node (lf 2080595991) (lf 138550545711156) (lf 2080595991) (lf 2080595991)) (lf 93696104730988573316399126) (lf 48933972287513) (lf 8523833451))) (node (node (node (lf 900812294115631236) (lf 3178785) (lf 900812294115631236) (lf 900812294115631236)) (lf 125906229502117) (lf 17114325167) (lf 1843297)) (node (node (lf 46730922074117) (lf 3359063) (lf 46730922074117) (lf 46730922074117)) (lf 10994736874783114616866) (lf 110514274869385) (lf 128108608413863)) (node (node (lf 101715631349909) (lf 100065759117336) (lf 101715631349909) (lf 101715631349909)) (lf 1466419) (lf 12544200349672429731908) (lf 1957999)) (node (node (lf 18144022470681) (lf 138550948364346) (lf 18144022470681) (lf 18144022470681)) (lf 101717107875993) (lf 123709622395033) (lf 139104060407996)))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 1753174) (lf 15100813457) (lf 15100813457)) (lf 846779546229620890) (lf 68725987057749)) (node (node (lf 11678236816) (lf 3359023) (lf 11678236816) (lf 11678236816)) (lf 100616656707747) (lf 104465954111648) (lf 6778806307)) (node (node (lf 117108525670533) (lf 3457381) (lf 117108525670533) (lf 117108525670533)) (lf 90673421184014633310388236) (lf 1925339) (lf 7047028777)) (node (node (lf 120409073885339) (lf 98967321215016) (lf 120409073885339) (lf 120409073885339)) (lf 33538661720085) (lf 52232775721031) (lf 13651140118577370775602))) (node (node (node (lf 11074117765) (lf 3227913) (lf 11074117765) (lf 11074117765)) (lf 55528088969251) (lf 16980091067) (lf 123709890928797)) (node (node (lf 14027071633) (lf 3359035) (lf 14027071633) (lf 14027071633)) (lf 57727112224777) (lf 117111478853765) (lf 13134568226422340206660)) (node (node (lf 10256777031044749778962) (lf 3424627) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 7449485359) (lf 8707854109071898083468) (lf 8255266859)) (node (node (lf 121506840682645) (lf 126455380754476) (lf 121506840682645) (lf 121506840682645)) (lf 828761849185206420) (lf 53332287348821) (lf 7986798647))) (node (node (node (lf 9740205143287027277828) (lf 3375385) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 99517145063587) (lf 1564735) (lf 12913288357382577635358)) (node (node (lf 7748434236364146507923) (lf 3162443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 128104984289417) (lf 15436792007) (lf 57731273482311)) (node (node (lf 48929945346057) (lf 3441021) (lf 48929945346057) (lf 48929945346057)) (lf 8781505959783715651750) (lf 14295916691) (lf 13429788191944845393964)) (node (node (lf 10805829787) (lf 116560447045686) (lf 10805829787) (lf 10805829787)) (lf 135802505322663) (lf 6510288921) (lf 8255135803))) (node (node (node (lf 42334217674757) (lf 3211559) (lf 42334217674757) (lf 42334217674757)) (lf 8412526040113757855906) (lf 140200551866543) (lf 106389051217826615441096736)) (node (node (lf 46732801187861) (lf 3490135) (lf 46732801187861) (lf 46732801187861)) (lf 129204227498147) (lf 114912455598217) (lf 9076870068535266394310)) (node (node (lf 6789122479188201341064) (lf 117657945423896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187603) (lf 12544200349672429617172) (lf 140203773485287)) (node (node (lf 10625756950164884652048) (lf 123158724870216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12416524441) (lf 6241869851) (lf 69826438225983)))) (node (node (node (node (lf 872488965) (lf 3326211) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 126458870415456) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 68725718556749)) (node (node (lf 3288473609) (lf 3375413) (lf 3288473609) (lf 3288473609)) (lf 127005875314855) (lf 46734143692805) (lf 15504023779)) (node (node (lf 7822122132367603810436) (lf 3408231) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915460059277) (lf 7315497029) (lf 128108474212521)) (node (node (lf 981886983952621714) (lf 116559507521576) (lf 981886983952621714) (lf 981886983952621714)) (lf 1387137825643986964) (lf 103367511432038939215151174) (lf 1859795))) (node (node (node (lf 13221798021) (lf 3260687) (lf 13221798021) (lf 13221798021)) (lf 29140078370853) (lf 103916399599773) (lf 139103053717709)) (node (node (lf 1543675923) (lf 3211583) (lf 1543675923) (lf 1543675923)) (lf 10920940892388331929608) (lf 125908377182341) (lf 13134568226422339960868)) (node (node (lf 100615985504407) (lf 3375481) (lf 100615985504407) (lf 100615985504407)) (lf 7449600047) (lf 123709085556881) (lf 16040943843)) (node (node (lf 6936696433977169445004) (lf 102266661453876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 30239992635415) (lf 6510288983) (lf 17114783927))) (node (node (node (lf 110511187370117) (lf 3195163) (lf 110511187370117) (lf 110511187370117)) (lf 125906229436579) (lf 11732696719070832476190) (lf 123710025162911)) (node (node (lf 46730922074131) (lf 3342667) (lf 46730922074131) (lf 46730922074131)) (lf 8560118005452542083208) (lf 57729259986953) (lf 61029808365607)) (node (node (lf 10330573015638421438472) (lf 3441023) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1369121227842879504) (lf 981902380739747986) (lf 139104127590605)) (node (node (lf 10671579287) (lf 1490998) (lf 10671579287) (lf 10671579287)) (lf 9076626847213796245654) (lf 119311441764553) (lf 68727732019293))) (node (node (node (lf 95118293049477) (lf 3408169) (lf 95118293049477) (lf 95118293049477)) (lf 1368103) (lf 9371806279240076607646) (lf 123710025179297)) (node (node (lf 99516071190675) (lf 3162463) (lf 99516071190675) (lf 99516071190675)) (lf 837765199746654370) (lf 8560262142083443769540) (lf 9076870068535266164902)) (node (node (lf 7969822190145161576584) (lf 138548666662936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840803) (lf 121510599237829) (lf 131407344877742)) (node (node (lf 123705863954589) (lf 138551887888456) (lf 123705863954589) (lf 123705863954589)) (lf 34638576050203) (lf 14967087323) (lf 140204243271902)))) (node (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 1867876) (lf 12013838499) (lf 12013838499)) (lf 68723570860061) (lf 123709890978005)) (node (node (lf 5436219409) (lf 3506485) (lf 5436219409) (lf 5436219409)) (lf 1035923583082487970) (lf 55531042021381) (lf 15504007331)) (node (node (lf 17044108140563) (lf 3178861) (lf 17044108140563) (lf 17044108140563)) (lf 130304812884109) (lf 15906513101) (lf 128108407095464)) (node (node (lf 85835946946058649289785356) (lf 1376296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 101716973740181) (lf 122610110881943) (lf 2023543))) (node (node (node (lf 40133315338245) (lf 3490067) (lf 40133315338245) (lf 40133315338245)) (lf 55528894308389) (lf 12684992669) (lf 8265136760400524181660)) (node (node (lf 10134659219) (lf 3178821) (lf 10134659219) (lf 10134659219)) (lf 92919941079177) (lf 1630279) (lf 128108474179749)) (node (node (lf 118209782145171) (lf 3473785) (lf 118209782145171) (lf 118209782145171)) (lf 12819243183) (lf 123159329734800) (lf 68726792478821)) (node (node (lf 8117414157133615890572) (lf 123157382692916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11437512784544503578662) (lf 53332287332425) (lf 974953))) (node (node (node (lf 110512261177481) (lf 3440925) (lf 110512261177481) (lf 110512261177481)) (lf 99517145063557) (lf 17114325179) (lf 140202699579551)) (node (node (lf 15944596496389) (lf 3424597) (lf 15944596496389) (lf 15944596496389)) (lf 32438747504683) (lf 99135754527523827993837576) (lf 108203214755541699262988326)) (node (node (lf 88520954929289) (lf 85772107743256) (lf 88520954929289) (lf 88520954929289)) (lf 11879686313) (lf 46734814781461) (lf 1135037413930598572)) (node (node (lf 14966579351) (lf 117660227125306) (lf 14966579351) (lf 14966579351)) (lf 101717107974313) (lf 119311441666201) (lf 14020088513050138345532))) (node (node (node (lf 918828891648401540) (lf 3195179) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628003282983) (lf 12819308721) (lf 8302034753247350751392)) (node (node (lf 117110136283283) (lf 3293535) (lf 117110136283283) (lf 117110136283283)) (lf 1417261) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 32437539397651) (lf 102265050841116) (lf 32437539397651) (lf 32437539397651)) (lf 12148170899) (lf 990910679573217476) (lf 974931)) (node (node (lf 88521223381137) (lf 125358553464916) (lf 88521223381137) (lf 88521223381137)) (lf 94905178115550791936065562) (lf 14967070875) (lf 1040509))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 123159664394326) (lf 10805780625) (lf 10805780625)) (lf 855787295844221098) (lf 68725718605909)) (node (node (lf 1302673) (lf 3391789) (lf 1302673) (lf 1302673)) (lf 10846928735012546469922) (lf 104466222612656) (lf 1859683)) (node (node (lf 117108257235077) (lf 3375461) (lf 117108257235077) (lf 117108257235077)) (lf 59926403915789) (lf 181426532859980) (lf 7047258185)) (node (node (lf 102815008792731) (lf 1277980) (lf 102815008792731) (lf 102815008792731)) (lf 12550824083) (lf 1761367) (lf 811091))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 2080894) (lf 1351717) (lf 1351717)) (lf 12685107381) (lf 139103053766813)) (node (node (lf 11879456905) (lf 3473719) (lf 11879456905) (lf 11879456905)) (lf 57727112241189) (lf 125907840344261) (lf 59930162520133)) (node (node (lf 47832446984211) (lf 3482023) (lf 47832446984211) (lf 47832446984211)) (lf 1433647) (lf 15906611405) (lf 8255299691)) (node (node (lf 103914386186389) (lf 116559775957036) (lf 103914386186389) (lf 103914386186389)) (lf 6936804533563976614036) (lf 9076798002144061472918) (lf 8523800679))) (node (node (node (lf 40134926016521) (lf 3277079) (lf 40134926016521) (lf 40134926016521)) (lf 55528894275589) (lf 139100905971869) (lf 53332690034775)) (node (node (lf 12013723795) (lf 3260743) (lf 12013723795) (lf 12013723795)) (lf 101716705222821) (lf 127008023060679) (lf 1062975421309026468)) (node (node (lf 963870386419859607) (lf 3375485) (lf 963870386419859607) (lf 963870386419859607)) (lf 12819226791) (lf 12470404365078758055954) (lf 59930162339885)) (node (node (lf 4228112407) (lf 139650057355316) (lf 4228112407) (lf 4228112407)) (lf 105015642841255) (lf 5973385241) (lf 8523833435))) (node (node (node (lf 1155085) (lf 3326241) (lf 1155085) (lf 1155085)) (lf 125905692565637) (lf 17114325151) (lf 53332690051105)) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (lf 10994736881380318601250) (lf 128107668906183) (lf 131407143526567)) (node (node (lf 119307817394325) (lf 102264782405656) (lf 119307817394325) (lf 119307817394325)) (lf 3691421747) (lf 12544200349672429731860) (lf 69826438291503)) (node (node (lf 18143888220177) (lf 139650460008506) (lf 18143888220177) (lf 18143888220177)) (lf 12416622761) (lf 1008925627905638600) (lf 139104060407996)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 138552827412566) (lf 1335331) (lf 1335331)) (lf 855786745484361882) (lf 53332555767837)) (node (node (lf 1187857) (lf 3211569) (lf 1187857) (lf 1187857)) (lf 127004935774371) (lf 103366442483872) (lf 7181492323)) (node (node (lf 117110136348821) (lf 3506533) (lf 117110136348821) (lf 117110136348821)) (lf 90673421238059478307602444) (lf 15705260236) (lf 128108608659657)) (node (node (lf 837756402579759250) (lf 100066832859176) (lf 837756402579759250) (lf 837756402579759250)) (lf 11363464594523139899412) (lf 52232775720983) (lf 2023651))) (node (node (node (lf 13221601413) (lf 3162383) (lf 13221601413) (lf 13221601413)) (lf 29140078338083) (lf 103916399665325) (lf 139103322218701)) (node (node (lf 14027202705) (lf 3391803) (lf 14027202705) (lf 14027202705)) (lf 57727649128457) (lf 125907571875973) (lf 13134568226422340206628)) (node (node (lf 87421443301523) (lf 3506547) (lf 87421443301523) (lf 87421443301523)) (lf 3154468903) (lf 1712209) (lf 16040960235)) (node (node (lf 121508719763613) (lf 1409068) (lf 121508719763613) (lf 121508719763613)) (lf 846776247694688404) (lf 48934106603593) (lf 7986667575))) (node (node (node (lf 9740205152083120300036) (lf 3408153) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125905424130211) (lf 34638576148527) (lf 123710025195735)) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (lf 6789194545579406164104) (lf 1646665) (lf 57731273482279)) (node (node (lf 10330573015638421454868) (lf 3473789) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1450033) (lf 14698602707) (lf 139104127639781)) (node (node (lf 10805829783) (lf 117659958689846) (lf 10805829783) (lf 10805829783)) (lf 7010591510958326464662) (lf 5973286937) (lf 2072701))) (node (node (node (lf 42334217805837) (lf 3260711) (lf 42334217805837) (lf 42334217805837)) (lf 8412490009117514285188) (lf 140200551866527) (lf 123710025212121)) (node (node (lf 46732801122309) (lf 3539287) (lf 46732801122309) (lf 46732801122309)) (lf 129205167038635) (lf 128106595131529) (lf 9076870068535266394278)) (node (node (lf 7969714099905612644488) (lf 123155503644696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959873587) (lf 121510599237843) (lf 140203773485231)) (node (node (lf 10625756950164884619280) (lf 125357748158536) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 833265998702641304) (lf 6376087579) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 87650737709102135901454371) (lf 1835104) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860085) (lf 51132995575837)) (node (node (lf 5435957257) (lf 3391797) (lf 5435957257) (lf 5435957257)) (lf 127005875298467) (lf 55531042086981) (lf 15772459235)) (node (node (lf 7822230218758660702340) (lf 3424615) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 130304007577765) (lf 7315628109) (lf 128108541542600)) (node (node (lf 1286173) (lf 117659019165736) (lf 1286173) (lf 1286173)) (lf 11363464594523139899412) (lf 103367511432038939215151126) (lf 1859763))) (node (node (node (lf 1122313) (lf 3293455) (lf 1122313) (lf 1122313)) (lf 24741763391493) (lf 12685058221) (lf 121510330736797)) (node (node (lf 1812111379) (lf 3277119) (lf 1812111379) (lf 1812111379)) (lf 10920940892388331913224) (lf 954875284611965060) (lf 130307497681061)) (node (node (lf 118208171548823) (lf 3408249) (lf 118208171548823) (lf 118208171548823)) (lf 91277957943850287122169894) (lf 123709085524113) (lf 16040943787)) (node (node (lf 8117288054694580748428) (lf 109963242962996) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 34638307581975) (lf 5973401673) (lf 16577781975))) (node (node (node (lf 110512261111941) (lf 3244315) (lf 110512261111941) (lf 110512261111941)) (lf 99517413531813) (lf 12819325111) (lf 140202833862815)) (node (node (lf 29139004465171) (lf 3195219) (lf 29139004465171) (lf 29139004465171)) (lf 8560118009301034123400) (lf 48933166948361) (lf 56631493189671)) (node (node (lf 88520954929301) (lf 3178881) (lf 88520954929301) (lf 88520954929301)) (lf 97318524526761) (lf 1744981) (lf 139104127590573)) (node (node (lf 12819095707) (lf 138550679928886) (lf 12819095707) (lf 12819095707)) (lf 9076653869361651826838) (lf 119311441764505) (lf 68727732019261))) (node (node (node (lf 112711552966797) (lf 3457321) (lf 112711552966797) (lf 112711552966797)) (lf 30239321546787) (lf 12819341497) (lf 123709890961617)) (node (node (lf 117108257235091) (lf 3211615) (lf 117108257235091) (lf 117108257235091)) (lf 1053937981860438178) (lf 7969930299079227113608) (lf 9076870067985174806694)) (node (node (lf 7969822190145161560200) (lf 139648178307096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12282405043) (lf 121510599237781) (lf 139654017663150)) (node (node (lf 10805829785) (lf 139651399532616) (lf 10805829785) (lf 10805829785)) (lf 67623924883483) (lf 14832853203) (lf 140204243271870)))) (node (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 139653278580836) (lf 11476983971) (lf 11476983971)) (lf 33538661785629) (lf 139103322218715)) (node (node (lf 9731940489) (lf 3522869) (lf 9731940489) (lf 9731940489)) (lf 1035927981531660455) (lf 11953868503918762827780) (lf 15772442787)) (node (node (lf 30238247673875) (lf 3195245) (lf 30238247673875) (lf 30238247673875)) (lf 6936768500368374268044) (lf 14027432077) (lf 1925227)) (node (node (lf 85837127663781805736280084) (lf 138549740404776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103915996995749) (lf 9076798002144061571270) (lf 1040503))) (node (node (node (lf 22541666164741) (lf 3178773) (lf 22541666164741) (lf 22541666164741)) (lf 55528088969221) (lf 16980091053) (lf 9298167940976811344028)) (node (node (lf 10403094675) (lf 3227973) (lf 10403094675) (lf 10403094675)) (lf 128104447402149) (lf 56630687899719) (lf 1062977070778040516)) (node (node (lf 118209782210711) (lf 3506553) (lf 118209782210711) (lf 118209782210711)) (lf 16040468655) (lf 1728595) (lf 59930565189677)) (node (node (lf 2214846487) (lf 125356405981236) (lf 2214846487) (lf 2214846487)) (lf 11437512784544503578646) (lf 6510288981) (lf 860249))) (node (node (node (lf 110512261243017) (lf 3473693) (lf 110512261243017) (lf 110512261243017)) (lf 125906229469349) (lf 12819292335) (lf 1008928926708973726)) (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (lf 32438613270563) (lf 99135754527527676485877768) (lf 108203214782563847118569510)) (node (node (lf 119307817394327) (lf 92369177608216) (lf 119307817394327) (lf 119307817394327)) (lf 11879686289) (lf 51133264076869) (lf 1067481769849749676)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 101717107974297) (lf 123709622493385) (lf 16980476124))) (node (node (node (lf 918828892453707908) (lf 3244331) (lf 918828892453707908) (lf 918828892453707908)) (lf 56628540153895) (lf 12819308705) (lf 1013431976714764448)) (node (node (lf 86321931657349) (lf 3318163) (lf 86321931657349) (lf 86321931657349)) (lf 59926672416811) (lf 8560262142083443753096) (lf 57731273498665)) (node (node (lf 50031738724379) (lf 109961632350236) (lf 50031738724379) (lf 50031738724379)) (lf 12550856883) (lf 990910679573217428) (lf 974899)) (node (node (lf 10805813401) (lf 126458065109076) (lf 10805813401) (lf 10805813401)) (lf 105016045559979) (lf 14698569883) (lf 1040481))))) (node (node (node (node (node (lf 141839281831940) (lf 3195139) (lf 141839281831940) (lf 141839281831940)) (node (lf 123705863905425) (lf 125358687682646) (lf 123705863905425) (lf 123705863905425)) (lf 855787295844221082) (lf 51133398294557)) (node (node (lf 1433745) (lf 3440941) (lf 1433745) (lf 1433745)) (lf 10847144907794660253730) (lf 104466222612640) (lf 6913040483)) (node (node (lf 117110136316053) (lf 3391845) (lf 117110136316053) (lf 117110136316053)) (lf 90671650296583557193433100) (lf 1794253) (lf 7047258153)) (node (node (lf 102814874558611) (lf 138548935098396) (lf 102814874558611) (lf 102814874558611)) (lf 6863008549520194945170) (lf 48934106587207) (lf 811059))) (node (node (node (lf 13221568645) (lf 3178761) (lf 13221568645) (lf 13221568645)) (node (lf 24741763391523) (lf 139654889193596) (lf 24741763391523) (lf 24741763391523)) (lf 12685107373) (lf 123709890928845)) (node (node (lf 14026940553) (lf 3506487) (lf 14026940553) (lf 14026940553)) (lf 57727649128487) (lf 112713432342661) (lf 59930430971973)) (node (node (lf 47832447049751) (lf 3359091) (lf 47832447049751) (lf 47832447049751)) (lf 3288719399) (lf 14832738445) (lf 7449960491)) (node (node (lf 121506572230805) (lf 123156845821996) (lf 121506572230805) (lf 121506572230805)) (lf 846777897163571364) (lf 9076798001593970114710) (lf 8523800631))) (node (node (node (lf 40134926082057) (lf 3293463) (lf 40134926082057) (lf 40134926082057)) (lf 88255274414894044026257412) (lf 139100905906333) (lf 12913153249393756520478)) (node (node (lf 12013756563) (lf 3342663) (lf 12013756563) (lf 12013756563)) (lf 97318121808009) (lf 14362935495) (lf 1062977070777794724)) (node (node (lf 963870386419851410) (lf 3391869) (lf 963870386419851410) (lf 963870386419851410)) (lf 16040452263) (lf 14430150867) (lf 68726792233005)) (node (node (lf 6375596055) (lf 102266795671606) (lf 6375596055) (lf 6375596055)) (lf 105015642841239) (lf 6510288969) (lf 8523833403))) (node (node (node (lf 24740957921293) (lf 3359011) (lf 24740957921293) (lf 24740957921293)) (lf 125906229436549) (lf 105015911309487) (lf 6510321753)) (node (node (lf 29139004465157) (lf 3424599) (lf 29139004465157) (lf 29139004465157)) (lf 102816082665643) (lf 119310502125705) (lf 127008828350631)) (node (node (lf 119309428007061) (lf 109961363914776) (lf 119309428007061) (lf 119309428007061)) (lf 3959857203) (lf 12544182333624451366932) (lf 1648378493627318318)) (node (node (lf 53328528777241) (lf 116561655005256) (lf 53328528777241) (lf 53328528777241)) (lf 12416622745) (lf 1794139) (lf 2089087)))) (node (node (node (node (lf 10872832132) (lf 3285391) (lf 10872832132) (lf 10872832132)) (node (lf 2617548835) (lf 139652339056726) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 53332555702301)) (node (node (lf 1140957193) (lf 3244337) (lf 1140957193) (lf 1140957193)) (lf 100617059377319) (lf 1613893) (lf 6913024035)) (node (node (lf 117110136283269) (lf 3539301) (lf 117110136283269) (lf 117110136283269)) (lf 97318390292621) (lf 1679437) (lf 128108608659625)) (node (node (lf 981871590655615122) (lf 102265856147496) (lf 981871590655615122) (lf 981871590655615122)) (lf 1387141674136125476) (lf 48934106488855) (lf 2023635))) (node (node (node (lf 11074183301) (lf 3211535) (lf 11074183301) (lf 11074183301)) (lf 55528357404707) (lf 103916399665309) (lf 123709890863261)) (node (node (lf 7674638256168252833928) (lf 3440955) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10920940892388331929636) (lf 125908377247941) (lf 13134550210374361710628)) (node (node (lf 100615582834835) (lf 3539315) (lf 100615582834835) (lf 100615582834835)) (lf 4228243495) (lf 53331750363153) (lf 15906726115)) (node (node (lf 121508719730837) (lf 138550008840236) (lf 121508719730837) (lf 121508719730837)) (lf 846777897163456660) (lf 5973401685) (lf 17114783975))) (node (node (node (lf 92918464454789) (lf 3490073) (lf 92918464454789) (lf 92918464454789)) (lf 99517413499043) (lf 34638576148511) (lf 140202833862875)) (node (node (lf 15944596496403) (lf 3244363) (lf 15944596496403) (lf 15944596496403)) (lf 8560118009301034123428) (lf 48933166964805) (lf 61029942616103)) (node (node (lf 10330573011789929414664) (lf 3359103) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 26941189365801) (lf 14430134419) (lf 130307900350637)) (node (node (lf 12819112095) (lf 123157516910646) (lf 12819112095) (lf 12819112095)) (lf 9076653869361651925158) (lf 103971162662587912732344344) (lf 8389615709))) (node (node (node (lf 95118293082253) (lf 3309863) (lf 95118293082253) (lf 95118293082253)) (lf 8412526040113556504708) (lf 140200551833775) (lf 123710025212113)) (node (node (lf 83418980732527781374738436) (lf 3178841) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 102816082649251) (lf 128107668971721) (lf 8781695141208057757862)) (node (node (lf 7969822190145161576596) (lf 125354526933016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3691405347) (lf 119311307530437) (lf 140203773452463)) (node (node (lf 88521357631641) (lf 126457259802696) (lf 88521357631641) (lf 88521357631641)) (lf 1531963) (lf 6107586587) (lf 140204310257855)))) (node (node (node (node (lf 2483101701) (lf 3391749) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 138553498501216) (lf 11208532131) (lf 11208532131)) (lf 33539064438813) (lf 68725718556701)) (node (node (lf 3288604689) (lf 3424565) (lf 3288604689) (lf 3288604689)) (lf 127005875364007) (lf 46734412128261) (lf 15369789603)) (node (node (lf 7822230220957683957892) (lf 3457383) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 130304812916909) (lf 14027432133) (lf 128108541542568)) (node (node (lf 51129505521691) (lf 123156577386536) (lf 51129505521691) (lf 51129505521691)) (lf 1387141674136010772) (lf 103367511405016791359471638) (lf 1728691))) (node (node (node (lf 13745036271621) (lf 3326223) (lf 13745036271621) (lf 13745036271621)) (lf 55528357437477) (lf 12685058205) (lf 139103053717661)) (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (lf 97318121824421) (lf 1026932878649892996) (lf 130307766132933)) (node (node (lf 118209782161559) (lf 3424633) (lf 118209782161559) (lf 118209782161559)) (lf 11879702699) (lf 123159329734856) (lf 1071986469458690218)) (node (node (lf 8117414157133615939732) (lf 116560312827956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 65424633159703) (lf 48934106505241) (lf 16577781943))) (node (node (node (lf 92919001391241) (lf 3277083) (lf 92919001391241) (lf 92919001391241)) (lf 95119098552453) (lf 12819325103) (lf 140202699612375)) (node (node (lf 46731190509587) (lf 3375445) (lf 46731190509587) (lf 46731190509587)) (lf 8560118009301034107016) (lf 57729259970569) (lf 108203214782563847118798918)) (node (node (lf 84122774184073) (lf 3277185) (lf 84122774184073) (lf 84122774184073)) (lf 11879702701) (lf 48933972369477) (lf 130307497500845)) (node (node (lf 14966579355) (lf 109963645616186) (lf 14966579355) (lf 14966579355)) (lf 9076653868811560468630) (lf 123709622509769) (lf 8389501021))) (node (node (node (lf 774704907479523460) (lf 3522857) (lf 774704907479523460) (lf 774704907479523460)) (lf 56627600613411) (lf 12819341489) (lf 123709890896033)) (node (node (lf 99516339626131) (lf 3244383) (lf 99516339626131) (lf 99516339626131)) (lf 1053944579064430763) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (lf 12550840499) (lf 119311307415701) (lf 139654017630382)) (node (node (lf 123705863954585) (lf 117661971955796) (lf 123705863954585) (lf 123705863954585)) (lf 94905178124558541550665770) (lf 14832853147) (lf 140204243140798)))) (node (node (node (node (lf 4630814725) (lf 3490053) (lf 4630814725) (lf 4630814725)) (node (lf 12013854883) (lf 1884262) (lf 12013854883) (lf 12013854883)) (lf 68723570810925) (lf 123709890977949)) (node (node (lf 11879456909) (lf 3359031) (lf 11879456909) (lf 11879456909)) (lf 1035927981531652258) (lf 11953940561512800755716) (lf 1876069)) (node (node (lf 30238650343447) (lf 3211631) (lf 30238650343447) (lf 30238650343447)) (lf 8707709976289488486564) (lf 14832738501) (lf 7449976939)) (node (node (lf 85837127663780156267462668) (lf 98967589650476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 103915996995733) (lf 8191327264458147414166) (lf 974951))) (node (node (node (lf 40134925950981) (lf 3162391) (lf 40134925950981) (lf 40134925950981)) (lf 29140078338053) (lf 16980091037) (lf 9298154428528259072156)) (node (node (lf 12013707411) (lf 3342661) (lf 12013707411) (lf 12013707411)) (lf 97318121824393) (lf 179226167279687) (lf 1062977070778040484)) (node (node (lf 819742003801809042) (lf 3539321) (lf 819742003801809042) (lf 819742003801809042)) (lf 11745452199) (lf 5839167571) (lf 68726792478765)) (node (node (lf 4228128799) (lf 126455917625396) (lf 4228128799) (lf 4228128799)) (lf 11437512780695877238806) (lf 53332287332377) (lf 206716105719896))) (node (node (node (lf 756688309946753156) (lf 3490077) (lf 756688309946753156) (lf 756688309946753156)) (lf 125905424130181) (lf 12819292319) (lf 1144037465621479582)) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (lf 58827831877675) (lf 99135754527527676485861384) (lf 128108608643239)) (node (node (lf 119307280507017) (lf 94568200896536) (lf 119307280507017) (lf 119307280507017)) (lf 11879653521) (lf 48933972254741) (lf 1135037413930401964)) (node (node (lf 8191210140627843104918) (lf 125356808634426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416639145) (lf 123709622493337) (lf 16980476092))) (node (node (node (lf 253969) (lf 3260715) (lf 253969) (lf 253969)) (lf 30239724199971) (lf 12685090977) (lf 1013431976714698912)) (node (node (lf 99516339658901) (lf 3408225) (lf 99516339658901) (lf 99516339658901)) (lf 59926403964965) (lf 745549) (lf 7047274569)) (node (node (lf 10404224882845128286226) (lf 116558702215196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12282388643) (lf 972894631594852500) (lf 1007715)) (node (node (lf 123705863938201) (lf 1736788) (lf 123705863938201) (lf 123705863938201)) (lf 103916399583387) (lf 999920078253867162) (lf 1024097))))) (node (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 15100813465) (lf 126458199326806) (lf 15100813465) (lf 15100813465)) (lf 855787295844155546) (lf 53332555767885)) (node (node (lf 1433759) (lf 3457325) (lf 1433759) (lf 1433759)) (lf 96218610196643) (lf 104466222547104) (lf 7181475939)) (node (node (lf 99516339626117) (lf 3424613) (lf 99516339626117) (lf 99516339626117)) (lf 90673421238059478307651620) (lf 1925325) (lf 57731139051561)) (node (node (lf 120407060603027) (lf 94569274638376) (lf 120407060603027) (lf 120407060603027)) (lf 1482805) (lf 48934106587159) (lf 679987))) (node (node (node (lf 10000375941) (lf 3211529) (lf 10000375941) (lf 10000375941)) (lf 29139809902627) (lf 12685107357) (lf 139103322218709)) (node (node (lf 11879587985) (lf 3522871) (lf 11879587985) (lf 11879587985)) (lf 57727112241161) (lf 125908377215173) (lf 59930162274341)) (node (node (lf 10256632915856673923090) (lf 3391859) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 4228259887) (lf 15906480269) (lf 7181459499)) (node (node (lf 121508719730843) (lf 125355869110316) (lf 121508719730843) (lf 121508719730843)) (lf 846777897163571348) (lf 1777753) (lf 7986798679))) (node (node (node (lf 9740061028098951421956) (lf 3326231) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 95119098552483) (lf 9298010295745849426076) (lf 12913288357932669026334)) (node (node (lf 14161240211) (lf 3490121) (lf 14161240211) (lf 14161240211)) (lf 128104447385737) (lf 15436677319) (lf 1892455)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (lf 16040583343) (lf 14698586323) (lf 13429788191944845590604)) (node (node (lf 6375858207) (lf 109963377180726) (lf 6375858207) (lf 6375858207)) (lf 105015642742935) (lf 53332287234073) (lf 8255266875))) (node (node (node (lf 24740957888517) (lf 3178789) (lf 24740957888517) (lf 24740957888517)) (lf 6641602578041397330052) (lf 140200551866551) (lf 6510288929)) (node (node (lf 46731190509573) (lf 3473751) (lf 46731190509573) (lf 46731190509573)) (lf 102815948431523) (lf 128107132035269) (lf 131407143297191)) (node (node (lf 119307817394313) (lf 116558433779736) (lf 119307817394313) (lf 119307817394313)) (lf 3557187619) (lf 12544200348022960848916) (lf 1648386740300103726)) (node (node (lf 53328528744465) (lf 117661166649416) (lf 53328528744465) (lf 53328528744465)) (lf 101716973658265) (lf 6376104027) (lf 8523735135)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 6644080675) (lf 125359358771296) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 68725987057693)) (node (node (lf 2214731785) (lf 3309873) (lf 2214731785) (lf 2214731785)) (lf 127005338443943) (lf 55531042054213) (lf 13060772241828668530722)) (node (node (lf 6641530511650192507012) (lf 3359079) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 130304007577771) (lf 6241755205) (lf 128108608430249)) (node (node (lf 981886983818403986) (lf 109962437656616) (lf 981886983818403986) (lf 981886983818403986)) (lf 1387141674136125460) (lf 52232641470487) (lf 2023603))) (node (node (node (lf 13221666949) (lf 3244303) (lf 13221666949) (lf 13221666949)) (lf 55528894275619) (lf 139100906021045) (lf 139103322218653)) (node (node (lf 1204243) (lf 3522875) (lf 1204243) (lf 1204243)) (lf 10920940888539839889416) (lf 125907840311429) (lf 13134568224772871192612)) (node (node (lf 118207768879251) (lf 3252619) (lf 118207768879251) (lf 118207768879251)) (lf 7449468967) (lf 123709085556937) (lf 15906726059)) (node (node (lf 121508719730829) (lf 100067638165556) (lf 121508719730829) (lf 121508719730829)) (lf 1499191) (lf 48934106603545) (lf 17114783959))) (node (node (node (lf 92919001325701) (lf 3522841) (lf 92919001325701) (lf 92919001325701)) (lf 125905692565667) (lf 69823216705591) (lf 140202833862871)) (node (node (lf 29138736029715) (lf 3260747) (lf 29138736029715) (lf 29138736029715)) (lf 8560081976655523119240) (lf 40136939708425) (lf 57731273252903)) (node (node (lf 10330573015638421454856) (lf 3383707) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 26941055115281) (lf 14698569875) (lf 139104127639725)) (node (node (lf 14966595743) (lf 126456051843126) (lf 14966595743) (lf 14966595743)) (lf 9076653869361651925142) (lf 123709622509781) (lf 8389615677))) (node (node (node (lf 112711552868493) (lf 3375401) (lf 112711552868493) (lf 112711552868493)) (lf 8412526040113757855876) (lf 140200551833759) (lf 123710025212065)) (node (node (lf 86321931657363) (lf 3359067) (lf 86321931657363) (lf 86321931657363)) (lf 129204361715875) (lf 128107132035209) (lf 9076843046387410583718)) (node (node (lf 7969822186296669536392) (lf 1245208) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405331) (lf 121510330785941) (lf 139654017663206)) (node (node (lf 10805829789) (lf 1638472) (lf 10805829789) (lf 10805829789)) (lf 33539064422427) (lf 104576584825608357357961242) (lf 140203773386943)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 126459138850916) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 68725718491165)) (node (node (lf 5436088337) (lf 3473717) (lf 5436088337) (lf 5436088337)) (lf 819750800968704162) (lf 55530505150469) (lf 15772475619)) (node (node (lf 1237015) (lf 3539303) (lf 1237015) (lf 1237015)) (lf 130304812884133) (lf 14832771277) (lf 128108541313192)) (node (node (lf 51131384569883) (lf 125355600674856) (lf 51131384569883) (lf 51131384569883)) (lf 101716973740197) (lf 103367511432038939215052822) (lf 135255098540210))) (node (node (node (lf 22541129293829) (lf 3358995) (lf 22541129293829) (lf 22541129293829)) (lf 29139809902597) (lf 16980091061) (lf 139103053652125)) (node (node (lf 82814444134824463330082835) (lf 3547567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101716168335525) (lf 1026937276964839556) (lf 130307766132901)) (node (node (lf 100615985488019) (lf 3449251) (lf 100615985488019) (lf 100615985488019)) (lf 11879702695) (lf 114912656949392) (lf 1941613)) (node (node (lf 8117414157133615939724) (lf 117659824472116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11437260579116744491030) (lf 5973401625) (lf 16577650871))) (node (node (node (lf 110511187435657) (lf 3375389) (lf 110511187435657) (lf 110511187435657)) (lf 125905692598437) (lf 12819325087) (lf 140202699612319)) (node (node (lf 46732801122323) (lf 3391829) (lf 46732801122323) (lf 46732801122323)) (lf 1400875) (lf 99135754527527676485877828) (lf 108203214782563847118798886)) (node (node (lf 119307280507029) (lf 3342721) (lf 119307280507029) (lf 119307280507029)) (lf 11879702697) (lf 48933972369429) (lf 139104127393965)) (node (node (lf 12819095703) (lf 116560715481146) (lf 12819095703) (lf 12819095703)) (lf 12416639157) (lf 123709622509721) (lf 8389369917))) (node (node (node (lf 918820095555379332) (lf 3162411) (lf 918820095555379332) (lf 918820095555379332)) (lf 30239724216359) (lf 12819341473) (lf 1013431976714764496)) (node (node (lf 117108525670547) (lf 3277151) (lf 117108525670547) (lf 117108525670547)) (lf 1053944579064422562) (lf 8560262138234951729288) (lf 7047274597)) (node (node (lf 32437673631771) (lf 100066027552796) (lf 32437673631771) (lf 32437673631771)) (lf 12148170915) (lf 121510330671253) (lf 974947)) (node (node (lf 15100813471) (lf 123159530176596) (lf 15100813471) (lf 15100813471)) (lf 94905178124558541550665754) (lf 14967070931) (lf 140203706269886)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3514795) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12013887651) (lf 138553901154406) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 139103053766869)) (node (node (lf 14026940557) (lf 3408183) (lf 14026940557) (lf 14026940557)) (lf 1384489) (lf 11953940565911115702276) (lf 57731139264581)) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (lf 8707709976289488486540) (lf 15906480325) (lf 7315742763)) (node (node (lf 85837127663781805736230924) (lf 100067101294636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 99517816152213) (lf 9076798002144061571222) (lf 974935))) (node (node (node (lf 22541666230281) (lf 3211543) (lf 22541666230281) (lf 22541666230281)) (lf 55528894341157) (lf 103915996946589) (lf 9298167940976408625308)) (node (node (lf 14161191059) (lf 3211591) (lf 14161191059) (lf 14161191059)) (lf 128104984289447) (lf 179227241021511) (lf 8707908163813707907236)) (node (node (lf 963857191877664914) (lf 3187075) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819226795) (lf 6107603027) (lf 68726792429645)) (node (node (lf 6375612447) (lf 1474612) (lf 6375612447) (lf 6375612447)) (lf 11437512784544503480342) (lf 5973385289) (lf 8389615675))) (node (node (node (lf 900803498022609028) (lf 3522845) (lf 900803498022609028) (lf 900803498022609028)) (lf 99517413499013) (lf 17114325175) (lf 1144036915530088606)) (node (node (lf 29138736029701) (lf 3539285) (lf 29138736029701) (lf 29138736029701)) (lf 10994520702001000833058) (lf 119310502125765) (lf 131407277777063)) (node (node (lf 88520954912905) (lf 98966247473176) (lf 88520954912905) (lf 88520954912905)) (lf 797232803100295312) (lf 51132995510293) (lf 1135037413527748780)) (node (node (lf 1318945) (lf 1523770) (lf 1318945) (lf 1318945)) (lf 12416639129) (lf 119311307448473) (lf 16980345020))) (node (node (node (lf 385041) (lf 3309867) (lf 385041) (lf 385041)) (lf 56628540137507) (lf 12685025441) (lf 1013431976446263456)) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (lf 59927477723179) (lf 876621) (lf 7047274537)) (node (node (lf 10404368998033204142098) (lf 123155772080156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282388627) (lf 990909030104334484) (lf 1007699)) (node (node (lf 10805813393) (lf 138552693194836) (lf 10805813393) (lf 10805813393)) (lf 105015911211163) (lf 1810525) (lf 211114689265760))))))
set_option maxRecDepth 524288 in
private def p2446668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc01a803705060ed41388117011e00e40098017002200cc0078003000204a441f8843100e203443c886b11860b7c1708285097a0fbc345872505fd150e2a189bb04ae26722a1cae304a6269a17fc2ff131e261c4cb895b1326262421985d907ca09840b784fd874a03c455e42ff87e60bfc36843f38bfe1854305895285ff0fa40cf885710b2208c40c890f11b21b542b486f505a21d1c16982ff06b2267217fc5bb0c2d065e16b807d00fe00d401b8283076209c40ba8117000600042a1812909fa0fcc206841b082a065c17f887d0a02201c434828515c218344b3895f12c60f8c1ba8ac88c1b00e4019860c95c3024c0478037007200d403f807d002a004c00b8033107a235446b88db1046205c40d892511fa242432186850d5d190e14183b1076a09c432186d192ca1b444b6450180fe000c43c850115c121f64c4898d06ea1022321c64313661d1c4ea83e50e530dd41d24643822e190c30b8aea8c8714f400180010b5219a4321818110aa203443e82e30d161ca43c44adf8a7a1e223a3c9b304b627aa1f9c11704e201f403f8035006e0a0c1d880010a8604a427e8091011e005400980170022000c1f9838b15be225444b88c91196206440d8803100e21644428909123221a40cf830b050a1c7c3a387d58d0a1bdc35647478faa1d1a476c0f3001922061038a1287e7045c01a80390066220401b807f0006045c138807d006a0a0c1d880010a8604a427e80330022005c00980150072023c04888ed0bd22b844038869050a17fc1da86150c1614f44a9868515da1c7c28188cf101a21540c083f30f12249441188d50b5a1592576c30b0d5e2ba64428907926e241a4a9c95315d226cc4c48aeb93720fa44694ae98c2e27c44cac4370fbd185e1f284ff15c6265430b8ae689ff283c27f8ae78bc205c2476c19f10b2206446c883d110325bc306c9bf13de0f942c589fc89ff081c50744fd8122023c01b8039006a01fc03e80150026005c0088033001e000c00084fd09fe183420a818105c6215448f887c8c1b18341c5889510322164442819f0a260c2a306c50d11020c2c443881b10b6067c2ff860d0c2623b434e896f137e0f9457289e913ca12d42ee81050b012b962c589f711a71784469495392ca25b44ad86d18e221b42469c20702e122063a1851311da067c42c881911b220f62d685688a8701f403f8035006e0a0c1d88091011e005400980110006000441e883f1086200c403880d10a221e446588d310d60a1456f850103022b841f98415006a00dc13881170122023c01c80150026005c00880330a86067c42c885b1032206c46c888706161cdc3a18745110223b44a6c5bb0ad123b64f789bf0b9a25ba440c271022e22042b485a713de25bc4df83e502e2185c441cae3143122064f789bf0b9a25c44b3888112d517361f285cc9103189c365c4370fc5185e10389948b9b162c4fc8ae31321162e08285df02dd150e4a988ed00fa01fc01a803705060ec41da83b3012200e400a80110002144c30686130c2e0c2c44088831046205c492894d1266162c2a1858f0b0e17343f586cd0f7917364a987fe8b17162c2e686ca8da325b44ad895f07c61b42571c71107ce1b4612d82d08b171b2c2c587890da21fac3ff46cb8f121b2c3de45018a0205ec1714ae19196214403e800103020b742814adf88360e2c44a881910b222140cf830b0a2617a438f85028507000c00081270506210c48f886a95631d2c5584add8f261b0256dc1d503192b66082878f074d212644e894f10912b5e0408503105a25044654ad5879a0f440eb813e8adb1e442b686c095a71f743ef874f14a52b462a285a0959f0de407c83a6959b03e40064913926e244a453c821114d2b2e4a7894c95930e941d380f9147524d649b8934958f2ae42a48796958b15240064ac38d221c343754ac194ce24c255fc379157b0ddc0064abb83a2030409e4ab984a209940064ab781f204340064ab586fe0032559c5450b3d1f8631a87e0914324dc45048e5926e2392558c7510a152abe13d86d6955b18b430e850a955716dc4f34aa9871e2a9e410889a954b15142cd4aa3829a2a864498a9f928e212a54eca7311312a6e07985490af52a662d689e6952f1b0435e851f09652a564928788952707cc0444a918102012c415893f10492a3e08583aa951b1ea436b878507792a2e110800c9513231441ac081102620d2543c1f304060222542c17503b92a0e118838c950308fc1c64a7f8392022253ec1f70412022253dc89b0f7a208449e4a79891a159253bc239071929d6522894894e7207c46e4a7186ca0e3a537c6250a1525164a3894494db29944984a6b8a9e1e5a534c7a90d0a08d413d86ab0dae240c533c94f121d29964a7889c94c7001c005826a94c3067c0cd806702f205dc52fc005010220144a0882c90130014405880894bb1aac52dc89714b3248c4844a578a96169252ac363071d294e30f8a518c62142a527c94711ad29362498a4b800a140c404892f1199292621b87dc948f142431e4a4590322252521c947126529064998a3f928e224a51ec4390402121a51dc24904b2003251cc217001928de1f383a5074e096451ac0f1001928ce31186370a1528c62c98787077528be2d885c912d128b625385789457286437b8a1c94531e3c513c3a5074e03c408082490019) (q (ReplayFast.packedGroup 6 0x251c48245018b761abc36843f1849600320c0c1970122023c01a807d002a004c008800108360e5444888951046206444e8859110a067c18583050bd2144c38f85030a02233c403880d107e2154093812903021eac1f844fd85aa0b4c10a826c819305d4307891901921bd427e8a27957e27761f38a26935309241d244fd881a10dc27e499788b2101227eca210e820c2c57486b081930f9c2c589fd157e0f9c0ba84fd049228ec51b80f1081a05bc06485a70bc214ec2b288d9103221640cf86150c1610dc50a44fd957e0f9c16a84fd07490fc61b583f1077113f61f384fd08fe263e0b889878bc2284a1dac4210e8218541da830a90d7236430589a88c1f0f9c388825b0b1621ac35e8737157e0e94206830b110a221c40c881b11b2216c0cf898715ca10dc30789fe930f0f9c388825b05aa1b4430a843708fe2b9c50a44fd87ce1b4430588d9103221640cf840d09fa25761bb83a492330f9c2c584ff13f2182c2dd856911ae236440b881911fa2164334819f0ff619042068415143628a44ee888388b21fd20cbc1970e8d21162a3857a901f21b4094880f108921ae3c887930d2a003407880c890d3107c307819e90af1e4434a88ed0af91d1e01b89988c1b16b41f9c53d0ac90ed60cf88871246216a184c7af0b3d065e01a896f0066004400b8013002a022c01a8039006e023c08b817504e201f403f8283076a003c04883b1032e0c241f9860d0722225c44c881b103e242446e89ef07d21d1a41ec4c30ddd1d1e3a386f50e1e1ab43428a1c8e8f0e1c169835906ae20f404489a30e4b07cc2ef81708c1b00cc0088017002600540458035007200dc047811702ea09c403e807f05060ed400780910762065c18483f30722226440f88dd10d6003c019808b0072045c2a18013002e1c941f4871105a20b4c12b885687e70fcc4ae89bb12bd0fce1f9860d12310c26184841b07160c143a38894861325bc1f989bf13de0fa4434824911061bd418487411442003421b8a8a910709241f482d309fb0d5c27e800c90d30b2c16886f50e1e0d5c434430986121ac2434c98f14390c2657483088e8f24dc44243f3937e0fa4441874705960b441ab86f5011207cc0b881690b4e04144f283f30ad21abe17f87bc89fb03c416fc08903e605a20cbc19705be21a401b803512b6261c03f899700fa0a0c1d880150026005c007800309fa1abc4c444fd87ca10cc27e824d157b0034545c379137b03c41d34869806a21a44b749bb86b2094c1f182ca90d301fc01b819705be01f401a82830762045c43489ba90ef21dc4d049bb80fe00dc4cb82710072005400980170066003c00189190d5f0e4444b881b12121aba4cec359135524661f4891907d221dc1ac82cb04a6091c46189b490ef26742c589a290d301fc01b819705be01f401a828307620ed41388175022e023c01c808b002a004c00b8011006621dc1c8860c8d5f1ab4357871f05c221e440388690dee0a12306c3e90c1a24664d989a106b2094c165487780fe00dc4cb807d006a0a0c1d883b5002a004c00b80030002224444b88991046206c40f892512122374357871f05c221dc43c8803100e246441f81290a7a2b7c2b387d10c261d224cbc0030d0a1a1c14282e10b9a21a241ec5530d3a064c4cb826d001604540b4816f040e169c41e460d87d226ec306825306b20b4c37a870f137a1a143568905102e24cc3de85a70b7605c410389b893770fa44ce8997049228ec1bc80f102d205bc06482070b4e14ec4d28565146e182c46c840d1353206442c819e932f0b4416586f50e1e0d5c4d4898f81121a140f986ad02e224142d38643902e24cc3de42df832e0b5c03e807f006a00dc14183b104e2023c01c80150026004400782df0c86263c4c3899712b626ec4c885df094e0e4444a881910b22a2c0cf85ff0af21e443ca8549001a093c1104a8b881a107c569899a93770e4444a881910b226ec2ff861513361d4c21d87e29377067c206841f133625b63a987dc8c8700d40cb8271007200cc321896512ba25b41ac82570e220b3a321c19704e2045c01c8033001e190c2a1c86b0a86254e4a982570496268c00683e910fb177c43e4953934e27e41f4894d848e230e2ef800d10fb03cc0b7464385be065c03e807f006a00dc14183b104e200e400a801300660e4444c881f11ba190c435c9eb13420fa41ac82570595190e08b808b0026005c01986430e4a1c4412b83e905a6215e1ab808903e605c42d385e1107b15a430589a48e4b0fa427f86d18c162532321c0330a87150c38883e905a117364a088788a87269c1f4860c85bf065c16b8035006e09c408b80390066003c16f8543131e261c4c8899712b626242ef84a7020a09842be87910f2a152454545438a8625944ae896712da257c253871104ae1b1436082cf062a1e4c34a8acd0755150e1f485430e8e18344d0454387d217342a1899d0c1b0d6416542df832e00d401b800f05be261c4cb895b1312098427ec3e5086613f41d643ef8aca0bfe527893285bf0bfc0cb8271022e023c01b8039006a01fc0098017002200cc00183f30c1a20f414288d910d22064403885910f2067c1f782de8c1b0bfc13881170126023c01b8039006a01fc03e8013002e004401983f3107a235446b88d91046205c40c892511fa21640cf840d07de190a17fc19700fa) (ReplayFast.packedGroup 6 0x10f458a88138ff6278a38fc1fb0bb2177c1f9860d0ff6282c4208a0c8bdb045c01983e90bd9150e32787af0fe90e2e1be8ab4860b060c04442ed848e0b2a141c2e7081105f607f86350a8a15ea093c1fd02d50006000898280ff211c281881311a100061f48001137d000e1b2841105c5000600780330022005c009808b011e045c000840d0822106c4ef800313560d64240807d88aa2772001c003160a234c0f989a5011211541ab8403110a0bb446189a280072c140f9808905ca11542014001801e00cc0088017002600540458039011e024408b8077006e00d403f807d000600040cc885910b6206440d889511b2221c4a68393024e0a0c1b0878706ca20fc4038879163205f41c5830502e10e2e2d385df0aca0e2c4d14305860a2c6c2d385650717150c4a94305860a267c0e4871e860b2bb4182838b15250c164cf8477060a0b5c2054b1b884a2c0258cc9c515d2234c04489db03e61b440b885df13ad2c0e0e48aec96032c140b8816f15da072405d8089001a0d4c12380c895db101420481cd16011d1e04482e508d2101c201818516051c7e044838b851a11941e542e383320e2c522885880ef01dc3a3417d860a0c2c38f82e280ef05f41f180769373110c3ef4077806a26e4007817d00ee256421a8abf15da2c2607a83a695db2afc51d83a4937305f408b803307ce26e4500c0fd03f605a24dcc077130525d631a843d0fbd05f65768077022e00e4045803302fa26cc4ba885387d2234c0fd89b90ff61ff44e18841138105fe469897e82fb01dc08b8039011600cc0be8899103e23740bf880b07d221464c18b090bda177c4fb81fb0ffa1fec4ff8a01108310f458a480b92f627941f481fb01fe05a22f6c1fb02e105f603b803500fa00540098001129a0e440938365108205f440588528acf0e0c006417f80ee00d403e8013002e00043068129107e201c428817f0bda17a42b34b1781fe260a58ac48516271184231808896230b4c10a82d4961f114c1e74b0d851a0222585ca9d0ac90c76173831c961317840fe8170960f2a741c94b0587062c0e1c0800c96030cfc0444aff8d221aea03bc03700ee266257ec24d07552bee13087530d792be61268a4295ef1cdc2ff87da95e7147c28e87da95df0a441684aed806a25ba521c44107490fce2d385e10bb227dc1f98a02946b1eb43fa4a17903624e24f6c7f31445252e26187b30b41246600680f310d315242be450191b224dc42c4077806a01dc4b744ff9246252a1d1c4a70d810b7e144837d07a1065e553839081930a1c16540778192065c0c98117011e00e404580150026005c0088033001e0fa41ac84ff00ee26cc28089e505be1bd41d189c715d202240f9816901e60034123828905950e8e3d083630722224444988951046205c40c889d126621641dc87bd0892169c0b88483040e10ec4f4886913e10b7e1ac83e905aa0b4c12b824713d600341d180f305bd14061ac83e913da1bd428089c715d22462280c7a106c60e44280889313d2205c103893302e2169c3de49ed86b20fa416a82d304ae27ac1d1808903e62bcc0b889e90b4e175c4f3853d0aca236c46e881b103e242444c87d513da0a444e3894d86c60e421d1ca37051e271c57c89ec80ef0d641f489bb04a610cc55f80770746086c51a44ff8192065c08b808f0072022c00a8013002e0044019800f02c6254c37a870f0e2213fc2a1472588be1ec43f945438e1e1c442a183e906b21c9448cc08903e62bfa392c72515f6177c521454387d22ba42a182871232230c57d4919918627e22a1c3e915d20d6417c85430596253457d44ff87d2234c1ac8a1709fe02240f9845d0902103421d891889ff234c27f8aed15e6022250bc3e911a62ba427f8a1715db273450883630d0a2bda50bc86b110a104422a89de89ff13fc50b879d0a01254e1f488d306b20be416a82d3048e2bbc4a988c315fa290c04485d903e627d43cf8aed13922bfe22e848895db0d8c1c88891112a208c40c889d10b20ee457684490876120257eca37051e2bee4e489fb15f30d8c34286f715ef0e4457aca5b0d592bbe1ac83e905aa095c4698aef1486169c2ec808903e62bcc501853d0aca237440f8899072a1034208848108ae276a579c86b0da2221420888d50892117422b8823138a2274578c7a106c60ee2577c3e905a6234c51b828f0686221450889cd06c60e4444b892309fe1a1437b89090d592216435840d0905058e0c98885137e26ec1ac8253086601dc19e821b0e1e0fa4577829d06e60e8c0b1848a80ef0c6c18e852700ed2bbe4dd83e902e205bc0f980f115de0032442c3e911a60d6416a82d3048e094c4dc800d10fa26d4435840d091622142414aef850e0222576c9f710d227fa4eec457011124664ee89190c2a2852575c9091246236a574c28d15932b2422d8ae78f1e0f4a570c28906fa0f2a56fc339039a0222564c45b0795290e5498170946f0d5c14682d29453206c44b472581121c944fc49dd8c1624660cf88591032225446c83930f0e159a435c86b0da1217e410885e910b0d0c54948779246221a064c039019227ba42ac43713b9032606489aa8d5f290c482460f86ae02220c0c3e911a626941c38abf10ee1b4430588d9103221640cf840d13b9032608b80930122023c04580150026005c0088033001e03240c089be8a27))) (q (q (ReplayFast.packedGroup 6 0x22ee3fe88bb142523363bd8779170d22ee07185c3083a17fc5cf8893112a22644a3893711fe212c499894911ba15a42b1853b0ef21dfc29e853f0f7a1f643fc87370e821d1439e8a2301c6170c5d08a191412140c3d788cd125e22ec5d2849d13de005c2ea814d022e167a5d2c6f5091a1bf45d1caff14392e7644989471266170c071889911fe23742b187790f7a1bd42ea8b9c9743193c5044b9f883a17fc1c7839514e20d843bd878706c608c42b188d5129e23843fc89df13a2266451184530f620f743fa83cf0c82193c08b84d714112e7633f81df01c6224c44c894711fe212c46e8b650ad200cc24684fa97371ccc1794b9980b20b4a5cbc36508260e4a400c93f100200125cac92f11752e4e0b88173017205125c8c12102992e3e08d814c905324bc4144b8d8f5a1a643cb49a18fbe1f742f989a095d30f745744b8b86b2120a5c4c0a10042057c02f4b87871e2a742b14b8587c60eb25c1c0db16f123464688502970316f40718b7896ff0dd421583aa96fb09c41ea4b7b8d0a1bec5008b370d552de60a88aa1071d2dde1b183bc96eb1e342bc4b738c3e17f25b8c52d09b52dbe1e582b907512db62be879507552dae3a6832096d30ea43ca857c96cf10d41d64b6581c60542275c02509d6017a5b1c0fb16c303bc00644ff8f021e143ec84ff0d552d7e3bf856296bb0d8c4d14b5b823a046c52f4b5984722532538c41314e12cd62478b3496af0e44514c7870ac521ce5148872876b1f641da856296ab04843d583ba96a712ec36c490986b60d5404444ff89fe2422595c4330749213e2e38b2a90432084427482d905a02025a8caa102a12d3e34286d4969b10dc08283a693b7276c3de4b4b94f60e3a5a4c1d50321285e50b88729037206c4394b4782f6292a5a2ca6d0f792d0e14883cc900f05440a5803f100d2d0619d877285ff1e7c29e87bd05fe158a59fc25b07c60e92575c2610755241606e8b2a902f241440b89330f7a1ddc3bc86ad15d6159259ec13907a12cee466850296731e843de490591ae24145984a9f953e235a59bc51310e12cd634286a88cc7198c0a54b1581822c52599c60b165d2cc635687830ac92cbe2dc848f0ad12cb609a83ce96570794594c04502a12c9e38686bc964b038c2b24b238f3a16fc590c6fd0f792c7e0ac82ca963b04b40064b1b85120f32256c4ad0d85233e11982b2901b140c40688ce900f0dac08d811d0f4200144028807105a020458cc27708960ee217bc33d04360bda58ac1d10321213647f884c960312ac3604819912a225c40c881b12922424576c7d90efa1aaa572c40f06ca2a0a570c85b04ba2ad616886bd0d82147c01284b2952704d41e84a7f8d221ecc261870b0ddd296e3d4827b0771289e3d085c50f79283638682cc94031bec13d82ac93bb09ec38082ae93b729041c648798c3e21e24d9c0e3072926964a788e084df0dec229840484d309a4004826e934710741c649a18a461cbc285497b817617d40c6495384060d741f484888e53108c39448d98f1e1eb4201840505d607543b887f6916720c448f88b29193097416848c3839e20ee053808881db00140768801127e20ea443c263049e003243cc5470afd21ae34884a70e161b0242ec4ad0a15216e12e84b10d81215634887690e961bac3f987350d7a0a2c147845904ae0bc2429c131011121462a38578907f1a4c35d4823820615f240fc051095213da405c0a706760222401c8031192140a38fc6850d55185e264870f098917b6261894b0f221bba26bc53d0b25024e26c809309ad07b60f680888a03038c2e0838f0f0e1592232c7c507e90fce52d838c876b2524176c93711b106661ac82ec824f1e9422783ba806f17840934001806e00044cc41818cb2022201cc2e5007105fe25386ba82c7130c2d240778d2a1af201ac8cb0a05000601a800112dd00e623284028023194c3fa4003903e2172000c077022e024404780370072022c00a8013002e0044019800f00020f9c50089ef00060f9c2c5816315ca2afc42a87fd13fd058e1f3858b0bda058c0bf886b0ffa261455f885482ff05fc1f985010331058e0b1886b1305058e1f3816f01e2003455f8171070e05fc0b1885503e6060450a8089076a0a1c30b45ed87ce234a171c7b1079d000e2068a26800301dc08b808f0072022c00a8013002e0044019800f000226cc1f4800312f6202c0fd816902e203bc00685ed13aa0b8c206840f13420d6424545ed83f60fa442d446b83060772171c5a703f60fa41b2839311222264411881f1152237430685690aca279c3bf85d707ee27a4224860915c227c44e3843d162a113c4f9400387d2000c4ea8b0500fa0b8c2d3846b081a106c4d083590806101424082e514fd11ae00189d500fa0fa40cc88591032225446c894d0726271c3c38ae915c21594044800d13ca07cc079816885c7000c4ea83e902e207cc0448ae9138e0d8c171840d08362c044d04001822e022c019800110a60fa4019808b022e064c428846b022e00cc00b8013002a022c2f6883f03f61034242848b06b20d5c38f88dd103e22644a68879110b1174044471f8bbe0fcc3fe871e90f32714207899e907f0fa441f846b83f6216a234c46908d6022242dc42700fa121241fc5e1107e21063fe8a12907f07ec2f0819310a21c7c46e881f11320e4c1b289e113b6) (ReplayFast.packedGroup 6 0x190c5eac53d14112f362d385ad0b8619fc32789689787226c3de48d78be21fd244dc93d126622dc4a3889b11ae28a6514838e96d718ec212837b090e17d453e863d05ca148c292831e947b1f2c2a98bc307be22542444885806e210451e801186aa0d6c44280890ff200445114a8987be1212008c7b1002128f651e889588be2efa449c05b02e51afe11c8a188b471cac3978a890fe500de0d3803713550bae38187bc806f210401b87f905d6168c4e84675843a1e5a2d1c5ff0f420d8c2d18aad13be27bc4c187bf0b7e03a433a838f1432224c44a8899128e24dc47f89331292237459187bd0fb215a450e86f50e121cdc24686bf13312ab620f841312f1168e556835506b6288c53e85a2955b10945118459090e19bc53e87f505ca2a263c7840285d727444f785bf17aa10e410087a106c60bac1ac835b13be288c4cc8bcd08262ab4589865315120c143fa87f7044628643c587ad0e561c5c35e42eb887208042458a3d0b7e2f542ff8b6b07d2277c4b78a2308262ab40718b1305d601b450c874d04ae0c825b5ca3d06c61e842df8bd50872277c511899908262ab45898a89060a01b41118b6b14312f5e209830497ab08045ea835506b6168c5114bd5947a2f4e22c8a2297a316fc4f74bcf8a8214fc52545a388b210942d18bcc97972f1c2b04bbd810220ac49f8860973b0214041847091b31da43f945a391b200422cec59d0f1a168a48fc7b30986168a459c45111660202418c91f1061269e11c89a6924b0d8c52d45f58bea1012470c79f0f42272a3e7c449090d1a862128459090d00de4e881a7006e26aa33ac41f01d20baa321c5d517790bae1b187a1071e224c44a8899128e24dc47f8933129223743de85630ad21dfc35287d8806f00dc3fc87fd0bfe1f2c5118a131432190c17586a1141217545de867517390bae3fe8a130ff2288c0d380e901c6260c4b7862d0c3a10e4100850b05d6277c2098305133226743a3c3e909150c161b187a10e0a08e44ed42eb887211641758a3d080e0d541ad83048d4314f41b187a105fe158c46a88dd129e23fc492889907220e3c35087cf0f1100de3fc87fd0bfe1f2c5118a130c861d1c33a86730cda145c2998037177a2c4c39b874d14121fd43fb850b0a7a1e3c3d685f50c3a1dc44c18341083e03a420583b5113b1efc4ef47478f961ff43fc8a231426190c1b187a1099617fc5ce8a090a7a1d1c2f0896f01c604842b188d511ae23744a7894711fe2274470884b11322d541de84d7029605341c8832d038e0054150808f15211d1e3e585530ffa1fe45ce8a091446284c32185ff179625bc5e1867f0c82194c3a380e9130610e45e6805700da0d6c0564bcd962602241aa84868e8f2f2c4b7853d06c61e8417f85630dea235446e894f11fe238444c8591071e29c425c840d083e277c27884f9130612ac02b8746979714f43d080e302420bfc2b186f511aa235c4a7894711c2212c2ca814d097200cc27c4b9d8ffa284c3fc8a2306c617fc32785d5177a081c100896f1306038c5ce841f071d190e2a985a70b5a170c504896f17862ef201bc3630f4217fc33a86730cda14cc5de8b1314121fd429e85ad0f161eb450e86430dea1c4427782ff0f7a266406580e901c624c413d898312de253c01b889d022e0ef2321c6bb0d7a123412b85611332235c37f864297930e44439c87305592f1e3c185590d591afe12b86910d7d2f1629e8562961b0f3c1e6813116192f0e0fd82070c752f060168114834f069c5dfc7f914452eee0eb8088976317cc2f8859a921f147428b84f08c1f121424581d70c1d22ee22e845b0111069e45d8841034e2ec44e8899906c61e8420e85ff04622a0c4488899129e23fc47088dd12de081c54489ef0bc22ef4504853d177614cc589890e977b1ebc327867f0a6606ba544c7090b7e276a487c3631506226447f88dd1126251c49988711122253c48788e1113a08c43d085ff099617845dd866d0fee1fd43b087ad143a1bfc5444bbb8cfe19043278a090b5a16444ed856109721bd424684f095131e843de85ad04f6296c36d83bd055a0abc25e81c301220d345444bb98892296a5dbc4ff10320e325d9c36315052ec64208bb105f2154c3e5838708be0f7c103848509121ec43fa87f30cda19ac329833b175e028c0b98171035a02e42238a4712f604541bd840b00120bca5d8c8bb12dd069e42081a70f62117c1ee87f50cde194c2448bab86ba183a5c9c7b10fe928d6236846f0111234e09a8170834f210445d8553034e25bc33686730cea0be43e5838711a61f2c1f48a35010601545c94a3587d2145c5d5853716260d5c02d848502e606b451a48d38ce619d41f488d306ba01544a9848b02e611640d6844691a70fa428b8675175614dc1ab805b11a604cc04441af96261fd20d3c8bb12de210417c820707d206bc1ae835717622ebc2f0866b0bae154c3e58b130112121451a862d0c3a069c5d987f50f322edc08b81dc976f27bc5048a1d0a7a12ec5918595176b26944984bb38fee1da42854a358fee291c51a87709763169c5d7c67f0ca602220d7c7cb070e081c1f484890916116422381af17562eb602a80ac97570fa45898488948f141c5234ba98f4227425d3c53d0b292e963a08a18974301540444b9f851e1db4375463f80660aba31dc63f0a0a18ea464c0531191)) (q (ReplayFast.packedGroup 6 0x3640a84ca381b610441c74ca187be22ec1e683cf052a214a63ec73b18f9327e3db813515a1327645d848899370db41b78804993308d45bd4c97894e1b0464ac7910af9324e3a08c0e99230d1414b4c8f8d521e0c2b04c7b886631ea09cc1390a9a252a646c5af17891c86390863c991705dc0f0819a991311342258814990f153c1bc8796990b252417685689907032c30640f581ea06e263fca1913de31fc50e4c818d22287263fc26118bd31f63438c0e98f71214245835b162531e601d814c98ef22f424e432f865e0ca415647cf86961f3a63ac6870d5129fe4f78a0914fe287258cc36b1631313e1b5811d189d31ce3c186d898b3200462c4c7196761a244044c6f8f6a1a6414986ea820f0e941d6837906ee041a595c26116552cc62898a4f093208ec5984c6d886a260a447c081111e0d42635cabf075531a604a815098cf14fc2b04c65930610fc4d54c638b962792171c45f05c531861bc800c98731a2461c4c5f8d221c2c35e4c5d819629e20b1c7b302c5233e62e88090076233a62ec22504e60ab262dc3b917ca0eea62cc8670489315e22f83d70909315634a86c298a700ec11d82b298a30cb41de4c4f889a0eea626c7b118970dcc1eb845f0799312624686c2988f0d3c1594c45807e078c0a84c438f3e135a620cb13090d30fe2c98117079d30f61b28bf298771e844d74c3984521aaa61bc37307ae0e9261ac2ad002a0ac2619c0f5020f041c0064c31808a0aba617c68d0db130b61b983d7074d30ae4d587538ea62862614cb95093917be2b1850f0ac9179e29f817b0c0a179c2f74c278bce191245bc7b30e1622da2f3c53f0bce158a612cbbd03d1308e3a989aa9843097c1d64c1f887620aa60ec4490901044e05d8112983714fc30085629833128c38586ba982f19042c9490b8d5a24344858aa714e60e443c38b24823308c44d9889710ee22645fb830b060e01ac03381189057122c242845d12110466071836505b60b6416e8b3b11a2202441a854102f2046441549a78462269a60aca9d0b79304e41c889698231a1437d86aa981f08d43554c0d8e561dc2605c0b9027d16f62de80dd0c16158a604c00b00120442603c261148522de261869114fe1ba41a28773052e1cac10a86bc91130cec3b84647824214f42d7889f114a293c42688890ac605340a588b50bce00fc0df81e90c8e22dc4304c05902a230425f4c038f5209ec37d8c029803048429e85bd112222644d2884d14e63002601c6850db1300645a86630ac52ffe383848f16612ff649b839097f700fc0f3815097f305440a5803f16b502de2a0811b016d2fde1a7806506152fd62a085628eaf1d5c3a7850a97e7038c1c74bf186ee09341d24b0986f22c225f7c2230749204602e84f28f4b113c3d2836b024e2f941dc40e781ce019c248803d046620425f2c27717c92fb64d28beb96aa22d42248be98c821fd25f3c2d914bd2f961398b5a97c712442b44be1914a22242ca4bdf96b609dc1a682b0979b09cc11282ae973f020c1af4aab8f4a0ee24f9c7ad0ed21ba24b9c1d1018205124a7c7690d2e1cd2321c4530c85251e1ac83e9090125062a48578927f0d8c378838f126f28fc44f492f92e6172c4f9492d925a2aac4b2492d8b66172c4b4492b8b9217144b249298b3a167c3d984c6924f1a4c3cb492386f6119c205491b86ce0da440449158a46147c2bf490186f6119c20148ff809a02b247dc42506aa0d6c47848f98f1e1012478c07d0112060c20348ef8f2a15fa378c36307751bb6376878b0de121563868854916b1eac5cf4005916a0012431c8b510c5211e45a8846810323ec04048e991f623e2347c92f0d1d230649788c0806b250401a480592822012463c9411235207649f881c916f24fc4784875916e21d2419c937106520be4a3882e9023251c40848ab928e22aa415c8ff1055007e47f801e911323fc474486591fe231a41cc923122917be4a785ee8667253c1994213929e084a05bc94f016d1e264958788906f24b43c4483392521e22417c9270f111a3e480868e8bdf23bc2f7433391120cca109c865042502de41b80b6905720e405b40819066020240ec82b010120564178080803f207400f4811902a007a002c8110009298620a8a60961b0f8458648558f5a2152482c5b912090bfe2d682fe94d31bec5344b9f8b5e2f325b2c5c316c917b63d985ec97371eb45cf4b738a8e2dca40fc5df103d1c7e37b871e80730dec01c412786d6049a51bc3dd146d2b8e02d8ae295f30ddc57c497b86822e6a0d2c1a512f52f7634286d697b7193c33d4bd98f66130c3744bcd8a7a04842c94843908620c6418808096d71e6c5114adf82ea06da402c80500092ab602682ca952b09ec1574a3d933224763828a1891bb1d8436b48cb9272296435848af916e22ba454c94f1151029e0538ade912b1a5411048858f0a1aaa3b2c7090f7918f64a78a948c770b9c20142e985d20882281c7550e9a142a0d3c5030eca232c4a0891c8023069c00889aa806f0d741ab848503de0222008c0370aa61f2c44280110c7504ee3db813b079d0046008863c8c870f7c21284848c7b1f2c2a9863b112a18f43378b93177d18f63e58553147a22545b58aad0c7617fc24483dd177e1ec446b863d0a2e2f344ef896f13320d94071838f119a226c44c87bd11fe1c2446e89ef0ac6) (ReplayFast.packedGroup 6 0x1c9469f82969a431a146908c0e9b770f7c1e74db98eaa1b0a6dbc121098133ee1268cfa99e708e434283630f5209ec1de889f1146144c40d883919e61ab26dac6fb0d0a1ea413d8b5918261b626d9c60b01d214f42d48b869a4b1cbc2054d078c3e1f6a3afc3e900aa05a205bc0d1016d1d663ac85070ebd046620d8118997b1e0c65e48e78f56239a679c7011a0d335e2848cd6995f10e46794a318f5628c2585c7a91a492b863d48cae8f9303ac58545e78f92179a36ac7a70da920f61ee883c8967002425948f1884e23c2464c8c915c1328e1b28ca2816f0dbc05b4b358df22cd26c4c7b11b1130663488c18988716b46214db18eae26aa581c08316052cf63db8b3c93e71a5c4f94daf84360a6268ac03f007634525fec36301c62ff41de483796aa229c41b4d058be2197a2d5c6850a7a12ec2d5848f0db234142b24dad8f162a5a6d5c10104b20ea26d4c0a100c1369e253857c98e71d3c3ee48e7877a239c4518595107231ca6d2c26b075532b613d8cac9b4705140b84cad8e0232b26d0c5150a6d367e22a8409042e0bca36ac9a514ce1b542ca4d9d8f161af26cdc2910f6a333a6b5c35d1ad52ab61ae8aac9b2f114c1bd83cc99f31cdc67c4d7d8f6e074241ec70f0f6a0a44261883d0dde0d741ab8d9689c71694271859e907b0a443878d7d1079232638888c89afb1e4c3c582910e1e35f241fc4a70e2220fa667c70d199d36663a587dc94f31a0c3c18a790d81365e3c988bb027602226cacd5b00be0b425c5c43b171501361ae804d05a900de01b8482862b0c54395875c9b2700240108cfd005e0b5436083370d220a725a9c6f90d0a2d4a296c52d09b93646245848308c234a26c7c53d0c2a03741da4d8d86fe04fa647c7d912920bb44838c8e9b17152451d8795075114762be857b0a3a12d26c4c28d08da0f326c3c2cd00460b4a398c7310f2d2c6e1be8b1a9b0b152405c857e9b0731cc2ca4d818e6e1aea6bfc29107a1074606081d09afb0f341698059117535ee12e82d49af32b3c51d49a986ee26a2216c42d074d35de1ba842f080935d62ff87de9ae7130c27b4acd959a15ea6b8c453090535be39782f2826f0dfc45d81369adb10fc1d64137826e0222680c089162634042444137826e0f3a6b5c05905a907460e8813e9ad303fc2ef85809acf33940064d6586fa0a4c1e84d6380c205c26b0c16d004205c2370c6e1098d357e01284b69abb1854646490b8b821c1c4854d5b859a028c1684d5981d2036c4b34b3d86fe2cf2573c25d07e1139627284c487972b9c1e541c9839220ea4aec25112b926f61bc83e51379355e20a83f69aab153c05d85fc9aa708c44c54d5186c61e844ed4d4f81d20bfa6a6c4330755346e68d83bc9a9715943c186a89a831dec3c28d410f7934be3d08363083634ba638c27105951a1e3438c7087a70fa41ae83571176022409883d29a9304b443e4d47826a1edc2e98ad09a7f1eb469f4d458e6e17fc3f14d43855a285e50b87bc99431ed465048b9891e16fc40b449b8a22200445c849a9a831abc3554d3f8eda11843f94aef87c22bba69ec3e1026205c269dc173039605ba69cc57b0af2032c2468af507290c9619483250dad34de1be804f001934d6069838e9a670e343c286ac9a6308bc4044d2f847e276a696c0e9091e1832695c2390d6134a60f781ff011114960da81b10a4a01e23a3c1fb0e8d349e22f87b1090a120c680880a99af17c446b8cd70fe1327e2618c9e9a4b296c13d87850dad348e38f8d218d5e1ef268fc9311645347656086da954716bc090836301c62a8c5f94a5f84ee09cc52f4cff8bfe33fa68dc2a1029904f60ec813c9a3312342bc4d1794ca299c1de86d9022e12e42d04cad8f5204842da84bb11ce16543c38783077a32b436c48e78f5223ac47388a710720ef43c286d89a2b326c416434386860a5a689c3bd1a231e1c2ca4d0f8e7208a45254d0d829a342e06880e1100934260fd80ff02d9341e3d4827b13ba133c36c4d059072236a5a8cb510729340e09f83d4910b22141c64d01839e1fd2679c1ff03de22ec679490b891e242a67fc48d0afd33f6010802d05a133ee12f800c99f312343544cf7886630da67ac37d0f6a0a4c1ea4cf39212120a259c6950d821af43a884b299e316842cd81d9017204f2677c1010019336e1298a428f87336c35d47c18f821f0a676c53d0b2133ae2a285788f871f0c56b4ce9822e167236ac7830da9339e34b879699cb040c2be802502dd338e30f857a99c312a44114cdf94ce1b52608c239182133763c3877918b5237646e87f299b700c42594a7786c629da66cc61f0fbd335e230877099ab07fc1ae848a90930ef4424814c99a724dc1de48a594e62292485c0e3121523b608188ec99a310dc59f4cc387522da41bc83771985333e34886ee999b19044944ccb8f2a15ea664c25b1709331e30f850a998b177c2be4cc389620032660c40b0806109c0c648339066252265fc343068a1fca65ec7790a7a150436c8cbb900a22fc25e4cb5867a32d265cc24307212c2e00a8017161518ee1c0863a996f0e0c0c28404996b086c1794501947e293c2804cb3805a0442587c37b161d242e11c890b0f0a1e0c585cb0b0721242e11c890a9963072c09e4caf84f6296c36d8cad9072228a655c57b195300bc25a4ca78c32193433d4ca58076)))) (q (q (q (ReplayFast.packedGroup 6 0x1f743ef874b133e28cc20d89769c8f0f7c5924e458946142a720c74d0d852b261ef8a87052a2b224e7c3e10522273c1c583d090470f8414883ca896312c44114e3f85220f4a712c4890fea028c0c04e2385220f4c1694d878962098c3614d45804a1472631c135161d305632a87f082fb174c0be4ba182da05cc0998ba097531db430b4a3581f6003250fca3516192846493885c940f11243b089fb8c821fda4fbc0570111273e02783e105220f2c1e88a6f19fa029c0b448c98e1a23223bbc6550fe9014e3cc80530f3a1e845b587770272273c32789e88eef1e843cc877716d6014c0a389f70c9e27a44e849f78f322384148845f07ba27a41e583cd0ca636324f4c45f0fe926062e18c628c2f1bcc30b86ea919b150c50446098ed21a5c37940538eee2dac029879d0f4227a44fd89cf1422038c2e183dd140e2334304860b143e260421e8b2493d31e843cf805316d61ddc0a38ba91406273414883dd167a281c41e89e91c4e27da5d4c7a113a22ea42e48053182a27f407188cd0c12288260ac7990eee0a445b5845f07ba0f2c08b8ba90b921dec69f87f5164a076421e8bab011212240ef80a10596088c1c689831132036c426814a97531ddc5b58ba9140f10341ee8b2480a7014c71145998e961b0a09cc79d0f3e281a029ca130ffa1e844e887990eee2dac5c187a1027228841ee829108be0f2c02985451c821fd432a859914a232a2537c2911b0e0e2a09cc5450e1a1a4442d8a6f13a625d442a8e430f2e142c32a8b73160a04e2537c29108be0f741c583cc82731fd40e9877880a70a442a285d10272130c387859b0dde27cc32a8699001a014c2854a158e1a1a4442d838b0f2d18d631a8982941f286438189ee92ff119c1bd83d48943128428549058c461f7a3bbc7771331213e53787690fe11dde3d08b6b0eee117c4e847778eee2dac2a18b828ef303140c547778ef21dec42780e30b861ddc48287fd12fe185420f8b86920b284c4828777109e038c1c387790ef61afc4c18c15072124165b5884f0b86038c3d0879f0f3a1e644828a111406273450a845f0e4a1fd43b486550a1637543a8840d0fb617fc46649058eee213c5078779130627bc2de8a9f1209283e711869d0eee213c2e180e30ef21dec4c1860b0b7a2e1c46f841b154e0e441118e1b18bd1dde50987fd1442283c42785c301c60e1c3bc87770ef610f43dc8a190d7e0e4444c889714e629646e78d450d55283e510843d0fba1f7c6ea874b1bd5213e4fe8a130ffa283c5108a1312ea38944c180db070e1dec4f786bf109d38963ce8a1d0b9225d41c3877b170615142e8894b022e1afc4c180db03ca378c1c84a0f96d638fc51087a10f3e1e743cc8e450b9238945074e459c86284450189cd08be1c943fa87690caa142a507c7a10f3e1e745048545143a1e64348879713de27444c1837b008a277c2088a0e9c8718c43a887da9c831da43924e258f3e1e7450e86910e1605fc5048ab10a8a187c7124e3f92ea288271ec6af0d5938ee254800c95ab0a4c56a4e3989521602711c79d1439349e38489ee97071e7c5044b259a4e1c92507c77b170527de3bc877b13ee388c4fb8b25141d38de2f887f09c6b070c0a74e338d22095c3604a578caa295a718c0c50bf938be10a8296964b17045924aa981962aa209ec13d0b3535ce2a28e2494bb29741c6405380a612946b94e2d8bea142a506cae7141938ae01284b49c4f1c347134e298af200bc2bd4ca98af215ec5798ca89c4f1a4457388c91b292a8605280ab05a5213e550884e9c4b17445164e23953a2fca70fca191c3e27ba710c0a100b936062468d80966f2cdc3564e1f921627f270ec02f0715386e6158a209c33129c2c04aa195420e42592c48f1649385e1b98cd09c2b045c1e54e13800a23124a3c1fb128d384625d85909c1f2a9c57245e18bc20182706ca5f0779367e6cf84049afb0f346be83ca9ba308e46e84dd39ba60e52705c1010759382607e8b669c0f086c14b4b8383ca2e0a702c12d07a1380e11883949c030dcc1ed83a6965b1edc5964dff885e0e9a414c049105220526fec2231a8537ee13d83b68643095401383209bf3094c5c24aab86d62aaa6fbc3950bfe10343f14cb3886e30dc6598c2c919716fc24788cb0f7937d611c82ae9be702c41de4df1820a330a6e3cdc7112d37be1b7811b077937b611c83f3182137ae311850a9bd30f8c4d44cd5884e335403e8036995b070c0a543bf995a27ba1dbc3bf0ef60eda141c43105ce0e046e58bbf0505379e4c8870513f1379610088409bc72a840a54de18b5e14f409085949bb71e143bb83b8863f200441242839bb60b9c0048283086228843ab88fb063d376e2188ddb0c75377e18f831b0e6e088c35546bf93321afc4df44ad849e1d542564ddd86c62d526edc06d00f937664cc8a191baf1bec50e4dd58fba148c3ef4aab889e2aaa6e9c0e512350a0e2188189160a0a0a6e8cd410721373e07185629b9b03845984bf581a22fd26e5c4590805115622a84069b9312c44774dc794b21c7a6a5c48f0b7e352a0cbc1971279079e0f38dc5807e053a490c0811241370e3a0848f191d2e5e49e8933154e2d5e5278b5694eb10743a0823f0f7e2e5c53a87d89b831cbc2014bbb8916121419c80a3177510b607e842c9b7f08dc11388089b7b1eb437686e90d32) (ReplayFast.packedGroup 6 0x146429b4d118f56344257bc703091e352c57b85689d73195c3fa4c29985223d275bc46707991db63b68a1c9d6b1a546244eb386ca2e1a357c7030f7a1abc6a54aff95e61d4457f4eb186c62742757cd4113b531fe1b989d08ea71c2437f87050ea631fa756c7f30fbe235c7504eab81ba260a399c73306821dc2754c22504253a9e220896c9d4337547504ea58a7e158a751c54314253a863ee8e9f8e56142a74ec4030fe637543ef87331c593a6e0ea85f90cb532b60de8cac9d0b038c74285af1d3304846f14bd997b2287256dc5f915b51436286850a9d2f25ec3f94b1b8f622c6a687c73319691256070849486e30dc416d846498cf319c34386ad1a1e1aa23e1c7c30d79246e404891b0456268a633c60318cd290e4d584411486394612f8a8b09ed38f63c28e3c99bf0dcc1ed8b2c8503337c498427f87720eec140827f16b513de006824d1355017625384f709e2029402e80230042325a2b3ce510acd3a56397840896a3036c5a845678ace1e5a749c223072921ee43d82e09a23048453289a51a21397e06d893e9a2334445aa4e299c522b3272ec4a70e220e8c72f8c969c73040c71c403d807a3972748ca77126e2492747c05b009e1472741c10104ca0ea26bfc73f0d510f661ec87b51afd38fe21783751aee0f641d283a7135200b405d800c96d7031c5b54d2186d61f147418aaa892b12542b44ce98f5233a2466c5b911992f763da8d2091971c0c4654a158f3a2852386c7b50e1925c63d48bdc8b5316a44b84a1f8f62287a049c7b50125318e3db8c629c47145c28c87e2906f1eac41b46598f5e1962690c3dd1c45285637d8d20839b075c0e649cf8f6a2852427c545109d1c3638689ce9b2709746c9493f80a624fa4edc05313b52f7637d8bdc96a71eac5a94cf38f6a38fa049c37d012533863808cf28b571e9c2d54bfd80a62ff2215c5df19c10c76215831c9b570f9c6d54c9f8ba2327a631c3df18c538ce3868e328ebf080c3af44ad8d2a12b2378c0530de130563d78c1492ff1ec44bf48d98f5a2362304c7ad0c11386e34e8e1a9bd310dc6f44df9886637e2704c3e51c1112d629084b49c0f0cf47034e8d86d20e3a700c37b085e0f6c7008403151628e451a4e8b99360eea744c117174d35b61f38d6c9d0f16b45044a938f6e2a4a742c36317e536963ad872f06ea10247248007001602ec6d24e8387ea0a1610882849d0301141584e7f91ea191273ecaf3096d39ee02a81729b37366c50e4d6d84a635b26d7cdaf146a37fc05f86f9805a00322d5c6f90b5539e605d840a9cef14f42d685629ceb2c6c0064b438f6a2d0a03bc25100ed28d61ba8a349cdb03847364e73808a1c241594e71915e237a737c32d0dad39b601d81509cd7150431e4e69892615a2733c6930d792d5e51f8b569adb03f46b64e65820a2a2c1d683a70f2a0ddc69a8ce10019398e006810104ca0eb2705ce0b001939862538b2f10d52db62538b2f16d9397e08188569cb7396c5d34e5d8086297a72dc8bf097d2af64d48abc9cb30de407883a88b331a4c2cc4ce38a8e338a72bc9150a1532ae6558cea997303f44c14b4f8dee2d3a106c20d05092a76075849919722a742b44cb981d632e272ac3e7157f26a455f825915792afe55f83a49ca71c3450e4abf9c162afa641c48d190539262018e490811394634c8e4f87021e5a726c0310019392e29e8541025139260e9818c9473040451c4c2182023082535c38314d510b61ba842c99d309ec37f86db151a12e46744bdd84f62f722afc55f0d0e1ab2712c27b15550c76126831c9acf08ec6b34b5384f62d4a57dc70b0d222bea709c0e914a912d601584b49bff0dd46ff4dd39c2612fa526c499149936fe37786e9042a32426d7c3750f2d359e24c86ac9acb123c3ea4d358a3a00c42be4cf5847e0e52577c70d15ce2bba5edc05b094e1c4427b4bcb81960bfa5e2c7b7141129763c0877d14b92e0e349873485af0b5c1104b6b8bf61542597c26504a22cba4b5c96b06d234d25a0c26504a2129c597c86900192b5634286fb192528d621783a49453294c4be421b86f6086a501c2350e3d27365588a2083f30a3416541ed809e03ec0fc81ed02d107e602a81f902d126b651f8a4f14510f5619e8dae843726b41ea821b080526b61ea8403067a0a624b8c60b01d22f124b5cdbf1ba60e324b0c7b51ac923362478513149e2f2c59748c9956228620e6c083039a05a4030c02300c11c9637786ed0d2e2d0226cca9d0729024e0058ad480a71e740298a1c808f1364049804680a71e8402989d08cb3254c0c0c1810fe9014e5b5865900a625bc5c1845f026a1c92427c1350ba6359a3ccc793052223241c547259046266232ccb6b0f3e1964392845f11991c963928b6b0cb21e84029879911c225844e9864f0bae081c5ed80111392329c42746598f421c9432c89cd0ffa274a32cc79f0e4a25c4029896b16d60e1c3cc845f07be04d46318dbb19ea0f2c564837f052a12142448e250fea05a432c8909146a111a4b8ca030ffa282a4b5c96b0ffa25c24c2c9ad087226123dcc90913551c963d080530f7225bc5c189d116d634fc14f83870ef61e6422f83df0e4a391c21d843d150e12241a5835f014604d46dd83cb02d205c43c9837f04e21b7c06585d31792045411189a7146700bc360499f887625b24bbc40d12da)) (q (ReplayFast.packedGroup 6 0x36fc50e4afb95f6287264fcc9f143925864b08a1c99cf339c50e4cf399e62872049c093143904e6363813895872b0c50e47998f322872537ca6f1439208e4118a1c95932b2450e48d991b22872304c6091439273e4e78a1c9c4f38cc50e4bdd97ba2872386c70d1439185e30b8a1c923f247c50e4a0d941a28726ecce271439375e3638dd69b8f1b1c6ec483d907a28726decdbd1439058e0b18a1c999f333c50e4d3f9a7e287266bc6c719ad32866508a1c9833306450e4c5f98be2872637cc6f143927ce4f98a1c916f22dc50e4b9b973628725c6cb8d143921ae4358a1c8bdb17b450e485590aa28724a5c94b14390a5614a8a1c851f0a3c50e46e78dce2872145c28b14390a4e1498a1c8987130c50e46df8dbe28723b4c76914391a6634c8a1c85230a4450e47ad8f5a28723d9c7b314391c3e3878a1c8f6b1ed450e470b8e16287214dc6c705350a6636382988ee31b1c3b8429d8d8e0a72379c6f314391bb63768a1c8dd71bac50e46ef8dde2872374c6e914391dbe363876e94571b1c51547758d8e1dd2372c6e514391b8e3718a1c8dbb1b7450e46978d2e2872264c6c709911c5636387148e271b1c38944c78d8e131a38bc6c70e2d35de22c8d76932f0dd4211899695030d8c540823f1b8d347e2e186d51a3d3c9611889da9e4708c437f8d509e43121c242835907d53c7e3018ea49e3b1044709451b8a3614da6a1cd4301220aba441c7af11052a560228a949c8309843498e408cc722d40908662877f25bc4cc8a09077e274278dc0bb04193c662df8d509e2f16fc3b2481987d210a4774848506ba01f227fc741103213fc5414f158fe61fd4789897b0806101c1c18ada9e27002c1c08adb08093c4620f861513593c3e02d813511a62ba454349e98f6227a2786ca870c8515c62b8857702e53c2e04784da98e710ec639415b950e056c5744bdb8bbe2f6a121c24316753c2621487de91a717644694f07891612141ad807c9e0b177c72e4f038a3e1d72780c36508260e3277fc3e91dd106063d78b1303013bf621e8746919b1c0c6a088cc9ae310a46b84d7b809e35ea77dc5450ba615ea77cc36507f12d462e3804516a1166622483ba8a1b166443c850c9d2b0dd46e54e3f8e0a3b62705ca651632205440480b782f202da656cabb0b3906fe08e893d104224c44d28a65029632b40df8a309b8b078c6e24e01823a07840a5454388b2150a6d1c2a70299115e3c587f4834b0dd46ff8a3508ae069474a8d9e9afb020c0518da299f726f45f88cfb1c1535de3d787f284271a2413982db042526a656789a9001a096408683ac87ab0dcc7008d77080638fc1ea8d7c9def122c242845d17553bd630a8e7688ab10c422a81b697bf2f345ef4ef38a06315236ac79d0dfa12ec36a4aed8a2625145764cff99fe1ac2778c7ad19cd3a3622486f09693140c36140cf819e3a32593c05b0e1e0b42348c691164d0e461128233149508362fc8b48802b0484071836300a6235446f8a65134a2a9c4108ddd077a2e9c1c8814d029632b41968d1b002a023c5488081097621b41064eef80a60d943e2863c9ddb0974026454d8a9a04bc2d04cdf88be337a775c45f025a36ea774c48b0906080c03e4be78f8a0fdc232817702f22f9a6b1cd611ac539464d584331ca20eb2094c3bd0772070c0944ee79dce107c4c14ee7941218044b74ee58b6e1ef2398c7310fe532c60a980b919613a0675e838c87e33974388885b07e1397e0908e5e966f014c3cf89b684d309a410a86168543338c285420d85420832473c4bb11cd2776342848f0e0e2cdc4ee4d0d8f7e18f2628ca6518a222ca602c1210a7a24c44d28595116a24f44108a65077a2d54139827b04ee071c60284bf007e343445f4e0d8f421c1453d8b589a2b1c143de4be386d6313c70640e181c22f8a688c7011d01281e13d8dfb12e20ef41988d148dab04844d28d110daa281c2cb44cf96b2225c52c881b0e0e08e43428db513ba133c3564af595ea0e4a57ec37715f93b8e05d8404906720cc3ec43438c120d0c46c4ee188061ccc3f94edf85ea088271dc57b0b02152471d4eb794a61f7a457c7b11d6d21ce118836304f621cc4d142d786d622bc45383b907ea09c416b4edd88521f724a7c365047e103c1c64455886234a4172845487f7253c46c8217067f0fec19f82f09db728fc4998ed98b921ef2175c5cb05d5374e43a8a0098871414284875a8257001c005812b04da03c40b445918b5a14f462185910246374a76bc5930b22049460248cd8e0616e62e589da8abf014c24785b90e061ef440b893301ae03ac289855f11992ea61478ba89dab2ae44354ed3839604fa0c8c5490a8e0642768c21504320f320e2c44d038a1bc2767c79f09761bf436c4e3586e60f5c1e6492184720aca0dec1bd1c691d9e49087669d9b16dc5044e978f623a5c4914ecb8a8e142a733c74d1ccd39e61c18e789d9319545b94de39bc6295274cc5230eb934c610c83848c0f0b641fa46019d322952121c2431a61157e30386010abd3b1e3de8a6d16a9169618484df0b49140602985c30e06123c3de850112652bde38187bd1266293c2898af69d8b17dc32f4ac195821ef26aec0dd1ab93b0e37a87bc814f029c05082d289c7169427184c69d8335d473b4ebf8d9e1ef2734c6071cd13af61b1836513890cce16c83329d77) (ReplayFast.packedGroup 6 0x10441c64883927a2a9c4998df716ad1256309849490e301f4202484385220f2a420c3e900a6112449f83b9022e09c42308b13150e01540b882d30596169c37a822313b51f4e2148efe8f83106c67a47498e6e3b7238ec74b0fb51ab609883ca8abb0f845a144cf9356267421c8d90864b1cdc5d28a49144103ae0208b7081af26945338d828123121419b81cb1075010e1c3869d0d7e26646eb804312160c92021c9991bae1a141c3869d0d7e010c4a684cf1122225c532881b14b2359c41440439332375c1c3869d0d7e035c021809114ee22443e08896808709ec342836300a6338424789dd0d5a010c481890d14ca299c43a892516a628040e18327108604a2048c0eb133209ec6eb868506c60e1c34e86bf00a6157440d8a59107228046fa882918221ab45e389710602024444f871d0a2220bc02487d3104e231c3a4455d81d626646eb8685070e1a7435f8053114624e441488710a261ab42ae87bc905309ec1b18053077a24940e18a011bea0c9c04888288f832664532892514ce25c4198827b06c6014c1de81c31bae1a141c3869d0d7e206c52c8a011bea30443568bc701221c74288863d0f821d9a192c27b0d0a0d8c02980e317fa25346da8bc9024204744488897097a299c40d88c5064a37d401f8834902312e42618de114111d5e7838ee903e62422350c101137a003233ec35d1759150e33e8a128507002c17382831c910c3e01c830e88030f945a643418a8a1ecc3cb433d8b9627ba187ca23040e1fec179ca130c4e1f7a172c7f91441081e5df8a208073277c103801508b2168c01c8dcb080e1e3c3ca838107061fd40068adb0bf2042472b403988b200e43fb87f503431ccc3d6403988b200e400a830f0b4617e40ea850b0a46147c17289410b022b6c08581a101fe121419e848685cb116401c8015061e075420085a306820b942ee8671090a121c19a8bab05e60fac10b8a8f1e250d0622c8015061e17e42008a131d361ebc2a28d771daa0d045c6897a86831d5c74e430f88b2168c47c84050fe60c3c1c087df12f628841728840861f148c46b850a802b116401c8015137e0dd46e0830f132a148c716430f88b20dd46e08e95132e27f44e886a10a8628245b582e50eb23a643ae8b3f0a32147c4cc830f010a0cd41a08d3f0906121c3fb84c907ca080456d8671077e001c408430f8b5a1e8453e82f3090a19f45c683e50c821bfc4b787bd176a22d2172c30f05ca22ba350c841144100564fe8459007200544c18cb71106288400889010c76003403884550306242442082010d412406510838708b21ff450982010b461214243875d0a4e14640db81b90d0219f40ea81650679220e22c85a30fbe0ff62918dea867b2eac1f5401588b200e44e8819301d20cf420f841b144226ac61583fd141216b47068999171635d400a433d81d2064c1b18e13113229cc19e8a2107fa3b0450443fd88b21ebc4418f150caa1d5a103c9df08b200e44e8840d084610a421389bf1442260c1b1820713fa0cf631f833d1411081e4ef84291442081c19ec5431081081e4ef8423137e116401c89d107fa10a451084271306109420687e514120cf43fe896f0fe6284c39582070bba3a643ae85190d010ff64ef84291442108c4df8459007227441b18053084e260c21289ab081a1f943c687ad0f5e282419e896f0ffa284c103863f13fa17741fe89ef0b661784791893d13322a9c1f4895314aa12240658357122a14dc5d7463f81d218542d6853d170d0ff63f289df08b200e44e8840d084610a421389bf1442260c3d78a09067a25bc3fe8a13040e1e343c784250eb217746538a2d1d320ff469245e18b662c821fec9df08b200e439587f713be0ff4213845903aa2b6c0038e79018218fc3f989df084e260c2148a21084626fc20689d108b21f943d78a090cb60cf44b78207091205a40b68bab0146178231fc9df0852288421189bf13a20d8c2138983084a26ac20684590fca11f46bb88d914120cf44b783e9133208c454186ff1e4609ec44b85a7103618fc0b5433d86c6014c0a380db1cbe04842db8a551dce22440f181e118a100e61bd803912020cf469249018852288421287b1067a248c65a8d9712fe0f7c3fa8e970ffa07640058a130a8604fa19ec4270f620cf456d87f4867b1ec41bd80c7018225fc3f98cbf181a1b8c3cb403984de0cf417c8039144227a42fc8db08073240419e830f00722104457ca7d0d410cf619e826f12020dec6e08cb512fe07442a18a13115e3a763fe8a20915f0dec3d88e9c867b0dec1ef88af1b82240465a833d1e192f9e20a8be6802b0fa41f1896f137e037400a8c8c9e5b08d44654f2b871604d41ef8d6098ff014c3d08c7f137d3ca62e187bc985f12f46174e038836380a5efc875104231140228bdf02993c9e511864d8c9a284a2dcc40f06ca08c438485b88a1b28644fe848d0a1a127a778c42f0fbd2d7e06d841f14a904f609e85a0943b1034551488996be1f623c0c7810f0e0ed2363c6c711110f5636383d48e671b1c3994343868628725d4cba9143909a61348a1c8d231a4450e4ee19de2287276ac6c71dc12c9e5938a1c9cc33b5450e43fb87f62872606c6c71819138e36384e295ff2bfc50e45678ace28721ecc3d914392d0e5a18a1c9c67398450e47258e4a2872577caef1439086e363821a9b7f))) (q (q (ReplayFast.packedGroup 6 0x2662466c05b0bbe05ca221ca21088626fa436c3dd142621b40fb8bab090520960a58e570299200e4018824876708fc3a088cc865b0f741488bdc811f0ecc19680db14aa22644268e01029a378c04788b281bf08dc06f894c9183048408e881516b62304617409b813e026c27a40cd84e623e45f280cd029e078452f4f3399363a2c1dc811b04e62012798ca8702e53cbe64086ea96ef014c5bb413d8f2a0de409e4f2b81b6107c02986150b863c5644d8f289e1b1c441d14d4b87c6234621b89a890e32eac1ae818310e11a2607e8f0c81ab16fc381848f0d52352c3588c750f061a2400c80d50ac20014302861311a10f6e2658d350ffa177200ec0f1025a0f6a00dc01d00360e526e5c3e71b952bbe31387da8e1b1c340968aee9e2708fc6a842818dfa178425d82809bc31b1c6f08baa9cc70f947314d3b8e961f741fd8c5e9077188c4dc40259902394c12d86c1004a00bc1f38d7b156a05cc69d83371075398e4ae8a8b1cc53c3e145800c9e1b07f40b94eff8cf6145c33f4c718c561f6a581c3e306ea120c2428b0317552ed621184591ded2986224847708ea05c40b98117074231c41e041eb83d62982474c46316262eac104848a90db22ec1048a128bd70dac3e28bb507ee21b42f588e90c892d1e0bc8b469def0f8c241848503ee2eaa73dcc5708be39ec6944ee9898a1ba22cdc64f0b353b9e100864f0a8532be2618718887f10fc1eb8cae83431fd420181a10fed3b5e0fb820901112b8e21b8e54956b320412d8e5315c62ad276ac23f16b93b0613d80450e0234445e68233069a0d3c5ad4eb9884e3ad610084869d3719342854e978b6e27d274ac61b0c56142a6b4c4a70c5235a24cbc083132d3a1609a83df110205c4795805711762cb2741c10507ca05b26a2c10507ca34d40b98d4516d139ee14a8e349cf3192c2cd4e618a8e18645164b09886a2c2272ec3730f6a1e5a5c2c437170930060298365071e22445328c4f18022d547428aa30896395e0478c2489b31aec35e848d044613642b44e39988a2b5a0cbc0e3032e3ca214cc215053125e61c6839506ca25e2719c0070016099a716cd9b05222cf42624c37886e30da4bec79b168a38924bcc9d701d225e24acc97d17e625625cfc087173d356e0c9810e87631e141d886d8940f14cc27941bf927a20844988a6714ca04840df8a07029932be657882a8bef17dc3cb45fb8bf61e5a369c9a514ca1e842e1853d024218f42ca86d3077915de30a8a4f178e15a439b8eb485af1ef416b893c8143096c589835d08c2117c1f18eed1ab60b5414e80a1014a37a45d686950d822a5c2bb85751d3a1a02708c35d06ae0602702c3e3086e2924241848506ae230c60687f696cf032c06e8b67130537de0fb80889bd714cc104867e9bc3194c3fb4dd7898617542784dcb84b639626cbc88102d932ae2a28caa92f7176c4bd4d938e1632040bf40a98cf602a433b4d9184b204045c24d8390f215f432d85dc9aef0de46bacd9300191976671857b0cba189a6b8c64f0fe1358e4c388810d01281e3d48a069a4310543c645918f56164213fc7a904fd2ed62278d20963f1eac76b44ff846213fa36ac5b50da92a563d38bb48e031c0454a4213845a084a31fc41f0c7d2a3e1f48b1e8b8f177c54740eb8b8e03aa692c7a71c2117863d385e096a70fa45a9454d8bb2153233ec2030cf934661ef8f0e94270f7477b46618bbe38e22f1c6610bc518e633086388a73198429c45358cc214d232ec6610cb9196e330865a8cff19fc50946798cf2284a33dc67b142519de33b8a128d031a045094205840a284a104c209142507c60f88a1283eb07d450941f783ee284a325c64b1425187630e8a128c37186c50946198c32284a338c6711425173e2e78a128baf175c50945d58baa284a339c673142514c62988a128a6714cc509466f8cde284a336c66d142519463288a128ca7194c509464f8c9e284a312c625142518b63168a128c5718ac509452f8a5e284a314c629142507f60fe8a128c5f18bc509466b8cd6284a2eec5dd1425189e3138a128403080450945db8bb6284a478c087010623c2686c74b02fd33d63a88c1899c31ecc26186ee982729dc6098970976b33845da85e09643172c5904ce18b66384265ac36513b51d5e2128756911b0254446835090af129c2ef8856994f002c004810e98430f946104c518f5a1fd258fca87051a2c7c5744c4b8f66130c6784be786fe38125eec7b51b2d2f1e4a28a4f0842185444448cf919e0ac401f8814977b0dcc1eb83a8975f1eb41498c4a975b0ddc12483e307512e2e55b83a896e31c445804b6f86d634325a9c2031cf52d365de81ea87b70dcc1ed8ae90ebe2a1c45d8b6f02d12c36387805b17b92a3e2538e5d17b6092c12e84c9001a1514079857c94fb10743a08a8093bb026c16a48fb99021e5a22ac8fb12120c340c18454932f04c46b1497f8c2a370a4bdce6101f238ca2a6c4c30a99249e3d78efb124e294a4a0c3db06e63a0a1f7c3ef0f7924e62e8894a92471d3c17b831a922b2c4c75c808892173abc35885a71a3107261ee84291ae2114c137848506ae07223c6c37117cd15ae1f487950f1a15ac2b7890b02e6015445d8b0c92171e343ca8a870406116c58643f18bbe0fc2480ca8702e123e60a8814d03c62d6a463c6990f6a0df43cb48af86ca) (ReplayFast.packedGroup 6 0x5647ac401d83d60f84144801d026a1edc59e824705be1be200ec1eb003a095409680310df200c400e8255025a07ac7a7801d16a60f840f58255025a00c4726815b0406132414484e717560b4c38984f30a7214142b58f5c8063056c00e820309920a241f084e7175600c42a981eb0012085c10c824b049209741e28b5308b636241a4876f0a0e12dc29c84f284bb0a241f084e71756056c00e825502a60b1a124c1eb04960a241f084e717560ae4169415b85120f842738bab05a607ac101815b04961c4c1f081eb003a22040b98255025a00c42a9815b04922f041f0888102e60f4c50988bb035a3d1a0adc1eb003a0f844408173005a2c7412a401d85120f842738bab05a6080c0f5815b0786097400e837f025a2f9c574824707960b8c3c580ef08a61dd41e389870e26095c35b82f10e6a16ac2238a12878f0f841e1825d025a0dfc1718f5c878707ac125815b05120f842738bab05a6080c3898987058f122422f8f5c84bb056c14483e109ce2eac169820303d6003464e825d058e13b4389428983d60ad41f0828d150e0a241e38488858f00a447f4289851a2a1c1448a128577117c511428983d6091c1d082c707920f0c229845f005a0f8415a82bb051200c42a9855109fa2d8c0f583a1178202fc22387971eba1acc34985ab9d2a1f6a2a8c28d150e0f8460f8206858f0f840f5828d150e0ad42444031806227f42a88a3703d60f84163802d048e04c45d5808905a60f1c4a9455183d60f8410a8b111756139e22e86ac858f0b1c0064031840607ac1f085511a3200c44fe8d4909ce17342d58f5c8b9b080c68c84c90bbe13cc440853311760f4a12ac3e104a916ae1f0845f0f6239d2273c3e11a92177c0f58e4d09ce16ac7ae845f163516ae1f088810ae21a02018c4c9006200b44fe85df0cc215745a984f30a2e14e22a8c55113f915ae22f83e11726122432d88808aa315ac1638551001915ae10181eb04ba1c4a2aec8810bba05ca2a8c1eb04960ae2163c12d01e6091a15cc713040509565748900848f0f845748a8702d107b60f583e10572015445d83ca83d707ac504856b0aba178c1f087a302e21fec2eb41eb8aa2288c0f683e10406091c2ae86170bc61e8c0b481710ce61c342ee82c708a60a244ef89ef03d6007467741ed8aba0f8430b85e30f4605a4144828d03d907ae4c187c50406185c13883e10bc615743d181710b4e284c12381690ce61c342ee82c708ea0b5437a82550a7a1f9c42c88ad019622ec0458449081a051c2d587850d1a1a2c23283f702f605dc0f582d90ff226ac21d8a2083d720b440e8ad70b9a218430981eb05c11f9e25d87a711ca244c69287e70db516ae29e87a71d9e24444178365137d09563d183e10aba178c0b8867304a90b1e065827109120f3c15f82c713de27f42d58a18858f1e2c16347a38c2e15741f08055057a3272386c05b131d19ce2a88f5c8bc7185c14685e28c2f157450983e11eb62eac23a86ac8bc704c41e38953011115ae2a88a228abb2f9454743d387c20f4c2444551848e287c22f895287a734f45d543c5950e0f845a9885302d90e4e77a8982858f28cc6d641ed83da2d82134c5f10cb509562ee89fc848f0f84123825505962a3c1e1848884ab091c1bd83730f1e0d843c9820307c22eac1e981f308ba04c413882bf02d2095470e86c10f3a032c4df89df133a2864207823f0d0a28ac1c9889114ce237212acbab03e6091c1f0813102d2032c69e878f07a60afc3c982030716040c07d802f0d82288c3d18373137e0dec1b0820313be26744fe898314321f14207823f0d0a0e4c44888990c7a29cc29e8a091a32175c59989ee848f0dfc69b420387c20a4467982030596013c02a838b1941080e67983e1040601541638a6f1941080e101801d1475080e4118203010a1c3414887b507c20f142ae8a9307a2117c0968255048e1a6413487730a121cac2a8856b065a0f84509844701fe05cc7ae85dc8ad71ed4673856b0fb515462a888c684ab0a441f083c51526157422f87b507a204b4224882304060214045870d19e60cb45868e4d001a003c016802904aa23fc0b985e30ee6141c2848535162a177433981b313de277c50c89bf1412288c4fe89ab13060d946968e711a41178e10183e102e61c3414887b5161a185c34b85e30eb614d433987db040d178e3c885170a6215fc2f143c586fa0dfc411820307c23d7c1e286f902d13d7e4a988238f6a328445d8793104604c409a8089175233cc1f0848911023d763fd8a229eb70f841658a8f1eb3015464e4f578b02368404180a502e605ac54d8efb07be05127aac42905e53bce77989aa9ea728247a8c5cf0a8a1ebc2cd41f5840a07d40444c9591da32527a7c25d00193d3646487da9e9714cc0444f49840a14cc33f4f478a661a027a2c05309b21bd45e14f4384621c244ed4f418a8619ec4c385369e7f11a47514e458dea2ac44a686bd0d8a1bf43498e4513dd3cf631787de98a331445114f3b8ed2288a79cc69905163382797c2710dea1d8436687b31e5d3cde476857a923f338448f8271022e2dda79ac685143117b637a8a2b141e17542f64ee38b8e28aa72bc5dd0c4e2a6a449c987112530be0fd898288ab260c4d5845513bd2f961ab8a868beb10a43ef8edd0bea23225eec0bd1dc52dc612e8b70929b320435e48f99ca6)) (q (ReplayFast.packedGroup 6 0x261c0d7850a81eb1db43b488eb11c62a9c5278f01137e1eb464082a705ea142c291851f0a4e2a74360896f1572357407a898285eb06bc64384df15721b02153cc8100ee25345d18c191c9a321c28542a58f5a277c01c84590fea193460c850a84ef2efc640817f0f5a1bac3b4876d04ee26ac3aa850b0ffa1c4a13bc7cb05f23a643fe85db0ee907160908d0b1cb501a6693827b19022abc15382a505461bd451083a313fa0ff44b780690ff6048c4df81c50e6e386c3a58e950fbe3c24206843d13be25e42c78982838b1fec2d687db0fba17fc317840d1e8a03a44c1406984f633d464086f504e2288c3d686eb0ed21db42858069137e2bec6438ab90d8212ac0068377112a0bd45c6842f1341048e21b8e6280d309ec67a8a230dea320413887ad0dd61da428585e50eda1bbc25c8aaf074627f42d6853d0e121e8415282a304ee0ebc4cf85a5122a26ac39b80390116103c5728891112e29944d28877163e2e9c1858307038a048c16e8a5f00d22b5a1d1cc81075e05fc1d184a7156221e42a38713005a1fec51187ad11f6159c10c839f143b02f41c243fd943a17fc5608a9f1446038c06e899f137e260c69d83fd149128764ca87df143a26fa560c7fb0bfe18bc7558a9f9cee2a7c3474aaf923a09c413d870914fd23de06e8a1913062d9c5848ab88d1f04842d7814c8c8b14f40908b550b5e2f822c7c891112e113c4548877155d069e5658b3b034e203434787eb11ee3bbc2c78644955f0f1418540f5840210d407a4a9d930e07d4251852f153a13ea552c24f135516962d287da953b19fc32989f6835f19340d74a958f5a1bbc6408a1895271a6400647a98f52345a547c365082236ca537caa71c05095e12b89aa94670fa44614a2985e211a43fa49598f322d0a461c8810911025e04b8f0a916f0dac22784648e0f307c4d545c19c5a0a446ec40198e0e17042478a4f0a26373400c85608e3b141c2848d990e3a10f431c449b8ca6126a409c52b0a851b8e5588aee884b10944d544698ca62eaa0eac4690fea1fcc0ea87330815096656a89aa835f37ac0d741a99412029e4c18db313f9013621b8de9014e1eb40268b85074e096463040a7886e263c5928de91c0a2c4c230829d014d013621b804d074a09644c7899503522c9452485231bd23ab455b800d1626118405f8209014e0a743cb86390dc638da026c437131e1e3c1cf8813009a33f40108b13197e0b5446187f490270de46f4800c8be737a421b8cd11aee33222f8c3e9131e2a1c23083570905169638585f30c3e17c430d86230a1217fc6408ba30d7a3b743ee848d0956088c20684370876204c3d688d711f61124589836104320e1413380c3017a16943af8a09116e272451489b51cbe259a45bc5b10a7a158446a88df14ca2a9c45b89af16aa257a45bc25512b1204e38585091902204c45b8bd919c20a3c3b948138fba10dc2068c810e161af41118edd0c3e186c3118813143f260c4e889bf13fa28241b58254942710dc1f28881090926e621d89aa931f12142458463175525f665189de9227036c3e044db884a10ec4f040419276219449e88210082136c04b814e9203173c55243d5885e0f5247fcbcf0ac123961988e6e91b71bfc4be4303882a1f146ab8371168d067624785bf0ad2237c46d885f14b2359459a8241045a1d0c1818b47033923760298f1691a705b46d4816e915b092c276488592ea27f2430c3651e85216639b890a90a71fc43f984630cb508be54e80e31e52065c499822f149e3a945fa8e6914952146297850a905f1a5c3ee8dd50eb520665f28818904717543278ea31bd62c4a1ddc5c30f423ca44988a6507760d845f78d40903b261c44081728fcf10dc17947d18e0a1e8413d8971180637bc25e88bf1e66201464d833104520ef46a188c08f472b3c006478d87ca041402b8f308f1712a4086857c8eeb3b5c33d86810ca63d2a3b7c5091b611c8e2a285cf0af51c862998f3e8e27176c73046f98e461c8235bc62f1371033649e8821029e05344988a6506d6313c58c83bd184a036406644b78b9e12da356c6951c9d19ce7ab86808cc336c43f146178c822a521a4c7af069100663c185411afe319a009c01300320aba309c36f1be5173630886850d52359c3e885cd18cd04ae5d582c5025511ae22c8487196e3a8c0a0cbab0282194c235460986960ac22fdc7a10dfe2b042f1c7a10dfe2aba2e6c36f1cd516ae3848c308b5310dc616456b93ee234a2a8c53d130e021402b820318ba05ca22ec881130e3a14242848b08be117445d80ab1e92341434045398ca6150a048c09109050a26148870f051114162148dd489372eac178436980a615fc2bc80cb0b4e2d2a1b3c5cf19d5006e1c68d33110a0d9c1b4801b093513f63878f3889db1a5478644e784f62dda25bc2010c5233ac65585150d010f8630f854719510f4e30f8850879317746cb43c783fa1774314867a878b019c03283c386d61e321a9c50f0fb10d262e78ad085e30bc46fb848885e3082424442df8912120c1008446858f16bc3a08d8e85730b8c0ec89e885130f7422e88bb17562e6212ec5fb0bf909562d480e9160d092634c86091dbd091e30d8542840702244fb8205140e05c40fcc4b91d1107b60bd817715ad07ae02a820502e1056e1a981f880631bf44f7401d87c200740f681eb058a) (ReplayFast.packedGroup 6 0xf944b88911177e144c63d8258829302d450487a10dfe09ec09480b101be27bc4c38881029211044fe41498dfe037c0a387a104f604a40098a19016227bc4c38363094e1c4c6b48983083e0524252824f13562a0c4488a6514ce2ddc2c686da849f140c12744a58f2210ac42b424f8d86361c127891882931bfc2fd81491aa21a0c4d58223169111061b186ff0f4218fc2d6801113061ef40a489311356299421c89250892121c1aa8775177d052620e8f22816b02d4510401384f625c411c8917154e229c43a801316b102d650480b5137e02c406f84370246286434285fb0b5a0bcc4fe40b58162037c13d86ff053e1e841b1812913de22044c3823b13be052451180b50c4e0bcc577867b081a193460988c8816b1bfc3d089fd016a16b450c87bd094a24f470789aa84773d5421489fd008628643ef817d9b323a520a4c6ff0f42236c712844f0f8a228457089510b121faa094c4bb1a3a178205ac6850bf616b44fe40b1829216c450487fd029217142dd85a701be08ec05889fd0a8a26fc08281231b4e27c2058c23b0ff6052433286670ffa16c42e285bb0b4e037c13d86ff0f42138448b86db097212f4462884713fa28842a283630d3a051c13d87a102fa11044c188911132299400183bd124a04a408b8449016202d42d0819b0f1e1ebc20885f513c513861b18aa713fa2884220c3491b323ada11dc1490b7627f43fd81490ffa16c42e285a701be1bfc3d08441022e04cc09784e1097a22fc11d88a3107218ea11dc27b0dfe1e841de8a8d1936245c4888a1910ea144c11d82af002e1f52270c27b0db6245c4538875077a0edc5bb880106c20dac22487af0fea19543f984e10e663302270c9e1080226c2220c5450ff605243fe85b10b8a169c06f827b0dfe1e8422086db122e229c43a88010f5e168450c81470dfe138430989be89c3131c082857d09c20f942c54801828e286c512861313860f9421b8e648c2709ec6da82390027004c41444418a8a051c13d84b9097a1684462878f0f5e211c50d8a2512e2100448b89c3154e229c1b18b590c2604a21a9c7af14450c9e1f2810515722da20a4c7fb153a24c453286ff14ce2c2c13d8a1710020ab419387a11a8611040a4840d151a070c49e8aa711662b941a9480188820524206823106a505260a489ab0ffa1292296c2ad1a860c9c447444182922a744988a670bc61e1449e8aa708821ff454189ab094b267c510444186a61ff4220449f930610d44df444194420e2621b89be86a7052406f8e63137d0d26206843b150626aa122c4a51cf905265028a9c81bf1bfc3d0896f0292037c76c896f0292037c2e48a17088209ec37f87a1126224f449d8a6514ce20844328def151a178c36d8b0b023a1a0c3468731064e25e425e80450e023b0411182451c360d24624852c86930c9c08e888e848b24c4533827b0dfe2994546896f0f42052406f85c90db624f46f785e30d1a2c2c3be893b10ca24cc4a284410d3a09120a4c27b0dfe1e8409085b712b22d1454640df92de1bfc3d088e901be2efc79489fd1ea6131c41184c881bf25bc47484410d3a09ec37f87a1126224f4499893b14ca299c5538875128a21946f78a8d0bc61b6c58581170d061df434684b9048a172c0a484bd055e22fc111880501be08cc4df89ab06a60d242538db907110d2649683490ff224ba1c4c4a70e26390428543538b8627f2122c6ff04f621d43988327023a208412284bd117e231440288350076004c6344245864e047443a882104f61bfc3808ec1111e011404a8099165213740098005100222f4433824501c60e2424f851106a528b679489fc91d3110434e896f053e0ebc5168a17155e23a42658701098e088c510862714121c5c2a285cf0e4633c46ce88c90c9632b45b94aaf955e2882302c0dd188a158c2f7860515ad2abe4b78441145a2abc50b844112de09ec37f829f0f4227f44f787171e521c0449885fb044629945338683151a1af47608e1a955f110434e896f0dfe1e844fe8a091e5217544988a6514ce208c6748a230c96236c4648a9f9dba277a50bc6ff0f42285a516c5cb0b8627f4474ca210e13189c5048d7313dd11064b786ff0f421c244988f2913fa1c2449888e912de28b454e85b71432240c4488a0914421a1437f862706ce1c8c24680cb0faa1aa45ac82350e6e26fc4d584410fc52a7637f8b38945b1bfc3d08ed9140b1c244984979917e2314402883500262fea4acca6712621e8477248e992de3cd42fd8bbf0b6e172c3fe87559412208c4f747319a2230d465d470994ce18ee4b88a188b4b26546ea86388b470dcc1eb8c0687ab114c31d8c370b520f5c1ea8daf04be2f7454945098fea1fcc3b88c0d0a0e142439887db0c72151432d458f91d23bda2b3c8bb0905155614489588a8314c434042438f0615542a0853f04862bd2293c2650e162c02291c5db1459141672089aa89bf15142a48ac5098a2b9c276427d889609f4578442f88521f7422c85050b46331c3ef43fd940a26dc4e583051325031e06380bb0afd0c2e2ea864f1bd50c1e36a89310bc10bd63ce8b4e854f1eb447d42a58bae22042a28d4485471a5c3d9872b0de632bc37542778e561f7207ac91d00d32abc138827b0dea0a8c0348d2704ee27f464087a1177e1eb437786eb0ffa1db43b487ad054a03d4408896f153a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x304224809f15be0fda07dc42707ba02cc07d8a210256050422c81919eba3cf20a0c42707da3ad47ae80391db904ae213835917560d5c43888f1070235bc76e40fb884e1ff45df820108d500ae1ee80b300560fb4213830f0fc228843fe8bbf0c52080422c8cb7020e050475c402b8aa622140154079887a24146d884fc8057277c1f189bf07ba27441b18053016625bc0c98a21082600ac065838f11222264532884d189e1ff45df86290402041c50481210b6e2d542258824805728843fe89df144203ec1f189bf082602cc4b78629040200ac2398207135628841ee89d107c626fc08380790bb61dd470c8d3f14322e945404079941216dc4d58a2113de13141d98a19060e32043d688d91ca6333c15b86911e061b02015c2010c52277c07d89ab07c626fc20980b312de06e40da8bbf020e28242db802b0bb627bc1d98a1900f2020c1ae809f0322121c2a1857f0fda193410680c5142101e65df80c10a3614e45d5402b8b021a040158521013e01e2083c5cf01ff193c33d40fb86b210e43fe8629040206e403680c198822efa059c3e901661ff4510843d018202ce0838037020e02cc07e89bf003a27441b181fb01fe27f407d80ef0196103421e81ad0346109c1c78a2113be2244532812b13de1c344c38117024e288c3ba8357118504ae00e89d106c60e3c51f893300a6003426585bf16461ef4549828b177e1bd45cd89530f5a1bbc04484c50266194c0ee4107816603f44df801d13a20d8c0658107081a10f423a838f144222445328841177d041e79e8a210be22efa059c1fb0166288421e81070c5e3bf424281b503a62eaa083c0b3144210f4060c5f11eb902ce05989ab133a10e43a340b38ffa03044df841d05f200744e887cb03f602cc2d385dd0bae224c4fe8a0913de13140088bbf19aa17c4076810703562862083c5f1112627bc00e89d106c60a7c083895311862eac1ab86530a861fdc29b8da10a0e14643b888f90d89041e23a8b1300aa1d7c16582d5022e09c437a88e71ca503b61b187a104460e344ed88910dea283c37e8a6519021eb43778271056a0ee422482de818307ec6b684351c12332451d812b0e8d02ce0608a19016626fc6e5825b07520eb41bb8443001a1ff402786888167030450c81fb16a605b40b9801d13a20d8c08b81470326041c206843d0872109c51089ab13be0f1c44f8a3f115625141c6822301661ff40fe40b3871a08ac11e838f0f7e0fd41fb82dd05fa02cc3ec80ed1236180c3088b3a83fb016c027801d13a211242278a2311862eac16481fc878f016c00e89d1009e1bc4093844914461ff44618bab05920b140fec653078e115c54b410783f6183a060c10703fa224c0b6817300aa030400e89d10c1e06ae4f7869d141e103421c89ab1e2616fc2d989fd096e2822060c10703fa05cc02a804f02da26fc6b68435075a14940608a3a820f1a7428b89fd0abe26fc6c5857d0af63a3c2b881ab1af2041a2afc51713fa00744e8869d03f634244668117141e27bc5138931127a299455386f10892157c4d588851daa28822afc439128d145e34e81fb02da05cc08b804f00b6283c4f78517003a274228bc517144e157c498823f14ca26ac4ce86f10872307228bc7fd137e110c55e44fd887a1f72177c69b050e0bbc11044e187d2021c0f98ba089a7174c2a28f3688e320643e9446581e237e218dc31b1355110626187b30e1e13f42a6881f00190e4e1f2843319f505ee37c876681bf17fc4ca40b5869e1d9a03fc53f00fe392a058c0df016202d42eb817b0c9e0e4c4b88917114e3a8c2248dfb022e167441184c6872702c405a817b07260dac751844117710e4e05880b502f6193c3d780df0bae3a8c3f88449068e07d433f8393088302c406f80b50bae05ec3278ea30f5e1fc41a381f50cf619fc28b827b0dfe0a7c3d088a314ca20e449885e30db61ef434184b91ea216745d889fd0266142c2df80890e5614cc38b87c313d50e4e3278dfb022e1674263872113bd08ee2248ea282f705ec06f823b0693286409182068477037c0bd80b1110202d42eb83490cf6081c30d823a869302c405a864b01be05ec103823b87ca220421b87dd09161cdc6d8834b193105ee4df817b01be051c13d86ff0d0a25c411c85fb122e244443a85131bea1f54269801282f70d8c06f80b1016a175c2c1827b0dfe1e84440839314461fe4220889f1146228451f88ab107225442f186db0efa12e411d844f15ca1fac4d586410b3a04cc4848465090e10341a4898507ee25ac0bd81771cfd119605a80df0162175c3d086ff04f60e4c5118441114620e436d84b9114225442f1877d0476113c3f586410b3a04cc44f8a3f15ca0fb4345868d11561fe41b183af08e20c8c270840d06922614232896b10f513861c98a230882227c51f823b15ca26ac3fc8a1912da288211dc7f901620a7c11d44418ff202c414f8e250477288411d89de872702c41b180b504f61e843d7864f0726296c22487f487271bfc4518a65107224c436d84b91ea2208c4f788dd13f909660b880b902e505260438463173e0bc2094c3e518f502d65048149016a096406f80b111021e8437f827b025227bc4df898707ca11044fe85ad0f7a17ec49889330f0a299452783bd022e05b406580fd072511060828b411985096606f80b11102052405a89bf1432) (ReplayFast.packedGroup 6 0xdac3d089fd0056260c0d689bf082203a47098891113228fc53289a514e624cc59189ef104628242d68e7717d61ef42ff896f0dee3d344c381ae80cf01943c7879303521e844fe89df0056260c30585bb0ffa288403389bf082203a444d8a8f0f7a282437a8a2b0dee136438e88c90caa30543fa83470ee1019e4ca843719ae1692032c02b00ee01944df8e9d07c6334421b8a4919b6310c2d2406593fa01dc2dd802b1306182c3f289df03521e841d7841101d2384c7598a8f113626b444c87fd0a7614fc5048b230f7a23f40018a7314421ebc4f786f514561bdc368899f091a1e5c4d5869500ca25bc1f4805b0bb213ec295806703be05cc12c8d7480cf067c0cd866900d6019c0bb8c290c91019607484111c26226453986d10f4216ec305889b0f7a1bdc00189ad1096227c591836b03ca2d940cf801700ca01ac24e827f172a322203bc1a913fa277c0158983053e01dc07f896f0b8606b44df81910dfa27bc0d58823141106b61f184370b1d06ae29e80dd06d610443008e5f1546078c0f0844b0f922a4207fc9fd00ee06a43d089df0056260c44083e90be2050421b89bf1c26224451f8a65134a24cc59189ef10461c3450481170b5a14f45bb8ebf0b2901de4ef81a906d60ebc4fe802b130628843df80770dfa27bc4118a09014225bc44083e900b61c344c3825901fe194c0a240ff910237ac5898a330cf6291c6f040a19aba1b4c46a40779442277c0d4836b13fa00ac4c18077137e0644008863f12de282444085d701fd01de4fe802b1306288430a89df0f7e10640d4836b07c601dc0508ea3141203544b788811186254c5d58de10ca6141c5238f4081ab037417f40a187c6163c21989ab13fa00ac4c18b1308ea035450487af0c9e0c2c4f785bf12fe286412d80a107522ab41658055022202e405f84e281ab0f8c01589830c2a1e8429e80d514320c94342883281ab096c5e583a880ef0f8c2c78433135627f401589830c2a277c3df84190fca06a41b587a1075e09c406a8a1904b60ea406581ad13de16fc03b844916261184050808b053a0b046048577113e24441e08a610bae282473b84bb1d9e049446a86db0d1622a4303876680ef16fc1f1825b0752032c01589830c2a06ac504853d1a3e0ed44b787371b9636ac461800d057e01da0d6c02b130618543888d6b162606ac50485ad0a7a39dc1da8a730e6e1af434187888357193c70887f7068a0bc206ac6150d0a1d043ec89431292299c31e82ed120e035438f822d048232f20d4c1ad0056260c4ef89fd13a200744b781a9035604ac0c889bf0366117c7028a210ffa068a0d9c02b1306277c00e896f032226fc5118207086e1fec43641ad8056260c4ef89fd13a200744b781a9035604ac0c889bf05220f646268207196602e42d4419180a606420d5ca19003a25bc2e183dd13be00ac4c187930f1e0dcc63f89bf0822328c2808191112227bc37a8a2b134a0a44144883d07961bbc0fc8a08835327f44e8801d12de0f744ef802b130606a43c9837306fa0dfc63f8799137e00340c88b71006106a64fe89d10056260c00e896f01ba170c1ee89df028206ac30581ad1442385c4df83650ff63acc0d48a230a761edc22f8d890572142415341ad93a21ff40d5c9df07ba05040158983003a25bc06e85c30346288c10387c5133e385c4d589bf06ca328c4488899115229cc2f381ab089222ec1fa83f701160b7416c81771a42125456b41ab803a25bc015898313be068c1038e17137e328c44c884d14461e6c0c886f507ba06ac1788489146e077c0198b6483570f745a1801d12de00ac4c189df194622645398891134a1e6c0c886f501ba170c5d5813b141214f477786c914f2165415a8e1483470f7422f8d8909362e4a0c8cca302eb290479441418056260c20a8411083226ac4df8cdb144104ae1ee8a0f14560a245a140fb88822822076c7b1144502ce34d82e8806f173c184402b806e288421e8f3d00563d7201bcbbf005700ac059896f032600dc07689fd01f626fc02980e319aa133c4c789df05f2103c21e8365187a28844488a3f0ffa00445328933028228b44e886f5180228243d7864f1dce19ec2ea89ef141e2c8c6408b9b1452112458983b904e22a8207dc02b006e10d44c740ed805603b466a89de81db25d45108037005602cc4b783ed0f7e03ec17c8417025610d44df805306ca1ff43148107141216dc0a089d1024203b422484751626377449f889f14ca032c51f88ab12623c041fb87bd044605d437a89dd036503b6015897507da288407d82f9025610d4059896f137e1ff40a089d10c5200dc0838a090b6e105c16f8bab06ba194c22b867b0a86176c29b8da113de131428c83b301da1b0c50c414188be2e4c23482de825700dc015898e81f700ac2674037806e37945104037805634a421e8461006d03065118f5d0f8a113c093865107ee045c542402b8182288421e81910182288421e83e3137e02cc4b7802b13fa0f744e883630fbe10f42e180530bfe18bc31b86230a161c6c6cc8a19045e1bd45078a2b0f5a27cc3b484c310a5030607d89df07c626fc059896f005627f407183dd13a20d8c02981930022104c53887fd1802224451f8201177e282445489331dce193c794867b0dea1754507812b018211cc751412b86ba0b0c29b8da10a321b12060c7bf090e)) (q (ReplayFast.packedGroup 6 0x277c1f1802511a228843df89a9004e1e840868ab7020a0e74276869512de27bc2e587f9144601ac032844905ae1bd437e828b1b2901ae23f8ed717120322032c48917560d7432980650cf619fc312853680cb15cc2ba85431d761b0a025c25b198500de0128037019600ac4c180db12de22041f488cd0aba012c1e485dd16a60e1c5dd844706b212245898206809722042ee86270ce500de4ef802b130610441b58025071e224451f8a65115224cc01b896f0bba0fa4440804b1446049c08b81eb0e1a05c410386270cf61a046d0857916ea01940ed83671d8901964f789df14462aac138802b130610441b5848917560b240608a09098a1784392404b871e2244532838700962104519404b8be222042ee83591756111c32986270cf500de4ef836b0056260c208838f113221344488a650f420094627804b1446019401b8a0916aa04843008449077a05340ef81e300d6112c41a406b84e2282451f89330f7a288c44889a5004a277c46289570ffe1efc03586410b2e134436784be80d71bd43fb806b0cf6176c4f784c50dfa1c0c54a406b947e24cc52289490bfe186431287d90a161cdc3b48b21145620fc4f740378a8a193c01b8117047624fa032c5cb0b6e1d52025c9df06d600ac4c18411071e225c52c889114ca1e8401287e50f8a113c55581271cbe045c50485cf0a8a012c2e589ef1296013650485450b9e081c3dd87090c4e28643ed85790d0a33e2025c5450b9e09c43f2838f147e24cc4488acb0f7a081c2f686271e5e35cc66687ea804b277c0158983053e27f40d487a106d6019401289bf082203a41c788911132299445489a5159629cc026806b0b86064462785e7009602340a087c5089e2aac0938e5f04e2045c50485eb0bda3cbc3f5414194461ffc3d68d3f17d62554504883101160602046c36b08960ee419588b707ea1ffc3bf87c712aa17bc406404b86d603a4208838f112229943d08c4f016e064444c8a730006182c36881e51702067c26a8017011a2a44025827d063d01ae01289bf13fa277c0d4836b0056260c0748411071e2244532806512de05043fd8a8f144628242f88d3f00d619620a0c96f07d200944df89fd13be06a41b5802b130603a4208838f147e24cc44c8a731122299403287a1028228242d6853d0c1a179c3de85ef02ee288c3d685f11a7e01ac5144177915229943e2844f1556049c45b8eef06560844092869f0e4e069a0a0c96f004a26fc4fe89df03520dac015898301d210441c7889111522994032829f0b06050451187c5089e2aac09388b707ee0cac142817702f2203a0a0c5f11d4601ae23a8840809b06a401289bf13be00ac4c1836b13fa1f2c31f87fd00222824103864f009a25bc44080678bae19ea026c025137e27f44ef81a906d600ac4c180e908220e3c52289490f7e18543ec8737113229cc03285c3032215a437a848d0d4a2e8c50c402580ca06a41d789fd13be00ac4c1829f07c6009c012896f0b860374026825b0d2223e464086c10e6e17cc2468a210f7e185464287d8809b06a4012896f0056260c4fe80dd0b86019c01383e300ca1e844ef8a1900d627bc0268a210f7e18543fc8a230f5a163c21989ab174a0b1c1da8a090a76028626185d50b350136032870f035200944b7802b130627f406e85c300ce277c1b58437009a113c3ee899500ef17fc74a86970e562f645048c8d114a2d52035c02b130603742e182eb091e24cc52786af0ad21cdc2ff86150d962882012c067004e0f8c03289fd13be2b8c51087bf004a03c40808a3b001a0a2c55a8b2700d626ac219858f040d00965718a2111020f8c4fe829f1bf2224c4d5806b04b61a4447c8c8119920ea454b86c10f1e00946bd84af0bae0c54774406b93de16fc01589831432283c4bf406780ca06a44fe85bb0ff63a74026ca2307c61e84015898315c601344b78e530e1e037450c8af713dd009e1f189df0056260c2068415083205044d5899d14420de41bb8df904a6003401080270642248c4dd406580ca288c3fd89df03520194511844f0f8a0dac3d089fd0056260c033896f0b8603743fc8a2100d626fc1f18995086e17fc30d8e950fba1c6c6cc8737119236c451583bb0d0a1054794811b126224cc454863d149e0dc429f8a4d0ad101ae4fe80651446277c01589830352019c4b785c30ff2288406e806b089e1f143d08411127e0644651811d023628ac4488899133e29944548acb14e626ac57888b70bce0dc436682dd0fd6309c47a88f31012125401a406793be06a40328a23089e0dac4fe802b130622041f48067137e1044074893f071e045c51f870d126601da033c06500ce3952035c9df03520194511844f0f8a0dac4fe806b12de0fa405089bf040e10dc55f40a193fa06a44ef836b00ca288c3e2844f00d625bc1f488810056260c20880e9127e028408b86fd0e1a27ba050c9fd0352277c1b5806514461f14227806b12de14f42d687a10056260c3de8931127a18f4553868506923c744df406b8a7a16b43d086450da620dc49886c90f79019e21b820680cb277c0d4836b075e27f4015898300ca1e3c033806b144210643df80ff137e0f8c1bc8377147600340cd8ea3145228241ab80a1146625ba0cdcb1308c20a7455640ff8056260c709863f147e2824499882300ef2c8c4f7406b80ce01943c789df0352) (ReplayFast.packedGroup 6 0x16c407d405b9a7e2a1c01287ad006e1bd403585450a8e214c3b48a530a161f6c7218af30a32283c02d85df09f501ae0128009054e2e3450788ed1199013601389bf00a600240058037004a277c01589830b92079465180db147e18046f189331412045c3de854512720a9c507404b8056260c01389bf13be22bc111802500120a7c2f8843b1356253c50c82a711f2215457f856d0541009e01b806b0049002601b80250ffa28840048d4b137d0026015898313be31fc01b800b00ea27bc2e2804b13a200244b787fd144207940128ca301b61fec51f8601144624cc50482eb1642286442a8d3f1c86142c0c08ec901061de2005c9df0056260c2088027137d002600480c3009a00dc3c7800b175607640eb87fb009f1fd4511404d809628ec698400b8016002406183e9006e012c01282cb043a0132005c0090186045c1f4803700ea27bc02589d10f2a1e4c012815502b2013c0ae800d0a3a0ddc10c89bf0ffa28846718e451562289c35e893105922994746848880130fa401b807513de012c4e887950f1e0d8401289df0056260c046800b00120ddc10e8219137e104405e80550182032404385d30b4214742638a0c810f1fec0438a228193030401b83610096274403a89ef011a087410c8377137e277c0158983082202f402a85c507d21e3c3c9802517560d5c4ce82c903e605b42e984e50dde1fec37e8a231e262c4c3f98a19181a1af2060c03706c2012c4e8807513de023410e821906ee26fc4ef802b1306104405e805518fe17143fe8a2107d21e3c065815f0ff60e3c5118a3f16261fd449984890f7a2eac50786571c8902f61f482cb05a22eac37a81f3144e05a4554893c811b0fa401b804b004a0234026c04d0709023601288ed0ebe00dc03a87950f1e001c3fe8a21011a02f450484d30ba613842d0859f14a6147432e84c710a902f663f803700ea27bc3fe8a2107d21e3c3c980250b061fec2628a2316261fd43f98761010e0b2415e80bd0dde28643428280810f1e3c58987f50f2a3404244808702ce09a42bd40bd8f262eac16282c90cae2ac435e408d806e0de43fe8a21000e0094476875f07d21e543c7816902de2a1c0f985d306ae1fec51185f1162632fc21d87f505960b4c6c186b904d901d6012808d00ea030c05e896f07d2016c43e40bd80962744046807506f226fc4ef802b1306104406180bd18fe1e5401b80250b92079465180db0c0228fc5048933127217443de8da71455023602589d118fe1e543c98037004a277c015898306ee08644df8f0d082202341f4896f0b92079465180db1bc6180451f8117141224cc49c8a2b0f7902363c9802504323c3450c804b13a20ddc4df89df0056260c208821d18fe0d8401b808d12de016c2ef8b2703320b2c77189ab17563c4c0f985b102e204cc504408d882217240f28ca301b62de451f803312663b0c1684075809600dc012838500d70f8c026c8d11d39012e63f8793006e277c0158983003a0f741b9837d06fe01ac4b789bf001a27bc2e481e51946036c5b88899147e3d74426893308be052c3de81171456210a01bc025006e2744025804d0f2a0df41bf806b001a27bc25485db0af9013601b89d10346012c012807513de176c04689bf009a1bd40958da7192e1524573408d806e27440d1804b0b52081a03ac03713a2068c511804b099601d44df85a905c9012e01b89d107ba009402589ef00d6068c03a89bf11a2081a03aca230f36277c1ee89ef003a25bc0158983194628fc49982eb1642170450c406b803a25bc01289df0056260c3ca837318fe26fc6518a3f12660bac59089cf1431012e065803713a200741ee802513be00ac2ed804b0f261e541b9837f1c3a26fc0878579005a2dc401085ff0c4e28645108a7513562674103815b08be0bc2025c03713a200940d18a23009601ac55b89bf009a1bd409585230f22216c562404d806e274400e896f0056260c4ef8ca3147e24cc44b8a5914461e6c26580250f7a16dc504804d107901ae00e802b194e37a4172404b806e27440d180250c4e081a01bc02513be1e8401b89bf07c6009c46889a9144210cc3df89ab00962e943ac808d021a2adc082839d074225bc3fc8a2300d6176c03a85ff0ade1f644a48b8d104624d45158ee5141101d60158775010a0d5c14382ef00ea0b2c16684ef09d619dc2948e9a80d7277c01b89bf004e0f8c01288d1144226a421989ab00962864046810512de1fe451183a1073a2adc07c810d174a1efc3d089ef00d60bac49989450fb217fc0838a09098a0c1c549828b0f5a2ea4124408d806e26fc1f1802511a228844d484331356012c5d28a19004e1e846c5808d0752088c06089ef141e0f6c4b782eb1266144c67f8aec8183009401b89bf07c602341d48223175a362c4688a21135210cc4d5804b174a28644ef87bf004e176c714857d0bfe186425087d91292241c38f8ee1177d023601b89bf004a2eb41f18d8b06f2003404685db0f1502360128037137e0f8c5d68379001a01944b7878f11a228844d484331356012c5d28a1913be1efc013836b0f4227bc10382eb126224cc53289450fb217fc3918a090daa2d5469f844914510196027855c809700dc4df83e3004a2344510825b00ca2eb402583a90bba176c2e7879306f225bc4f78a09001a216c7298307177d019601b89bf04b6))) (q (q (ReplayFast.packedGroup 6 0xca401d8804806f27bc0048999005626ac21987a104f61bfc794893114ca37bc49e88751042299c4d280b1075e170c0a38387066200dc090811d141214b401d87d118b2230450c820f007e1b6415884b9012a05440658aeb0f1e04f43fe85d4807739b461a8095111d00de13d8def077a0db401b8d0b18f22012015c7a104f61bfc794893114ca37bc49e88751042299c4d280b10b8600ac02382af1a860cbc01d88c11bf60ef464d8036808f09ec6f78233044a201445f80471bb60edc36c81210979011e112827b1bde08cc4028331006e0ef408e8b5b069e233a01bc331116222fc3c2836b0db212f445a87e9038e1142015c27b008a1c047608d11179a08cc6fd834f069a20240de8814804b1f2c0128206804f1e84004899914322e94796402593fa009c4c184350f5a00ac4988a65134a00dc50488b50c8200945f5403793fa170c0048999004e00ac49e8821130600dc4f780450096349c49d88651266293c43a893114ca10d43fe82010c9e011c24880e109ba17fc409404b81a22e3a023c64f004a00244cc80450f42170c023808b16263a8a023cc5b089206f42438a5f0c1100961b0836b004a277a01bc7a1001226642e184cb006228243fe8822806324f44108931134a04846028ba706da0dbc25f81c5117e1a3c01d880480571eb43f28983086a1e8400489990b861d9479487fd13de1bd448e80691902149c4118a09024200c44a68c6b005600e406588d506d6191c5f6403199021eb421a83af001236fc55c881111d6229c1de83b706d6112465b89de80571b046418c6a804f1e84004899913fa170c06e86150ffa2efc3d6802711aa24c477a85630eca282429d80a113dd009e4fe8bbf0ffa185406e87a1001226642e18a65134a00ac50c891d01aa3ca4504893d1266193c4108875149e251459880271c0231142b18bf50ad2337452f88890d4e2e94296402b93fa2efc3d681930f420ebc3e580091332170c0a38c8100561d9479489ef0dea20446de89f30dde36fc1a2894d0d820a5c28f8c0906ee35343ae402b99022efc3fe861501ba00244cc85c3127a24cc52789451dea15a4504848d0c9e009c44487370d861aec13086f50e1626ac4f780e717bd009e206841913be0dd4012c459034100260048037144210a4012837507c6336c7788b03034a1f72012c037144200943fd8026804b00244df80371442011c2248edd006225bc01b8a2100123d544fe85c3004a0cb44e883630056260c06d87a10096186c4648db115ee106c78989ef0dea01da025c009006e3c245104047806e288400489bf08521f7c023803112de00dc51080091eaa27f42e18025065a27441b1802b1306036c3d084290bfe3a5430d872f1b8223246d884070f2a0e0c57b841b15762b6c4f78b8702c62f52023c03714423b740044037806200dc4b74031804a00241f4804714422efc22c87fd0f5a34fc514402580620094510404788e20022018c04712de012c4df801d13a200c40158983083e01345408a1906c600243fc8a2308b21ff47518953110228cc07f84c9175637844fe8bdb0ca6141c2ee85370cfd0136023896f07d200243ab89aa80970024023896f07ce1fe451184230ffa163a018c04712de00c44df800906ea1cdc2118b3f174a26ac4ce846518420c740064031808e25bc0158983003a27441b1804b0dfa00c44f789fd0c7e1ff45048823177d012e023896f07d200243fc8a2308b2012c3a087fd133a230a025c0090ff2288c22c804712de00744e883630056260c20f879d1432012c52a8a3f0ffa24cc75180ff0f7a282426489fd0b662f6c4f7404b943200243fc8a2308b2011c4b783e90e6e00ac4c180cb01d227f43fe855d11860b140048459008e25bc1f480650aba230c582805517560b246ce81d4808f00945108037801200ac4c187fd177e1fe45da84591d4626fc504841f006e0dec0d140378b6e00ac4c180db00120fb44e88a551cbe0484047889114ca2dda012c025004f288c004842f0029009601283e3137e1fec00481c913a210a40158027130500960048429004a26fc6ff837519b628d451d80bb0812367c3978edc804b009400481c913a210a40158983002a288c3fd80278fba1f7c39b861b119236c420d8a80802b10a400a87dc804b0024005c42907da0c3c76e4009805600dc004800b13a20f743fe87fb1442288c22f87b11b120ae42848b428017009c4df80530012002c01b802513be00ac4c1804707d225bc2e481e50ffa328c06d87fb0c02288451f8a23141224cc02d804c808f009c4df80530012002c01b802513be00ac4c1804b008e17240f287fd1946036c3fd8601144228fc5118a091266016e2a287af1db22c843cb8a2b13de1a4c5298d72808f00dc74e804b006e3d74012896f0062011c02d40319dc600c202dc5f1087626ac0128027137e014c004800b006e277c51387bd13de169c2d885c7141228642a287af047e253c3428797112e34e452c8a530faa1a6c2468c94808f25bc2f8843b1356009401389bf0012002c01b855313be00ac4c1829f127a24ec553886514aa22bc4a780cb01a60394111822b143200144028f05117a209c4f7850d0b8a1bf402384bb14121514493404b804e26fc00580370ffa3d74510804d12de016c035893d154e2954065804a80d7009c4df8053006e009451387bd13de) (ReplayFast.packedGroup 6 0xae50c8009133200ac4b689aa806300244cc879d0dfe3ca449e88211262299449985c30d0a373401889d104f600ac01f8def044608a440480351446292401c80791632313c4c1881501ba311201ac00913321e744988a6504f637bc40489ab14ce300c058893d10ea208437f88db0ec6277c5bf80cb037e2fe4446873080631a1400489990f3a1bfc79489330a2610dc61b8223006d009600c8a21086e1f74004899913fa0064510802513a21e8401d891d1e5228642e189330a2624f44108931134a299439b80310a761e1c3c1853d0d561aa46078a09091e15646d887b313de346c408811714ae16847ae85d4806300244cc89fd0032288401289d10f4200ec48e8f291266293c50c8031046a36c44ca80790c3616f44c14031806200244cc89fd0032288401d891d143200944e887a1001226647948931134a1cdc46589ef102224cc28986b10926170c01f8dcd149e10dc4ca8dd50bfe2fd42b18687019603742f283ab1306142c1bb86b706863d72018c009133227f400c8a21004a27443d0803b123a3ca450c85c31266088c01f8683006a29243d987371412232c018403f8a2610dc01bc6ab0e6e1f7201ac035072e088c004899913fa0064510802513a21e8401d891d1e5228642e189331b9a24f443a893114ca10dc3cb8a490e6e232c6a080311412152c6d8803718b6112475689a11446100c3d289de807700645108437190200fc01d8ab9190e2ac43ee403b93fa0064510802513a200fc64080350b86051c02380cb073200ec3cb8c090d6e012c41d8e44809714ec34e87a10b863ca41f78931127a24cc24689a51042293c36185631192198c2a58a08808f320401289d10f4210dc00489990b860eac6358375001e149c4ef89ef1a4e01143b28931127a299443a8b19189e011c5e68ea71355011e2e18009133200944e880450f421d9449e8821009624ec4328809000a2054462804701ba260c35b81e71b6e03aa023c7a10b861d9449d8865127a2084022868f1652130404b403b99021a743d080091332032c1cc8c330f2e260c05f8047001900d64fe8019144200944e887a1086e00244cc85c3028e00ec34e8c8112ba23dc01f8035075a0e94619837913060444023c00f005e149c36189ef1a4e30ac3b28bdf127900d64ae826115720de401a83a6807f10dc3d68a230ff605f44ca403b93fa0064510802513a21e8421b80091332170c50c891d1e5224c449e893314ca21d45278dcd007637fc1d683a713be088c1b0837906ee2c64006825f1356084c01b8b5b17c6037c5fa403b8012266448e89fd1432170c00c8a21004a27443d08f291266373449e8875104224c45328437019600ec61989831c02311401f8a35074a277c1b080b71c16316c52f8229042614b201fc0091332032c3d0891d1e5224f441085c3188a380450c89331b9a144c527887512622994111802d04d62ffc00682f913de00c405780b9017e282452f894b0a5a175466e85bc8077032c0048999123a27f450c85c30032288401289d10f423ca44998dcd0a26293c49e8875104224c45328437028e082c604837715f2064c1d289ab0446085c63e8817092600dc01d840313be2c646278807184a306c56b403b8012266448e802513a21e84794893d10ea00dc49889330b8628646e68a650892316c1928d40806f00fc6234025886e00244cc85c3028e0f5c1b98c370b522c943da82230196288c3cd8025006a1a64128821501263b4450c845b006e24747944037801226644998a4f0a262ffc4f784c30de609dc3b94035805a0024006826b017e23ea012c3d7086e2c94511879b0b52032c61b802d04461ed41b980091332170c17c87530b460f545f884f71e5228644ef8c33015e02e405f893112662cc440b898307a20f3c6738a4f0a26123424784930bce22ec17b89ef0d0e0d6c6ef806f0a16321c36e86e5013500664fe801913a20f5c1b98025006a26ac2198bbf08be0b8c0488c4c806b00dc06e8035130500de3da837307ae00244cc85c3177e117c1718baf022e00dc471884b029a052c02289ef0076260c0f2882314121e7c29e8be90b2500ee21a8c33185900de52785c3006a260c30a8d5d178e15a450487fd177e1cdc5d2848d08be193c6268ba30dbe1fda01ac7b5086a39ec5df402593fa00644e883d7001226642e186ff0f3a3ca4498893d1266208442f8875149e144c0128ad5143223dc78f8035081a10d4211898313be18545e38c8b17ea158c39e874507221e0c71c8a67065e0d3413c88e5066500d61b983d70f960e941d38ab901720b8c1034025801226644fe879d0dfe3ca44998513149e24f443a893114ce00644e8837307ae170c4d58b2b14321a146e680370e3e1ce439f8047049a097c00680af006a180c75280dd004900d63ce86ff006a292c44582750dae350c01d40478032274467b89aa80770ab41978350806f00644e8822319ed009621f8982803327f400489990b861e8401286ff04f602c47948931127a24cc49d8a65104221d4432802b135610cc01b84cb008a1c04688871704460ca400c8a190076223c08e81bd1bf500ee022809501322ca426e80cb091a2b7457540198a26293c00c848f0b9900de004899900561e8413d86ff1e5224c45328def127a21d44108a670162170c01b8a5b1bb60edc1b686d90242047425e8731117e)) (q (ReplayFast.packedGroup 6 0x320437a8cf5002a3434253886b02fe294c2858c2307461f7c2a3887913a2231c01683a10079005614f8a3d0dfe003c4df8f5d01c200543d6871d1a7e277c285891506ca2b9420780831122299409489d113d219541348a090fbe10f4053412981c226fc207836504620ebc07a83b90892235c09487df087a287a0eac41d1765072e14a86ea80cf192c03341c98b863a5a0d2c0dd01b626d20bac175136505b60d28f29127a2a9c0b689be838f26d44fc89f51bce06ba0a1c1cb19621c8c0a141c594f625f20dfc9af1392271c4c58ebd037b16fc7a141b3935e27244e58ebd1aa616b44ed41b187ea355c16c81ec80eb01d475e89da835f08fc3cf85b71d5e35040cb8158835b037420d8f1483571bdc3ce8d22835303a47a241a781c616bc29e8781170d068e00781a2834b1c1407541a3937e288400889fc8343014c61d410b8216260a0cec12d11a5066e2a285d11b4d0666253871301fd0606263896082ef13c427c82451abd05be0298d1482db03a43e0416784b235f20b1cbbb02d905867098027804e260a0afc5451215057642c87da82b7129c1f880f30a9233120acc41b02af22144c141559b36394c64089cf10b6137a0a6c6291305052678d8542828308044c1413d93be08e4457412b8f72121a094c7af0eed025e10f80968247129c2ef810510d20c9a08ecb2f17790446042878c817f320461b8c2d1cba02fc55c410f87be26e43838a8708b601ac2414107868e07d2080c2350e82108457640ff954a3bca07ec23103ca106c5a840138df6004a07dc1610d0103c61b28053115218f43938ef881d700244cc40e78f423b1a047c8ef0afe00c604783ab00622b12072c0951cb103864cf89aa81bf093c4d540d585f2310a069c2f9105d034626d89aa81932b4c4d540c19b0e26aa05ec2f9173d02ee14189aa817320ac4d540b785f238ca059ce27135502be63989aa81433c844d5409b9e0e26aa04cc2f91d31025e17c833e812b0be45314093816626aa047cafd1355023673389aa810f0be4687407f8a0626aa03dc4ad135501e644389aa80ef2cac4d5407585f2269a039c643135501b603689aa80e30c444d5406f861a26aa035c355135501a617c807a80cb0c644d5405b862626aa026c74d1355012e17c875a809301c44d5404785ce26aa01fc445135500f617c826680770be41af403980e626aa01bc2f9088d00d618b89aa8063097c4d5402b84c626aa014c35b1355009e21c89aa804710c44d54019886626aa007c9fd0032008c74e800f0b7e16b44f78a091046081a007c96f1d3a00c44998513149e24f443a8931134a288400782070012266448e8a1911020f940148129029227444d587a1004e2e9411a8ad513de30e43588823130e123424c8a090aa2080c2c88b130eda27ea007c96f07ca251452780091332398c1c9840d086a108c4d5898313be18543df87d9177e1cdc39e8745005227441b5802b001e040413283a90f261b0c246856111fe1e0c13982db1d5100ae4b78e630846277c1b587a10012266439b843513060e4c4d5840d07ca293c4548a65006a00ac4f780e7006e0ef41dc81c300fe11242b0863d11861234341834b1bfa1b0a01bc36b0e6e00244cc827b04e6320447f8b47091a355c1fc86c3089a0bf417d8ab9056602bc01e402b87ca0e4c00481491cc626644c3802b04f61eb462f8c19035e0fec28540358f4200244cc83e5072605246938069005500c6510800913322efc1f288810252052401489d10f421ef437a86ff123a349c0348c811cc6208c293840d086a108c504898313be14f430a87bf0056227c52789450ac236043ec402b9cc6108c4ef836b130e22041f283bd0772045c224816d02e2230c07883a1073a27dc19a800d066e2252014c3e500122204094814913560dcc3d88cdf08be31341718c571dd628244618337022e103421a84230f3e14f41af80ab1306277c30a87bf0052250455c800d177a032c0ab85770cfe238c60b40298f3e00244cc8a19123a2e9411a8dc3191e2bb44f7848d11c6261c1014023886e292400c896f00460f9467d4023803225bc004812307ca310c015803101fa07ec70483a706ee09ac014802303622c540b440318b4a0092015c9bd07ca0dd4394842d1bfe28e47244025805600644b789fd0012266409183e5086e284c4408a1915161f74245873700622c944ca8b130252274474a89ab0f423cb439589ef004a261c6be4031942610dc1f2888109160ce43ee81230012265435b8dd51d2a186c395874f1b4a0d7c5ce85a908ba1a8438c8c6e805700644b789fd005600c41f28437006a284c440848b06721f7434e8009132a1adc6ea85ff1d2a186c4c1871b0e9e36c46d2835f13be2e7420a85a908ba032c0ce89ee806b00244cc87dd0fbe1cdc74a861b0e5636c40128e87142900c6015801913fa25bc21b803113a2391c7ae4031886e25bc1f285bb0f3a00244cc86ff0f7a24cc289803106ee1f74350873714063942018c00913321bfc342879d0b761ef449985131ace293c49e887504f610dc4b783e514860e9c11a8c7d1406032c6b287d5055e350c2888c1b10060122015c01912de048c50c40258f5e35c200cc9fd0012266400c8a21086e009437f8031143200ac4e883d7186e16a447b895d157230cc4ca87dd1baa36642ff8e950c721acc17f8bc5190d) (ReplayFast.packedGroup 6 0x2c640bc81c10422020452f888f10fe24841708017065d0586075808f143206340f881610f720a044df81a30cf6107c2d3830483e322044b74161890e27f44df8705058200440b085a70cf607ec504418d85a626fc4fe8a1912de1854074841f00220cb44f780ef8a66358a047c3af011e003c1d7808f143203ac013814101de121c3dc8281137e068c33d84550b4e2f5a077c02702820ebc5e9827905a609dc3dc848b07d6068c03681b9019e03bc0b2820d03e1021e2118375009e1e5c20282811e4e15240c6403791020f7c15d8489090a03b401b80bd06f62c3c0438291025a0632152c8810bba3a0c0418111054a05120b5c25f05a60bda0b4c0190121059e14081dc8287173c0fd8259028619ea0b1c14d0282177458b83df008e1a042ae851509d238aa04ac08904d627b2030cc6d028232e41f283ad05ae058c2428095039a01840b440a18146059a047c141004e023c0b583eb01420c64245416b829a05042ee8b1705e2011c34081b509d205aa05cc3df017109ce7938542827709cc09d432f8e7231d2196c0530e0616fc5e1432b84022702130c6811d2a094c38a8f3a810f03b405d8261010e102a193c5c305d308e4382816f127a220c55387371ba1041e0fd82e70cf6041c027427d84fa0ba2192c2390e0a123c2df88dd1c7a276a158c6971e761cd2146c25f056105ae33d816b03f625ca09fc2bb07ba007407681f71dae0a3457483cd06fe0b440fd813e8643014c5af833d147e24cc3b2431f82822f4c1508484863b122c242831984f21ee20c1c0cb036901be0c1806e85e305342ee8b1705e10c5e3fc8bd2862b013c24382810f7107ae66c81ea81f7147c28c80fb0b010c4e396872b17b10c462ea81fb123d0c365e989ec82eb014c0ba42ef8c36220403342ed85520b0a148cf2705a10186051806082c722044c38163103904462ef8110811f042c177814d011e176c1764039852200e40dc430b8f4216dc09087bd14da0ef2048c2bb01da024205cc0b903de07fc3dc856683270d7416940d581aa064a043c08707990b262eb82c886131f743ef8dd50ede029a183c2bb01da27b217fc28117550bf60fd804e85f71cac02542f984be3cec0eb86f285ef27b4244826b0075061615d84888093014c3de4023837206d4665802300920612178c2ed008d0bbe0858c65029a00c2176c4b503710b260fd867e84a7243c16441b1889e094c24b81b085d7113c0d842e981da09d44f642e783f60d4c14242e383f60d4c48040bb81da02ea0ecc37517a6076216fc36b01cd0b764c085bf12c90b6e12f89ec85b317746f842d7828231b424542d384f209dc044416982e605a42eb814485a303b415d804e8597256c4af8ae512c50b262788d5f09f10b1e34c8674858b0fa4617848a85870a743f142598a8a173c1a981fb04b224a2067c06d036d006e49e8933154e144c00d4005819e038c4d98bf3046e1e1c00285650bde31da037c1b700de101a160c6151a9d0afe58b8efa8213042456242bd84720fcc69542b98c3221120c4c03d108902ee13089ec808f2c5c0a685808047008c02380bb0312102215bc5b5172104062ff810102990ad653289a51a2506160c2800c85671e5c5b5840485631a5c79d82850de607ec26242af8a6602b2053c0a70a1507c633d80a903e20222156c09f0371064e0c98638806f064c01b411583260452034c19300d106360c9818c8317064c0c5418f8326063a0dbc1b7130506d60da8982807f00fc4c141f183e2260a154c62f13050a9e3168982854718744c141ef83de260a036c06d130501260248982821304244c141ff83fe260a150c42713050a7621e898281df03bc4c140f781ee260a01cc03913050a463198982831306244c141838306260a0c3c187130506160c2898285131f943b942878fca197a142c7f114450a0e3fb8a228503194c511427f8cae288a13ec76b144509e62318a2284ef1184511427588da288a139c46f144509b632a8a2284d71db451142678fda288a131c7ef144509862338a2284bf1eb451142598ba22aca0d8c4150361090e2ab824284a710541e141ad882a0f120cec5c30359001e003819c81cf16dc07340f18f8e03c2127c74b054502d619480b4849b00742e040d78f4e035a124c7a70501091620e84fe84831e8479641db8f56076a05fc437017d03264dc80c8847b0f7c22e423b8ef60ec2119c5cb1651010e0048042845f03a4788422d80120efa115ce1f01d508a61ee855481770e0405d4225930e3a1210fc9871e9108763498d0c8137109404d4215958a2b32109c61b1329083e3d9854c840f002451e420580121afa04fc09f0a35080e3a58b82840300944df41fd8fbe1f743b78e9482b712940ad419d81e60672048c3d706e638d404883ce8047008c4c141fb8c9e288a0fcc5c51e8507d621b83ac83e7036c071815683db036c7014161881a0d8c3d087bd13b624f41188aa702c107ae46487dc806315ec665803083cf151c2ee86190af507964c381e4837306e44c141e580ae08140b941e3955624dc78e41db86c603d407181210b5e2ff4154884881cb0f9407241d9884637020ebce070e6906a608285dd07ca330a0bfce770ac6282429d87b30986175473c417d8bfe18bc74a89830e9606a2094c42902fa3c22053c623130500f63108982802b3a7437f829f147a)))) (q (q (q (ReplayFast.packedGroup 6 0x5240db404b8012012a031c0cf022606e2025c0171432018c15d83df060e0f5c054896f00e203ec214847d13be039c08d8aef0e56012c28c86810b4e176c5078b370201046e50c8207166e0724080c7bd127a2a9c4a789be81cf005c31380e681f7005c4b782f3057602a403880ad01ce1f8c39b8a19166e05b40e340e7802e0aec07380651d29039e00b82d10cda19ac15d80a90e2a1324129822b0401039607d87dc815b0aa43ef4063802e018c05480ad01ce039414183eb086e292407dcdd505f5039600b8063015202b4072825f07d61c542648437132a0bcc335866d02ee08b2072c0e7002e018c05480ad13da039431583eb05f62922073c01700c602a405689b901ca186c0738ea10505039e140866f025503964ca83ea815b005c031820700e2286407280ad009d03963c7825f01ca103421489df13a20f94073836b15de03ac4df87371bd903961f282f30fbe1f7474a8dc101ce034a056c063002e01c44f680e5015a2742072c5dd15de189c07d82fa815b286400b806313da02b414e8f270502081c440807101ce01941358e950112142c29886810b4e34bc10040ad87ca018c00b8207110201c450c82f3090e0cec01d80ab013a02b407380651d2a03bc3f1868113fa1cdc2d389ef1a5e09044c440ad855206e40b2868080e3005c4dc81fc80c7005c23982f300c600941f54063802e11cc179847b05a62f4c50c83e501ca018c10f80ad05de0d4c2eb82e7020e3bfc15489df082a06fc0738070815b03941f28017040e11cc1798bd3015a034e0d989c5081e26ba056c2d300c6087c26280170e3203941f2820708e60bcc23d8bd308922864073825f01a61ba43b08f3b020202b44ef410185520bb42a18e230095018e07283e5002e081c23982f308f211ec13b82d304f22f4c2248a190c8207ec13382630fbe0aa44ef84150366039c4fe80d300c5039e4fe80430401039600b847303f902b626281a113fa02b474387bc815b0dac498893d14ca2a9c1dc8f1d04e2262405886ee80c7277c1b581a1000616b43de8931127a29944d28aa7077233b478e82710972262452d86f28007277c1b581a1028e022c4c989b7027a08e420880e9112222644ed88b9127e299400185a713ce2c644fb8533015a1a0403185ff033e06ec5a640a986a60bf2047c5a71e8e0cf200bc009002d018603680cf1e3606e2018c6190a8e0ae46aa818b0bf90066242848303ee202a00bca2101d6006400b806105a2005c00c806101da2864018864103f608d43828741141216dc3cf8d410f7a24c449e8933134a2a9c28989a3192626fc3c1837307ae30fa030ca190062018414187610e8227445348c5080c3286432081fb11c21c144e88a090b6e04843de89311266269428985930f06324a018c44917a60aec1698031012a08d438287411a82022c4e887a1011e039c3de89bf141224cc00785cf020202a2018c2bb03f6238422482350e0a1d0476687bd1a8224c453289d116aa282200cc0eb002e00641688017003205a44df8a19002e006415d82810f7205e40fd8239083e036c1ca8a3f12663b340b740199432018400c82830ec227440588c50803327440a382810f72058c76b83230ce219bc0ef817903f6238438280e5137e00640c687bd127a2084652800f0062032c0868c450296380410a811b102a082c404418d83f63b320b1c489090e00641f540e582f21c1411c841f06c63b344ed406194322744169808b17a6112438287a100c202543de8931127a299443a80e513bd01863d084490e0a07ec76687bd126224f453289a510ea0184072c36b189e2c644478c5318b5028e00789be812b169c6f5833c80c319040fd89d90b6e04845184017944225bc075888101ca005c04a806113a203b41ef803709120dcc71a8dbb066e04c404480a3001e04142ae4061812a0394440801702c601841ef849f0909058e50c82350e0a22043a0841d176e3abc2ff85a70cf607ec4e881631d0e27f2030c061135d025600b809481cb005c072896e82f30504013848681cb025407282d113a1039644082810f720394244416185020b42072c3df13a1025615d89d0802f2884075801702c205e44b78a19012a06342ee8881075e26fc04080e51d060a040fd8144831b1774440870514fa091469780650bfe1a0433d81fb1e4e282428585b30a5e27ba04ac00f012905e600b896f14321e84382844917a60b4c045808f075e05e44df80e5054905e6169874113fa09044f785330346358a0b0c01712de286411a87050e820ebc03080950bba011c24686b1121a2a9c0ea89be812b28644df87050e820d8c122841d060a0af42ad89fc811f08d43a0836316ba091420e8891112e1f344ef82bd14ca22a452c83f70a1e2c643788c7d038217a456b4017802e2882032c25f1e7627b200bc01712de006444083e50639005e0758161011e286400b89bf083e0c142d380650f7207dc140808080cb2864047816103e20ebc00b89bf09120fac2438425027a277c44885dd01020a040324081850619ec3b086250c3202c4038cf3b0a1501965338487081a0c143d081fb1e4e28242d989ef00ca1a14601858516dd0196243825f012a14cc02b8d63015a189403880650562142a00bc7050f4211245e982d3011626fc20f8363027a277c44888970f7e2994454881b14b20fdc1fa8af10de2) (ReplayFast.packedGroup 6 0x600187f900ea000c44080b90836286411f80091442081c075800107be007c4f7832513fa177431383e1132e19ec1438d47026a0604269401f81d608f411284291412277c09e8365112e276c52c85ad13fa2bbc313873702ba03bc60887951941000610380eb143202e420d89d11766225c52c8c7d10ee2244454836300ea08fc0018071000227f45778f550e6e277c52e82bd17ee06c2000c20701d6286405c841b1766225c52c8c7d11322244182836301d2023c39b874304862a7c50c8743115229941b1823f00061f14093844f1dde0bac0d683030d46000400f408f943203ac05c841b060a16b450480e9040e2ecc44b8a5918fa21dc44888a914ca0d8c03a8881047e000c52e82bd17ee124c17589df08523b743ef8e95049e09c457887cf179101c650c8071011e1cdc57740b980061fe403a80b5944202b614e80ac80eb1fec001403f86a609b40274013804e01d401480b50f71000e00187fd007e28840078013132a02bc52940a784be1a5c79d86ea807f00fc5108013019100fe01f89bf143203ac38280030472012c4fe403f807e2882048c027017100fe009803e811f27f404789be8037029c3ef401380061ff4075829f0036004c12f80031442003c5248995086e33640728a53012227b4142827904ee196c2a2824f058e0a5a00dc9bf00363a74001401b943208fc0298003040e034c20d810101d625bc0258e3f01fa006a080c0d30836004c1038a19047e097c00180eb053e012c4fe81010e6e1f6c76e8a5313be1a5c0328f3b06ca0aec13c828503f20be413484c313dd040612f8eaf0b4e16c42e28a0913de327c2a2820f098627442158363001a2a4c15e82c7091a1bcc6758f3b14a5039e4c8801d139103564b7809d13f9034e14e80d313fa2864001801304be0a7407585bb02de24f45538ae513be039418640a585760292009c00300263a7205ac2d303de121203ac483016a122a009c0750026000c50c8a490e6e1e740758a030a2624cc71f896e816b07fc1694075800601d474e409591663a2c416407581d626fc0018a19012a08d43ce809d00ea38fa04ac01312dd01d649e8159154e07cc1ca404397a60a84186804f090a120c0e7880a8027000c74e8013016a10dc0728043001e10dc4ca83e5000604142008ad903ea1e544f68285039a34d42e9826880870254050401380063a7407589bf143208d437b80b5098e051c34280030086012c00983070ec227bc4fe82491a8e2822009c00314321bdc20d80130b8a28543a4807480870a7c0018a19185e0a7402182bb151102d605a8003143203ac11a8e9d086e02444e88a490e6e10dc1f281ab16f616ec1a589fd0906044416940b59432000c06a814701d602d44df82350dee106c02583df05761bdc26589fd0036177c0b785b114122cb409a854519ca0e2a05ac4cb137e004e20d89d1143208fc1b18a7700263a4444888971bda299440d873b09ce28040e180b481ab30bc0048003143226fc02182bb07be3a74052c29d0909010e4e880a50086055a069c6350fbd029637b8685047e3ac405285a70b7616c44e88a7d133627fc505827b06a615143d4886f1122240c5008a770602303a052c23f0f3a1bdc0d587bd13b61d0449e83011336374c4e9409587d2000c21b8de91b221e8c04a40a1985e0fa414e848503260b1204ec0e3064d02566ea87dd01aa1f7a047c04313a100fe01f8308809716ec074860b172e012200cc1351ac20e2c596813b04ea15aa001c0090005005e16882ff0309000e0258017003210dc14e842913be000c054809501da0b441838281040e2cdc050896f014a0d140738ed70112023c04e40a1802e02541688281060e012c44081850676022405580a11102005c00c8437137e286400b80190852277c1b289b9047e012c04a818505a20a04183833b011202ac1038761000602a4206894f13b6224444b85a714ce29643408e9500ca132417a87d504c213344f740a5879a36341e540a18bba189c3404095802e000c50c80191372081c04a80a115de029406940fb84d60b6a069c01707120062052c737015206bc50440a1812a005c00c8437000602a421489df023626e204ac017000602a400c89b9009625bc4408489017a02542ee8aef0c4e395c0508681028a022428c853702e20cec2748b7513d902560258003002e25bc4408489003210dc1038a19015210a414e89b90202034c0b589bf008627f2038ca190d0a371c35540039432005c00c8429086e0a744ef89b9081a012c22482bb04f20b4c13b847708ea081c0d0800300e207ec04a809d8f7a24f45538ca3137d01c61038a1902262bbc3138737011e0ff416f81af135d000e21b8429137210344b7800305de0d4c0fd85d705ce087c33f8eff020e1d84052862702e205cc0df850b022e032c79d893f01622622001c96f000617743138e570d0205140528170800703ac2148437053a277c4dc80d306d625bc2068235000603bc4fe89bf13b60c9454c400381a625bc2ff89fd0006353c4df40198096005c1798019004a01c200cc48500320a0c33787de80e3005c5e982d30412012c24580ab013a01c40148a1913be105415d844905e6081c080811303f6025407d89d08227072406982df07f90406055820912de0b244b7820700522864104804b01a602842d380fb9a5e26fa038c2a90372)) (q (ReplayFast.packedGroup 6 0x10740608099067a03ac05989ef0f7a16e449e830f13be2a9c0f682a08133052c2ed80b70a1602640a48519005a356c0a08680818300f40228291057601940958075070e1ed40af818d018e02bc19e80b3044602dc28589db0c4a0d841b382d1060e0a0436f8d028127011401e82bb00ea3a74148806500fe04ac07f804100a61ed40af818d018202bc19e80b304461ef449e8aa710ea024c4cd89f10a1600342d5862506fe36145be4093825602bc11180ff01822b147808186808b00f4172815512de1e6c02280930ff6189c0f782f3067a02cc784829d0f7a24f455381ed1946263205fc6350585024e01e82e500f702fc4df4045808a01ec1be82930366024c76588c6808b057c0db80c10f6a2b14006837f032500f6090825f02be075401e862705e62bbc06681011e120a742858f27008a013c5b981d3039900f607080f704be00f42a981c713a202cc0f98387028507ce4df81f1886e06a20e3c087031a052c0e3854710f2064c0168219073e2c1450e41d5807a2882090c2e50ff61f9c090896f13a207540f7c18d030205b40f5c1010a150756059833d0aa6050e07589bf02b20d8c79240fd93de03ac07e89be824306dc3fd8aee807b1f2c02082e503aa1ff401e89d1070e00241f58143083a088c5ae8009113221344488a6504be057c0a783111b7e12e40f5805301d625bc50480db0b6e048415a8da31aa107ae2ed814d02821a04299816a83ab00f43fe804105ca06ec0ea838707d6017e02f801283ab053c0c081b4807b274401e814b0ffa0104172814380be02cc20e814d028624b46a8823101d500f63fe804105ca052c1c3805f00790736062818a807b052c12f815f029a004c0a183eb098a05a4083803d1e1e1bba0dac1bb02be01fc063812b1e76075c053418793be2c143cb40f78b4e28bc49585451896066a026c0af009a142a011c5dd162e05340a480228167349c075406381ca0234095405f81d627444f7832112dd00f607b80b302d20234095899d02be041c013803d030e06d40f781ff00be022414782ce8083288402089bf0ff21ed415d8e3505260f5c1b983cf0ffa0a44032812b156e142c5de86251b0a04d2002c063000906a603181ea800306a400041c98dc60002094c1290001071e4e680008387080c00041c19b9200020bec17d000105560aa800082b7056c00040bf817e000208ec11d0001066e0cd80008247048c000419983320002015c02b000106ee12b800083731294000407980f200020dbcc230001038607080008183030400040df81be00020d9caa5000106c62828000835f148c000407780ee00020d6cda7000102ce059800083571ab4000419f915a00020c9c8fb000106366c980008307366400041818e2600020bbcf0d000105ce10e800082e32dc4000416f8b8e00020b6ccf5000105a6729800082c72b0c000415f990200020aecaff0001055e62f8000829f1c2c000414b90d600020a4ce19000103fe07f800080ff01fc00041479dda00020a2cc55000102360468000827b1f0c000405d80ba000209dcb6d000104d655c8000825b12c4000412b90ba0002093c977000101ee03d8000823712cc000411394fe0002088cab10001041e42d8000809b013400041018e960002072c6c10001037635a800081b3092c00040d384ca0002068c2510001033e2558000819b1d4400040c78d760002057c6c30001027e3628000813b1a4c000409b84b6000204ac4a30001021e253800080fb265c3dc4075800208a41ee824c8083288400089bf008232043fc825f12de0f943fe82d904ca09447318ac507361e5a037c00118da398a036c00119021b0c4a6885d05f21b8414640239102177458b8027029a06d454d8023041a3d5c33c404180822882022cf270c32151c12e404181d626fc03a80010ffa25ec19e8c810ff2097c03689d11a4e27bc4ef87a10eca01144988a65163201bc50482e304b212e408b8041019901d63fe8001029a042c6368141036a06e4391897b190227443fc825f00ea349c04f8a090a86277c16f8f27041a1124063806510b901d60008375158e0eaa037c045127a20844988a6502420adc6e280cd029e03640f0809480db2f4c04340638d3a0002003c01d07be174c64f8135000e2584427400180ea000200fc1410136009c001847900fa01b4067806303720ffc016831a800705040bc802700de1ee2000c0d313fa000c3fc8a21013a007c0a08001004e03ac001879b01a62864012820105521f8c10281070e6e36c446582ef13de28244c385ad0cf638342fc8182813b286407580d312de288404e8200803f034c4fe80e5003e02bc001879b01a628644b785c301ba03ac3828f2912660344195823916ad0346057896f00061e6c0758a190e0a3ca449e8aa701ba170c06980010bfe0cac6e881910e6e03443f18a20815f034c007801f01d6034c19580af0201041e08789d0815f288400080af1d29040650c800101d228844dc82e90fc616b46d882ef14110396069800e81ab08540868e3a81a7000c3fc8001144226e43138cd90cc10326079812d079102e65ec831319c20d14144400180061fe403a8001011f003c038c7e71441007e3fc8002800326fc00187f9000202e420d8a19047e01d4001879b12de244c44b8a3f14b224cc510820701d61ef406a8aef0b6e189c39b815f1411) (ReplayFast.packedGroup 6 0x224444c87db109a29cc39b80b90222179c08c8a0902fe0d34155853d16ca07840ca80f10c09012e0f68200808f00fc00d402b8f6a0dfc05b819302ae153c088401b807a006c005802b05ca288400e80470ffa00da023c3df0ffa22040c281610f7100ae005801b07be001c617802b05ca0aec74e831f0122121420689bf006727f407589ef13be16fc430402b8036002c1728a21029e009415d8c2f07be00743fe81850122019401d804701dd00662ec80188037006c51040258f6a057c13581ca8037002c172801b137e1ff401280b3006a3cac4b740258576019414880071ab2107c0a780350c2a25bc28580950a5e375c5048ef5034e237c39b8aa71d26027a00dc00b05ca0aec003801b137e1ff40598065008e009420e89fd01d625bc1188174804b050400587b500ea008e02582d08037002c17282bb0f6a057c265814f006a1ff4148814100ca26fc029801100361074075896f0a1608c42e180e3012a14bc4d98dd70a86224444c8a090c820a044d2884d19da135c25c84bf023e1ba427a88c504d600cc431808902a2022c0f4401b828201d402588510a85004e79382a30cf5002e00d80070026009400d80130016001c070802300aa04a401580ad01c2001c02d803480c3001c1004059819a31c202ac01b0026002c011814f02da01541698277041214cc02c8e2f02ae044430d827280b3015412f815f01321bac2858263048d008e05680e104be001c0af81690046057476b805504f20b4c5d5805900c204f4080850b0c363c9c3ef8473028e00342a78e31032501660b8806900b20aba02ac25f009e019402a406181b2046a005c01b0026038400380090016274405689fd00b7028c07589ef06c6106c0de400b81c2002c4e880ad000e27f409480a301d628244ef841b03c608c42d680f51aa100ae4d78127037d004e01e801b002600ac1728a2113a200d420f83631c2618fc4488a3f14ca24cc0af80eb141223744f7814f0621004e01582e50012001c00d801300b62884059841d13fa03ac11889d11e3227ba02dca21029e0504003815f083a27f400880eb04623ac44e88045112229941888a090b5a276c07a81db15e225bc22489871ac6019433d852f00ab3c9c285404785460a9c28540418282012c33d40138036050412f8075004e004c1f580470082012c33d854302ca0ab2025c02702820a0403087b905a605e2023c15f05460a9c03f850b1e76075c04c4041930e024a00dc03d13a23a740708007034226fc00d80b3007e27f407582310095006e1b180070036106c4fe80eb0b7608c400a89da803705b400d403f853a375400dc29d0306006a011c25f04d60102005c023001500f6003800e806b001c4fe402b800e028a011c15f029e02e2005c7b302be053c2618dbf02ad001e011800b006a072400587fb004600d40aa802b007a0f7c00382d10cb6073c041816a806b1ed401e85470c3e231c0c9837f001a040c0e0400b804600f401a800b0bba2204018c0550391002e011802b006a097c018803f0016154c0af804702b23af402d80b3098a019c06681010a16151c30f836901ba1bbc163806280cf008c0af87db1a0e0be4528405b804600f404385df029e05b40b983d30a1500fe011825f005600f40af815b02d2041c05084c502ba1bbc03486e90a6a0d1433e8f3b05a60224285827f009d00c60118035007a057c2e983410062016c06681010a16187c136803f15360afc5b982790315016e015802302be1f6c68387dd0c62142c79d8065012e1cd2018c0350046057c01e85d304be10a40188ea10619011e0f98022806b008c01e80350ff6189c2ee81ef0fce0bcc577888103921a04033840d02020ae41e98da1098a032c06e808505121bb413889bf1d7a0e3c4488a6513a22aac4ef403580460fb4214830f1dba008a015c0e10047008c0aa82e5007a0f7c15d8e9d0bba0a444408065091204ac023802b006e041408e402b807a0f7c0aa807d007a0f7c2ef818d029606cc015805b006a2b1424081ad02a62b22020c28f02c5008e1728e9d00f60104011808114410266146814f014d020601e88811d7a177420e809913a2014c07589ef008a3d0c44885b314ca282412c81fb022e16640404099831a052c39b82231d0229144a480990bfe02fe44e87d8813300f444085dd012703bc33d82d3050203ec044407b9d3a0b940af803d04be1774018888117a6019402780fb0502142c04486250a8101b60298cd316b901164e88bb301d5008e0118a208063151c53581ab025a0032011c04105ca097c01e80450ffa17744408023083e01d402a807f0061015679386190cf500c64ef805513de3af401e85dd0166014c03d8a3f12661ef42d98a0904b207ec099812f006201e4036407b807a22bc1c782230196079c036407597a6109418a406382be1bbc64886e880ab00f42ef814f029606d40d9802b0a8e003407981ac808b097c01e815f07d205a408381bb133a018c16a82cd0a8e0154147828b0f2e0b4c0448a87001a0314061827f03b900f601e804500ea01ec5778291022101ee03a896f00f60e1c0708093019a02640d480fd053902660228075007a0aec03280e100f60e1c0aa8087029602dc2858cd910f20a740168d5a8127063407e80be80f700f403d807592de024c0208e9d14420e1c01e8075008a0a4415d806500a6))) (q (q (ReplayFast.packedGroup 6 0x1c37e879d0bc212ec2d9893101ae2994533823b07723b3c22487830c2e0a0a002c007001a0a4400189c100b20444002801915de1c5c09e40138026007c0754013800e000c006801700261e7407586ff0f7a24f44998821004203b44df801b083e08bc01289ef12de036c011823303be01d2012c00700261e7437f87bd127a2a9c14f84c703da2a0c4b282cb12ce1e1405d82e30ec209244b44023800e1e7437f81c48037001c4df801700420aec001800d00261e74075829f0dfe1ef449e8875154e27bc4b78717004600d4054801a8047001c15d817906961ee4739828104460a0c04686c68043001c001800d002e004c3ce80eb053e1bfc3de893d154e0fac4df8021083a00aa010c00300bd006e07682bb0035004e00384c7125a0b8c0094017801a03ac01187f9000627bc4df8021144202b4094841b13be0d947a185b30b7e282400b89fc804703ac3fc801f800e000c4b7833d0dfe008401189bf003e07b2011c00d016900860708a20802f0bbc0e44013867a0b744b3401193362b944f0400d800e3a743fd803f01c2000c006801107be0aec18389bf01d627bc3b0841b03f20d843c28b2d04922822008c0071d3a00fc0708003137e03ac4f789d108361714791400d802e3a72001c00d0046008400180e10022089411e840d0852001c10080eb13fa28244ef86ff046216b465a4011801a008c00180ad01c2004400980070402274407589fd1412106c2d68f228023000c0068023000e02b4094820113a203ac4fe89df04f6078a006c0210022001c01080250006009c1ef801d0006021c2ef81b907a6037c08880af016e1fec15d80ed0fb63b4452988ed001a09f40288f30804b00940038003004f03843ce803f137e106c4fe85bb0c1603a444d87bd0dfe03aa012c0210006038400380870bbe0f4c2a981b913a203ac08886ff01621f6c05781430ec2294c2d881c31412085c476819a8043000c0108059004a10dc10981830a150096001802112de008c00380ad025203ac4df89fd13be1bfc0c84023800601640c081eb15dd0086010800f03e2000a010c003002f00fc07080070f3a03ac4b789bf0dfe3b6c0f64005827e0f7400b40039442001400880050ff2000a005c881003a0f7c15d803701da0a440c2807300d600a43dc81370015000e0118007000600844fe89bf01d6282430a86ff1a9d008e00380031d3a261c043816f030206e401180070f3a26fc07580df1412107c37f80370462274402280b106c621cc791827b112201b41a78329024a161c0bd4005800e001400189fd014625bc07586ff1e55008674e80138baa004a002c0071d3a000c0c085db004a132401080eb0ff2009c2ff8625000e1324002805d0dea04e4043896f1412142c2db809d03621ef42108933128a00b407c8135015e1cdc0ec80be805b001c043811d02762744211827b13be0dac1854027800a176c0c08087035e2dd40a480d50f221e542a48135021a0514013885109e638843404027800e1cbc3958221060e27b413b829a800b0f8c0024021800e00942648e9d0bb60604043800301d60a7c02e86f50ff2008431289bf083e001c09c896f1412142c2db80db013a1ef449e8aa703da0e5403f8223015d008674e85db0302021c00181af16ea05243c885491ab600840168a0709e602bc169852f1d3e27b2012ce9d0ff2008e2ed801383f60d4c6f582d3009d0046091800e800b026c0cf80050f262e2a002c09b02ed000e002806f1442001c74e8005130e0504075800300461fe400989bf083a00446b180ef0cf614bc0fd82810a16282404485ad04fa3c8c4e8402393fa261c58b814d0291000e74e8005004a261c3fc81a300820c5c00140059d3a001400785db029a042c0a440059442001c74e80eb0dfe00144df841d046225bc0ba89fd010e176c0a6814906ce032c50483950b6e007e51f8933009100162658027137e00bc00887f9003e008c00386ff0f3a27444b78eb104f6170c7948197126224f44998237044e299c5538a4f197a00143eb8dce805f27f4013c0870bb605340cc8581021215e2012cc2f004e0092015ceb11505009604385df162e06e40d680390312152403c804c8037001c150826f03a2086a00cc09d0a150056395813c8017063c0988166800f00f40058015003a001c00d8047009600640878025083602cc4fe802b06ca03ac1188bd113b500ae07489d5131a2374537893c804b001c0258019021e018405983af137e106c01285bb0c1603a444d8048804b039c4f289d706ca07e200cc3df003a001c0a780e1005600644408987004a015c29981e509f600bc08a40258f6a057c45d848900760a5419d86ea80330074070802b029e132c1ef87b5000e057c4df841b0ff60aec183802505a22a1c00c82f70912020c02b80ab0cb617dc1b0837d001a033c07284f504461b9c4fe82550225012e3da800702be0dec631845308520aca023c01b0016005405683df185e1fec052403581d62b944ef40158016006c4b78047002a00d402582bb00ca03f414880590a15012e059800713021e6c3de893d154e1fec02580ea806b038400d40158036002c0b680550576019400a82910a15005600d804701c225bc01a860b01d626fc02980150339015600d804701c2053c003896f034a057c3fd89fd0b8604a4075820113be106c0f6819102fa) (ReplayFast.packedGroup 3 0xdcc1eb82bb079e01dc00980f918163b4c05e81848027001c002800d07ae0dcc07682bb079a00445de80d101a60a645628337068a0614141866f0ce215ea006c00d003600463fe8005144207c4007400d8ff200143fd808e8017003c002c007001a000c00b80130042007438b8023000a002c003888107be0614148800300b2007c1838019002a1b1a005c0070046000c15d80a907be007407689f10016282c04880430bc229040084023857622041ef8485081a000c07687cb0016024402189bf0066177458b814d0ce5008600680170035007e2ee80308037000c4f780eb13a2001c13d80b10ec2006c1738a088037)) (q (ReplayFast.packedGroup 1 0x40088071000900060028003001e0044002800d07ae041400085dd019204740688e4c8007001400787f90012001c0088003098e0b8c00680ed000a) (ReplayFast.packedGroup 0 0x16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446668 : (runProg 6 (evenMask 217) (s2446668,get4 s2446668 0) p2446668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h60 h64 h96 h120 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2446668 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z800 96),Z4139,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1490,Z2330⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3527,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z935,(R u96 Z1653 96),(R Z2487 u128 128)⟩,⟨⟨Z480,Z3769,Z480,Z480⟩,Z1091,(R u37 Z1885 37),Z2657⟩,⟨⟨(R Z625 u5 5),Z3975,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z1279 121),(R Z2169 u122 122),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R (R Z4163 u56 56) u120 120),Z859,Z859⟩,Z1520,Z2362⟩,⟨⟨(R u71 Z365 71),Z3575,(R u71 Z365 71),(R u71 Z365 71)⟩,Z973,Z1749,Z2545⟩,⟨⟨Z503,Z3824,Z503,Z503⟩,Z1128,(R u101 Z1938 101),(R u37 Z2712 37)⟩,⟨⟨Z679,Z4005,Z679,Z679⟩,Z1331,Z2220,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨Z159,Z3425,Z159,Z159⟩,Z883,Z1544,Z2382⟩,⟨⟨(R u65 Z424 65),Z3645,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1006,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2591 u122 122)⟩,⟨⟨(R Z543 u67 67),Z3868,(R Z543 u67 67),(R Z543 u67 67)⟩,(R u71 Z1171 71),(R u57 Z2074 57),Z2771⟩,⟨⟨(R u7 Z716 7),Z4032,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1367,Z2238,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3469,(R Z190 u67 67),(R Z190 u67 67)⟩,Z908,(R u96 Z1588 96),Z2435⟩,⟨⟨Z455,Z3716,Z455,Z455⟩,(R Z1046 u5 5),Z1848,Z2630⟩,⟨⟨Z584,Z3943,Z584,Z584⟩,Z1235,(R Z2138 u58 58),Z2806⟩,⟨⟨Z759,Z4063,Z759,Z759⟩,Z1428,Z2267,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z804 96),(R (R Z4143 u56 56) u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,(R Z1498 u125 125),Z2341⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3536,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z945,(R (R u96 Z1657 96) u128 128),(R u57 Z2497 57)⟩,⟨⟨Z484,Z3780,Z484,Z484⟩,Z1099,(R u101 Z1901 101),(R u60 Z2667 60)⟩,⟨⟨Z635,Z3981,Z635,Z635⟩,Z1305,Z2175,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,(R u65 Z67 65),(R u65 Z67 65)⟩,Z868,(R u96 Z1530 96),Z2368⟩,⟨⟨(R u71 Z369 71),Z3589,(R u71 Z369 71),(R u71 Z369 71)⟩,Z986,Z1753,(R Z2562 u58 58)⟩,⟨⟨(R Z515 u3 3),Z3837,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u7 Z1139 7),Z1957,(R u37 Z2720 37)⟩,⟨⟨Z691,Z4012,Z691,Z691⟩,(R Z1338 u122 122),Z2224,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3432,(R Z163 u3 3),(R Z163 u3 3)⟩,Z892,Z1553,(R Z2408 u39 39)⟩,⟨⟨Z436,Z3661,Z436,Z436⟩,Z1015,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2597⟩,⟨⟨Z555,Z3876,Z555,Z555⟩,Z1177,(R u121 Z2100 121),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z733 71),Z4041,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1385,(R u60 Z2242 60),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z266,Z3500,Z266,Z266⟩,Z912,Z1594,Z2457⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,Z1056,Z1857,Z2641⟩,⟨⟨Z593,Z3952,Z593,Z593⟩,(R u57 Z1245 57),(R Z2143 u58 58),Z2843⟩,⟨⟨(R Z782 u32 32),Z4107,(R Z782 u32 32),(R Z782 u32 32)⟩,(R u96 Z1437 96),(R u37 Z2285 37),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3327,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4148,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1506,Z2346⟩,⟨⟨(R u7 Z340 7),Z3563,(R u7 Z340 7),(R u7 Z340 7)⟩,Z952,Z1727,(R u121 Z2516 121)⟩,⟨⟨Z488,Z3786,Z488,Z488⟩,Z1110,(R u37 Z1911 37),Z2689⟩,⟨⟨(R Z651 u69 69),Z3990,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1312 u28 28) u58 58),Z2191,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3386,(R u65 Z71 65),(R u65 Z71 65)⟩,Z875,Z1534,Z2372⟩,⟨⟨(R u1 Z389 1),Z3608,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z995 u28 28),Z1758,(R Z2567 u58 58)⟩,⟨⟨Z525,Z3858,Z525,Z525⟩,(R u7 Z1149 7),Z2052,(R u101 Z2738 101)⟩,⟨⟨Z699,Z4018,Z699,Z699⟩,Z1355,(R u60 Z2229 60),(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z182,Z3443,Z182,Z182⟩,Z899,(R Z1577 u32 32),Z2415⟩,⟨⟨Z444,Z3670,Z444,Z444⟩,Z1020,Z1828,Z2607⟩,⟨⟨(R Z572 u28 28),Z3883,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1206 u32 32) u56 56),(R Z2112 u97 97),Z2796⟩,⟨⟨(R u71 Z742 71),(R (R Z4046 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1391,Z2251,Z3166⟩⟩,⟨⟨⟨Z290,Z3509,Z290,Z290⟩,Z917,Z1605,Z2468⟩,⟨⟨Z469,Z3750,Z469,Z469⟩,(R Z1070 u69 69),Z1865,Z2645⟩,⟨⟨Z597,Z3958,Z597,Z597⟩,(R u57 Z1253 57),Z2154,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z788,Z4112,Z788,Z788⟩,Z1461,(R u101 Z2304 101),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3333,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R (R Z4154 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1510,Z2356⟩,⟨⟨(R u7 Z344 7),Z3569,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z966 u67 67),Z1732,(R u121 Z2529 121)⟩,⟨⟨Z494,Z3810,Z494,Z494⟩,Z1122,(R u101 Z1934 101),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z673,(R (R Z3995 u56 56) u120 120),Z673,Z673⟩,Z1317,Z2203,Z2999⟩⟩,⟨⟨⟨Z154,Z3408,Z154,Z154⟩,Z879,(R u96 Z1540 96),Z2377⟩,⟨⟨(R u65 Z415 65),Z3632,(R u65 Z415 65),(R u65 Z415 65)⟩,Z999,Z1765,Z2583⟩,⟨⟨Z535,Z3862,Z535,Z535⟩,(R u71 Z1163 71),(R (R Z2061 u103 103) u120 120),Z2758⟩,⟨⟨Z704,Z4027,Z704,Z704⟩,(R Z1363 u28 28),Z2234,(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨⟨Z186,Z3454,Z186,Z186⟩,Z904,(R u96 Z1583 96),Z2427⟩,⟨⟨Z451,Z3710,Z451,Z451⟩,Z1025,Z1842,Z2618⟩,⟨⟨Z577,Z3939,Z577,Z577⟩,(R u96 Z1219 96),Z2126,(R Z2801 u120 120)⟩,⟨⟨(R u71 Z749 71),Z4057,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1422,Z2258,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3519,(R Z296 u69 69),(R Z296 u69 69)⟩,Z924,(R u96 Z1637 96),Z2483⟩,⟨⟨Z476,Z3755,Z476,Z476⟩,Z1076,Z1869,Z2650⟩,⟨⟨Z605,Z3964,Z605,Z605⟩,(R u121 Z1271 121),(R Z2164 u122 122),(R u57 Z2921 57)⟩,⟨⟨Z795,Z4134,Z795,Z795⟩,Z1472,(R u101 Z2317 101),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z801 96),Z4140,(R u96 Z801 96),(R u96 Z801 96)⟩,(R Z1495 u125 125),Z2335⟩,⟨⟨(R u71 Z320 71),Z3528,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z938 u3 3),(R (R u96 Z1654 96) u128 128),Z2488⟩,⟨⟨Z481,Z3775,Z481,Z481⟩,Z1095,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2661 60)⟩,⟨⟨Z628,(R (R Z3976 u56 56) u120 120),Z628,Z628⟩,(R u121 Z1280 121),Z2170,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3341,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R (R Z4164 u56 56) u120 120),Z864,Z864⟩,(R u96 Z1527 96),Z2365⟩,⟨⟨(R u71 Z366 71),Z3577,(R u71 Z366 71),(R u71 Z366 71)⟩,Z974,Z1750,Z2547⟩,⟨⟨Z509,Z3830,Z509,Z509⟩,Z1129,(R u101 Z1939 101),(R u37 Z2714 37)⟩,⟨⟨Z684,Z4008,Z684,Z684⟩,Z1335,Z2221,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z160,Z3427,Z160,Z160⟩,Z884,Z1545,Z2383⟩,⟨⟨(R u65 Z427 65),Z3647,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1007,Z1799,(R Z2592 u122 122)⟩,⟨⟨(R Z544 u67 67),Z3873,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u71 Z1172 71),(R Z2086 u33 33),Z2772⟩,⟨⟨(R u7 Z722 7),Z4033,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1378,(R u60 Z2239 60),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z247,Z3475,Z247,Z247⟩,Z909,(R u96 Z1589 96),Z2439⟩,⟨⟨Z456,Z3718,Z456,Z456⟩,(R Z1049 u5 5),Z1852,Z2633⟩,⟨⟨Z585,Z3944,Z585,Z585⟩,(R u57 Z1239 57),(R Z2140 u58 58),Z2824⟩,⟨⟨Z769,Z4064,Z769,Z769⟩,(R u96 Z1431 96),(R Z2270 u124 124),(R (R Z3210 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z4145,Z811,Z811⟩,(R Z1499 u125 125),Z2342⟩,⟨⟨Z334,Z3546,Z334,Z334⟩,Z947,(R (R u96 Z1658 96) u128 128),(R u57 Z2499 57)⟩,⟨⟨Z485,Z3782,Z485,Z485⟩,Z1102,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2676⟩,⟨⟨(R Z646 u69 69),Z3982,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1309 u28 28),Z2177,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R u65 Z68 65),(R u65 Z68 65)⟩,Z869,Z1531,Z2369⟩,⟨⟨(R u71 Z370 71),Z3591,(R u71 Z370 71),(R u71 Z370 71)⟩,Z989,Z1754,(R Z2563 u58 58)⟩,⟨⟨Z520,Z3840,Z520,Z520⟩,(R u7 Z1141 7),Z2011,(R u101 Z2729 101)⟩,⟨⟨Z694,(R (R Z4013 u56 56) u120 120),Z694,Z694⟩,(R Z1339 u122 122),Z2225,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3433,(R Z164 u3 3),(R Z164 u3 3)⟩,Z894,Z1564,Z2409⟩,⟨⟨Z440,Z3663,Z440,Z440⟩,Z1017,Z1818,Z2598⟩,⟨⟨(R Z569 u28 28),Z3877,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1182,(R u121 Z2102 121),Z2784⟩,⟨⟨(R u71 Z736 71),Z4042,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1388,(R u60 Z2243 60),Z3158⟩⟩,⟨⟨⟨Z267,Z3503,Z267,Z267⟩,Z913,Z1595,Z2462⟩,⟨⟨Z460,Z3724,Z460,Z460⟩,Z1058,Z1860,Z2642⟩,⟨⟨Z594,Z3953,Z594,Z594⟩,(R u57 Z1248 57),Z2144,Z2847⟩,⟨⟨(R Z783 u32 32),Z4108,(R Z783 u32 32),(R Z783 u32 32)⟩,(R Z1444 u124 124),(R u37 Z2291 37),Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3328,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z833,(R (R Z4149 u56 56) u120 120),Z833,Z833⟩,Z1507,Z2347⟩,⟨⟨(R u7 Z341 7),Z3564,(R u7 Z341 7),(R u7 Z341 7)⟩,Z958,Z1729,(R u121 Z2519 121)⟩,⟨⟨Z490,Z3787,Z490,Z490⟩,Z1115,(R u37 Z1913 37),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z652,Z3991,Z652,Z652⟩,(R Z1313 u58 58),Z2193,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z141,Z3388,Z141,Z141⟩,Z876,(R u96 Z1537 96),Z2373⟩,⟨⟨(R u1 Z392 1),Z3610,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z996 u28 28),(R Z1760 u97 97),Z2574⟩,⟨⟨Z526,Z3859,Z526,Z526⟩,Z1151,Z2055,(R u101 Z2742 101)⟩,⟨⟨Z700,Z4022,Z700,Z700⟩,Z1358,(R u60 Z2231 60),(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z183,Z3445,Z183,Z183⟩,Z901,(R u96 Z1580 96),Z2418⟩,⟨⟨Z446,Z3699,Z446,Z446⟩,Z1021,Z1833,Z2610⟩,⟨⟨Z573,Z3887,Z573,Z573⟩,Z1209,Z2117,Z2797⟩,⟨⟨(R u71 Z745 71),Z4048,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1392,Z2253,Z3167⟩⟩,⟨⟨⟨Z293,Z3512,Z293,Z293⟩,Z919,(R u96 Z1633 96),Z2472⟩,⟨⟨Z470,Z3752,Z470,Z470⟩,(R Z1072 u69 69),Z1866,Z2646⟩,⟨⟨Z598,Z3959,Z598,Z598⟩,(R u121 Z1265 121),Z2156,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u96 Z790 96),Z4113,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1467,(R u101 Z2307 101),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3335,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),Z4157,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1517,Z2358⟩,⟨⟨(R u71 Z361 71),Z3570,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z968 u67 67),(R Z1734 u33 33),(R u121 Z2532 121)⟩,⟨⟨Z496,Z3811,Z496,Z496⟩,Z1123,(R u101 Z1935 101),Z2700⟩,⟨⟨Z675,Z3997,Z675,Z675⟩,Z1319,Z2217,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨Z155,Z3412,Z155,Z155⟩,Z880,(R u96 Z1541 96),Z2378⟩,⟨⟨(R u65 Z418 65),Z3635,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1000,Z1773,(R Z2588 u122 122)⟩,⟨⟨Z538,Z3863,Z538,Z538⟩,(R u71 Z1165 71),Z2064,Z2760⟩,⟨⟨(R u7 Z710 7),Z4028,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1364 u28 28),(R u60 Z2235 60),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨⟨Z187,Z3455,Z187,Z187⟩,Z905,(R u96 Z1584 96),(R Z2430 u103 103)⟩,⟨⟨Z452,Z3712,Z452,Z452⟩,Z1028,Z1843,Z2619⟩,⟨⟨Z579,Z3940,Z579,Z579⟩,(R u96 Z1222 96),Z2128,(R Z2802 u120 120)⟩,⟨⟨(R u71 Z751 71),Z4058,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1423,Z2260,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3521,(R Z298 u69 69),(R Z298 u69 69)⟩,Z926,(R u96 Z1638 96),(R Z2484 u128 128)⟩,⟨⟨Z477,Z3756,Z477,Z477⟩,Z1080,Z1870,Z2651⟩,⟨⟨Z609,Z3968,Z609,Z609⟩,(R u121 Z1274 121),(R Z2166 u122 122),(R u57 Z2922 57)⟩,⟨⟨(R u96 Z796 96),Z4135,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1475,(R u101 Z2320 101),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3319,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z802,Z4141,Z802,Z802⟩,(R Z1496 u125 125),Z2336⟩,⟨⟨(R u71 Z321 71),Z3530,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z940 u3 3),(R (R u96 Z1655 96) u128 128),(R u57 Z2490 57)⟩,⟨⟨Z482,Z3776,Z482,Z482⟩,Z1097,(R u101 Z1891 101),(R u60 Z2662 60)⟩,⟨⟨Z631,Z3978,Z631,Z631⟩,Z1282,Z2172,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z865,Z4167,Z865,Z865⟩,(R u96 Z1528 96),Z2366⟩,⟨⟨(R u71 Z367 71),Z3578,(R u71 Z367 71),(R u71 Z367 71)⟩,Z977,Z1751,Z2553⟩,⟨⟨Z512,Z3833,Z512,Z512⟩,(R u7 Z1135 7),(R u101 Z1940 101),(R u37 Z2716 37)⟩,⟨⟨Z685,Z4010,Z685,Z685⟩,(R Z1336 u122 122),Z2222,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z161,Z3428,Z161,Z161⟩,Z889,Z1546,(R Z2404 u39 39)⟩,⟨⟨(R u65 Z430 65),Z3651,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1008,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2593 u122 122)⟩,⟨⟨(R Z545 u67 67),Z3874,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u71 Z1174 71),(R u121 Z2093 121),Z2773⟩,⟨⟨(R u7 Z723 7),Z4034,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1379,(R u60 Z2240 60),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z261,Z3477,Z261,Z261⟩,Z910,Z1590,(R u64 Z2447 64)⟩,⟨⟨Z457,Z3719,Z457,Z457⟩,Z1051,Z1853,Z2636⟩,⟨⟨Z588,Z3948,Z588,Z588⟩,(R u57 Z1242 57),(R Z2141 u58 58),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z771,Z4105,Z771,Z771⟩,(R u96 Z1432 96),Z2276,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3324,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u1 Z814 1),Z4146,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1500,Z2344⟩,⟨⟨(R u7 Z335 7),Z3547,(R u7 Z335 7),(R u7 Z335 7)⟩,Z948,Z1712,(R u57 Z2503 57)⟩,⟨⟨Z486,Z3783,Z486,Z486⟩,Z1105,Z1905,Z2677⟩,⟨⟨(R Z647 u69 69),Z3983,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1310 u28 28) u58 58),Z2179,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3384,(R u65 Z69 65),(R u65 Z69 65)⟩,Z871,Z1532,Z2370⟩,⟨⟨Z386,Z3593,Z386,Z386⟩,(R Z992 u28 28),Z1755,(R Z2565 u58 58)⟩,⟨⟨Z522,Z3841,Z522,Z522⟩,(R u7 Z1146 7),Z2029,(R u101 Z2732 101)⟩,⟨⟨Z697,Z4015,Z697,Z697⟩,(R Z1340 u122 122),(R u60 Z2226 60),(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z179,Z3437,Z179,Z179⟩,Z895,Z1565,Z2411⟩,⟨⟨Z441,Z3665,Z441,Z441⟩,Z1018,Z1820,Z2601⟩,⟨⟨(R Z570 u28 28),Z3880,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1183,(R u121 Z2106 121),Z2786⟩,⟨⟨(R u71 Z739 71),Z4043,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1389,Z2245,(R u64 Z3161 64)⟩⟩,⟨⟨⟨Z287,Z3505,Z287,Z287⟩,Z915,Z1597,Z2463⟩,⟨⟨Z462,Z3725,Z462,Z462⟩,Z1060,Z1861,Z2643⟩,⟨⟨Z595,Z3954,Z595,Z595⟩,(R u57 Z1250 57),Z2145,Z2850⟩,⟨⟨Z785,Z4109,Z785,Z785⟩,Z1447,(R u37 Z2294 37),Z3256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3330,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z4151,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1508,Z2348⟩,⟨⟨(R u7 Z342 7),Z3566,(R u7 Z342 7),(R u7 Z342 7)⟩,Z961,Z1730,(R u121 Z2523 121)⟩,⟨⟨Z491,Z3789,Z491,Z491⟩,Z1117,(R u101 Z1932 101),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z656,Z3992,Z656,Z656⟩,(R (R Z1314 u28 28) u58 58),Z2194,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z152,Z3390,Z152,Z152⟩,Z877,(R u96 Z1538 96),Z2374⟩,⟨⟨(R u1 Z398 1),Z3613,(R u1 Z398 1),(R u1 Z398 1)⟩,Z997,(R Z1761 u97 97),Z2579⟩,⟨⟨Z529,Z3860,Z529,Z529⟩,(R u71 Z1158 71),(R (R Z2058 u103 103) u120 120),(R Z2748 u125 125)⟩,⟨⟨Z701,Z4025,Z701,Z701⟩,Z1361,Z2232,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z184,Z3446,Z184,Z184⟩,Z902,(R u96 Z1581 96),Z2420⟩,⟨⟨Z447,Z3707,Z447,Z447⟩,Z1022,Z1834,Z2615⟩,⟨⟨Z574,Z3890,Z574,Z574⟩,(R u96 Z1210 96),Z2119,Z2798⟩,⟨⟨(R u71 Z746 71),Z4053,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1393,Z2254,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3515,(R Z294 u69 69),(R Z294 u69 69)⟩,Z921,(R u96 Z1634 96),Z2476⟩,⟨⟨Z472,Z3753,Z472,Z472⟩,(R Z1073 u69 69),Z1867,Z2647⟩,⟨⟨Z599,Z3962,Z599,Z599⟩,(R u121 Z1268 121),Z2158,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z791,Z4132,Z791,Z791⟩,Z1469,(R u101 Z2311 101),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3336,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R (R Z4158 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1518,Z2359⟩,⟨⟨(R u71 Z363 71),Z3572,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z969 u67 67),(R Z1735 u33 33),Z2541⟩,⟨⟨Z499,Z3820,Z499,Z499⟩,Z1124,(R u101 Z1936 101),(R u37 Z2703 37)⟩,⟨⟨Z677,Z3999,Z677,Z677⟩,Z1320,Z2218,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z157,Z3422,Z157,Z157⟩,Z881,(R u96 Z1542 96),Z2380⟩,⟨⟨(R u65 Z421 65),Z3641,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1002,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2589 u122 122)⟩,⟨⟨(R Z540 u67 67),Z3864,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u71 Z1167 71),(R u57 Z2067 57),Z2762⟩,⟨⟨(R u7 Z713 7),Z4029,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1365 u28 28),Z2236,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3456,(R Z188 u67 67),(R Z188 u67 67)⟩,Z906,(R u96 Z1585 96),(R Z2432 u103 103)⟩,⟨⟨Z453,Z3713,Z453,Z453⟩,Z1032,Z1844,Z2624⟩,⟨⟨Z581,Z3941,Z581,Z581⟩,(R u96 Z1225 96),Z2132,(R Z2803 u120 120)⟩,⟨⟨Z754,Z4059,Z754,Z754⟩,(R u96 Z1425 96),Z2262,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3522,(R u7 Z304 7),(R u7 Z304 7)⟩,Z928,(R u96 Z1644 96),(R Z2485 u128 128)⟩,⟨⟨Z478,Z3759,Z478,Z478⟩,Z1083,(R u37 Z1875 37),(R u60 Z2655 60)⟩,⟨⟨(R Z620 u5 5),Z3971,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u121 Z1276 121),(R Z2167 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z797,(R (R Z4136 u56 56) u120 120),Z797,Z797⟩,Z1481,(R Z2325 u125 125),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z803 96),Z4142,(R u96 Z803 96),(R u96 Z803 96)⟩,(R Z1497 u125 125),Z2340⟩,⟨⟨(R u71 Z330 71),Z3531,(R u71 Z330 71),(R u71 Z330 71)⟩,Z944,(R (R u96 Z1656 96) u128 128),(R u57 Z2493 57)⟩,⟨⟨Z483,Z3778,Z483,Z483⟩,Z1098,(R u101 Z1892 101),Z2663⟩,⟨⟨Z632,Z3980,Z632,Z632⟩,Z1288,Z2174,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,(R u65 Z66 65),(R u65 Z66 65)⟩,Z866,(R u96 Z1529 96),Z2367⟩,⟨⟨(R u71 Z368 71),Z3579,(R u71 Z368 71),(R u71 Z368 71)⟩,Z980,Z1752,Z2560⟩,⟨⟨(R Z514 u3 3),Z3835,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u7 Z1137 7),(R u101 Z1941 101),(R u37 Z2719 37)⟩,⟨⟨Z688,Z4011,Z688,Z688⟩,(R Z1337 u122 122),Z2223,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3430,(R Z162 u3 3),(R Z162 u3 3)⟩,Z891,Z1551,(R Z2406 u39 39)⟩,⟨⟨(R u65 Z431 65),Z3658,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1012,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2594⟩,⟨⟨Z546,Z3875,Z546,Z546⟩,(R u71 Z1175 71),(R u121 Z2096 121),(R Z2774 u56 56)⟩,⟨⟨(R u7 Z725 7),Z4038,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1384,Z2241,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z264,Z3488,Z264,Z264⟩,Z911,Z1592,(R u64 Z2454 64)⟩,⟨⟨Z458,Z3721,Z458,Z458⟩,Z1054,Z1856,Z2639⟩,⟨⟨Z590,Z3951,Z590,Z590⟩,(R u57 Z1244 57),(R Z2142 u58 58),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z776,Z4106,Z776,Z776⟩,Z1434,(R u37 Z2278 37),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3326,Z35,Z35⟩,⟨(R u1 Z821 1),Z4147,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1505,Z2345⟩,⟨⟨(R u7 Z339 7),Z3550,(R u7 Z339 7),(R u7 Z339 7)⟩,Z950,Z1726,(R Z2511 u33 33)⟩,⟨⟨Z487,Z3784,Z487,Z487⟩,Z1106,(R u37 Z1910 37),Z2683⟩,⟨⟨(R Z650 u69 69),Z3987,(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R Z1311 u28 28) u58 58),Z2183,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,(R u65 Z70 65),(R u65 Z70 65)⟩,Z873,Z1533,Z2371⟩,⟨⟨Z387,Z3596,Z387,Z387⟩,(R Z994 u28 28),Z1757,(R Z2566 u58 58)⟩,⟨⟨Z523,Z3854,Z523,Z523⟩,(R u7 Z1148 7),Z2048,(R u101 Z2736 101)⟩,⟨⟨Z698,Z4017,Z698,Z698⟩,Z1341,Z2227,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z181,Z3439,Z181,Z181⟩,Z897,Z1566,Z2414⟩,⟨⟨Z443,Z3666,Z443,Z443⟩,Z1019,Z1822,Z2604⟩,⟨⟨(R Z571 u28 28),Z3881,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1194,(R u121 Z2109 121),Z2788⟩,⟨⟨(R u71 Z740 71),Z4045,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1390,Z2250,(R u64 Z3162 64)⟩⟩,⟨⟨⟨Z289,Z3508,Z289,Z289⟩,Z916,Z1598,Z2465⟩,⟨⟨Z467,Z3733,Z467,Z467⟩,Z1062,Z1863,Z2644⟩,⟨⟨Z596,(R (R Z3956 u56 56) u120 120),Z596,Z596⟩,(R u57 Z1251 57),Z2150,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R u96 Z787 96),(R (R Z4110 u56 56) u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,Z1455,Z2299,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3331,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z4153,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1509,Z2349⟩,⟨⟨(R u7 Z343 7),Z3568,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z964 u67 67),Z1731,(R u121 Z2525 121)⟩,⟨⟨Z493,Z3792,Z493,Z493⟩,Z1120,(R u101 Z1933 101),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z662,Z3993,Z662,Z662⟩,Z1316,Z2195,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z153,Z3401,Z153,Z153⟩,Z878,(R u96 Z1539 96),Z2375⟩,⟨⟨Z410,Z3620,Z410,Z410⟩,Z998,(R Z1763 u97 97),Z2580⟩,⟨⟨Z531,Z3861,Z531,Z531⟩,(R u71 Z1161 71),(R (R Z2060 u103 103) u120 120),Z2753⟩,⟨⟨Z702,Z4026,Z702,Z702⟩,(R Z1362 u28 28),(R u60 Z2233 60),(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z185,Z3451,Z185,Z185⟩,Z903,(R u96 Z1582 96),Z2424⟩,⟨⟨Z450,Z3708,Z450,Z450⟩,Z1023,Z1839,Z2616⟩,⟨⟨Z576,Z3892,Z576,Z576⟩,(R u96 Z1213 96),Z2121,Z2799⟩,⟨⟨(R u71 Z748 71),Z4056,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u96 Z1421 96),Z2256,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3517,(R Z295 u69 69),(R Z295 u69 69)⟩,Z922,(R u96 Z1635 96),(R Z2482 u128 128)⟩,⟨⟨Z473,Z3754,Z473,Z473⟩,(R Z1075 u69 69),Z1868,(R u60 Z2649 60)⟩,⟨⟨Z602,Z3963,Z602,Z602⟩,(R u121 Z1270 121),Z2161,(R u57 Z2920 57)⟩,⟨⟨(R u96 Z794 96),Z4133,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1470,(R u101 Z2313 101),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z61,Z3337,Z61,Z61⟩,⟨(R u65 Z854 65),Z4160,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1519,Z2361⟩,⟨⟨(R u71 Z364 71),Z3574,(R u71 Z364 71),(R u71 Z364 71)⟩,Z970,(R Z1737 u33 33),Z2544⟩,⟨⟨Z500,Z3823,Z500,Z500⟩,Z1126,(R u101 Z1937 101),(R u37 Z2710 37)⟩,⟨⟨Z678,Z4000,Z678,Z678⟩,Z1322,Z2219,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z158,Z3424,Z158,Z158⟩,Z882,Z1543,Z2381⟩,⟨⟨(R u65 Z422 65),Z3644,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1003,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2590⟩,⟨⟨(R Z541 u67 67),Z3866,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u71 Z1169 71),(R u57 Z2070 57),Z2770⟩,⟨⟨(R u7 Z714 7),(R (R Z4030 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1366 u28 28),(R u60 Z2237 60),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3458,(R Z189 u67 67),(R Z189 u67 67)⟩,Z907,(R u96 Z1586 96),(R Z2434 u103 103)⟩,⟨⟨Z454,Z3715,Z454,Z454⟩,(R Z1044 u5 5),Z1846,Z2627⟩,⟨⟨Z583,Z3942,Z583,Z583⟩,(R Z1231 u120 120),Z2135,(R Z2805 u120 120)⟩,⟨⟨Z758,(R (R Z4061 u56 56) u120 120),Z758,Z758⟩,(R u96 Z1426 96),Z2264,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3524,(R u7 Z305 7),(R u7 Z305 7)⟩,Z932,(R u96 Z1646 96),(R Z2486 u128 128)⟩,⟨⟨Z479,Z3763,Z479,Z479⟩,Z1085,(R u37 Z1876 37),(R u60 Z2656 60)⟩,⟨⟨(R Z621 u5 5),Z3973,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1277 121),(R Z2168 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R u96 Z798 96),Z4138,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1487,Z2329,(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446668 ok2446668)
