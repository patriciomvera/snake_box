import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2480637 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117659019165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331913224) (lf 15906513101) (lf 1007715)) (node (node (lf 1187857) (lf 12885491776) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 1794139) (lf 140204578693311)) (node (node (lf 102815008792731) (lf 126458199326806) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559987) (lf 141302345474257) (lf 3359031)) (node (lf 15100813457) (lf 140200686117047) (lf 7315742819) (lf 3539325))) (node (node (node (lf 2483200005) (lf 125355869110316) (lf 2483200005) (lf 2483200005)) (lf 837765199746654370) (lf 1958095) (lf 1859795)) (node (node (lf 1812111379) (lf 14362001475) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 68725718605909) (lf 3162371)) (node (node (lf 86322065875085) (lf 1966204) (lf 86322065875085) (lf 86322065875085)) (lf 1548349) (lf 15772475619) (lf 3227973)) (node (lf 29140078370853) (lf 1441187619047702560) (lf 132507057873125) (lf 12886007872))) (node (node (node (lf 319495) (lf 125356405981236) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 14698569875) (lf 17114783975)) (node (node (lf 117110136283283) (lf 14227767368) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 121510330736797) (lf 3293455)) (node (lf 2080595991) (lf 68723570810925) (lf 8707908163813707907236) (lf 3342687)) (node (lf 125905692598437) (lf 55531042054213) (lf 132507192090799) (lf 15435874311))) (node (node (node (lf 112710479093893) (lf 126456051843126) (lf 112710479093893) (lf 112710479093893)) (lf 16040468655) (lf 1761367) (lf 17114816699)) (node (node (lf 118209782145171) (lf 15436734566) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 123710025162911) (lf 3375401)) (node (lf 53330676293661) (lf 35738356244511) (lf 1908841) (lf 3342703)) (node (lf 127004935774371) (lf 745551) (lf 141303419363537) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 16107503656) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 13758931085) (lf 2023669)) (node (node (lf 3288604689) (lf 117660629778496) (lf 3288604689) (lf 3288604689)) (lf 132504104607919) (lf 14967087323) (lf 9445881521099733975230)) (node (node (lf 120407194820755) (lf 125359358771296) (lf 120407194820755) (lf 120407194820755)) (lf 138001394393259) (lf 1153045214564941984) (lf 3522871)) (node (lf 2617548835) (lf 105015911309471) (lf 16040960235) (lf 3441023))) (node (node (node (lf 11074084997) (lf 139649520484396) (lf 11074084997) (lf 11074084997)) (lf 59926672416811) (lf 123709085556881) (lf 16443547861)) (node (node (lf 1220629) (lf 15301640259) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 68725987057693) (lf 3285391)) (node (lf 121508719763613) (lf 33539064504365) (lf 59930430972003) (lf 3244363)) (node (lf 29140078338053) (lf 9445602264933595480224) (lf 132507057823917) (lf 589831))) (node (node (node (lf 1630343) (lf 139650057355316) (lf 1630343) (lf 1630343)) (lf 8707709976289488437388) (lf 51132995624981) (lf 16577781943)) (node (node (lf 14295408773) (lf 15435874376) (lf 14295408773) (lf 14295408773)) (lf 11363464594523139899412) (lf 995415378645057692) (lf 3162391)) (node (lf 12819112095) (lf 106115557187741) (lf 1892455) (lf 3391845)) (node (lf 125906229502117) (lf 117111747289221) (lf 140203773485287) (lf 1106044))) (node (node (node (lf 647185) (lf 105565599039546) (lf 647185) (lf 647185)) (lf 12819226791) (lf 1108007568553951382) (lf 1711436586065690684)) (node (node (lf 1237129) (lf 1695868) (lf 1237129) (lf 1237129)) (lf 1499317) (lf 140202699579551) (lf 3309867)) (node (lf 106113677910173) (lf 69823350956087) (lf 7047274537) (lf 3424627)) (node (lf 127005875298467) (lf 12175328519692063703106) (lf 141303419347121) (lf 139648446742556)))) (node (node (node (node (lf 1597587) (lf 100067101294636) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 8707854109071898083468) (lf 2007219)) (node (node (lf 10805715085) (lf 16107700288) (lf 10805715085) (lf 10805715085)) (lf 132504104607917) (lf 14967070931) (lf 141304358904033)) (node (node (lf 981886983952621714) (lf 139653010145376) (lf 981886983952621714) (lf 981886983952621714)) (lf 102816351084699) (lf 1859683) (lf 3522875)) (node (lf 12013838499) (lf 140200551833775) (lf 9224444023324234498218) (lf 11275395112))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (lf 97318390292621) (lf 1008921229322190992) (lf 1040503)) (node (node (lf 46731190509573) (lf 1966147) (lf 46731190509573) (lf 46731190509573)) (lf 12148170915) (lf 105180088500219139439820828) (lf 3449251)) (node (lf 8117414157133615939732) (lf 68723570860061) (lf 13134568226422340206628) (lf 3424597)) (node (lf 95119098552483) (lf 680003) (lf 1080994218401956012) (lf 14227767303))) (node (node (node (lf 9731907717) (lf 13087719478) (lf 9731907717) (lf 9731907717)) (lf 4228259887) (lf 12544200348022960848916) (lf 2056315)) (node (node (lf 117110136348821) (lf 14227767375) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 69825498701911) (lf 3178785)) (node (lf 14966579355) (lf 106115557073053) (lf 108203214755541699262988326) (lf 3359079)) (node (lf 8412526037914533249156) (lf 1026932878448541828) (lf 9372026984762366017742) (lf 100066027552796))) (node (node (node (lf 9961593105864873607174) (lf 117660227125306) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 712789) (lf 2089087)) (node (node (lf 87970997764232) (lf 123159530176596) (lf 87970997764232) (lf 87970997764232)) (lf 1581237) (lf 1843297) (lf 3260721)) (node (lf 123708011454623) (lf 34638576148511) (lf 7047028777) (lf 3187075)) (node (lf 8486322024707295297670) (lf 1925315) (lf 9445818464107210014896) (lf 102265856147496)))) (node (node (node (node (lf 1409359877) (lf 13892943916) (lf 1409359877) (lf 1409359877)) (lf 129205167038635) (lf 909391) (lf 2023603)) (node (node (lf 14027202705) (lf 1597512) (lf 14027202705) (lf 14027202705)) (lf 132504104607889) (lf 16846119067) (lf 141304291786976)) (node (node (lf 85837127663781805736280076) (lf 139653278580836) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9224227824150620029082) (lf 6913024035) (lf 3440961)) (node (lf 1351717) (lf 1581121) (lf 68726792429645) (lf 12214255623))) (node (node (node (lf 7231862348606289805445) (lf 13893009460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739125901) (lf 14698586323) (lf 8523800679)) (node (node (lf 10537312403) (lf 17046683715) (lf 10537312403) (lf 10537312403)) (lf 12282388627) (lf 121510733455517) (lf 3162383)) (node (lf 2214846491) (lf 35738221912093) (lf 128108474179749) (lf 3211615)) (node (lf 125905692565667) (lf 1728707) (lf 69826438324327) (lf 15033171975))) (node (node (node (lf 95117487743109) (lf 116560447045686) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 1098999269653364884) (lf 8389615675)) (node (node (lf 12282159251) (lf 15033172047) (lf 12282159251) (lf 12282159251)) (lf 11437512784544503578646) (lf 123710025195735) (lf 3211559)) (node (lf 1318945) (lf 864795044384964764) (lf 8781695141208057757862) (lf 3211631)) (node (lf 56628540153895) (lf 1035941177349128326) (lf 9372022478413690945710) (lf 13892812828))) (node (node (node (lf 1302663) (lf 12483264570) (lf 1302663) (lf 1302663)) (lf 35737416605713) (lf 794709) (lf 14093884496544365527102)) (node (node (lf 50031738724379) (lf 14228095060) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 12986944728738600452128) (lf 3424565)) (node (lf 106113677893777) (lf 69823216672799) (lf 132506789388457) (lf 3416479)) (node (lf 57727649128487) (lf 6241755205) (lf 9445818463007429755056) (lf 11274879016))))) (node (node (node (node (node (lf 1106053) (lf 123156577386536) (lf 1106053) (lf 1106053)) (lf 97318121824421) (lf 14027432077) (lf 1007667)) (node (node (lf 3288473613) (lf 12885549120) (lf 3288473613) (lf 3288473613)) (lf 106114751783085) (lf 6376104027) (lf 140203773386943)) (node (node (lf 102814874558611) (lf 16107880534) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 123709890896033) (lf 3408183)) (node (lf 15101075617) (lf 140200686117039) (lf 7315742763) (lf 3359103))) (node (node (node (lf 4630683653) (lf 126455380754476) (lf 4630683653) (lf 4630683653)) (lf 1053937981860438178) (lf 1712209) (lf 1859763)) (node (node (lf 1812127763) (lf 14362894422) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 68725718605853) (lf 3195139)) (node (node (lf 121506572230805) (lf 17047617662) (lf 121506572230805) (lf 121506572230805)) (lf 35738222026805) (lf 15504007331) (lf 3227975)) (node (lf 55528357437477) (lf 1441187618913386528) (lf 132507057873069) (lf 1597447))) (node (node (node (lf 581639) (lf 126455917625396) (lf 581639) (lf 581639)) (lf 8707655931444491223180) (lf 1744981) (lf 17114783959)) (node (node (lf 10537312389) (lf 14362001480) (lf 10537312389) (lf 10537312389)) (lf 1387141674136125476) (lf 1008927827197329612) (lf 3326223)) (node (lf 6375596059) (lf 68723570810909) (lf 9003056068993060733092) (lf 3490145)) (node (lf 99517145063557) (lf 55530236715013) (lf 140203907735783) (lf 15436144742))) (node (node (node (lf 112711552966797) (lf 16107618358) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 6376054807) (lf 16846250171)) (node (node (lf 118209782210711) (lf 1966159) (lf 118209782210711) (lf 118209782210711)) (lf 9076653868811560468630) (lf 140202833862815) (lf 3408169)) (node (lf 53330676293649) (lf 69823350956091) (lf 7047274597) (lf 3482023)) (node (lf 127005338443943) (lf 876623) (lf 132507191877809) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 11275305000) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 15906611405) (lf 2056437)) (node (node (lf 5436219409) (lf 123158187999296) (lf 5436219409) (lf 5436219409)) (lf 97318390276241) (lf 14832853203) (lf 9445881521099197104318)) (node (node (lf 120409073901723) (lf 126458870415456) (lf 120409073901723) (lf 120409073901723)) (lf 105015911276699) (lf 9445746397716005126304) (lf 3359035)) (node (lf 2886000675) (lf 140200551866551) (lf 16846266603) (lf 3539327))) (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 59926672416805) (lf 132505178579089) (lf 16443547829)) (node (node (lf 29139004465171) (lf 15302418532) (lf 29139004465171) (lf 29139004465171)) (lf 3691405347) (lf 68725718556749) (lf 3293443)) (node (lf 121508719730829) (lf 33539064504349) (lf 57731139264549) (lf 3260747)) (node (lf 55528894341157) (lf 1597507) (lf 132507057627309) (lf 1105992))) (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 6241820741) (lf 16577650871)) (node (node (lf 14295670933) (lf 1966152) (lf 14295670933) (lf 14295670933)) (lf 1387141674136010772) (lf 1008927826794610844) (lf 3277083)) (node (lf 14966595743) (lf 103916399665325) (lf 61029942616103) (lf 3424613)) (node (lf 125905692565637) (lf 125907840311429) (lf 131407411994799) (lf 17046683655))) (node (node (node (lf 385055) (lf 12482838586) (lf 385055) (lf 385055)) (lf 16040452263) (lf 1108003719927611542) (lf 1711436586065559612)) (node (node (lf 10805747849) (lf 17046683727) (lf 10805747849) (lf 10805747849)) (lf 1581239) (lf 8265145767599913156766) (lf 3440941)) (node (lf 123705863954589) (lf 69823350956079) (lf 57731273269289) (lf 3539315)) (node (lf 127005875364007) (lf 1794253) (lf 141303419314385) (lf 94569274638376)))) (node (node (node (node (lf 1597603) (lf 105564659515436) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 663631) (lf 2056439)) (node (node (lf 14026940557) (lf 12885917760) (lf 14026940557) (lf 14026940557)) (lf 132503030833297) (lf 16846151899) (lf 141304358904001)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 138001260044443) (lf 6913040483) (lf 3350935)) (node (lf 11476983971) (lf 140200551833759) (lf 1941613) (lf 11543830572))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 103915460059301) (lf 1728595) (lf 974951)) (node (node (lf 46732801187861) (lf 1966275) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 105181121517887267174711324) (lf 3482023)) (node (lf 8117414157133615939724) (lf 35738221977645) (lf 13134550210374361710628) (lf 3277145)) (node (lf 99517145063587) (lf 811075) (lf 1067481769849749676) (lf 14228185172))) (node (node (node (lf 11342520453) (lf 12214403126) (lf 11342520453) (lf 11342520453)) (lf 7449485359) (lf 121510330785989) (lf 8523849851)) (node (node (lf 1237015) (lf 14228774996) (lf 1237015) (lf 1237015)) (lf 34638307680295) (lf 69825364451415) (lf 3277089)) (node (lf 14966579351) (lf 103915996946589) (lf 131407143297191) (lf 3424615)) (node (lf 1368103) (lf 1630279) (lf 8855513644349823500462) (lf 105563585773596))) (node (node (node (lf 1187975) (lf 123157785346106) (lf 1187975) (lf 1187975)) (lf 35737416622125) (lf 794711) (lf 14093884496544902529118)) (node (node (lf 1269787) (lf 125358553464916) (lf 1269787) (lf 1269787)) (lf 1482921) (lf 6510338141) (lf 3309873)) (node (lf 10805813393) (lf 69823216705591) (lf 132506789404901) (lf 3219847)) (node (lf 1384489) (lf 1925339) (lf 8892402629997261095088) (lf 105564391079976)))) (node (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (lf 102816082649251) (lf 1712335) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 1597519) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855234388183685070992) (lf 9224371956933029675162) (lf 141304291786944)) (node (node (lf 85837127663780156267462668) (lf 16108011622) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 9224227824150619963546) (lf 15504023779) (lf 3506497)) (node (lf 29139809902627) (lf 35738356260913) (lf 68726792429613) (lf 12214919222))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 130304007577765) (lf 14295916691) (lf 8523800663)) (node (node (lf 14295408787) (lf 17047249022) (lf 14295408787) (lf 14295408787)) (lf 12550824099) (lf 123709890928845) (lf 3211535)) (node (lf 2214846487) (lf 68723839311917) (lf 130307497435301) (lf 3277151)) (node (lf 125906229436579) (lf 1859779) (lf 13503516619794991923246) (lf 15033491552))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 1098995421161226388) (lf 8523833403)) (node (node (lf 14429642899) (lf 15034081376) (lf 14429642899) (lf 14429642899)) (lf 11437512780695877238806) (lf 140202833862875) (lf 3227943)) (node (lf 35736342749213) (lf 1564735) (lf 9076843046387410583718) (lf 3260783)) (node (lf 88859811084653856798556166) (lf 40136939708425) (lf 141303419363565) (lf 116558702215196))) (node (node (node (lf 1433735) (lf 139650460008506) (lf 1433735) (lf 1433735)) (lf 35737416572945) (lf 696393) (lf 14093884494345342271550)) (node (node (lf 32437673615379) (lf 139652204838996) (lf 32437673615379) (lf 32437673615379)) (lf 94905178124558541550665770) (lf 123710025212113) (lf 3473717)) (node (lf 123705863938193) (lf 106115691405487) (lf 131957033566376) (lf 3441021)) (node (lf 10920688686960707141640) (lf 7315628109) (lf 1007735) (lf 11274936360))))) (node (node (node (node (node (lf 1204357) (lf 125355600674856) (lf 1204357) (lf 1204357)) (lf 11342766217) (lf 14832738501) (lf 811059)) (node (node (lf 2214731785) (lf 13893107776) (lf 2214731785) (lf 2214731785)) (lf 132503030849709) (lf 6241869851) (lf 9445881521099734106334)) (node (node (lf 120409073885339) (lf 14362312790) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648939) (lf 1153045214564942032) (lf 3424567)) (node (lf 123708011454609) (lf 140200686117023) (lf 7449960547) (lf 3383707))) (node (node (node (lf 4630814725) (lf 16107536428) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 12396644407632502292552) (lf 1728691)) (node (node (lf 10403111059) (lf 15033172035) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 68725987057749) (lf 3227907)) (node (node (lf 121506572230797) (lf 17046683772) (lf 121506572230797) (lf 121506572230797)) (lf 35738222026797) (lf 15772442787) (lf 3162443)) (node (lf 29139809902597) (lf 17248559295) (lf 130307900350637) (lf 1105987))) (node (node (node (lf 1237127) (lf 16107601972) (lf 1237127) (lf 1237127)) (lf 8707709976289488486540) (lf 6241820755) (lf 17114783927)) (node (node (lf 12147990677) (lf 15033172040) (lf 12147990677) (lf 12147990677)) (lf 1387141674136125460) (lf 1008927827197329564) (lf 3490065)) (node (lf 4228112407) (lf 68723570745373) (lf 9003074083391570215076) (lf 3514795)) (node (lf 125905424130181) (lf 97926090784102505085681668) (lf 132507192058031) (lf 1966087))) (node (node (node (lf 918820095555379332) (lf 12214829110) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226795) (lf 1108007568553951430) (lf 16846119099)) (node (node (lf 7896026205551422750854) (lf 1966287) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953510069) (lf 140202699612375) (lf 3457321)) (node (lf 10625756950164884652048) (lf 35738356211759) (lf 57731273498665) (lf 3359091)) (node (lf 127005875314855) (lf 745539) (lf 141303419347177) (lf 16107405340)))) (node (node (node (node (lf 1335431) (lf 139649252048936) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 14832738445) (lf 2007267)) (node (node (lf 82209907429036952849055752) (lf 125357211287616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833321) (lf 16846135515) (lf 9445881518900173848766)) (node (node (lf 120409073868947) (lf 16107962464) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 1153045214564843680) (lf 3391803)) (node (lf 11208532131) (lf 140200551866543) (lf 15906726059) (lf 10470088732))) (node (node (node (lf 10000375941) (lf 102266661453876) (lf 10000375941) (lf 10000375941)) (lf 90673421238059478307651620) (lf 132506252353681) (lf 16443416757)) (node (node (lf 46732801122323) (lf 15435874371) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 68725718556701) (lf 3350935)) (node (lf 6936696433977169445004) (lf 68723570860085) (lf 59930430971941) (lf 3342667)) (node (lf 55528894275589) (lf 565315) (lf 130307497500845) (lf 1105999))) (node (node (node (lf 22541129293829) (lf 105565330604086) (lf 22541129293829) (lf 22541129293829)) (lf 3288719403) (lf 6241820693) (lf 974953)) (node (node (lf 99516339626117) (lf 1015880) (lf 99516339626117) (lf 99516339626117)) (lf 12685058213) (lf 1826911) (lf 3326235)) (node (lf 10671579287) (lf 103916399665309) (lf 61029808365607) (lf 3457381)) (node (lf 125906229436549) (lf 125908377182341) (lf 140203773485231) (lf 17046757502))) (node (node (node (lf 647199) (lf 13893058618) (lf 647199) (lf 647199)) (lf 16040583343) (lf 1108007568553853078) (lf 14020088513050138345532)) (node (node (lf 1319061) (lf 17047347326) (lf 1319061) (lf 1319061)) (lf 1499305) (lf 9371954918371161129118) (lf 3178801)) (node (lf 12953329823) (lf 69823350956063) (lf 7047258185) (lf 3252619)) (node (lf 6715398561535624495238) (lf 1925325) (lf 132506789224625) (lf 98967321215016)))) (node (node (node (node (lf 873787397950718084) (lf 13087637548) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 647239) (lf 2023651)) (node (node (lf 11879587985) (lf 139650862661696) (lf 11879587985) (lf 11879587985)) (lf 132504104607913) (lf 14967070875) (lf 141304358772929)) (node (node (lf 51129505521691) (lf 16107995236) (lf 51129505521691) (lf 51129505521691)) (lf 7010609527555859234970) (lf 7181475939) (lf 3375425)) (node (lf 12013854883) (lf 9371810785588483047582) (lf 68726792478821) (lf 12080021511))) (node (node (node (lf 13221666949) (lf 12080185396) (lf 13221666949) (lf 13221666949)) (lf 95119232770189) (lf 5839167571) (lf 974935)) (node (node (lf 46732801122309) (lf 1015875) (lf 46732801122309) (lf 46732801122309)) (lf 12550856883) (lf 123709890978005) (lf 3547567)) (node (lf 8117414155484147122316) (lf 35738221977629) (lf 13134568224772871192612) (lf 3244381)) (node (lf 125905424130211) (lf 1614019) (lf 1080994217999302828) (lf 14362001415))) (node (node (node (lf 11342585993) (lf 12214460470) (lf 11342585993) (lf 11342585993)) (lf 3154468903) (lf 1098999269653364932) (lf 8389615723)) (node (node (lf 10256777031044682629126) (lf 14362001487) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11437260579116744491030) (lf 105784551419033653416149022) (lf 3293473)) (node (lf 14966841503) (lf 864795044787683484) (lf 9076870068535266394310) (lf 3457383)) (node (lf 30239321546787) (lf 98530627489893313900199942) (lf 9372026984762365821102) (lf 13087506460))) (node (node (node (lf 1302673) (lf 126456320278586) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 712777) (lf 14093884496544902529086)) (node (node (lf 32437673631771) (lf 126458065109076) (lf 32437673631771) (lf 32437673631771)) (lf 1581225) (lf 6510338081) (lf 3375413)) (node (lf 12953329821) (lf 69823216705583) (lf 128108608659625) (lf 3375485)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 9445818464107209818288) (lf 11274838056)))) (node (node (node (node (lf 4630585349) (lf 117659287601196) (lf 4630585349) (lf 4630585349)) (lf 129205167055019) (lf 1695943) (lf 2056403)) (node (node (lf 1204243) (lf 14227767363) (lf 1204243) (lf 1204243)) (lf 8855301943827497287824) (lf 1810525) (lf 141304291655872)) (node (node (lf 85837127663781805736230924) (lf 15436054630) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9224218816401005428890) (lf 15772459235) (lf 3522881)) (node (lf 29140078338083) (lf 35738356162593) (lf 68726792233005) (lf 12482723847))) (node (node (node (lf 73735) (lf 117659824472116) (lf 73735) (lf 73735)) (lf 130303739076749) (lf 14698602707) (lf 8523800631)) (node (node (lf 99516339626131) (lf 647240) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 123709890928797) (lf 3244303)) (node (lf 4228128799) (lf 68723839311901) (lf 9003074085041039229124) (lf 3293535)) (node (lf 99517413531813) (lf 1613893) (lf 132507192090855) (lf 15301640199))) (node (node (node (lf 112710479126669) (lf 123157516910646) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 9003002017000365523092) (lf 17114816747)) (node (node (lf 14429708439) (lf 15301640271) (lf 14429708439) (lf 14429708439)) (lf 11437512784544503480342) (lf 123710025195679) (lf 3309863)) (node (lf 53330676293663) (lf 35738356244535) (lf 9076870068535266164902) (lf 3285391)) (node (lf 88859811120685952352403462) (lf 4899512329) (lf 132507192107217) (lf 117658213859356))) (node (node (node (lf 1433759) (lf 12885450816) (lf 1433759) (lf 1433759)) (lf 11215841098488869093392) (lf 794697) (lf 141304358985951)) (node (node (lf 10404368998033204142098) (lf 123159664394326) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124558541550665754) (lf 141302345490653) (lf 3506485)) (node (lf 123708011454621) (lf 106115691405471) (lf 1925227) (lf 3473789)) (node (lf 10920940892388331929636) (lf 14027432133) (lf 974947) (lf 13892911144))))) (node (node (node (node (node (lf 1335429) (lf 126455112319016) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 15906480325) (lf 13651140118577370775602)) (node (node (lf 3288473609) (lf 116561118134336) (lf 3288473609) (lf 3288473609)) (lf 132503030849705) (lf 6376087579) (lf 9445881521099734106302)) (node (node (lf 102815008776339) (lf 139652339056726) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648923) (lf 1013431976714698912) (lf 3473719)) (node (lf 1335331) (lf 105015911309487) (lf 7449960491) (lf 3408255))) (node (node (node (lf 9463472261) (lf 11543740460) (lf 9463472261) (lf 9463472261)) (lf 26941055131685) (lf 132506252353741) (lf 9224480056518695862450)) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 68725987057741) (lf 3252619)) (node (lf 121508719730843) (lf 68723839311931) (lf 1876069) (lf 3195211)) (node (lf 55528894308389) (lf 17248559281) (lf 132507057823949) (lf 1597575))) (node (node (node (lf 1368199) (lf 12080611380) (lf 1368199) (lf 1368199)) (lf 8707709974640019669132) (lf 5704933397) (lf 16577781975)) (node (node (lf 14295474325) (lf 15301640264) (lf 14295474325) (lf 14295474325)) (lf 1387137825643986964) (lf 1008927827197264028) (lf 3178773)) (node (lf 6375596055) (lf 106115557187757) (lf 9003074085041038983332) (lf 3539297)) (node (lf 99517413499013) (lf 125908377247941) (lf 140203907735727) (lf 1966215))) (node (node (node (lf 918828891648401540) (lf 139650191573046) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452267) (lf 999917328870719638) (lf 1711436586065690716)) (node (node (lf 1237141) (lf 1015887) (lf 1237141) (lf 1237141)) (lf 12282405033) (lf 140202699612319) (lf 3522857)) (node (lf 10805829789) (lf 35738356211743) (lf 7047274569) (lf 3391859)) (node (lf 127005338427555) (lf 876635) (lf 141303419347153) (lf 10469998620)))) (node (node (node (node (lf 1335443) (lf 98967589650476) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 15906480269) (lf 2007251)) (node (node (lf 9731940489) (lf 126456722931776) (lf 9731940489) (lf 9731940489)) (lf 106114751766673) (lf 14832853147) (lf 9408965512754617893054)) (node (node (lf 981871590655615122) (lf 15033401440) (lf 981871590655615122) (lf 981871590655615122)) (lf 138001528610971) (lf 1153045214430625952) (lf 3440955)) (node (lf 11476967587) (lf 140200551866527) (lf 16040943787) (lf 11274616839))) (node (node (node (lf 11074117765) (lf 105565196386356) (lf 11074117765) (lf 11074117765)) (lf 97318390292645) (lf 1080987069898670284) (lf 2023543)) (node (node (lf 29139004465157) (lf 15436636262) (lf 29139004465157) (lf 29139004465157)) (lf 12550840499) (lf 68725718491165) (lf 3416479)) (node (lf 8117288054694580748428) (lf 68723570860077) (lf 13134568226422340206660) (lf 3211601)) (node (lf 88255274378863047984037892) (lf 581699) (lf 1080994218402152620) (lf 1695879))) (node (node (node (lf 40133315338245) (lf 12214362166) (lf 40133315338245) (lf 40133315338245)) (lf 3288719399) (lf 5704818709) (lf 966760)) (node (node (lf 117108525670533) (lf 17046683720) (lf 117108525670533) (lf 117108525670533)) (lf 9002857884217955877012) (lf 69825498701915) (lf 3522845)) (node (lf 12819095707) (lf 103916399599773) (lf 108203214782563847118798918) (lf 3539301)) (node (lf 6641602578041397330052) (lf 954875284410613892) (lf 140203773452463) (lf 92369446043676))) (node (node (node (lf 647215) (lf 116560715481146) (lf 647215) (lf 647215)) (lf 8781505959783715651750) (lf 9076798001593970114710) (lf 1711436585126035516)) (node (node (lf 1220745) (lf 117661971955796) (lf 1220745) (lf 1220745)) (lf 12953493673) (lf 9371950412022486253726) (lf 3244337)) (node (lf 15100813471) (lf 34638576148527) (lf 7047258153) (lf 3449251)) (node (lf 8486322024707362447494) (lf 1794243) (lf 9445818464107210014928) (lf 100066832859176)))) (node (node (node (node (lf 1089541) (lf 11543314476) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 778319) (lf 2023635)) (node (node (lf 14027071633) (lf 589891) (lf 14027071633) (lf 14027071633)) (lf 132503030800529) (lf 14698569883) (lf 141303419248833)) (node (node (lf 51129237069837) (lf 15301836900) (lf 51129237069837) (lf 51129237069837)) (lf 9224227824150620029098) (lf 7181492323) (lf 3408193)) (node (lf 8338730055520019054755) (lf 9371806279240076607646) (lf 68726792478765) (lf 12080701492))) (node (node (node (lf 13221798021) (lf 12080242740) (lf 13221798021) (lf 13221798021)) (lf 130303739125925) (lf 14430150867) (lf 974903)) (node (node (lf 10182981046450943836164) (lf 1597564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12282388643) (lf 123709890977949) (lf 3383707)) (node (lf 8117414157133615890572) (lf 68723839311925) (lf 13134568226422339960868) (lf 3277149)) (node (lf 99517413499043) (lf 1630403) (lf 1957999) (lf 14362402902))) (node (node (node (lf 86321394720901) (lf 13893025846) (lf 86321394720901) (lf 86321394720901)) (lf 7449468971) (lf 990909030104334484) (lf 8389615707)) (node (node (lf 10671546515) (lf 14362992726) (lf 10671546515) (lf 10671546515)) (lf 11437512784544503578662) (lf 105785658223678075989245982) (lf 3178789)) (node (lf 8191210140627843104918) (lf 864795044787617948) (lf 9076870068535266394278) (lf 3178861)) (node (lf 30239724216359) (lf 963883583311200390) (lf 9372026984762097385646) (lf 10469572636))) (node (node (node (lf 1433745) (lf 16107651130) (lf 1433745) (lf 1433745)) (lf 35737416605737) (lf 6510256201) (lf 14093884496544902398014)) (node (node (lf 32437539397651) (lf 16107864148) (lf 32437539397651) (lf 32437539397651)) (lf 105565331554472) (lf 6510321697) (lf 3391797)) (node (lf 15100813469) (lf 69823216705567) (lf 132506789404841) (lf 3391869)) (node (lf 57727112241189) (lf 1679437) (lf 9445818464106941382832) (lf 13087604776)))) (node (node (node (node (lf 4630618117) (lf 123156845821996) (lf 4630618117) (lf 4630618117)) (lf 129205167022243) (lf 1827023) (lf 2056371)) (node (node (lf 1543675923) (lf 14228676692) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 68725987057755) (lf 141303352131776)) (node (node (lf 121506840682651) (lf 139653412798566) (lf 121506840682651) (lf 121506840682651)) (lf 9224227823600260169882) (lf 15369789603) (lf 3547567)) (node (lf 55528894275619) (lf 1441187619047702576) (lf 13429720636300764741676) (lf 12483354682))) (node (node (node (lf 188423) (lf 123157382692916) (lf 188423) (lf 188423)) (lf 6936768500368374268044) (lf 14430134419) (lf 7986798647)) (node (node (lf 117108525670547) (lf 1695816) (lf 117108525670547) (lf 117108525670547)) (lf 6863008549520194945170) (lf 123709890863261) (lf 3260687)) (node (lf 6375612447) (lf 33538661785629) (lf 9003074085041039229092) (lf 3318163)) (node (lf 95119098552453) (lf 55530505183301) (lf 140203907735787) (lf 15301927012))) (node (node (node (lf 95118293049477) (lf 125356540198966) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 1098999269653250196) (lf 17114816731)) (node (node (lf 14429905047) (lf 15435874383) (lf 14429905047) (lf 14429905047)) (lf 12282388647) (lf 140202833862871) (lf 3326247)) (node (lf 35736342732817) (lf 35738356244527) (lf 9076870067985174806694) (lf 3309935)) (node (lf 96218610196643) (lf 647245) (lf 132507192107185) (lf 123155772080156))) (node (node (node (lf 927837191354318982) (lf 13087801408) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215908654132681342992) (lf 1549291054145634376) (lf 141304358756543)) (node (node (lf 10404369013426501148690) (lf 125358687682646) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 94905178115550791936065562) (lf 123710025212065) (lf 3522869)) (node (lf 12953329809) (lf 140200686117051) (lf 7449976939) (lf 3506557)) (node (lf 10920940888539839889416) (lf 14832771277) (lf 974899) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249e42d847310b9 0x11cc494c47d1185 0x23f423a88c49257 0xfc400a492d9256) (w 0x24be0c7822307e3 0x15bc46481e50ff1 0x5ac03f49318ac6 0x197c1fa493382f6)) (q (w 0xc3412249358cba 0x1dc43764937869e 0x24e6038827d0d72 0x193a49dc7790ded) (w 0xa5c2fb493d8ac6 0x1964334493f885a 0x250e35886f89283 0xfa4352876d0e51))) (q (q (w 0x34c16c49458002 0x1c7635a871c928f 0x1d324a4c2a10589 0x253637d894b8ec6) (w 0x1a9c352494f8a62 0x1dcc35d46a58002 0x1a9e00080710d46 0x1c544a8c7850e01)) (q (w 0x1d463c2875092a7 0x193a4aac4410c4d 0x1de43bb49578c66 0x19ac4acc7170eef) (w 0x25764ac83a092b7 0x257e25a84bb07e9 0x1dea4b0c2a30589 0x69c16149639286)))) (q (q (q (w 0x259e2d4853e92cb 0x25a62d481c90a7d 0xb0a0f8c19303e1 0x25b61a0896b8356) (w 0x1b0a4b7c1a10585 0xb3a356c0710d5a 0x1d94303497181a2 0x25d62b488c892e7)) (q (w 0x19aa4bbc18100fd 0x10ec22c4979895a 0x1e143ba497b8176 0x25f6303866b0eca) (w 0x11924bfc5930cd1 0x1ad437f4981886e 0x12fc25b83f49307 0x261e3c28714930b))) (q (q (w 0x1e24382c76f0e09 0x262e28d85569313 0x263628d85750aad 0x1e0a4c7c76f0f11) (w 0x1ad438449918f0a 0x1d4e3b787528e13 0x11aa4c3c9870f05 0x1d143a14993886e)) (q (w 0x26564ac83a28e87 0xb624cbc4bd08b1 0x1dcc393499992a6 0x266e03883e90d76) (w 0x43a4cec3730ced 0x2544370499f82a2 0x1b263b886c89343 0x268e17882f30fe5))))) (q (q (q (q (w 0x1fe446385791195 0x1d2e3b7874a934b 0x524d3c43b014d 0x158432749a98176) (w 0x26b617a88809357 0x524d7c2f31069 0x18842a1489f913e 0x26ce49d87169363)) (q (w 0x11a24dac6290a7d 0x26a422d49b78c86 0x26a631486210a3e 0x1d224dcc43908b1) (w 0x1ad436747498ef2 0x1b3e35986fa8d6b 0x26ee12f814900fd 0xb5a1bec37d00fd))) (q (q (w 0x26fe31b89bd8542 0x81a4e0c2a1058d 0x1d8c3be41df83be 0x271632c866a9387) (w 0x19a24e3c6371279 0xe8a4e4c6530b36 0xb2c37b86af0e2e 0x272e0db82ce8d5f)) (q (w 0x193a4e6c51b0a79 0x137c23649cf8c6e 0x274e319893c93a3 0x524eac26500fd) (w 0x209a4ebc2bd0576 0x1fa413c333066e 0x23324ecc383070a 0x188422c49db866e)))) (q (q (q (w 0x1adc3c1867693bb 0x277e140807e8d6f 0xc6418e814913a9 0x2786268867693ab) (w 0x24921bec37b06f9 0x85c18e49e38cc2 0x279e080807e93cb 0x27a626f86430d11)) (q (w 0x204e40983411125 0x27ae1c6838f00fd 0x1aba45bc8b70029 0x129446646af93b6) (w 0x27b64e7885293b7 0x6441a86af1359 0x21c042804f0036 0x8e4099401985e6))) (q (q (w 0x1abe1c383168037 0x14fa4d6c72707d1 0x8544f349ef8a3e 0x1abe10a86ae93cf) (w 0x1fc08083890631 0x180c33549f18d5e 0x27d615087ee93e7 0x27de33485930489)) (q (w 0x13402780190ff1 0x18f41b982d88033 0x13e3b78730809b 0x14cc398c94d0585) (w 0x17fc3018676929b 0x27ee32d82fa93f3 0x19e633d85fb0cf1 0x19ee0a8849509d9)))))) (q (q (q (q (q (w 0x17541368267062d 0x1dbc3bd49fd8b12 0x2806329866893ff 0x280e18c84950d1d) (w 0xb0a502c5130a61 0x1f5a503c2a30646 0x98403f4a0988fa 0x11ec3eb4a0b812a)) (q (w 0x37c23484370fb6 0xa64144807e941b 0x18bc26f8a0c941f 0x18d43ee86310fd2) (w 0x283632786370fa2 0x28365068a090fbd 0x116a508c61b0d0d 0x147429e4a138192))) (q (q (w 0xa1c03f4a158b42 0x1e0c3c286f4942f 0x28660da853e8f07 0xe7a50dc9631401) (w 0x6641614a1d86d2 0x136421e8464943f 0x16f429085549443 0xe14271868c9447)) (q (w 0x170c32085f7141e 0xfd426c8504944b 0x17e42de85a712be 0x3742344a278bee) (w 0x28ae03f84e11453 0x191c5138297050e 0x11d43ed87dd086e 0x1f643ea878d08f6)))) (q (q (q (w 0x1f3c50487df0ac2 0x15b43f087e50ae2 0x28343eb85670fc6 0x1a1426f83d6850f) (w 0x170c32089350aaa 0x13640b78508926b 0x17141fa895f00fe 0x78c515495f8b7a)) (q (w 0x10dc323895f0aae 0x11ec23a87db0fba 0x1e341438427085a 0x1f7c2b087d90faa) (w 0x1f942b887cf1412 0x1f8c2b687e10a36 0xa1e50687d70ace 0x18a40e283cd0a85))) (q (q (w 0x116427e84688fb3 0x257e21b80bb01b6 0x78429f85db0aad 0x1f644af8015036a) (w 0x1f6c3ee86290c8e 0x146c143847b08ea 0x1f3c3f287e10fc6 0x1f5c2b8856d0ace)) (q (w 0x28342b08a090fbe 0x52143c7d50f1a 0x1b1a3c6c1cb0372 0x405b86a10ee2) (w 0x1b1e1a082c2816f 0x1f560ec856b03fd 0x7f23eec953073d 0x1f862b287df83b2))))) (q (q (q (q (w 0x14c43f2c6010cd1 0xfc02082da92a7 0x18fc0ec82d69413 0x25de0b78976941b) (w 0x289e28d85751431 0xca619482a312dd 0x28ae33686010a61 0x1ac4359877b0e9a)) (q (w 0x442358c6f90df6 0xdbc16b4a2d829a 0x18c1244a2f83ae 0xfa4354872a9463) (w 0xc941cf46a98e6e 0x1cde1e385448e57 0x247a519c5750a7d 0x2945164a358c66))) (q (q (w 0x28de06f846a945b 0xfa251cc7490dc5 0x18dc43347298e52 0x28f62b9853e9477) (w 0x1b9251fc0db014d 0x54408846b38d66 0x187430584549483 0x2916289854e9487)) (q (w 0xe8235dc6bb00e1 0x270c3a64a478e2e 0xa3c141807e8e9b 0x29260bc837c9387) (w 0x2582367c6cf0dc9 0x69c4e046e5865a 0x292e15086c692c3 0x146628b85191289)))) (q (q (q (w 0x19b43a6c74d0a61 0x52526c6030c0a 0x117a527c0c30172 0xb8a22bc4570c1e) (w 0xc9c4a0445f86b6 0x271619689c494a3 0xb12529c2a105b5 0x14c252ac2a30646)) (q (w 0x144c2b287e11472 0x295e0e982e29473 0xd2e157834b059d 0x249252cc72d07d1) (w 0x225252dc895066e 0x19aa52ec7e9066a 0x298632c8a5f8952 0x298e32085c30aa9))) (q (q (w 0x2390c76d0e41 0x4da532c7710d42 0x19da533c05b02e6 0xcb41644a698ca6) (w 0x85c0cb42c98546 0x6c410b823e94d7 0x29be2c7822294db 0x133437c898f0ce5)) (q (w 0x34c2668468931f 0x1be44ff866a94e3 0x1e7e3cf807e94e7 0xb1253ac51b14c5) (w 0x15a44854a7794e6 0x17bc14a85c31006 0x243214ac5610bf2 0xfac2624a798d26))))))) (q (q (q (q (q (q (w 0x15cc4c544c58996 0x24244c5c5c30997 0x242c2cd8641121a 0xb5c506866d03a6) (w 0x1e143b787010ef6 0xca431b86f50df2 0x21cc42e82a90cb2 0xd041ad837f0702)) (q (w 0x242c320898a94f7 0xb5c50681d31317 0xa543ef890a94fb 0x178e13885e30b86) (w 0x10c23efc47111f9 0x7f414a8a7f87fe 0x132a540c27111b6 0x74c0ec890b0c82))) (q (q (w 0x262a265c5e31502 0x1f7a2f1c1d303b2 0x132c1d444e989d2 0x1d42748157024e) (w 0x34c22184c502ea 0x18dc15085e305b6 0x171c53f85f4824f 0x12c0ff44cb80fe)) (q (w 0x130c1ff809b052a 0x1c4c39683e90902 0x132c04080710d86 0xd24095887306de) (w 0x165c0938a0f0752 0x22943dc85930b3a 0x29e446d87bb11b2 0x29ec22184c502ea)))) (q (q (q (w 0x1bdc3bc86e3093a 0x29f42f182db028a 0x1bd43c287010c6e 0x217415081a11496) (w 0x49e17a880305d6 0x8b408082090635 0xd241d48271141e 0x19b4328865910e6)) (q (w 0x2422095c8db0f76 0xd04095859b024e 0x110c262817514f2 0x1bac3bd849d14f6) (w 0x217452586f90ede 0xbd440181a105d6 0x155a093c88b121a 0x1502095c1e30b9e))) (q (q (w 0x49a116c5470c1a 0x15b4440412788f2 0xdbe23d8880852b 0x132e34686130d15) (w 0xfd2274c2f506dd 0xe4c03f45479166 0xbac1b743918722 0x1e442b887aa8727)) (q (w 0x276427184ca8bc7 0x17dc14c85e3141e 0x22fa345c5610d2a 0x1a2e34587fd0ae2) (w 0x13ec2f189d90995 0x1a54345841b085a 0x1a364ba87f88d17 0x1a2e34585c308f6))))) (q (q (q (q (w 0x1a342b88567100d 0x1fdc4c287ce8d1b 0x41425f83f48d87 0xdfc33083490632) (w 0x212c14f88510fa2 0x684194896f1496 0x27d2361c3410d86 0x2cc16582c50342)) (q (w 0x1fe2361c3410d86 0x190c4e846eb88f6 0xb6c23880d31186 0x18dc15081d907b2) (w 0x1eac42988c91132 0x1e1438086eb08f6 0x10842df86c30dea 0x1bde30e86848d87))) (q (q (w 0x230c32184df08ca 0x1eac44c83d908e2 0x25ba380c47b117e 0x1fe4429872d8542) (w 0x17bc27d84ca8fbf 0x1a54361870092eb 0x289421389348d87 0x298c02383b7083a)) (q (w 0x1a542b9851b0aae 0x2012380c5c30c82 0x1ac249ac1ab0342 0x292c23d88c70b36) (w 0x1ac4161498b8682 0x217c2cd89d1949a 0x1b0c38089351316 0x1a2e1a0868b093a)))) (q (q (q (w 0x216a361c3490fa1 0x13a4345470188e2 0x49e093836f0726 0x49c274c47b1195) (w 0x1a2e3188a34824f 0x24d6245848908c9 0x13160ba81830989 0x233a4c5c65314e5)) (q (w 0x11ec3ef49f588f6 0x1bfc17a82eb0682 0x194c33587810e3e 0xdbc1a0849d13ea) (w 0x146c2a04127824e 0x36c23447df8382 0x4944eb831c944b 0x198c1fa412580be))) (q (q (w 0x1f8436782c6946b 0x251e1ad8946858f 0xea2539c1130991 0x29ee1a38a7986fe) (w 0x216a53ec5ab0be9 0xc6253fc6350c6e 0x912540c48d091e 0x27fc4e249e793ce)) (q (w 0x2a0e1508a0c93ff 0xc5251dc6311475 0x298a18ac31b0c3e 0x243218dc5c31422) (w 0x1d7435f4a1188f2 0x8c4527812c8d7f 0x1fc0808315042e 0x12e02580f0949f)))))) (q (q (q (q (q (w 0x11b2542c6530cd5 0x248a233c4670c2e 0x2cc372446d86e6 0x1e0438f86ff050e) (w 0x2cc53b4a87938a 0x1d41cb4a778686 0xdfc4f44a8980ee 0x70411649e98d2a)) (q (w 0x1dc43684a8b8b52 0x11e44624a8d8d72 0x2a340384a8f88f6 0x1a4c2e185f0951b) (w 0xaec53786869523 0x40418a83190c32 0xd241448693141e 0x492549c66106fe))) (q (q (w 0x8643318245069e 0x168c4654125930a 0x22644c287ab024a 0x293a092c47b117e) (w 0x494141828f06fa 0x11ec44c87ab117e 0x27a44674125868e 0x1f5c53b86510ca6)) (q (w 0x110c262849d024a 0x11ec23888c30542 0x4b451680f0824b 0x15041e7805f0056) (w 0x144429588c70b4a 0x2a422381990c0e 0x193c37282c30ac2 0x1e1438f87650dfe)))) (q (q (q (w 0x12fc25b8351130a 0x271454387750f02 0x4944358659065a 0xa8423d88bf1132) (w 0x1314547849d0c6e 0x214a015c44306de 0xae015812588f6 0x29e20cac1950c4d)) (q (w 0x205a223c3491526 0xae093802b08f6 0x52093c5a90459 0x69c48a44c5842e) (w 0x15062df86868a57 0xc5a4c2c9ff0df1 0xad44f4c6630432 0xad41a789e893ff))) (q (q (w 0x1e7e436879e945b 0xaa436c0df08cd 0x11ec435402b8726 0x102c20682448727) (w 0x12342448688881b 0x1bc43ae86d2949f 0x4cc186823e8da7 0x18842ab46f1869e)) (q (w 0x1dcc3ac4a7988d2 0x1c9e1f485bb0e4e 0xfd23acc42d0a1d 0x29a549c5ad0b4a) (w 0x40405c80d70882 0x275c03f801507ea 0x17c10a82170432 0xd3c12482411462))))) (q (q (q (q (w 0x28c633183168883 0xd3c124805b0881 0x41400d83148883 0xd3c2d585a307ea) (w 0xc5c0828a348037 0x8e451ac9d7062a 0x30c262423980be 0x16c53382450172)) (q (w 0x279c09944c5869e 0x8d451a49e7869e 0x13144f3806300be 0xc5a11ac34f0882) (w 0x544eb8441842e 0x13161a780b90186 0x1fa00dc01b0469 0x25ca142c293050a))) (q (q (w 0x18c11c49738f0a 0xa2c03f4239869e 0x1ade26686b693af 0x1c943b887570b3d) (w 0x1dc436b43e987d2 0x167e00081af0d42 0x26ea350c61b0aad 0x15bc4844725812a)) (q (w 0x229c40189cf0f1a 0x1e3448a475790ba 0x202432788b30ade 0x1d624ddc05b0de2) (w 0x11e43ab89bb0d2e 0x299c37880b905ea 0xdfc1be8a3b00b6 0x1e1438546f186a2)))) (q (q (q (w 0x26ee17e86f50eb3 0xa8432c832d0dca 0x14224f3c85d10e6 0x125423c89e70d2a) (w 0x2a405c80f30222 0x16c53383970266 0xd6c1a8807700ea 0x15bc32743978de2)) (q (w 0x2a562d48909146b 0x1d5c17d82090481 0x4c43c280b90e16 0x279c37280f30dea) (w 0x21cc196885d0542 0x1c4638f87108eaf 0x2714079878105fa 0xcb4054844d0262))) (q (q (w 0x1dbc3bd866893cf 0x1b943ab86f90b26 0xa84329832d13ce 0x11e442e891110e6) (w 0x2764378835b06a2 0xac1b782f5072e 0x1bfc4f386e4952f 0xcb433487810e3e)) (q (w 0xe4c37fc2a30cb2 0x1bc41ad83510b26 0x142435b88ce9533 0x1964372847b0dea) (w 0xe4c151865913ce 0xe4e51d835b0d2e 0x1bc41cb89d910ee 0x22cc3c646b786a2)))))))) (q (q (q (q (q (q (q (w 0x181c05c8529122a 0x82422281310482 0xbec32789c501e6 0x1c2c3b2877b05fa) (w 0x1bd437c87850ede 0xcb432c82a30dca 0x1be632c89e70dfe 0x2a641c986b70546)) (q (w 0xe5c4ec8a3b152e 0xd44015835b0de2 0x11e4453439386de 0xea401586990036) (w 0x6e1b783510726 0xe5e2628239026d 0x8d2262c6611166 0x1a4c26282359166))) (q (q (w 0xe4c1d4802b0036 0x200a00dc36f06a2 0x28ec34c8479152a 0x1ade3498a10898b) (w 0x15bc4e744c5898a 0xdcc4f387568de3 0x244443982a10ca6 0x6c262847910ba)) (q (w 0xd441c983a905ea 0xea435b802b06de 0x6e1b783510726 0x2024262c56f1229) (w 0x4cc24c89cf1526 0x214c4598239072e 0x1bfa11ac23508f6 0x164c491887706e6)))) (q (q (q (w 0x11b437c423990c6 0x8e451d82a110ee 0x1a5434b823510c6 0xe4c1d482f50036) (w 0xbac1b783510056 0x141c46d401b86de 0x6c20d841f08f2 0x164c120401b8056)) (q (w 0x8e63518000846b 0xe4e32286610d1d 0x27d41cbc69314f5 0x29ec34a890c88db) (w 0xdbc23684791246 0x1a8e2568a7688db 0x1f5a35bc6bf00e1 0x11ec32982a10d46))) (q (q (w 0x6c236847b10a6 0x1422236c36f05d6 0x21aa35fc69509be 0x11ec14384ad150e) (w 0x1bfe2b3886a8df3 0x6e00d846d0df1 0x29ba236c41f0cf5 0xedc1ec467b84ce)) (q (w 0x176621085d887b3 0x13aa1ebc3b707ad 0x107c27744eb883e 0x175e21085d689df) (w 0x17422eac4210ba9 0xed41e845d18842 0x13b620f84ec87a3 0x174a0f6c04703d9))))) (q (q (q (q (w 0x11c0f745d38842 0x7c613181f083df 0x10ba072c04501c9 0x106c218442f8836) (w 0xf3e1da83ce8837 0xe4a218c4211415 0x18ac4b443938716 0x35601f80d48df3)) (q (w 0xf52209c4130849 0xeb41e240438086 0xf5620b84d4878b 0x16ea212c41709ad) (w 0x1040ed44d58832 0x77602081dc83b7 0x13226bc56d1261 0xad4357404d8552))) (q (q (w 0x1abe2b18a048b77 0x4aa385c5750fbd 0xa441cb412b8c82 0x1d5e1dd89a8872f) (w 0x27f23b2c6651405 0xecc28c47858842 0x1c9e20c87268a33 0x111a3c6c2b513e1)) (q (w 0x1aac0004397872e 0x111e35e80708003 0x1c2355c6b900e1 0x1b1404640718d82) (w 0x1ae63b38606811b 0x181a35ec7690c0d 0x1d8c3aa46078ed6 0x2363a2808c8d83)))) (q (q (q (w 0x1ae2362c7790e19 0x1dbc35e46b98ef2 0x1b9e38f86e68d7b 0x8e2355c7710d55) (w 0x1dcc4d642398ee6 0x1c7e3b687228e1b 0x1d6a36dc76d0db5 0x1cfc39e47238eba)) (q (w 0x1b5639f86d48e7b 0x1c2000c73f0001 0x1c4c36640718e7e 0x1b7e38986de8d9b) (w 0x521ddc3bb0029 0xee400a43b5876a 0xeae1d580148773 0x521dbc3b70029))) (q (q (w 0x1e8c00a43ef87de 0x1cfe44d80148e27 0x523a2c8990029 0x1fdc00a4755902a) (w 0x1d7645d80148eb7 0x523b1c8ab0029 0x228c00a4767915e 0x1dae41980148ed3)) (q (w 0x523b6c87f0029 0x229c00a476f90a2 0x5645980148ee3 0xfd2008c01107e9) (w 0x4c1fa40098012 0xfd63d383f48027 0x10e20a83af0085 0xf5a1ecc41d07b1)))))) (q (q (q (q (q (w 0x11c0f843d7883a 0xeae3d283aa83e3 0x1c4a1dbc049076d 0x1eb439f403b8076) (w 0xfd63d783f48e27 0x1d5239fc7ab0e89 0x1e443ad47458f26 0x1d6e3e6875c8eab)) (q (w 0x1d9a3aec7bf0ec5 0x1edc3b447638f86 0x1da63d9889e8ecf 0x1db23b5c7970ed5) (w 0x1e6c3b7476d8f42 0x1dce3e488b68edf 0x523b8c7bb0ee1 0xd3c3c640158f8e))) (q (q (w 0xe5e34983968ef3 0x16a4009800903a1 0x746122823f0b46 0x1b5c3948599035d) (w 0x1920d7ca650d4a 0xed422e40658062 0x1b5e30886250576 0xfba3c6c0110ed1)) (q (w 0x18542ae4793821a 0xa8416c45598ab2 0x1844312845c8f43 0x182c30e845a8f47) (w 0x1e9e15d831c8f4b 0xdf403f81010629 0x35c08380a68f5b 0x1512083c2bd0876)))) (q (q (q (w 0xa3c3d647af8c52 0xc5a141c3470506 0xad41c587b38cc2 0x4041c483148f7f) (w 0x19943c983188713 0x102c203845c8f27 0xa9415386a48f8f 0x1fde05d8a3e8fbf)) (q (w 0x205615e82bb07dd 0x18a4419c51d0c4d 0x11a432383d890a3 0x199424d487f88ce) (w 0x22fc23e88da9133 0x4433183189137 0xaf454084c10206 0xaf44f48010913f))) (q (q (w 0xa4434b83a89147 0x85c5188012914f 0x143c33f85069157 0x22ce30689dc915f) (w 0x22de2e485210b21 0x34c102c20501e1 0x17e245dc1d305b6 0x143a46dc42d0d22)) (q (w 0x81a498c42d0d22 0x187422c496981de 0x16c11f49a98c16 0x15bc40149ad869e) (w 0x18f416b49dd9212 0x14fc20383ce93cf 0x83c39349e98a86 0x1e36009878c93e3))))) (q (q (q (q (w 0x1caa4fec9910ce9 0x4c3a2472b84ee 0x1ba41094a038022 0x1422000c5870002) (w 0x24ec4b74a0b899a 0x243b64a118e2e 0x1daa518c0130022 0x28fe00980110012)) (q (w 0x2782501c0091405 0x68c40e463b8c76 0x443b749e191fe 0x299642b80130012) (w 0x28fa537c1a30a61 0xdb422348399072 0x26cc1d04a3f86d6 0x29ee4d9839e94ef))) (q (q (w 0x295652a836314ed 0x1e32442c8851461 0x1b6c0ee478d8012 0x28c638b839e83bb) (w 0x1d524c3c9870741 0x29de00480130022 0x155a52ac32314a9 0x1ff453b4a878b6e)) (q (w 0xec41d989728ffb 0x106420b867294ef 0x4f409f86769527 0x2a5639c83d4827b) (w 0x2a5e1dc83bb0c4d 0x295a395c3630e55 0x1f7c3944a5786b6 0x2a6e31b882a9533)))) (q (q (q (w 0x193a2a3c8e50a8d 0x234c3c64a9d8bfa 0x2400887728f1b 0x2332474c8e90026) (w 0x147c2a24a9f8ae2 0x2a8e21e86269543 0x2462258c6a90961 0x1aa648a89090d22)) (q (w 0x19d213fc6f304fd 0xcb44174aa586e6 0x7a42ab4aa7864e 0xe7a554c6490a46) (w 0x6a555c27506d6 0x19743424aad8522 0xaa45174aaf8b7e 0x145628a852e945f))) (q (q (w 0x1da209cc13905f9 0xe82297c0cd017a 0x29a209cc3610272 0x146c37c4ab1899a) (w 0x2ad631888ce9567 0x158437c851b0d19 0x3f43668a58956f 0x3f617d82fd0b06)) (q (w 0x29ba135c26b03d9 0x258c1614a6f8b36 0x252c3be86689573 0xea23beca6f0b36) (w 0x2aee1488a6f86a2 0x19ba55ec5cd0d0d 0x188422d4995932a 0x19142a04abf8c1a))))))) (q (q (q (q (q (q (w 0x2b0633186910716 0x2b0e31680cb0695 0xa4e149842b14f9 0x8e615582ad0471) (w 0x29f615b82b90769 0x1e963d284051351 0x26a625a84db0a11 0x2b1625d84270a1d)) (q (w 0x2b1e22c803507a1 0x1c7c3944ac988aa 0xda416c40438086 0xa5c50b471f8542) (w 0xaf40818318942f 0x110615d84409597 0x20b2566cacb0ee6 0xe82567c337064e))) (q (q (w 0x1dea568c36702ba 0x196443246bd8d7a 0x189422c4ad39096 0x34c266887e95ab) (w 0x6e40e583f095af 0x2b664b986f487e3 0x259256dc5890d0d 0x58427c49658542)) (q (w 0x2b7e01b83ce95bb 0x1152570c5210c4d 0x32c22c4ae3886e 0x14f2573c43715cb) (w 0x7a41714adf95be 0xe7a574c2b70c92 0xda44ae4aeb8676 0x12743354aed9402)))) (q (q (q (w 0xd940b1899a95df 0x2bc61cf83a315a2 0x7643ea83db0aa1 0x7d416143db8c7e) (w 0x127c39441f585ae 0x1f56335866907f6 0x127c579c6570cd5 0x1c240fa839e95eb)) (q (w 0x7d6150871d1306 0xfec2dc848307d1 0x19d4534896512de 0x1e2c49d86690cd6) (w 0x26f40fa87030f02 0x18f432982a1066e 0xb7257bc1d906d2 0x7b257cc6751312))) (q (q (w 0x298c2ae852304d2 0xf3a18dc5c30636 0x14fc2fc81cb07fa 0x157614885a90a7a) (w 0x7560eb81d50d4d 0x195c4cd859d04f9 0x1bb4335866f0caa 0x165c33446a78d56)) (q (w 0x296413e8afb8caa 0x1bb4353849f094e 0xd941b386ad0d56 0x1a9e14685f0894f) (w 0x193a355c2a10585 0x2bf631986ed8ad2 0x190434281550d0d 0x1a443424aff8b86))))) (q (q (q (q (w 0x11f44354b0189be 0x137c06f89b69607 0x21c421b8b0310e6 0x21ec31b884b0c6a) (w 0x29d2581c64f0c62 0x10241e74a758ae6 0x14fc12480310c52 0x146c2d481c10e16)) (q (w 0x5a60b4807e8e17 0x155a582c56d10d5 0x5a2583c5bd0a42 0x15cc559416982f2) (w 0x2c260d385369567 0x21ba585c0ab0589 0x190c2324b039606 0x2c3e36d8446961b))) (q (q (w 0x2bca588c56d0c9d 0x1a8c5814af38946 0x193c2ff864f0bf6 0x2722581c879160a) (w 0x192c4c94b058e9a 0x16543344b1381be 0xd4c4b846558caa 0xafc54b49718c5a)) (q (w 0x2c56008800907ea 0x2c5e40881a10fdd 0x11ba58ac0131629 0x107c21086430dee) (w 0x190c551446f883a 0x9a40cb46f78cbe 0x19944744aa384ca 0x19644dd86c69633)))) (q (q (q (w 0x180c33649bb8546 0x2c6e49d87770586 0x224a58ec65314bd 0x275a58fc343066a) (w 0xadc1db49d784be 0x2c86252866a856f 0x8463948211088d 0x2c8e210841f0d09)) (q (w 0xe0c592c5c70d0d 0x2ca61328222964f 0x116422a80c10769 0x2cae19d89c88183) (w 0x1f64067862108b9 0x116420283d0965b 0x12e40044b2f88b6 0x2cb428e8b318982))) (q (q (w 0x4b2596c7d9079a 0xf0c4a24b3380ae 0x7842ab4b35877e 0x1241eb4b378a46) (w 0x1344267804287af 0x1854304853e8087 0x1e4c594831c89a3 0xaf4007800507e6)) (q (w 0x63c111410d821a 0x43a111c37b063a 0xc6404d8411023e 0xa4119822f046e) (w 0x16602c8005006e 0x23b400980110eb5 0x12d425d80128467 0x10464b1866e846f)))))) (q (q (q (q (q (w 0x287a30ac2190639 0x1b3c1614a1f9276 0x60c0bb8a5c8d9f 0x23b4004823294bb) (w 0xf6602483d88467 0x2c62032c40900c9 0x2ec0834b198cc6 0x206640c8a02820f)) (q (w 0x14ba45bc65d116d 0x10fc3fb452f81a2 0x280e28d8a3c8fef 0x2c0251bc64b146d) (w 0x1a4c5934a3d8c86 0x436332810c9603 0x1e4a36bc2bd0dad 0xcc45304793902a))) (q (q (w 0x2c9e3148b2c94c3 0x1eb2455c2bb1155 0xd3c56647ad8692 0xc6e320831a959b) (w 0x302385c5730e15 0x105c02140c18c5a 0x75602081d48087 0xf6a594c3ad1669)) (q (w 0xe6c25343db8ad6 0x16bc1f685b48737 0x436005810c894f 0x10a2d7c28d0e15) (w 0x2afc29e4043875e 0x41444c43af8c52 0x168c2de85908b6b 0x41409a470b8432)))) (q (q (q (w 0x16ac2d188e89133 0x2a1e0e98a86965b 0x14ca38fc63d0e3d 0x1d2435986c107b6) (w 0x76416d87030e0e 0x69c28982a10c7e 0x11645988b2e87b7 0x148c0d88a6a8a67)) (q (w 0x2a340b2463f8576 0x169c2d088e88d83 0x6940cd86a48e0f 0x198c2048a648337) (w 0x227c3c9845d026a 0x2c21d81031596 0x215c0db81c70ede 0x18b415780d1059e))) (q (q (w 0x10fc51241a5869a 0x21623c9c4df08bb 0x15c09b489f88f2 0x85411f4a2582f2) (w 0xe64015886494d7 0xb244b1866c951b 0x168429f42c98cb2 0x1e9e33187a68cdb)) (q (w 0xd042cd81ab0591 0x2a3654688588593 0x1dba597c0c710b1 0x2b2e5658317043e) (w 0x2174598c47d10a5 0x150259cc4bd166b 0x2ce454645418cba 0x2ce6178882a951b))))) (q (q (q (q (w 0x96c3394a8d951a 0x534078425b8cee 0x2a3409b80270262 0x11e422b8858829b) (w 0x1a5c59ec85d1677 0x2a3409b8031167f 0x2cec284885c9683 0xea41be8111092a)) (q (w 0xc40a68a0f1682 0x1e6c42b8067000a 0x19e5468131026e 0x4461d2826d0be9) (w 0x1fc0888b3f0751 0x4463cd8857141e 0x2cf20a6c1bb059d 0x4440a88b3f0a16))) (q (q (w 0x100c20784090262 0x19e546813700ce 0x44642e8479165d 0x286c16543a58d2e) (w 0x100e2cd83410356 0x103e05c80c30edd 0x19c063812510b1 0x286e51d864e80cf)) (q (w 0x170c2b08a0510c1 0x214a502c5f50bf2 0xfe44cd80fb1652 0x16242fb85610a6e) (w 0xb242428a050b66 0x1e6442785270b36 0x3ee432881110aa 0x10e442e84a510b1)))) (q (q (q (w 0x17d2164c49b0a16 0x19aa502c5a10b7e 0x164c2fa86830592 0x2814532865f0cd2) (w 0x217c0d580fa8593 0x4cc02e80930592 0x83c105820d01e6 0x252c3bd82fb05fa)) (q (w 0x1bd437d89430eb2 0x2b4c1ad82a30dca 0x1a4c1cb83a91096 0x204546879b10ae) (w 0xd0405480670532 0x272207dc8651022 0x1e9a105c9430ef6 0x15cc2ec840f043e))) (q (q (w 0x81a106c5f50bf2 0xb2c0c98b170af2 0x260c3b78223063a 0x1e040868665102a) (w 0x164c2d08a0114ca 0x24c201885f041a 0x17402b8121011e 0xd0405480770f36)) (q (w 0x2a2443388651022 0x3ec03382990752 0x3bc04d405d9056 0x6a43ef408f8532) (w 0x1ddc16582c50faa 0xd043c587871306 0x19d43178626821b 0x21642db8629086e))))))))) (q (q (q (q (q (q (q (q (w 0x164c252851d0b22 0x27243348a8510be 0x836329863b10b6 0xb2c107c2f5162d) (w 0x43410687811306 0x10b4532885d0afa 0xc3c185808f0856 0x1740998105061a)) (q (w 0x213c1d4835b1512 0xa6454688550f32 0x20441a080a900ce 0x20ac07d88670ca6) (w 0x17606283a510ca 0x41453286631595 0x18a42b7885e811f 0x193c17a84590fde))) (q (q (w 0x249a07dc6711476 0x3ee42c80fb086e 0x17442e8a8d08f2 0x43434b850e821b) (w 0x2a3402e81370126 0x252c357409380ce 0xcbc10789ba821b 0xd6c0798b391022)) (q (w 0x212c43282990752 0x4c442b879b072e 0x1a4c0338a8d00ba 0x27da02ec09310ce) (w 0x4cc07982ff0412 0x1dec37a87590522 0x282c33b40679286 0x27644338a3b0222)))) (q (q (q (w 0x16c1d283a906b6 0x1b9437a899100ce 0xa443cd88570152 0x20ac19682a315a6) (w 0x2a3402e886505e2 0x66411a40679096 0x250c3ba82c30cd2 0x1fc387875904ca)) (q (w 0xa8c1ad814f05fa 0x3ea049c0f3065a 0x2aec34988670036 0x1e6c42b8093114e) (w 0x20ac56982910732 0x16c425886505e2 0x19c098805d026e 0x168c5324067951a))) (q (q (w 0x4cc49b81050b56 0x1e6c42b837d00b6 0x19c02e8291151a 0x3ee06381368127) (w 0x4843b782170629 0x23a088c05f017e 0x17c08881310dae 0x6c42c80fb00c6)) (q (w 0x69444f408f8f36 0x229c42e808f1056 0xa4443280670126 0x5d4546839900ba) (w 0x17dc20085f080bb 0x23e3308b0080cf 0xc52049c3cd0f45 0xdfc3d9411186f6))))) (q (q (q (q (w 0x69602e88628243 0x414332881513c9 0x2bc3ef4209869e 0x1ddc4f982c4815f) (w 0xdcc4f3420d9276 0xe7c4d98964841f 0x1154091845a843f 0x88e14183948247)) (q (w 0x202448a85651235 0x88e12f8222846b 0x25c2164c5ad0025 0x16ac0e842ff836e) (w 0x53c03f41d1848a 0x4c29287a71546 0x6c453689ad00c6 0x1c104834f0576))) (q (q (w 0x1642186c217001a 0xe54551826d047a 0x1e9c331814f0ef2 0x4c1be89eb0a4a) (w 0xd3c15d806300b6 0x85c00680070412 0x222c19b821e847b 0x2424401883f10ba)) (q (w 0x1694164421f921e 0x1e9c26080128593 0x1c104834f0266 0x1cda1bdc217001a) (w 0x7421cac1b90b5a 0x1c1048285061a 0xc740a7823d001a 0xaec10b834f062e)))) (q (q (q (w 0x245c51c891c874b 0x1c5a201c80b10ca 0x103e19b839f1636 0x20ac3f68a391085) (w 0x100e201840f1082 0xb260dc82c9048d 0x224448d8af710c5 0x238c49188451162)) (q (w 0x1fc1c38921081f 0x526404814902e6 0x29240a4817313d5 0xbfc392830d03a2) (w 0x82410b823d0576 0x5261a7800d000e 0x8d4186c68b0c9d 0x12964e788628857))) (q (q (w 0x15f6215838b046a 0x15f231dcafd1235 0x1c10482170592 0xdec18783a5001a) (w 0xbfc11e834f0292 0x14ac422457d8576 0x275c536452b9012 0x5241bd814f0afa)) (q (w 0x52611e834f001a 0x52422086610619 0x244a2bec569069e 0x1984345857d146a) (w 0x1c10488ab072a 0x1104305861b001a 0x277a2bec34f0292 0x1abe0068a6d0516)))))) (q (q (q (q (q (w 0x202236bc2851011 0xaec17f873783a2 0xc5408086af0afa 0x5244558063042e) (w 0xd3c00680070412 0x4042be86af0dae 0x524455831500c6 0x340038209069e)) (q (w 0x85c39b4149842e 0xd3c00680070412 0xdea2bec2bb05fe 0x1b5c08083150e4a) (w 0xd3c00682170afa 0x18fe0f0863e8afb 0xd3c031823d1155 0x8f600680070412))) (q (q (w 0x184c218857b0aad 0x1cde19b884c8863 0x3ea3d9c4c50c9d 0xc5408082850862) (w 0x101c09140fb869e 0x18fc07d8245080f 0x110430e860b062a 0x52429188ab0982)) (q (w 0x82410b823d0592 0x3ee1a7800d000e 0x10c648b86f110c9 0x3ec0c68407048d) (w 0x22ac18a860b0c3a 0x1c10482170882 0x3ee11e834f001a 0x18142fe82d710c5)))) (q (q (q (w 0x1b8c4a887490a62 0x15bc0d381fd0dc2 0x53c1428845122a 0x9c4392859306f6) (w 0x6340f4823f048e 0x82410b82c903a6 0xbfc1a7800d000e 0x18fc11e857d0576)) (q (w 0x101e07d835b0292 0x24823eac4c1026d 0x1c941bd814f050a 0x204600680fb047a) (w 0xcdc329895b073d 0x215644888451246 0x130442a88b70025 0xd6c0638137093a))) (q (q (w 0xdec0a782851022 0x9c4141823b0e4a 0xd3c00680070412 0x65c07d823d05fe) (w 0x85c0a48523080e 0x1efc25240fb8576 0x193a1bdc4c51246 0x13141bd84078c62)) (q (w 0xaec17f80fb03a2 0xb240a4863f0afa 0x1c1048217047a 0x10c207dc34f001a) (w 0x202c49082850712 0xb2412382450362 0x1c1048217047a 0x24820a4c34f001a))))) (q (q (q (q (w 0x1c1048149165a 0x26845414149801a 0x29c433b42ff8fc2 0x198c33085d48863) (w 0x175620581328afb 0x4c45588b70445 0x91400680070412 0x88e10b823d069e)) (q (w 0x23ca408c7870ce9 0x273a42ac7ff0ade 0x202444fc863098a 0x6dc0e888a78592) (w 0xa0c31f823d047e 0x340038209042e 0x2ba245bc2eb069e 0x15ec2ad40e781ce))) (q (q (w 0x18fc0e882c90c92 0x148c0f48197036e 0x3400382090576 0x249e10b823d069e) (w 0x15f413680df15d1 0xf5c2bd8aa90f0a 0xb2412281d1124e 0x340038209047a)) (q (w 0x6dc1a787bf0c7e 0x85c29181e9032e 0x18c43d9457b8576 0x8f416487bf1246) (w 0x15ec14280070412 0xd3c10b8389001a 0x85c1c4857b0dae 0x15ee31f834f001a)))) (q (q (q (w 0x91a2bec63f1011 0x28742d58717143e 0x19841388013101a 0x15f41d281d10cc6) (w 0x1fcc3f783370542 0x85c11e82c10292 0xd3c00680070412 0x15f645b863f0af6)) (q (w 0x1e1619b8a7b0595 0x1e143d9c02b110d 0x66409681330152 0xc54123835b0e4a) (w 0xa1400981010b56 0xe940e8866304e2 0x340038209069e 0x52407d823d042e))) (q (q (w 0x1e1645b863f0582 0x250c4a5877b12a5 0x1e1444f49278df6 0x8f4164857b0afa) (w 0x85c00680070412 0x97414e457d869e 0xb5214ec23f032e 0x229a16ac2dd0bfe)) (q (w 0x1e9c08086af0b46 0x3400382090026 0xb761a78217047a 0x202416e81e90c75) (w 0x40435785a3032e 0xaec00985250f4e 0x82410b823d0332 0xb76006834f000e))))))) (q (q (q (q (q (q (w 0xdec2be86710619 0x8f416484c5108a 0x340038209042e 0x2a74298430d869e) (w 0x74c0fe86e30e92 0x6dc11f819704e2 0x202416e84c5061a 0x149416482bb122a)) (q (w 0x85c3d381010d5e 0x168c2c9834f047a 0x3400382090026 0xa14357880885bb) (w 0x40411e82dd048a 0x1c10480130f4e 0xc3610b834f001a 0x1e9c080857b0445))) (q (q (w 0x3400382090026 0x88e16e8217069e 0x218c48a82ff1089 0x175c3df82ff9236) (w 0xa1412f830d0446 0x16440cc81b704e2 0x40416e8247048a 0x14943d3866306b6)) (q (w 0x8f416480131156 0x340038209042e 0x9740f74223869e 0x19dc23b804283df) (w 0x1b843a889910aa2 0x144c2b281d90fc2 0x83451840438c72 0x165402142dd866e)))) (q (q (q (w 0x20ac41d88411092 0x7cc20182dd1086 0x213415082c68087 0x10c417888d111e) (w 0x127425f80a9043e 0x19841878133025a 0x6dc17f83a50ca2 0x85c11e82c90332)) (q (w 0x3ec1a780070412 0x7cc11183f70292 0x34392827106b6 0x3142958a388087) (w 0x4dc48a891b10c6 0x91c2c9840b0b56 0xb2413887250086 0x1c1048217047a))) (q (q (w 0x7cc111834f001a 0x9142d5889e8087 0x82410b823d0592 0x88c1a7800d000e) (w 0xa140db840e843f 0x186c3308101032e 0x7bc0218441062a 0xaec00681f3043e)) (q (w 0x10e0a48217069e 0x65e12285ab1011 0xc5408086af0dae 0xd3c0068217047a) (w 0x65a0f7c0430446 0x25220cbc21714da 0xcdc1cf821f9366 0x4b40db80a90fda))))) (q (q (q (q (w 0xa142d58101048e 0xd6c3f987ef1012 0x10c0cb872504e2 0x8f410b81490446) (w 0x52600681ef069e 0x1abc12381010ba9 0x65c39281490362 0x85c11e804303de)) (q (w 0x10e111834f001a 0x5a404d80ef026d 0x1004206826f0f5a 0x8fc0c68223048a) (w 0xd3c11e800d0506 0xf0446440ef842e 0x252c541853711ea 0x258437a86fb12a2))) (q (q (w 0x202411a8915108a 0x5e409b80a910c6 0x1744077835b06fa 0x164c2d58199036e) (w 0x29b4122823f081a 0xaec02182830242 0x82410b823d0592 0x3ec1a7800d000e)) (q (w 0x10aa021c22307da 0x3400382090592 0x10c1c486af0f7e 0x3be1a7823d042e) (w 0x3bc14285ab0489 0x8f411180430712 0x10e1a7800d042e 0x6dc12385ab0949)))) (q (q (q (w 0x3bc4e7882a81df 0xd3c10b823d0446 0x3be021857d0af6 0x1fb2090c0c5026d) (w 0x4820a4c8410ade 0x102c2d5829d012a 0x5240db823f048e 0x8f416482bb01de)) (q (w 0x340038209042e 0x18fc2918223069e 0x1e021857d116e 0x10e469847b117d) (w 0x25650e89591401 0x1bea077c6451645 0xda44f3410d821a 0x9e44cd41218542))) (q (q (w 0x5e604f82da8293 0x2520cbc3371401 0x101a0d8c2770676 0x8942d941ef8ade) (w 0x186c170855e8413 0x235c26580ef08de 0x18d447688e110ae 0x18bc31886330c6e)) (q (w 0x3be20e841f0842 0x107420f86471301 0x8d631b89aa8447 0x101a107c2a9041d) (w 0x1a44476423d8ac2 0xd2a077c63101de 0x273a0e4c62b0392 0x159c327429d8ad2)))))) (q (q (q (q (q (w 0x235c11188e1058f 0x239407788bf08ea 0x7b2021c89b0086 0x127454240ef8326) (w 0x17c06181368327 0xb2615482d68447 0x19ba057c0af0595 0xcfc4a442dd895e)) (q (w 0xbfe1ae839e85c3 0xc8c1d0430d864a 0x12e4474430f86c6 0x23e4192c7e70982) (w 0x17fc367820086f7 0xe9631484588713 0xfde29086630e15 0x189a201c98b0585))) (q (q (w 0xd422c440f8926 0xcdc3e9403588aa 0x115a20ecb1f0fce 0x107e06783c98792) (w 0x48a210c8271025 0xcc09b4123886e 0x1036031823f081a 0x2192215c46d08d1)) (q (w 0xcdc447446d8e6e 0x253c161446f923a 0x124e021893288ef 0xdf203fc04300fd) (w 0x10c3bc437d8086 0x149602189d48a43 0x283a295c04312ed 0x10c14245518086)))) (q (q (q (w 0xe5e0218396850b 0x27aa2b2c04313b1 0x10c1c8457d8086 0x16ce02187248723) (w 0x1eb2009c0430025 0x10c14145d18086 0x175602189c28507 0x422ebc0431145)) (q (w 0x10c00440118086 0x18e60218a168013 0x2c9a0b4c04302d1 0x10c58a463b8086) (w 0x3ee02180fa8d5f 0x74211bc043046d 0x10c29941d18086 0x15ee021857a8a67))) (q (q (w 0x297a003c043000d 0x146c4b340438bf6 0xaf43b846cf8382 0x188422985448daf) (w 0x18862e1855688a7 0x1fa370c18d03d9 0x11f4467470b8b8e 0x18c439bc9110e4b)) (q (w 0x1e1653a89028ef3 0x189a3d3c5711195 0x11b443c89e3056a 0x1cfa3d6c3370646) (w 0x15c446247bf8026 0xf5c3c289008fa7 0x1f8649382c28f0b 0x2024409c5c31479))))) (q (q (q (q (w 0x107e260841e90af 0x8b61e385ad0459 0x1d8a2d6c51f0c4d 0x226e00880130012) (w 0xed244fc47d1195 0xf1c1fa80110026 0x11f446448a3879a 0x22ae00481ce914f)) (q (w 0x22de2b8856f118d 0x4400480130ee1 0x440098766917f 0x18cc3c248d38012) (w 0x235e4518ae28f0b 0x2400883b71301 0x1a12470c4bb046e 0x2386470865d0b92))) (q (q (w 0x150a15bc2b9056d 0xad417148e59146 0x15b446548ed8716 0x18d44804933922a) (w 0xcdc47c494f8c66 0xc8c43c4953910e 0x224c553886892b7 0x182c30e86610f5a)) (q (w 0x224a3d6c2c10c36 0xcdc434495b92b6 0x21a6160895b154e 0x28f211bc23711ad) (w 0x1a862e185770d42 0x148246bc81310c5 0x295c0fd495b94ce 0x117c33c4961873e)))) (q (q (q (w 0x253222fc5b70aa6 0x228a2a9c5fd0bfe 0x7a42ad494d90a2 0x19841a7895a92cf) (w 0x25c604c85f092b7 0x37c26f83d908cd 0x3d4352821092ef 0xbf417d80f701f2)) (q (w 0x2c8207ac5fb0bfe 0x4c3ae40f98bf6 0x1fa108c0090022 0x26420d475d82e6) (w 0x268604c807e9317 0x26b632f84e50d09 0x1fa353c5770d4d 0xeda0b6c17f02da))) (q (q (w 0x72c3d749bb8176 0x139434747af879a 0x1d3433449c38cbe 0x116452788a28e9b) (w 0x284a4eac62908b6 0x18c439249d7879a 0x257c01a83b693b3 0x17ba4afc43709fa)) (q (w 0x16842f881eb1342 0x2b1411985bd160e 0x11a427084d912be 0x1f3421b8b130c52) (w 0x8da4afc57301be 0x11a40f484d9160e 0x23ec21b862912be 0x27644888ab508f6)))))))) (q (q (q (q (q (q (q (w 0x28ec06f862f0ae6 0x18c44918635120e 0x1ca413a81dc846f 0x61c251838903fe) (w 0x233c3ad87e907ba 0x115c05d80c9018e 0x19ac24e844b11f6 0x1acc3bd85990b2a)) (q (w 0xef437d8943124e 0x296c49285530586 0x17ec2ff856f034e 0x23ac45c86370c66) (w 0x18c411b8919112a 0x18c451d82ed101a 0x11620eeca3b05d6 0x18a423484ff01da))) (q (q (w 0x28ec06f862f086e 0x8de3188635120e 0x233c11b847b11f5 0x8de31881dd0ef2) (w 0x11a427f80ed08ad 0x28ec06f862f086e 0x9d63188635120e 0x9d447d83c1119d)) (q (w 0x15bc0d38553077a 0x1de452e82371232 0x20320eec1dd0c62 0x18c451d81dd05da) (w 0x77431a878483bb 0x9d631489d6846f 0x1a044ea8ae91375 0xadc313865d0cfa)))) (q (q (q (w 0x146c06f8b1308d2 0xe2621b82750c52 0x18dc31781dd166a 0x13fe23e88c08947) (w 0x128e11b84a311e2 0x30c028817301e1 0xe2c56685210cfb 0x21a420e84210f92)) (q (w 0x128a290c7ad066e 0x11f444044a3951e 0x256a3bcc88b0d03 0x31c1c589ff06f6) (w 0x107443484210f92 0xcdc19a895308da 0x2bbc22b437b8642 0x154c4a183bd0ef6))) (q (q (w 0x231c46681a70586 0x11f445b85fb0bfe 0x2ae40214785818e 0x17fc46388cd034e) (w 0x13fc3c2828708fa 0x2c0c1ad80f48087 0xa1c47682e3030e 0x184413d81d3076e)) (q (w 0x7fc06480c70176 0xf7422b8ae30402 0x1acc3bd866b093a 0xef41e183bf0eb2) (w 0x231437a86fb1286 0x69c58982c30aa6 0x1ee4487890911e2 0x10c4ee88d9114a))))) (q (q (q (q (w 0x17ec2ff862f01be 0xdec59a81f303ba 0x24b425181dd0c6e 0x154c1e088c48087) (w 0x11e44ee8909034e 0x18c431780df0a42 0x128c0f981dd0c6e 0x3e207ac043125a)) (q (w 0x11b443281a71572 0x10c07a885f10ba 0x1de425186370bfe 0x74c291855e8087) (w 0x32405d81ff0ece 0xf5c461845707ba 0x1acc3bd866b093a 0x1bec4a183bd0b86))) (q (q (w 0x69c16185531206 0x18bc11b88ff0ade 0x77431a85fb0bfe 0x11ec46140f5866e) (w 0x3d4477863501f3 0x3d631a89050c6a 0x8de23680df0a41 0x204c1bdc4e911ed)) (q (w 0xe244db861d077f 0x77407a84df01be 0x16cc28443898c5e 0x15cc34885f10996) (w 0x164c24e88630b86 0x250c3bd86690cd6 0x137c2fd85ff0586 0xf0631b879b03ba)))) (q (q (q (w 0x235c32e865f0025 0x18a413a876f072a 0x18bc0ee8793086e 0x18dc1e08b170a36) (w 0x11ec42c439583e6 0xe244328853072a 0x77402180f5046e 0xe2631786310c6e)) (q (w 0x26dc30e8437077d 0x77407a84df01be 0x12742138504872b 0x26b432e866b14ca) (w 0x170c34888130ef6 0x69c16188631286 0xe241ca886510be 0x18bc07a84df046e))) (q (q (w 0x18dc31885fb0bfe 0x224207ac04303ba 0x37c4db861d1026 0x3d4444884d09be) (w 0x77431b86350086 0x1f4207ac2eb0087 0x18dc59841a5834a 0x3d631b80f510ba)) (q (w 0xac42c89a911c1 0x219426f81830d7e 0xe6431b862f14fe 0x10c0ee80f50d2a) (w 0x1fe2021c04305d6 0x200c02180f588fa 0x29a11bc2ed0086 0x8dc59a43898206)))))) (q (q (q (q (q (w 0x187442b42378c6e 0x200406f84df136e 0x8dc02181dd0c6a 0x28a403f439585da) (w 0x24fc265861d04d2 0x15dc34888130d42 0x218c1dfc4df0b86 0xe5453f87ef0f36)) (q (w 0x18bc0ee8043046e 0xf6458940438c6e 0x10c430894f03bb 0x23d211bc6330c6e) (w 0x18cc11b839588f2 0x7741ca42378086 0xf062b688c8872b 0x21821e1c6911235))) (q (q (w 0x1a2c4a7863712ee 0x10c31982371216 0x8de29189668087 0x10fc070842b014d) (w 0xe1c17140a78572 0x1caa171c64903d6 0xe21c3ca071366 0x6841c340398796)) (q (w 0x2e40618768870f 0x2e4061877287bb 0x96c39386728857 0x2b3c434884684b7) (w 0x1fb419b880a88db 0x211c19d880e8947 0x31c1ee4521904e 0x2be05782c287bb)))) (q (q (q (w 0x57c223419b8336 0x9ec51f455382b6 0x17fe23c88ee8bf7 0x1ab2345c2770745) (w 0x29640ad86a182be 0xcf45798afb0d16 0xccc13b839e8d7f 0x21604286c08e57)) (q (w 0x1b023bcc1670259 0x9ee1cf83a104f6 0x1e162d482850491 0x145c2dc86b91021) (w 0x16e60b3875c8a2f 0x1b023aec56712ad 0xe841cf808904e6 0x1eb6199868a8f27))) (q (q (w 0x28da3f4cb190a49 0xe8215bc625056e 0x564025481189ea 0x9dc0d087ad12c2) (w 0x11cc0ee88008097 0x11e42a48afd0ffe 0x17fe23985fe83bb 0x204e4388a551079)) (q (w 0x154c1d085fb0745 0xa9c58545539556 0xcd42a9819b8336 0x77437688028aa7) (w 0x17ee080877883bb 0x1dcc02f867d00fe 0x148419b857b0f92 0xb8e15a82e30642))))) (q (q (q (q (w 0xccc373871d0095 0xe561ca89008097 0x1e040c9c19308b1 0x205c45b804b0c52) (w 0x19244608437119a 0x9d2025c0df0ae2 0x230445b873f086e 0x29c171804b0af6)) (q (w 0x15c432482b501be 0xa1c3278479125a 0x20d2171c1dd072a 0x11cc171864f0ae2) (w 0x22b446f855285c7 0x15ee4c1871d0f82 0x23443d8889d0aa5 0x2c72373c9830e3a))) (q (q (w 0x23e437387798f02 0x6e41db46e7866a 0x16a431482751406 0x264c21b87a7116e) (w 0x192406f80a70096 0xe54373892d0097 0x11e419a84730c9e 0x11f441a46e7856a)) (q (w 0x77417186e7104f 0x9d415b42e385d2 0x10dc41a88b70096 0xe54236864f1182) (w 0x11e417181dd08c2 0x11cc461404b88fa 0x3d4174847d0096 0x24742bd87788097)))) (q (q (q (w 0x117c1ad898685c7 0x11a42668aa901ce 0x37c4c98437076e 0xe5605d80c90c96) (w 0x31c20e82e31186 0xa1c41a82e382c2 0x193c2b088c1018e 0xad423c847d08e6)) (q (w 0xb8c1ca884288bf 0xa1c0b08813056e 0x158446080c70192 0x11e423e84730c9e) (w 0x2a40ee845f08da 0x291a171c2e90096 0x12a4073820d06b6 0x2ec3e7875502c2))) (q (q (w 0x11e43ff80c70192 0x2a43f6880b0946 0x77417188070096 0x260c2a9404b85d2) (w 0x11e444340e78e3a 0x12e025868083bb 0x200c171c7d30c9d 0xb0a025c04b072b)) (q (w 0x1c5c4c8893b13f2 0x11da22fc3a10e2a 0x2a1223bc6030c02 0x241e744a38f02) (w 0x15ee23c88f28aa7 0x12a373c9d311fd 0x2a3c478404b85da 0x1f4e0d582ca8ef3))))))) (q (q (q (q (q (q (w 0xa9615282a7016d 0xe22025c04b0e6d 0xd8c4254389887e 0x7343b7481386d2) (w 0x15540c6826a90af 0x9dc575426b8ab6 0xccc508872a90e3 0xaf406d83888e57)) (q (w 0x7d619b81f48713 0x215a1e8c03107a1 0x10416a48578376 0x257454248d7807e) (w 0xce41cf48e1867a 0x2e41c4492384ee 0xe2442b82ce8713 0x193a42bc0c5055e))) (q (q (w 0x11e427f492790aa 0x7d419b84a2929f 0x254e12c82d68947 0x4210fc21f0741) (w 0x256e15e81030c2a 0xda40fa878b14d1 0x255615e895492bf 0x43a233c0dd08cd)) (q (w 0x16dc53c410f829e 0x26f433a80d303a6 0x53e38187870f42 0x128c4b3c47d1199) (w 0x18a41b48459093a 0x25de06382868947 0x2a410f49a18946 0x26842518161163e)))) (q (q (q (w 0x28d448b421f86d2 0x1e042798a848947 0xda419b895f03ea 0x2cc410f84a312bf) (w 0x12c4a780f5086e 0x128e239885a843f 0x128c4af84731209 0x128c23988008947)) (q (w 0x17c210fc04b043e 0x16842de85ef1316 0x193c46485610f4e 0x101457e88a308fa) (w 0x18b422c84b908b6 0x193a251c0cb086e 0xa1c251895f916e 0x12a447044a3904e))) (q (q (w 0x26864b3898b82c2 0x128e59883690946 0x264416c8ad714d1 0x12c25149a992a2) (w 0x3d434e894f043e 0x58419e83a0843f 0x87e10f892c8947 0x43e18b810f0639)) (q (w 0x26de45a865314ed 0xc5c20f82190011 0x187421c843b0772 0x3ee07d834f0c4a) (w 0x1e8210fc21f0d01 0x10c64a889910862 0x193a4ddc24b0e4d 0x87c1ca49bd93ba))))) (q (q (q (q (w 0xe560da876e843f 0x13424eac28114d5 0x7141ca49d78382 0x106420b8678872b) (w 0x19e62b18a44882f 0x29a24ecc2a10d45 0x1e044c8871d1022 0x261c53448118eea)) (q (w 0x204433584f309ee 0x20ea4c3c65306d2 0x261c19b89df85e6 0x11e442c888711f2) (w 0x2b8a4c3c21f0096 0x13cc22f49e3958e 0x2804542852d09ee 0x259a22fc8110c9e))) (q (q (w 0x12741d249e5866e 0x204422f8a85118e 0xa1c063847d119a 0x10dc1b489a106d2) (w 0x261c0258b3113ca 0x87c179892d104e 0x117e28f8a18874b 0x1a02105c20b12d9)) (q (w 0x262438f43a5874a 0xe843c9813b027a 0x1134542471f86d2 0x204637a87751292) (w 0x25cc090854d0ce9 0xa841b489511322 0x181c38481208a9b 0x12ac0d785190312)))) (q (q (q (w 0x2a1401080ad0942 0x1aac4a4871f032e 0x153437a87150eea 0x1a8c19b83690a2e) (w 0x1de20d7c6530542 0x159c4624517874a 0x26a22a6c9cf0a33 0x118c47e4607886e)) (q (w 0x26443d08a690c0e 0xa841b487bb12a2 0x207c31486ce8c0f 0x14b4115890d1212) (w 0x28744e781970ac2 0x1bd438a87750d56 0xcdc2a6890b0c0e 0x222c025885d043e))) (q (q (w 0x12e28b83a5121e 0x64e3c387770325 0xe9402582f3107d 0x15c4467404b843e) (w 0x193c2b08542843f 0x25b42cd8410874b 0x12e02587368823 0x2a6228bc51d0a7d)) (q (w 0x24ec10682c50942 0x153625688e0841b 0x8363bb8afb0419 0xc620a4cafb0291) (w 0x181e3328105102a 0x22a2053c64b014d 0xeb61d983ad0a6a 0x1c05e80cd0ea9)))))) (q (q (q (q (q (w 0x11a205ec7cf0fd6 0x17e2066c43f01c2 0x72c3c240e18b52 0x93c1298af88d47) (w 0x19c41cc804a8e3f 0x1f3e01883ce8e6f 0x26441078a870ce9 0x6dc3aa48e192a2)) (q (w 0x1d120dbc7eb038e 0x6dc0de81b30386 0x6de250866a8367 0x1e040e1c33d12f1) (w 0x9ea3aac65301ce 0x4fe55583a1027e 0x9ee4ad86630021 0x19aa4adc4b7097e))) (q (q (w 0x4c2224c9490892 0xd2a4adc10312b6 0x76a05ec7eb017a 0x261e17d89798316) (w 0x264438e813f14d1 0x1efa09fc7750f02 0x16d23dfc0110012 0xf40424989896e)) (q (w 0x2163d3864e807b 0x18ac42b49a19012 0xbcc236434d869a 0xa9c16248578732) (w 0x98c07740ad815a 0xa9e20483d081df 0x23b211bc649046d 0x190c4d643d18c8a)))) (q (q (q (w 0x26b632189c291db 0x1a32236c39908d9 0x192c06649c383e6 0x1e8602187a0819b) (w 0x114a367c5730d9d 0xd3c13d44538c1e 0xf6e2b583da84f7 0x256a2b5c0030d45)) (q (w 0x190c1df460f869e 0x10461a08410877f 0x1620fac04303e9 0x10c218405980ea) (w 0x52619d81488863 0x1620a7c647029d 0xd04106405987d6 0x5261398148841b))) (q (q (w 0x83a0a7c63d029d 0x1a8e154865b130e 0x4ec09e860305b1 0x4c54b46038d82) (w 0x6f41a5495b8012 0x261e08187628697 0x2c4228801f0235 0x25f4156823901fe)) (q (w 0xf9c2c283d5086a 0x1cec365875f09aa 0x94c35b80710d76 0x13c33a8677143a) (w 0x1dec4c8871d0d6a 0x56c0af87750f02 0xcf42a684ad0386 0x7e329873709e2))))) (q (q (q (w 0x1a8c26a86df0ec1 0x27ec33a82590b0e 0x25443ac8991041e 0x158c463404f8552) (w 0x46e20380b18ace 0x231a11cc47b1199 0x18c40f7864f0ae2 0x10d623d88c884b3)) (q (w 0x114626084b904f5 0x198c33288a308a9 0x12fc00444ad8c3a 0x11222c2c4b70a9b) (w 0x10cc4d486f50eea 0x10ce15086530086 0x26fc044824f0c05 0x1c0c3c38a1d0742))) (q (w 0x112619b80430e2e 0x8dc2c3c0370769 0x146c2b98a030a7a 0x1c6449183e88d97) (w 0x15fc394819b1286 0x19ac579867507f6 0x39c3c0878b032e 0x66e32983370086))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2251510887994791519974630409420804),(3,102815948365981),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,131952268165252),(12,1140924421),(13,435807185773713844138603446325),(15,11602063203519176645015261680364760223356930990086),(21,995364242830393397),(26,1098999269653364869),(28,69218567076679453313663109),(29,89070240825351),(30,29017097570010325697396745),(33,974901),(37,139653010686070),(38,1396185707433091094),(39,68623971450508982361529346626880462888),(44,340316931007193313763440874919893052563589),(46,8892199941622394495030),(50,108312365498509),(51,9445818464106941358256),(56,14942214005766452543494),(63,95668115996806),(66,16107094057),(70,129660245848911147956273160),(71,9408947495604309156015),(73,8449599694786998206597),(74,38388006945207401595723824),(83,9371954913970765332627),(86,1387155418501259283),(87,983017480915942727563134345222),(88,15301681255),(91,207993875130472236912331505668),(94,604171263131810607647852658716),(96,66498779337635443300679812),(102,122060220588179),(106,1252047977422446610),(112,77380144830940816776495277),(114,963870386419851410),(115,8782597818727640525625098340900870),(119,100067035119783),(122,11275083816),(124,14362001493),(125,64383085276264854132596870),(126,234973840395912376422046390803157348393671558875545618),(131,117110539018387),(134,1391671665398423588),(135,619035913036677177452637946002),(136,7121289991997915218074),(141,15301861479),(144,11437553318590417379366),(145,9002979499001288827035),(146,12214509622),(147,8892375604548789969060),(149,9408884439714182324393),(156,792376530320781445275872280607),(158,14093884496544901898271),(159,4248464844534060541382599131103583094450651142),(164,517249968732870609721648218416342255255558),(166,73752924452054386326397076),(167,69124561871839074044042597741621600309),(180,869290396399935622),(182,106114550341766),(188,93696104699460626340290579),(201,948335822426856595646787330108),(202,75566940623001156505100451),(203,14020097521898660306997),(205,172884213611704977710878363901544854953990),(210,869298094389772316),(215,95044101763230458033263218128897269835266174656774150),(216,38388006945207401260097577),(217,815242252061605928),(219,14020088513048997437500),(225,14020088513048594620445),(228,1031427131153162388),(232,4888600513163336140453903810756748),(234,1582191373794258791636246970105860),(237,10847144907794660253730),(238,116561118240832),(239,70124191579785292424700040),(246,819750800968704162),(247,8523653161),(248,126456052408487),(250,130870831952070099880812585),(258,761200156985180308),(260,1067481769849749549),(261,38388006913679454955257901),(262,567611758935757454295969254151111464501252),(263,1396185707433091110),(264,1053967671761666148),(271,139646433304617),(273,8117414164280642871429),(278,8560320691627646886052),(281,1144042962843959422),(282,1908791),(283,1044962120432017571),(284,1015893),(286,1908863),(300,15301861417),(301,63473212966842433501781209536843579458),(309,609136625549358428175966994597),(314,125908377288837),(317,8043699253277296402579),(319,14905257468874591666192),(321,58337570675921678262050950),(322,1085464828586475654),(323,1277980),(329,9445818464105129156753),(330,105560163524672),(334,6912663593),(338,207993875831552098353216012292),(339,15302434957),(347,118209782374532),(355,7919689801),(356,11437512784544772055078),(362,1396149973036613654),(366,14020088505351476314141),(368,11363442076524667445268),(369,123153221943337),(383,11806208974139200823344),(390,11806208973589176516653),(391,11806488200064876847136),(394,855787295844155546),(397,633902378027490739006675009704),(402,1053963823134769180),(404,1387141124380270633),(421,9002853380617993003156),(422,69218936115162413383524406),(439,12885598272),(445,1966292),(446,869299743993495686),(451,4685765761137155350569),(452,118210050629779),(456,1148522920622030982),(457,1148548761762881719),(458,8449428533810962776118),(459,77077913200373681049804934),(461,4237311745022750506392440503135045280143114246),(466,9003042556542897651830),(469,89070240825411),(470,1603406818917769252),(471,8707908163812835491988),(474,887298196832829572),(475,109412279795844),(476,950348591616016516),(477,1022406185653944452),(479,77077913371531361301897350),(480,126450884460645),(481,1157565307403640934),(482,11953868503918762827780),(484,990909029768396933),(487,116561924366468),(488,1148520721598955670),(490,12913153249393756520478),(491,1753287),(492,1884359),(493,31133566426172603503026198),(494,89070979162196),(500,269902968788186869195566759980),(503,986377388634980484),(504,8671001134076987064454),(506,128657491853447),(507,1085496718316232877),(513,38388006873147058308923428),(515,1040488),(518,507612242114560930430376452229),(519,74357940935343790536409266),(520,4612140932570844381229),(521,1513262256791060552),(523,210015244378174),(525,123159329734800),(526,105563585749045),(527,117111746961541),(528,105564659490869),(530,12913288357382577635358),(533,89070979162236),(535,131956429430988),(536,8377244297794979301006968348926005),(537,35725720544081055454796496051376676917),(538,15435874389),(544,9224227824150619988131),(547,14610172612439680614406),(548,566250962586413597262991129177999469150214),(552,8154420250116200046739),(553,8707894648615906992292),(555,120960574849172),(558,135254830145683),(559,9003074085041038762147),(563,122060220711071),(566,102266661511229),(567,1035933474257084469),(571,37178453918299658996064292),(585,1013405584475791494),(593,11806479210458210877469),(594,16107618408),(595,131957302001836),(598,9261364529220120387771),(600,2150173130585465956269840052797468),(610,131956697014313),(613,1153061708313116862),(616,1112518865903722660),(618,1648378493627318318),(619,100616521982053),(628,1966165),(629,1008928926708973726),(630,1144037465621479582),(631,1144036915530088606),(639,14227873876),(650,13134568228071808999492),(651,9003074086690508021924),(652,123152349585504),(656,98967589756989),(658,619026846056096037842839535750),(661,123706736386182),(663,815240603533221972),(665,73753109099656702850211988),(672,9445881518900375281854),(675,131957100593356),(678,8634089657922894405765),(680,1085473624947933318),(681,1053962173800874181),(684,1071984270166769830),(686,5192901046120339846584829820281005),(690,1148524020670529670),(693,72846230087339015056490629),(701,125358553464929),(702,1148522920890466438),(706,1053966022695166085),(707,887299847174111366),(719,2028404381750012634529708617285636),(726,75566940623002805772632227),(727,8892371100948625727657),(729,105015240040582),(730,8191345281055680061597),(732,95668317429894),(733,9224218816401341014189),(744,58337570662409229239976070),(745,1080995317913796782),(746,869292046472691846),(747,65893984296366659362726035),(748,1144045712696983726),(753,11275395177),(765,6936818032266821402764),(767,14363033697),(769,34896808379664129874778939703021582400203528470534),(771,66195699233428501764817028),(775,68008977214817165452148883),(778,75566534542408513138040986),(784,77078097884011944036024486),(796,1085464828318040198),(797,8560320691625230835845),(799,1040434329870999715),(810,1711436585059000380),(822,73753367385609378811625636),(828,13208400242012121243718),(829,131403183644834),(830,86321730297989),(832,12885696576),(837,11806208974138261184544),(838,15436415081),(848,1012658528587207463445446500358),(849,427446166400878266673539187374803858604072),(850,14647012050793696116740),(851,77380144857966264374894761),(852,1157550457016320096),(853,1387141674270367780),(854,15089787958356128956422),(855,5071211541165355067697820354396340),(856,765084727195193116863389728804),(857,3481897),(858,3547421),(859,14794640053176776130566),(860,15385134061506068627506),(861,14462598659850004201478),(862,14056968488198980911154),(863,4237577169921246848400250581401117624841248774),(864,237708063293524588113074192390),(865,7121294495598011400220),(866,3416379),(867,11363757328498919055396),(868,3186967),(869,4949504701725089921193984413286534),(870,3350811),(871,9003096602489419833513),(873,2498849),(874,3318049),(875,8264983616569360810080),(877,3252519),(880,819750800968704165),(882,1387177408666705940),(883,125358687707222),(885,11274985512),(886,7919689769),(888,6778445865),(891,9408938480160462266546),(892,8892375604550803300525),(895,102261628657722),(896,117659958681654),(898,3449143),(899,1085497817693896828),(900,3547447),(901,9408924976504311513222),(902,14499618272979467206722),(904,3547451),(905,89070240825423),(910,3547457),(911,314473646569695690826415726614),(912,3252549),(913,3285359),(914,17046683745),(915,33551602663466231138893870),(916,14610298737421724516418),(917,2398355981899552628777),(918,11363464595622852927529),(920,1607818055877279780),(923,123153826103361),(926,3318111),(927,89070240825416),(929,3514721),(930,774708206148550700),(932,3416421),(933,3449189),(934,309521886043808464729033637924),(936,3383655),(937,3449191),(938,21104029944759379108411043335368843270),(939,8449631219985530536068),(940,3383611),(941,1144003375592931454),(942,843849),(945,1035916984536039526),(946,631423777755086811763161129138),(947,963859390498111574),(948,954852191243370580),(949,810737003167514676),(950,864780198695960640),(951,819744202422255670),(952,1008895386771816544),(953,89070240825468),(955,3416445),(956,15034122336),(958,309521885896220999688657412137),(961,3137845),(962,596756316875481214642514133126),(966,1053962173800874068),(969,53171067135856878937267547814341345286),(975,837765198806908986),(976,1396149973036736534),(977,990909029164671124),(978,138003005153428),(979,16106987561),(982,11806208970289970487328),(983,8707894651364685750405),(985,8154415749262129758261),(991,128657491853384),(995,9003078578194030895252),(999,116561924366477),(1001,11363649245956354187284),(1002,64382863906313925882445964),(1004,8560320698775009304709),(1006,1400655222401368112),(1007,14647012061241271173124),(1008,309517654655852327595355291684),(1010,1711436585126092860),(1012,4138077081123561902506967917707388),(1019,968391029819654291),(1022,1053962173263708200),(1032,124524045456298213913321525),(1033,837769594772398143),(1034,986391134744920196),(1036,1053962173263740972),(1043,12080390196),(1049,75566940623006105582846130),(1052,1053962173263806516),(1064,75566940582470409327886514),(1066,1026937274548166740),(1067,102265923313725),(1076,105565599014965),(1078,122060220711095),(1080,11806479192865823367209),(1087,999917328870326406),(1090,1053962173263904832),(1100,66499000599488434212601996),(1101,1053968771273293926),(1103,1966177),(1105,1053968221517553861),(1107,15435874401),(1109,579421832369809290518511001762),(1111,9408852908468268949664),(1113,124809335447700),(1115,15301681193),(1117,767573907634747666451237625906),(1119,1053965472738410592),(1129,1053962173935091798),(1131,170428463505415),(1133,77077913394053208400593041),(1136,562187348620351752458918858312450883149879),(1138,604185469892033728732838142116),(1140,128657491853436),(1142,1153061708313092311),(1171,1026937274548273236),(1172,14362091606),(1173,1753185),(1174,1835222),(1175,52594619603403980974112900),(1176,9408924968811890999441),(1177,16107995241),(1178,1108007019066613958),(1179,584365431650461100515561529484),(1180,193133457167108237248782532614),(1181,3416373),(1182,7919689829),(1183,77380144857964064948953233),(1184,1711436585125773371),(1185,3449141),(1186,2150158270771006118228631549427716),(1187,11437841596249796960306),(1188,1387141674270367764),(1189,3481957),(1190,619044377030187124733630783666),(1191,1736801),(1192,3383607),(1193,93696104951668803683893295),(1194,75566940623001157109244051),(1195,852071),(1196,3121473),(1197,5071211541165355067697819817230470),(1198,1715907196317302816),(1199,15301787689),(1200,3568522166964807085882078008816484914179637256),(1201,3121461),(1202,11363649245956488470569),(1203,1015905),(1204,8560081976655523119253),(1205,11363649245956354228269),(1206,11363757354887399489581),(1207,11363464594523139973161),(1208,77380144857966264442298513),(1209,15237560108916392214578),(1210,5192928280801425517408258914754750),(1211,14295408668),(1212,10847144907794861588519),(1213,134155184283795),(1215,1711498158918287420),(1216,1108007568553976006),(1217,3547445),(1218,1391681010508718133),(1219,69520134439794206617665638),(1220,8302034752697192112285),(1221,4686035998006323953693),(1222,9076870067985375895718),(1223,11401092210096583131246),(1224,3383679),(1225,1108003720128938134),(1226,37782916774043986845630496),(1227,9003024534998502056084),(1228,11843341154166113714198),(1229,2150158270771006118235229424582662),(1230,115457101795695840444506167),(1231,1004422574141300882),(1232,16107503734),(1233,12147228712),(1234,128099816112168),(1235,7859114700806403817619),(1237,1908854),(1238,1148548761561784510),(1239,11341987892),(1240,9003056068992054100132),(1241,2629941),(1242,8707908163813708046500),(1243,1860056473011773490),(1244,1098999270056042644),(1245,52894600262762031548563522),(1246,1026943871618039904),(1247,1396149973036736550),(1248,1387138925356941332),(1249,15435898921),(1250,1711436584052023349),(1251,6913040439),(1252,14020097521898190503981),(1253,73751411787513495148585108),(1254,9003074085041173471428),(1255,852023),(1256,309517654655852345188011122724),(1257,843877),(1258,56826413392396192471875724),(1259,9113754549483296104617),(1260,4612235504314862706717),(1261,53332555767880),(1262,1026943871617933408),(1263,116559574630452),(1264,8412679162495584509989),(1265,73752887702700121030017228),(1268,73753035317191154599231620),(1270,12214665288),(1271,9003074085041038721187),(1272,2251600032976984778332598683672619),(1273,1711436584052031539),(1274,17046683733),(1277,94905362591999278646181930),(1278,15237582629114894729278),(1279,8670825501939333521581),(1280,1711437685778645052),(1281,9003096605238333579428),(1283,1387144423317872676),(1284,1396180759362289671),(1286,11437445230550093021225),(1290,9003096604688644874436),(1293,17047142504),(1294,11806488200064943972400),(1296,1108009218089869510),(1297,9076883580983483097286),(1298,66498041368780108037496965),(1299,9003074084491282948259),(1301,7708197100478522779962659396091940),(1302,8670825501389309190301),(1303,11437512782895236112425),(1305,73753182900152593737392292),(1306,7919673385),(1309,17047142519),(1312,1004422576154566802),(1313,138003474981060),(1317,11363757329598632009764),(1318,309517654655852345188011106340),(1320,1711436585125814331),(1321,11437512780696078565398),(1324,15053020595190753755202),(1328,1711436584387567645),(1329,9408924972660920434886),(1330,1053962173263822902),(1331,8117414164280441471121),(1332,14093884498194169839678),(1335,77378373754329416902901917),(1337,995415378645057565),(1338,1148550411634647238),(1339,1860053724232704050),(1342,887309743919513732),(1343,14362787959),(1344,8154447273364238590130),(1346,1711437685778513980),(1349,8892375604548789969065),(1352,77077913394053208803385520),(1353,1720444884832141391),(1354,14462679751585358856222),(1357,100067638698036),(1359,8322359337),(1360,9003074083389556687011),(1362,115457101795695841518247991),(1364,1071984270166646947),(1366,4888538611627161988944772733599797),(1367,9445881518900375281886),(1368,14094316844858378993726),(1369,1085494519158710445),(1371,8892362067360085246057),(1374,77380661420849021597499567),(1375,124808865546388),(1376,9408924974309784903863),(1377,959369537115234468),(1380,9003038049645876625612),(1384,11806353092076122857503),(1386,1098999269653110932),(1388,11400637341584805478450),(1389,77380661420849021732085950),(1390,106389051217826614904102941),(1391,604186074354943536047022768293),(1392,75566940623006105717063858),(1393,1098999269787607236),(1394,1098999269653364917),(1395,1098999269787607221),(1397,11806479192865823391789),(1398,38388006945207401595723808),(1400,3568263527607189239452275158109090302256349190),(1401,1711436583984922653),(1402,1711436584387829820),(1405,1711436585058664493),(1406,843817),(1407,9445881521099398504607),(1409,837725059920863261),(1410,2576175537318417996189787459264548),(1411,9076883580983483097254),(1412,107598382910851808959569961),(1414,1148539965200285894),(1415,10883930309550351187974),(1416,7919673417),(1417,118211795796151),(1422,14020097521897922068509),(1426,77380661420849022000152751),(1429,14020097521898190544941),(1430,1085497816955330684),(1432,12214607926),(1433,56825417187140972093513861),(1435,9076870068535265927331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480637,get4 s2480637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7e1e680c908ad 0x2c12336c51d0cd9 0x2ac40a7475f8b36 0x10c37a893b1322) (w 0x185c564414f8ca6 0x25f61b4898a9247 0x115401a80bf0769 0x262e1538456817f)) (q (w 0x11624d4c0cf026d 0x14bc0e440bf817e 0x18f4470452f800e 0x279633288a291c3) (w 0x14f24f3c6650c4d 0x6ac3af49eb8b4e 0x214633188508ebf 0x29624fbc42d0a0d))) (q (q (w 0xeda2cbc59d0b2e 0x26cc3d649f9857a 0x1c13d87629367 0x181429a4a059046) (w 0x18c458888c09417 0x28465888852941f 0x15b4509c2ed0ff1 0x15b44298a178ade)) (q (w 0x96a50cc369080e 0x287e549870d152a 0x2864463847b11e5 0x1cde31887369433) (w 0x20d2514c47b118d 0x2c444664a3188f6 0x9f43698164946f 0x18c450b864e8da7)))) (q (q (q (w 0x13c00f4a399452 0x70c3ba864f0ac6 0x7e3298631067a 0x128450f806b0e4d) (w 0x70e32981c2947b 0x1cfc02f8585026d 0x314003860f07ee 0x21ac40b88c902ee)) (q (w 0x2842062c7d7106a 0x183e51c85858c62 0xf5251cc335108d 0x1adc00f873b07ca) (w 0x264446b841714d2 0x70c238877512a2 0x70c466401f8c62 0x27f21f2c7170eee))) (q (q (w 0x70c00f877504a6 0x56c46686310ca6 0x13c41cf83a102be 0xbcc423401f87ca) (w 0x7c19e83351016 0x180a00fc4070ada 0x25444c888d7082e 0x18c44e482730eea)) (q (w 0xf961cf83a10112 0x19d409e82530da5 0xd4c062413d8112 0xb5220bc835102e) (w 0x1b540ed81650276 0x9f437786f30db6 0x1b24368427d8112 0x1ac38f816501aa))))) (q (q (q (q (w 0x1ae415582ad04fa 0x2a1450084450a52 0x1e2c3c387090eee 0xe8404483e5027a) (w 0x193c2b18653073e 0x105a035c63108e2 0x2cac542844d1292 0x1c5c027893b0eee)) (q (w 0x158c2b6806b0e2a 0x13c4329864f050e 0x15b4466406b8c62 0x13a40358a3681ab) (w 0x15b4062406b8c62 0xc9c19b84070ac6 0x1ac19084e90676 0x18c439b801f146e))) (q (q (w 0x28a43078a1903de 0x1ae50788f2803f 0x1aa062c56d1181 0x14b4500401f803e) (w 0x5962508a1e827b 0x113416581a90419 0x1ddc5008a850b3a 0x1f7c0ce86c6841b)) (q (w 0x6a4165419d8d4a 0x214a05ac19d016a 0xda423d827d85da 0x3e623880f88557) (w 0x1124106c93b0419 0x204453b895111ae 0x194c31889d90542 0x22f216ac853135e)))) (q (q (q (w 0x11ec16a83e588f6 0xaac39b84f105da 0xd3c2d742d58472 0x27640d782871192) (w 0x225c32984f10866 0x18c43d481f3117a 0x7c3d582ed10a6 0x13a20bc9af0e6e)) (q (w 0x214c2198811035e 0x230c32984f105da 0x22f444b87ab08e2 0x18c423d87a903e6) (w 0x205c20b886b135e 0x1cdc238847b1186 0x8e416a82ab09d2 0x1eb401e8960809f))) (q (q (w 0x68413b87170dc6 0xaae0038762835f 0xd8c40982e91059 0x216c174883c85ab) (w 0x37c32581ae882f 0x214c461820d056a 0x22f43d4889710d6 0xda41b1847108f6)) (q (w 0x20aa0d7c36b06da 0x28c2106c7d1069a 0x11c420b820d05d2 0x13c41b481af05aa) (w 0x1cdc02786eb003e 0x2bf42ce8a3c835f 0x19d45008a8515f6 0x1c5c44b89910eee)))))) (q (q (q (q (q (w 0x21c4238847b0e2a 0x1cdc27886eb035e 0x6be329804f0c62 0x20d4106c2e910a5) (w 0x1c7413b8755143a 0x1fe445e87a9112e 0x6bc0e1847b0f02 0x13c37541af809e)) (q (w 0xe24111873e8387 0x230c1a7800702ee 0x1cfa111c8170fae 0xad41118a810a9a) (w 0x28b41a780070712 0x1f5c461886b10a6 0xda4238847b102e 0x6bc39b835b06c6))) (q (q (w 0xa8c56c86e485ab 0xd3437c8834869b 0xfa428d886b0b02 0x11142b0868d0446) (w 0x127425084ab089a 0x4fc5008a850c9e 0x205c45e87a9112e 0x70c16a847108f6)) (q (w 0x7c293873709e2 0x194c027863109d2 0x2adc41a413f835e 0x1ea444b87550c9e) (w 0x11ec3fc8817117a 0x13a400f81af027e 0x13e11c804f0c62 0x1f3a09fcadf0a7d)))) (q (q (q (w 0xcf451c41af8812 0x18c02d87e88387 0x1852111c1350262 0x194c47342d58cc6) (w 0x195c0db434d9526 0x2f60d980bc836f 0x6ce255859d0cdd 0xdae45087b51335)) (q (w 0x19141c98765133d 0xe2624a899e86db 0x1a2434384e30e15 0x1e9c40443938d22) (w 0xdae46a836a8813 0x105e3f384bf121d 0xfd61fa801112b5 0x10ce2c782670ba5))) (q (q (w 0x1116439835d10b9 0x142a224c4e70d11 0x124e2e385dd0926 0x128615082a31095) (w 0x1fc1c885cf0d0d 0x15f459244ab8c8a 0x10c58844e780fe 0x153624a812c8a53)) (q (w 0x24609a80910261 0x16422c0c4db1311 0x6ac35545cf8b7e 0x27144b186e48ba7) (w 0x183e45189ea8c07 0xd7453089590945 0x13e621284f88c2b 0x226228bc5a50a2d))))) (q (q (q (q (w 0x169c2fc46b78972 0xd941398aea8d73 0x8060d3820084e7 0x1df2364c65d15c1) (w 0x17f62b7864f0bfa 0x193a070c57901c1 0x1b4602188810ae2 0x15dc310c6410c41)) (q (w 0x1b560218a348da7 0xdd417d82570ce9 0x1d2c50582c284af 0x27243c0877b1306) (w 0xce41d143758b36 0x85408846db82c2 0x912088c34f02d2 0x1762371c2190506))) (q (q (w 0xd5418483030726 0x90c124858f04ce 0x17c421684d100ca 0x16a40708579024e) (w 0x19da181c1c1051a 0x50e1bb82fd0286 0x1bd43ba813d0585 0x16640578728827b)) (q (w 0x2792057c52d0b2a 0x258c4b643098cc6 0xdde15889ca86ab 0x2a922c7c3410415) (w 0x18143a646778cb6 0x20f223bc7e108ee 0xc52302c0430c6a 0x197455e46ef8712)))) (q (q (q (w 0x27c0c480008de7 0x13410789fb0cea 0x612b802106e6 0x1c7e21f80db08d5) (w 0x12a39bc4951481 0x10f42328a2109ca 0x10c327443d8086 0x6cc0db87288e77)) (q (w 0x146c51941b395f6 0x1d3621b8996836f 0x1b223aac5710e75 0x1ddc51546c98c82) (w 0x1cec42147498e92 0x223b2c9130ade 0x226a3bec5a10b4e 0x13a3d6c6650cc6))) (q (q (w 0x1a3439d47b58886 0x11623e8c1f30f9f 0x12344c186e50152 0x162c334889b0f02) (w 0x194430e860b0b26 0x271424e897a8fbf 0xb0c2c389430ef6 0x14f429f8199036a)) (q (w 0x182c30d87c30fbe 0xa8c3e888070af2 0x15e430747df9236 0x1f7c1f583ed1236) (w 0x1f44403860b0c36 0x186c307891a8fbf 0x15e448d47e18c16 0x199433187ad0fc2))))))) (q (q (q (q (q (q (w 0x1f4440387df10ea 0x1f8658888c88fbf 0x1f7c48987e78086 0xd3c08881328fd3) (w 0x1ed43f488f48223 0x223c330891f067a 0x17c4d447b5923a 0x7e458789788fd3)) (q (w 0xbec09c824f0112 0x1c4417f83a105ae 0xaa431b871d0e12 0x2bcc0a4481186ba) (w 0x4ec27b89390d82 0xe8412781f90112 0x19a433583fb05fe 0xb5c16c8659064e))) (q (q (w 0x1b061ae82a90c6e 0x15c40fc84130119 0x1b64397801903b6 0x266c30a8115022e) (w 0x160c07e89450e1a 0x28c24282550316 0x1d6417e82fb0282 0xb5c36087150e36)) (q (w 0xfec1ae82a905b2 0x20443c086690cd6 0x196419386370c9e 0x13dc08a84b08033) (w 0xbec1d084850b06 0x2544362871505fa 0x19a41fd80190e06 0x193c40887810cd6)))) (q (q (q (w 0xc9c1ae82a90c6e 0x1f0421a808d8cb2 0xfa208bc8df115a 0x76e46f88ad0782) (w 0x25ec3b181b913dd 0x76a12ac6290dbe 0x208c12a89130caa 0x12741fd85930292)) (q (w 0x1f04579866b0cd2 0x194c2b088df115a 0x23220edc15b067a 0x13541f383d508ea) (w 0x94c35687410ec2 0x1dd44c88a690cea 0x193446f87c103b6 0xe740ad815f0ca6))) (q (q (w 0x19341cc804b09e2 0x285c48941db8ce2 0x9562d4825484a7 0x1f821f3c04f11e9) (w 0x196c4ce44138c6e 0x195c24f86668c9b 0x3ce07989a6893f 0x23d236cc9c30c9d)) (q (w 0x18dc36c4435886a 0xbcc40382e910c2 0x28142be86068e37 0x1f0c02f805b00c6) (w 0x100a303c823069e 0x1f3c421472f8332 0x10dc22c47418e36 0x114622881308ec3))))) (q (q (q (q (w 0x4f6021813d0c9d 0x1ac652686b112dd 0x1f3e151832d0585 0x1c09887e9130d) (w 0x2e406182aa8fc3 0x6760ce81b28557 0x23f0c34f0fc1 0x1f9c42148138cb6)) (q (w 0x9b42ec47e78e36 0x17c4146868c9133 0xc0c48948a18ac2 0x1c6c3e1868d0782) (w 0x193c1cc88a71216 0x246c38d88430086 0x175c10c86ee8607 0xd440a43c19136))) (q (q (w 0x247c18c83e70c22 0xf0426d84950922 0x1c6c421846f0f86 0x242c27e87ad0732) (w 0xe7a1e0c303114e 0x1c740edc3a103b6 0xf9c534864f0f16 0xf041ad867f123e)) (q (w 0xe642378043099a 0x247438d88430fc6 0x76c32743c18606 0x24741cc846f0086) (w 0xfa20edc71b1086 0x28042bf84af015e 0x1ddc33a8af3150a 0x1c5438b89911276)))) (q (q (q (w 0x247c329864f03b6 0x10c46f88ad0f82 0x1c6c421839908de 0x242c1e180af923a) (w 0x175e1ad8225114e 0x23d402783c3123d 0x229c48585d70cff 0x1c6c421839908de)) (q (w 0x229c33f890a8baf 0x1c6c421839908de 0x229c1e1890a8cff 0x12d44fb807e8787) (w 0xc64295889b0216 0x218415a85bb13fe 0x247c34d80af06d2 0xf042eb867f0786))) (q (q (w 0x242c3e187ad0606 0x8943f18399114e 0x1b7c4bd8762815f 0x3241e4410b8c52) (w 0x3c402a88068607 0x2943b2852b00fe 0xaf418b8319042a 0xc0c3b180bb020e)) (q (w 0x12ec3da84410216 0x242c38d88430f86 0x29621a8399114e 0x15f40c08429115d) (w 0x246c2d588a08607 0x175c18188990c9e 0xfb405284350976 0x242c02187c3015e)))))) (q (q (q (q (q (w 0x1f8c38d8843114e 0x42c22f8806814b 0x66c24e85930c52 0x2cac5428a011226) (w 0x193c38b85610eee 0x237c45687c103b6 0x24741cc846f0086 0x246a057c71b1086)) (q (w 0x229c48581811262 0x15e42d085f08337 0x246c34882970b7e 0x1cac20888071226) (w 0x210c48e88a71216 0x12ec25a889b0e36 0x2184150819b093a 0x2bc48f838b0afa))) (q (q (w 0x229c48587c306b6 0x273a057c71b1086 0x16844ba419b8d1a 0x76e34885bf0af2) (w 0x76c336872f123d 0x18a40cd891b0af2 0x11bc15084111226 0x12d444d849d0732)) (q (w 0x210c453890b0976 0x201a0cdc91d0e36 0x2a143c080e705da 0x22b43e08ac1123e) (w 0x11bc453890b11be 0x247438d88430732 0x226c0cd88611236 0x242c24e84bb096a)))) (q (q (q (w 0x11da073c0af114e 0x244c0d5859b04a6 0x1c6c421839908de 0x179c29f419b923a) (w 0xdb434d41db8bd6 0x142428381db0866 0x63c10d83890a56 0xc5c18c897b0a3e)) (q (w 0x66c3ef86290216 0x11bc48e87c3056a 0x2bc453890b0732 0x1f8c052882301ce) (w 0x141a0cdc71b1086 0xe24295850903b6 0xc5c18c818f0436 0x42c4bd82bb0a3e))) (q (q (w 0x24743e187df0c52 0x229c485839908de 0x246c38d8843015e 0x1f8c052882301ce) (w 0x2942098912814b 0xc62052c19b10c2 0x2be00782bb0712 0xc5c18a82bd0711)) (q (w 0x1a1c34480af0cf6 0x29421a40af8cc2 0x1c6c3e88842814b 0x12d4311894c81cf) (w 0x95422984d10a7e 0x16a43ef8629024e 0x1f9c48981c10af2 0x11bc48e88a71216))))) (q (q (q (q (w 0x201c38d88430732 0x210c02184350db2 0x2941ac891b0e36 0x1ac2052c3990e36) (w 0x17ec3c2410b8b36 0x181c1a782ab0382 0x17c20cdc7c31046 0x1a4431c88db0e16)) (q (w 0x185c249868483b7 0x226c2c084b709b6 0x19843e185a10b4e 0x86e453890b0d22) (w 0x35c18f81c5125d 0xe4c0ab861909a2 0x1d41c784e30202 0x89410d81db00fa))) (q (q (w 0x1f9c48985790336 0x5dc3e186610e82 0x246c453890b014a 0x1d3423a890081af) (w 0xf9c06386291192 0x210c23780d7123e 0x229c48583990e36 0x6ac1ba419b814a)) (q (w 0x208c0cd891303b7 0x31c22b87e1077a 0x35c48f83e7097a 0x229c48580a502ee) (w 0x210c48e839908de 0xbb443040a58e36 0x29443a891d022e 0x2943e88806814b)))) (q (q (q (w 0x672052c71b1086 0xbd440340d7815a 0x296052888f01ce 0x18bc17686ed0f21) (w 0x1eaa073c649014a 0x193a08bc7b708ea 0x1f3417686310bc6 0x11e022804707a2)) (q (w 0x66e02480451325 0x1e403980470f3d 0x1e6a023c79b00f6 0xbac3cd407385d2) (w 0x1eec26f886c80f3 0x1db4027875b08f2 0xcb40cd876900f2 0xc00580730f2e))) (q (q (w 0x1f243cd8049001a 0x1e6c0738117008e 0x1ce3238992808f 0x2c3b4847b0f55) (w 0x1f0a001c00d0006 0x11d42b387b700e6 0x193c02480450f56 0xe00180470c6e)) (q (w 0xc52005c6930d11 0x16842f7400d823e 0x25ac0d5810c808b 0x15cc05240478542) (w 0x1ce2a483d88093 0x29203cc5490bb1 0x170c052407b8a36 0x4362aa80a481cf)))))))) (q (q (q (q (q (q (q (w 0x29208bc55b0149 0x1564052419b8aae 0x86e2af80a4833b 0x2920f8c54903e1) (w 0x15d405242538c92 0xa5e2bb80a484ab 0x292155c6470149 0x79405243038c82)) (q (w 0xc5629180a483cb 0x29218fc5cb0149 0x172405243598b7a 0xdd62e280a486db) (w 0x2920f4c1e90149 0x78c05241e183c2 0x7ae0f580a483c7 0x2920f3c1e70149))) (q (q (w 0x298c0524389944e 0x4ae09580a48717 0x2921c9c5490d19 0x2a4405243c19552) (w 0xf2653a80a48787 0x2921e8caff0149 0x2c1c05243d99406 0xc6e18d80a487cf)) (q (w 0x292209c5af0149 0x18fc05244299566 0xfde1fb80a48867 0x29211bc2370149) (w 0x273405243bf877e 0x110636780a4886b 0x292229c6a70149 0x9ac052445f931a)))) (q (q (q (w 0x11be59b80a484d7 0x292249c6cb0149 0x288c052414f829e 0x148e47080a48a37) (w 0x292255c4ab0149 0x1b4c052452b8c42 0x155636480a48a93 0x132a052c1b70149)) (q (w 0x21320dbc5c70706 0x16403f41a5834a 0x24dc10a83130622 0x47c2ea840d0492) (w 0xffc205805f0202 0x67202cc003069e 0x150c262411f83c2 0x7b2189c73b0ac2))) (q (q (w 0xc49741ed84ba 0x1fe001807e898b 0xdf22abc0030ead 0xc292437d8006) (w 0x154600185508a4b 0xe5a142c0030509 0xc2b243978006 0x156e001857c8ab3)) (q (w 0x16ca1c8c0030721 0xc00d455f8006 0x1596001887e8037 0xa0a2b9c0030ba1) (w 0xc1dc42838006 0xfbe00183ee8773 0xed21ddc0030775 0xc2ea43b58006))))) (q (q (q (q (w 0x15de00186388aeb 0x29f21f8c00307e1 0xc0b4457d8006 0x30600180c082d3) (w 0x5b21dfc003077d 0xc07d416d8006 0x124e001849281f7 0x88a05fc003017d)) (q (w 0xc25542238006 0x139e00184e68957 0x16e22c0c0030b0d 0xc37145878006) (w 0x44600181108b5f 0x193a001c0031559 0xaf400a45b39266 0xaac31345b98576))) (q (q (w 0x89425345bb886e 0x85c003810e894f 0x10c2d9410f801e 0x16f61a18b1c8b67) (w 0x1f4a2e1c2bb0dad 0xcac16145c5867e 0x112403f432b8546 0x15b446244498ab2)) (q (w 0x172614b819c8ab3 0x22fa2e5c0e70d09 0x25022aac6f70aaa 0x40408845d1865a) (w 0x44614185750462 0x23c431487611259 0x236445287b901ae 0x1a1a06bc90f0682)))) (q (q (q (w 0x35a118c30301ce 0xb1405486c70352 0xd04150896b1212 0x35e24e890f103e) (w 0x24ec4b782f51005 0x243c40f83410e06 0x35c33741a98542 0x1ddc1a0839f0456)) (q (w 0xa84381893b0d8e 0x207c48781a91116 0x1c9a06bc9510e2a 0x2a14500848307f6) (w 0x194c534867515f6 0x14aa0d4c3410086 0x26f4115c04900f6 0x26443bd81a91222))) (q (q (w 0x75c37a8943121a 0x2294401872d141a 0x243c40f83410086 0x35c4df81d30542) (w 0x252c2ac853083af 0x166c0d5896d0df6 0x8ac2a489090a22 0x12a288c2a1121e)) (q (w 0x10c486851105ea 0x1464327404b83a6 0x11a298c0430a23 0x12a023c3410b36) (w 0x35c4df81d70a62 0x147c1dd404b903e 0x75e02182e281af 0xd940a486a10745)))))) (q (q (q (q (q (w 0x2964258888b06ce 0x8c41fc844b0d26 0x180432b89110a6a 0x19a410584110ca2) (w 0x236445287b915f6 0x1dec38c86fb1296 0xa844b680471286 0xd041ad859b0356)) (q (w 0x12c4868909121e 0xbd4445420b903e 0x200c02583690a93 0x161c263455983ae) (w 0x26b422d8205080a 0x24b44bd80bb01b6 0x18a43ec87710876 0xc0c095846f0ef2))) (q (q (w 0x156448880e70456 0x15e4025835b00f6 0x24340eb88030416 0x4ae2b3873a8097) (w 0xe5a025c5310095 0x15a439d416982d2 0x6ac2b1847683af 0x2312102c3410b36)) (q (w 0x1d54401420b8a52 0x1afa1cbc2ed118a 0x1a2c2e8803d0b3a 0x1acc38c877b03f6) (w 0x1bec4a1835f06c2 0xd0415183290e56 0x217201ec2770342 0x101a025c04b072e)))) (q (q (q (w 0x144c3af41fb8ae2 0x20fa194c3410ac6 0xd86025835f85d2 0x2174401863705c5) (w 0x97437042e386c2 0x1ec1e1853f06c3 0xbcc17143978456 0x2ba025c04b107e)) (q (w 0x23e349808f02d2 0x91a057c6330a21 0x281a0b4c2190b4a 0x1b0432742479306) (w 0x217422282c885c7 0xb9c42e42c990e6 0xf0e0218637107e 0x19ac49d844d0dc9))) (q (q (w 0x6404687810e06 0x1464046c6591022 0xbcc176883f10ba 0x236445287b90c9e) (w 0xf0c487887310ae 0x111623a88fc8787 0x1102105c20b1211 0x1de402586290a32)) (q (w 0x1de2105c20b0e76 0x82c41f81bd1586 0x6f648683c30096 0x24604885250261) (w 0x25443ac89910001 0x271430184030eea 0xa8c19686590086 0x6f60de85488003))))) (q (q (q (q (w 0x1122105c10308a1 0xa0403f43c38cbe 0x23439d42818516 0x8bc141408d866e) (w 0xd1c141823e845f 0xf240fd89108507 0x2bc46281bd1006 0x3cc17e4449921a)) (q (w 0x2444026837301a6 0x1ec22483d70aaa 0x10d42c0843b078e 0xcb432c81b90092) (w 0x1bd43ac89510546 0x16a41ec81990f9e 0x10a441f87790c52 0x243c02580af121a))) (q (q (w 0x10d4053858081e7 0x16a41ec81b90092 0x1de4314890d015e 0x1112053c5550096) (w 0x2bc462807b0b76 0x1162222c7790c52 0xf5c28d88a3091a 0xf640dc85810876)) (q (w 0x2bc02484350c26 0x18a4025890d0b52 0x3cc42e80a70ef2 0x1ec222830910e6) (w 0x10d42c0843b078e 0x16a41ec81b90092 0x12c314890d015e 0xdcc29140a78ef2)))) (q (q (q (w 0x1bd432c885d01e7 0x72c2e188730f9e 0x243c214883f0332 0x6e421a85810572) (w 0x16a41ec804900f6 0x2bc3bc86190c52 0x222a222c90d0096 0x8ac1cb81d30592)) (q (w 0x1bd44a884451222 0x170c15c88730f9e 0x10c0e58199037a 0x16044878429107e) (w 0xf640dc8049086a 0x18a448680af0b52 0x2ec053804b0ef2 0xf6421a81b90b02))) (q (q (w 0x12c2d480490c52 0x12e057890d0ef2 0x273c021835f10b9 0x6f402589dd0c9e) (w 0x1c07d80be8097 0x105420c854e814f 0x10c16388bc815f 0xe244bd871281f7)) (q (w 0x15b446e862904ea 0x19a4327849d0b26 0xcdc3c38777150a 0x220c473834d0ca6) (w 0x1d543fd80fb0086 0x235446882f5086e 0x1d543fd847508f6 0x78c1e8807e837b))))))) (q (q (q (q (q (q (w 0xf5c1c5819d0c36 0x39c348893f077e 0x238c14b81bd11d6 0x12c3aa87fb01f6) (w 0x2438940fb88fa 0x15ca0dec0130022 0x12a03ac07d00ea 0x1a54025407d82fa)) (q (w 0xb2634b804a82fb 0x12a0bdc17b0095 0x12f4025417782ee 0xe2e348804a86bf) (w 0x12a1cbc4bf0095 0x109c02543bf8976 0x106627e804a882b 0x12a213c4df0095))) (q (q (w 0x1374025444589b6 0x1136271804a8893 0x12a228c4e10095 0x10b402544bb89f6) (w 0x12f6281804a885b 0x12a25fc5010095 0x12d402541838306 0x12de25b804a896b)) (q (w 0x12a26cc4d90095 0x5bc025417182e2 0x5ae0b5804a82df 0x12a0c2c1850095) (w 0x143c02541818302 0x1376282804a89b7 0x12a26fc5090095 0x141c02544e18a16)))) (q (q (q (w 0x12e286804a89c7 0x13b2275c4f109d5 0x13c421744ed89e2 0x106e278841a885f) (w 0x130a27dc4f10d3d 0x13c426344c389e2 0x13f6278869c898f 0x2a2a278c4f10d31)) (q (w 0x1a4c0db45018af2 0x140e19985d2836f 0x19da282c63d0c99 0xdfc04745078c7a) (w 0xfae1f5860e811f 0x95a0a1c65b0285 0xd040ed42578cb6 0xe1cc800283b7))) (q (q (w 0x1a8a085c1a10215 0x18f4409450986e6 0x15441ba85f68a17 0x52c0c2850d80fe) (w 0x2aba0a5c4dd09b6 0x1372287c643084e 0x137204bc4df012e 0x23aa26ec415077e)) (q (w 0x12d40de8aaf080e 0x278a288c8e309ba 0xdac1558511086e 0x1bc036806908ea) (w 0x13741f183e107be 0x3ec41b862d0ada 0x144645e88dd11c6 0x1cc1b584371619))))) (q (q (q (q (w 0xd3447588bd08ea 0x158c05787530f12 0x1bc03680690c66 0x144c1f183e107be) (w 0x22f2034c8dd0a22 0xbcc3fd406d8ae2 0x2b92036c40700da 0x2352037c439096a)) (q (w 0x2abc32180af88ea 0x1b4475806f037a 0x238c034862909ba 0x22f407d8837117a) (w 0x3ec179883680d3 0x23ac21380ae80df 0x1bc3fd8571080e 0x22f2034c8bd00d2))) (q (q (w 0x1b6036883701f6 0x1b4475838b11c5 0x11f445e406980d2 0x1134265406980d2) (w 0xf94468406d870a 0x1264313406980d2 0x1244207406f892e 0x3ee00988aa815f)) (q (w 0x73a0dec1e508bd 0x136a002c005001e 0x1a4223400f882a 0xdae0348728869b) (w 0x1aea038c06900e1 0x1a435643df80d2 0xf8e0348a5887c3 0x12c21f2c0690e19)))) (q (q (q (w 0x1a41f4440f80d2 0x3f603480fc87d3 0x2bc21cdc0690735 0x1a40ea444780d2) (w 0x1246034879283ab 0x52224bc0691271 0x1a42cb414980d2 0x6ce03481b28933)) (q (w 0x204200cc0690031 0x1a401e44b180d2 0xb8e03482e2807b 0xd32034c0690119) (w 0x15c4460408d8d4a 0xefc25a8a64869b 0x109c1c58aae8a23 0x144e3178a3b14fe))) (q (q (w 0xdae1e2872106d5 0x1466321865d1065 0x112291c3030b95 0x12d4119404586b2) (w 0x19b44724525877e 0x5c428645318c52 0x28ea286c2c9030a 0x1254276454985d2)) (q (w 0x136c0228524892b 0x79c1f340458092 0x11443ad88a300fe 0x137c4bd8ae309b2) (w 0x9d431480490556 0x116022842d086e 0x193c02185491091 0x63c2c0421f843e)))))) (q (q (q (q (q (w 0x198c2c883f7000a 0xd643368a150b42 0x414048418f80f6 0xd3420340918cca) (w 0xfec2bf83e88a93 0x155606e807e8a9f 0x6f22acc0c511e5 0x12a420141bd84a6)) (q (w 0x1f9429a45978686 0x1bec4a1894b0ef6 0x169c3c645358d56 0x15dc2fb45c38b42) (w 0x206c39587fe8b97 0x1e322e9c2850aee 0x1a1455782930cbe 0xe4626586450722))) (q (q (w 0x17562d585a30f19 0xea22ebc47511dd 0x106a2ecc34900fa 0x10b402545e380ee) (w 0x17ae0d58a4a8bcf 0x1fa300c0c5139d 0x1ffa301c171030a 0x23ec203834d05e6)) (q (w 0x183e14285f48c0f 0x1ffa310c63114d1 0x255c14b462f8a92 0x159c46046398ac2) (w 0x273c17488588c7f 0x191631f89568c83 0x160c27b8115081d 0xbf41d083fb090a)))) (q (q (q (w 0x1b1438a866b05f6 0x12c438189510f02 0xc9c1ae864f0032 0x45631b82a90cb2) (w 0xfa2198c33115e5 0x273c2c183fb0ac6 0x1ddc17d83310cd6 0x196438a87170eb2)) (q (w 0xf52198c35d0552 0xbf436e84870e7a 0xf56154865b0a12 0x2162197c32f1281) (w 0x156432043e98c02 0x17bc1fe813e890f 0x1ec024862b086a 0x148a27bc0e7090e))) (q (q (w 0x23b42e14509888a 0xf2407384f707ae 0xc5a243c607090e 0xff42f744f786fa) (w 0x255c24343fd8a7a 0x1fa243c4870c7e 0x121c47b417b82f6 0x20ec31f873a890f)) (q (w 0x11343074559890e 0x93411484968b07 0x27ec09c85d10112 0x1c443bb839f061e) (w 0xa8c3c587870e3a 0x8a61b186590646 0x19d42db81bd00d5 0x1ffc03488590452))))) (q (q (q (q (w 0x1ec444e854906c6 0x1964243883b0086 0xbb43ff41bd91f2 0x206c2ea85f48453) (w 0xd6c216872b0ba6 0x20ec1e882310956 0xe42187c0e7090e 0x249a191c5d50b06)) (q (w 0x227401e81d30456 0xf60f980430f62 0x19741cfc4150f19 0xe44222830f0646) (w 0x2164114803d1036 0x6f447d80e700d2 0xa8c3d8889d11f2 0x23dc27f84871076))) (q (q (w 0x21ba01ec86f0ab2 0xc9c3ed881b0a5e 0x2d20dec33d0676 0x8c16540ad815a) (w 0x7941f34023804a 0x15b44674025852e 0x294a05ac0430c9e 0x1ec0cd42298086)) (q (w 0xc8e0d58476861f 0x9042a2828f00c9 0x1694314851d02d2 0x114a032c219068e) (w 0x10541e741698b52 0xc8e2cd83228723 0xf4612a80491011 0x14fa255c57f09a9)))) (q (q (q (w 0xb409944d580f6 0x1b84268402d8262 0x134603d819d021a 0x232a297c4751069) (w 0xaac187454988ea 0x74c2b085b70a96 0x1ddc05681b2861f 0x6ce21d83b8815b)) (q (w 0x15660c0816f00fd 0x1f144e7856700d1 0x152448145839162 0x1f642dc85bb0a93) (w 0x198c39d85610ace 0x23dc314858310ee 0x218a2e1c51d09d2 0x12d42a385c305da))) (q (q (w 0x232c27488f7077e 0x16e42dd45c38b66 0x21dc4818567095a 0x218c2c184750e76) (w 0x25ec00a851f05da 0x18a446585c30dbe 0x268427488f70b66 0x11cc48140158086)) (q (w 0x248444f80148b07 0x16ce23a88d2802b 0x16e647c80c90ee5 0x24822e1c48909d5) (w 0x15e442045d38592 0x11d441e45d5908a 0x181e23a87668c03 0x212231fc38b0029))))))))) (q (q (q (q (q (q (q (q (w 0x2032320c83b009e 0xd7c26f4647843e 0xe2c118464982ee 0x1936174880e8463) (w 0x19343aa82ed0fd5 0xab40bc464d902e 0x1374476881882f3 0x109c1c58aaf01ce)) (q (w 0x260403988250c86 0x207423e84270c86 0xab623d881b08ea 0x16842f9856706b1) (w 0x1fac41288210aee 0x101c2b085710ada 0x106425f856501ba 0x11d440e843708fa))) (q (q (w 0x11bc2ed83888ca3 0x1ec3ec897b0e8a 0x209441082ab0c52 0x15c42b685670fd6) (w 0x196e23a881d0ac2 0x193632682ad1435 0x1944414465b8cb6 0xefc25a8819055a)) (q (w 0x17c2328c47d0cb6 0x14c42d0865b8406 0xaac03d835907ce 0x159c3f588251042) (w 0x101c2b085710ada 0x12d440c82ad1052 0x11d440e847d077e 0x177c4b442ad8ca2)))) (q (q (q (w 0x11bc0f083890ca3 0x1d844bd8745036a 0x2084155862904ea 0x15b42b387eb104a) (w 0x207421b85610ae2 0xab632682ad08ea 0x5fe0bf82990135 0x189a14cc61115a9)) (q (w 0x1252326c51f0576 0xfec07e415182a2 0x5040518331090a 0x6417e86690cd6) (w 0x1ddc3ac8659064e 0x1c544a882d90e2e 0x6631b835d0552 0x143a051c36512a5))) (q (q (w 0xaac21840fd8716 0xab440d42d9886e 0x106a156c81708f6 0x156426d433192e2) (w 0x5ee0b5817a890b 0xf7a21fc43f0a31 0xcba0aec15d02c6 0xd1c43c41638b36)) (q (w 0x884131819a865f 0x11cc44442218cf6 0x12a40b0899484c7 0x74614281d0892b) (w 0xab2287c4a915b9 0xa441564519868e 0x19841bf86868cc7 0x19fe1cb88388cef))))) (q (q (q (q (w 0x1a3a093c1270559 0x27ea345c6610ab6 0x20d2346c2a906e6 0x18a4348c8410ada) (w 0x1a5e518883a8d2b 0x1a5631b864f0d2a 0x176c1ba85590095 0x1dac1c4846f0bba)) (q (w 0x20ec3f6843704ea 0x15b423d85711082 0x117441a847d0ace 0x1a663278561107a) (w 0x1a7615585671069 0x193c34e86991089 0x11e42134699907a 0x1daa320c83b0c82))) (q (q (w 0x14c40c981b50176 0x1ec13a83690c42 0x136442087ed1092 0x159c2b68571084e) (w 0x190421b883508fa 0x158434c84cd108a 0x20bc19d86370c9e 0x522320c83d0d2a)) (q (w 0xcec1d083a306ce 0x126416e83e28293 0x2bec24883e115e6 0xb7657582790676) (w 0x23a21f0c52f0c81 0x7041564417882e 0x12464ed88c08383 0x15c4463822b1195)))) (q (q (q (w 0x126637c82ac8457 0x7d4575852f906a 0xc3c33a878b0e3a 0x194c1b481f90ac2) (w 0x1f3a0fcc1d900f6 0x441db4641930a 0xab234ac0130012 0xf5c0ce46998372)) (q (w 0x1a761f383590556 0x17e427084490aa1 0x165a286c2c90a1a 0x1ebc1db45978542) (w 0x1f5c34fc8c1000e 0xb0c15683430006 0xc34f46a19496 0x13cc1fd8a1e8d3f))) (q (q (w 0x2bec2018a010906 0xb22351c6530682 0x1a7c1d487d70b2e 0x1dec35182ad0522) (w 0x1ec31b86a11286 0x177c1d4469f912e 0x1a8a2efc69f0bb6 0xb0c15689430ef6)) (q (w 0x18dc2ef8321068e 0xbc441a4347912e 0x133422e83470bbf 0x21ac1ad837905a6) (w 0x264407986750ce6 0x233c329863703ee 0x45c187856f0456 0xaac0cd837502da)))))) (q (q (q (q (q (w 0x74c465856100f6 0x2302079c57103b2 0xc3eb86a10416 0x2a419083430b52) (w 0x2704161886b055a 0x20d415087cf1496 0x5b407986f505e2 0x45c0cd888106ea)) (q (w 0x1ec0fb85610556 0x7642b881d31196 0x230a079c5711186 0x18dc46580f303f2) (w 0x15c42b7822b119e 0x22dc46681d303b2 0x12dc20b40f38ae2 0x7d4438852e82db))) (q (q (w 0xda433a878b0e3a 0x22020fcc6530c6e 0x16dc0fc822b85e2 0x137a169c8cf00f6) (w 0xa841a08403093a 0x18dc525898f061f 0x42424d43478ca6 0x1fc39f84b50892)) (q (w 0x1ebc21681b91146 0x15742fc84d5086a 0xd1c15682910b52 0xb2430182d3106a) (w 0x185c30981f91102 0x16dc1ba83590c12 0x233c0ce811708e6 0x11842b881f707ae)))) (q (q (q (w 0x15842958a9f01e6 0x1e9c0ec807b03a6 0x15e44eb40f3916e 0x6e6176882a8213) (w 0xab20fbc6330cf1 0x109c29142918b52 0xa4c15642d38716 0xd1e2d383fc8527)) (q (w 0x1d64382877505c5 0x125a1bcc6370e1e 0xde417d8139049a 0x641d082ff0112) (w 0xaa41ae83270cb2 0x6cc15c86268033 0x1d644c8850a8273 0x74c0ce424d92a2))) (q (q (w 0x536158814c85ff 0x9fa193c3bf11d1 0x121c41d427f80e2 0x29e1af80a687fb) (w 0x221c20bc02b09bd 0x211224dc64902ee 0x15d4537450b8592 0x29e05382ac8a47)) (q (w 0x1fca295c2c911ed 0x116a2aec84d05da 0x8fc15645a7876a 0x16a64e9885e847f) (w 0x2b8c4bd80350769 0x8541564035886e 0x184e00a8844842b 0x5444846279122))))) (q (q (q (q (w 0xbcc17a86268c93 0x33c03087d48ce7 0x14a629488ca8cf3 0x2022204c6730811) (w 0xab234fc673053a 0xd3c156435386a6 0xd461a882ac869f 0xab2147c28f0559)) (q (w 0xa2c156428d851a 0x72e0e582ac8517 0xab20e3c1c70559 0x16ac15641bf837e) (w 0x168e2d182ac8b57 0xab21abc22506ad 0x90415642498492 0x18e03182ac8483))) (q (q (w 0xab2122c2450559 0x89426242438486 0xa6e112829a898b 0xab20e7c225039d) (w 0x17c1564217842e 0x16962d282ac80bf 0x16c211dc23b0559 0x86415645b1844a)) (q (w 0x16e02d82ac8433 0xab2350ca670559 0x89433d4285850a 0x6e00d82ac8cf7) (w 0x27822bac5750559 0xfc415646a3844a 0x1a9659682ac87e3 0xab20e4c1c90559)))) (q (q (q (w 0x10341564007800e 0x110622082ac881b 0x1082116c22d0559 0x9ec1564421844a) (w 0x1486112852084f7 0xab22b5c56b0559 0x88c15642d585aa 0x140628082ac8447)) (q (w 0xab228bc5170559 0xddc15646a793aa 0x38607082ac86ef 0xab22d7c5af0559) (w 0x104c156405980b2 0x1ab63f482ac8827 0xab2229c4530559 0xc15644298852))) (q (q (w 0xfde1fb82ac8007 0x12219c4330559 0x89407d4005844a 0x82e10582ac81f7) (w 0xab2117c22f0559 0xa0c15642818502 0x43e08782ac8507 0xab2047c225011d)) (q (w 0x1ebc15641118222 0x19603282ac8d63 0xab2307c60f0559 0xd2c156416982d2) (w 0xcbe19782ac8697 0xab2110c2250441 0x42415641d183a2 0x89629182ac8213))))))) (q (q (q (q (q (q (w 0x97e132825f047d 0xddc16781c70365 0xab62bc866c838f 0x213442585190349) (w 0xdde3398808859f 0x148e3cc82ed0f1d 0x155a2afc55f0be9 0x49c29e83af0066)) (q (w 0x1b0c0d240338522 0x49e1cc82a10942 0xe6a17fc5b705fd 0xd94150849706aa) (w 0x15442ec435586ce 0xebe20a86b886cb 0x117e1ba81e308bd 0x1092250c2f30c8d))) (q (q (w 0xd143a44147828e 0x17ca2abc1a30b36 0x13c41d445e38bc6 0x1aee20a860e8d73) (w 0xd2a1e1c3c30991 0xf621a5c62d0196 0x120c2a744c98522 0x280432986750c42)) (q (w 0x12cc19d8afa8a9f 0xf141b587210e6a 0xac42d6436b87f2 0x13dc1478240878b) (w 0x2a8410b82bb0612 0x101a120c5190c52 0xa3e3e785d10a5a 0xe6417a89a30fd9)))) (q (q (q (w 0x2c0c0d3832a8967 0x1f603e82868657 0x219a0a6c62b0299 0x87e10f880d05da) (w 0x196a27bc35f050d 0xf9c2d082ad06b2 0x18a402282ab0a4a 0x11d448c88fb120e)) (q (w 0x15842b6856708f6 0x128442480430c9e 0x26e411940458e4a 0x23ec31482ad0a4a) (w 0x8ce2bc847b075e 0x77a022c045119d 0x3b411941df836a 0x3b60b78577119e))) (q (q (w 0x25ec1ba84bd0bed 0x7144e7875b0ace 0x18a42bc81df01da 0x15dc467847b11f6) (w 0x2d448c855902de 0x12844248045043e 0x14ec2f840ed8e4a 0x6cc2b3845b06ea)) (q (w 0x3ac11981b5139e 0x23ec31480ed00a6 0x24642bc88cf08f6 0x5bc2ac8577016a) (w 0x2124392821f008a 0x1160f983770942 0x2d625080b51091 0xd642c8845d0989))))) (q (q (q (q (w 0x106418485310b42 0x116c22f84b50a4a 0x1f6421b82ab0ec2 0x1ec220890710f6) (w 0x233c2b3847500d2 0x15e445c87cb0c52 0x87c32780b51232 0x249425088490086)) (q (w 0x7cc1bb82c9112a 0x25a2034c725008a 0x6d40f083890bd2 0x2ec06485670eb6) (w 0x15e43148069119e 0x10c32780b51232 0x7cc1bb84a11092 0x27d447d4045808a))) (q (q (w 0xa1a022c647008a 0xdc12f406986a2 0x17c356845702f6 0x29c05f81b3019e) (w 0xde1af8007069e 0x1274254897708ad 0x1fe44b28852814f 0x3ae02983b6816b)) (q (w 0xde43480370839 0x1712076c177050d 0x11e416440b38166 0x17ac2ae416f8a52) (w 0x10844e487811306 0x7c36a816f1126 0x5be29380450886 0xb720bdc5090089)))) (q (q (q (w 0x1c5413983a102b6 0xcf438189510eee 0x87e25a87fc83bf 0xdda119c56d0ff1) (w 0x15b41c988050792 0x10541e1425f8ff2 0x12c26f81b7085a 0x6de0be8643084e)) (q (w 0x4212fc3d704bd 0xacc22e843f09ca 0xd7a16ec6430c56 0x344316845901ea) (w 0x1bac3ff8437050e 0x19ac27a895c81a3 0xd4622c849d06be 0x34440084750ff1))) (q (q (w 0x6417487ee81a3 0x44c1ab878f0fea 0x202c17c839901a2 0xf0e23a880086af) (w 0x13341b4819314d1 0x36c16e8565008a 0x116c20284751002 0x18b4190897b0876)) (q (w 0x1fbc31b87f91016 0x1bac3ff80cb05d2 0x2b9c25a853081b7 0x15841c9880100f6) (w 0x25f41bb864f08ea 0xb7631b87f90c5a 0x116c13a83c50769 0x32c31684370c86)))))) (q (q (q (q (q (w 0xf1412f89ce878b 0x36c16e80450cc2 0x34437587ff059a 0x1fbc1ab87f11016) (w 0x2c4440240d185d2 0x1fbc31b87f901a2 0x273c3f740d185d2 0x34417887f281b7)) (q (w 0x97e2e6868a81a3 0x218a006c1290019 0x170418f82b50d3e 0x2bb448241298b0e) (w 0x98c29085a908e6 0xfcc2c185a30efa 0x186403989810b26 0x5d40ac82af056a))) (q (q (w 0x187c31181290b22 0x19c42768587043a 0x98e1f9816702ee 0x1df40eec01f03b9) (w 0x5dc0ba826306f6 0x188c094859107e6 0x98e2c3821d0c3e 0xb361f082050af5)) (q (w 0x16a416689d3122d 0xfcc27d85a30efa 0xb760df86a6859b 0x5d415782b50599) (w 0x1bcc30f86230b22 0x4a434584eb0ec2 0x5dc0b383f30c32 0x1142ad800d0186)))) (q (q (q (w 0x161c10e817304c6 0xabc30942638c22 0x1bca1abc681059b 0xd5c0bb43c58ab6) (w 0x17c16e440582ea 0xa5c0cd42dd869e 0x78e30c862303c6 0x139c20ac4070089)) (q (w 0x188c0cd85610bca 0x105220ec61f0c32 0x10562b085e50a82 0x106e1f6841b0bed) (w 0x215221dc0431535 0x10fe21d864f08f2 0x13f434584eb0ec2 0xfcc30c86110836))) (q (q (w 0x3420a82af056a 0x78c20e826904ba 0x164413184050efa 0x188c1f9821d0252) (w 0x5d4061861f0c32 0x5cc2c3817702ce 0x114299801e801b 0x3406186250c22)) (q (w 0xd3c10a81d08253 0x184405f843e843b 0xabc0bb82bb0c4a 0x130421f4263856a) (w 0x1a2c13184890012 0xabc15a86190b8e 0x5dc0b9800d0b0e 0xf8442341298252))))) (q (q (q (q (w 0x98412242639056 0x5dc0948356848b 0x13ec343412982ea 0x1ffc1b4872a84d3) (w 0x26cc4b7435790b2 0x105623c87fe880b 0x10162908263080a 0x106e1a7805f0ad5)) (q (w 0x24c26084b90011 0x4a4166841b080a 0x30c15782b5053e 0x5dc0b3817502b2) (w 0x5d40bb8681001a 0xe603080388127 0x1cc31d843d0bfd 0x161c30c845f0af2))) (q (q (w 0x14c0e280390012 0x24c15782630186 0x5dc15a8175001a 0x78a094c0930ce6) (w 0x814131416786ea 0x21920f1c2b5055e 0x78e15a81e3138e 0x78c23c853311e5)) (q (w 0x1844094837702ce 0x5dc0ba80c30c4a 0x24c0f9800d0b0e 0x362c3809305ba) (w 0x24e14081bf047d 0x24c15782b505ed 0x4b418882830bf6 0x17c061834f001a)))) (q (q (q (w 0x97c20c83c48253 0x48c261416780ee 0x184412f81670b86 0xfb403b848f0c32) (w 0x59e35c82f68247 0x1dd44a882db059d 0x23e20bbc6530cce 0x5de0bb81e38472)) (q (w 0x816021863d1055 0x7c07880d302ed 0x9bc0e9816706be 0xbe42c9823b0b12) (w 0xc2c24e829f0226 0x123c188809303a2 0x11410280290396 0xaf409485810246))) (q (q (w 0x3409b812d0576 0xd3c061805f0bf6 0x1642091c2b5055e 0x48c30f8623048a) (w 0xd3c02f812d0622 0x112091c00d0186 0x164130826903ba 0x241cb8679081a)) (q (w 0xc2c30f86190246 0xabc2fd809303a2 0x4dc096848f0622 0xd3c02f80c3001a) (w 0xbda091c1290396 0x59e02f80930732 0x123c26180590d01 0x89425f809a80b3)))))))) (q (q (q (q (q (q (q (w 0x1ecc4494177845e 0x1640bb81dd905e 0xc2c0b3802900be 0x1fc0948137055e) (w 0x4b418882b50246 0x17c06185fb001a 0x8bc04d4059869e 0xd7c33c842f05ee)) (q (w 0xabc04981d1056a 0x4dc096848f0622 0x1fc0948029001a 0x30c02f85fb0246) (w 0x2cca014c059069e 0x156c18080598616 0x4dc183812e8247 0x2fe1af80be8253))) (q (q (w 0x220405f847b110d 0xaec34086250c22 0x5de20888c682cf 0xa7c14c8275093a) (w 0x11f446082258c4a 0x4b4018845a845f 0x2484047815182a2 0x189430c861111f2)) (q (w 0x30c00683490052 0xa40618167045e 0x23e23c82af104e 0x19dc130867d00fd) (w 0x11340be80e50bb2 0xad430c8123084e 0x59c00680c3057a 0x9c07840e5811e)))) (q (q (q (w 0x9e06181530bf6 0x98412e89ab0335 0x1cc1be807f0bb2 0x1864311846b0cfa) (w 0xabc02282050c4a 0x15c0bf40f1856a 0x15441d480e906fa 0x1641be40e98692)) (q (w 0xac47b40598692 0x3a40bfc8451242 0x106401384ef01e2 0x2fc1a484b70976) (w 0x184431282bb011e 0x340b380e5055e 0xddc1898844804f 0x3a6164836481cb))) (q (q (w 0x404017803101ca 0x1640138131026e 0x188c0b38349011e 0x3406182af0c22) (w 0x24018854c804f 0x14c01c82ad0a86 0x13c1ab81c50af2 0x2fa047c0c3003e)) (q (w 0x23da072c0c302a2 0x1084072804f011e 0x1882047c0450732 0x39631286110326) (w 0x1cec2b68275122d 0x2cc41b480e5119a 0x30c3128611017e 0x4ba072c3990842))))) (q (q (q (q (w 0x150c00480310912 0x15e40298039055a 0x7c0278357038a 0x23c183801501ca) (w 0x184414f8623008a 0x3406182bb0c4a 0xa41318421099a 0xad415780270732)) (q (w 0x150c2bc82f68073 0x14f2047c02f0062 0x3963088623046a 0x3941e585cf0aa5) (w 0x4bc24480e58efa 0x187c3118307060a 0x122418880e481e3 0x188c0788137025a))) (q (q (w 0x109c42d40e58c3e 0x3c642c847908e2 0x1844311808f01c9 0xe4078800d0186) (w 0xad415780270732 0x9c1cc8263002a 0x39615a8029055e 0x1dec118849f06d5)) (q (w 0x15b429a894306ee 0x11c2cd84110ade 0x23cc19181ab12da 0x187c14f88f9113a) (w 0x3e2097c3990842 0x3940978479084e 0x48c00b811301e2 0x98c061800d0072)))) (q (q (q (w 0xabc01383990052 0x2b6c2d84017856a 0xc4047854509f6 0x9d2047c061005e) (w 0x89446640e58c4a 0x11f40bb88cc81e3 0x4a424e80e5025f 0xe640148263053e)) (q (w 0x3415a82af004e 0xaec00b80bf0186 0x4ba072c6110c4a 0xc404787a3093a) (w 0x48c00b80bf01ca 0x9c1cc82630072 0x1864308829f0c46 0xabc15a86250c3e))) (q (q (w 0xa400680c30576 0x30c23e80f0802f 0xabc1cc802904c6 0x52013c94f056a) (w 0x7c022868b0b7e 0xabc1cc82630c32 0x1840048057056a 0xe631285b50252)) (q (w 0xe42a285a10029 0x18401780310012 0x30c31185b50252 0x9c05f8017001a) (w 0x98c30886250576 0xad415783990052 0xd5c0e282ac8073 0xe64210804f002a)))))) (q (q (q (q (q (w 0x48c31f8688802b 0xa7c00a808f808a 0x34061861f0c32 0x189415d80bf002e) (w 0xabc01482630c22 0xe5c0048399056a 0x560138039096e 0x98c00a801f011d)) (q (w 0x18441cc8027017e 0xad4312861f0c32 0x3406182bb055e 0x289200ac0170052) (w 0xd240be85730986 0x16fc44883f307da 0x1a24347867b0b9a 0xaec30f86190246))) (q (q (w 0xac2f084e2804f 0x224c44384fd0d36 0xa7420a4039905e 0x17417a835901d2) (w 0x9c01c80750692 0x3400b80150186 0xa433d82b5055e 0xbd4402405d8576)) (q (w 0xc418f8545053a 0x28940948573005e 0x3406186110c46 0x162415d80290cf6) (w 0x1142c7817f0692 0x5406180270072 0xabc0068029002e 0x174490805d053e)))) (q (q (q (w 0xe41a48113034a 0x5c00a80c3004e 0xad4157800d0052 0xc7c14e84b280bb) (w 0x12fc1d3809a811f 0x14402b8a250986 0xd241f983ed0186 0x174047882a80a3)) (q (w 0xe402880590ae6 0x5401382af056a 0x19ec061800d002e 0x289201cc2bb0052) (w 0x1544130829b02fe 0x16403a83a905ea 0x30c00680150692 0xaec014867b055e))) (q (q (w 0x11e424d40518072 0x15e4178893110e 0x54157803900a2 0xac5184039802e) (w 0x5400b82af09be 0x6841874051801a 0x14441d88590ffe 0x9c022805705ea)) (q (w 0x5c00a80c3001a 0x14615a82af0052 0x233406983db122d 0x17b40ab83e7027e) (w 0x1fc14d83110b1a 0x186430886230ae6 0xaec0f683ed0052 0xabc42382b510ca))))) (q (q (q (q (w 0x12c04c82f51016 0x30c02c83a9002e 0x5fa02ec00d0692 0x14426f805d0512) (w 0x15c1a480590752 0xabc00b80150186 0xe942534051801a 0x40418885510b22)) (q (w 0x4a4098802f0062 0x1641d480510986 0x184431180570692 0x8141f983ed0c3e) (w 0x5c00a8027008a 0xabc061800d0052 0x23ca028c039056a 0x15e23c883b0b1e))) (q (q (w 0x211c47c816f122d 0xc442c885a100ae 0x13f427883490262 0x187c14f86230986) (w 0x9c02283f307da 0x340148017002a 0x14401c82af0186 0x542e9889280af)) (q (w 0x23ca02ec05700a2 0x5fa03ac58f0056 0x151403a882f0592 0xb4096802f0062) (w 0x188c2c883050622 0xabc30f8611053e 0x5c00a8027008a 0xe4061800d0052)))) (q (q (q (w 0xb602e805700a2 0xabc00a850b105d 0xdda017c05700a2 0xab444640398592) (w 0x66401c869b05ee 0x1e044c1896f0586 0xbc1a0858f1402 0xad41578611053e)) (q (w 0x11402e805700a2 0xa400b8015004e 0xb42c980c3001a 0x4a40308008804f) (w 0x1ffa016c6250b6a 0xd0401584030342 0x44c0b6402f893a 0xbc47c84790073))) (q (q (w 0xb400a8029053e 0x30c0068017004e 0x11e441d402f808a 0x14425b867e80a3) (w 0x9c01682af005e 0xbd4061800d002e 0xb400a82af03ba 0x30c0068017004e)) (q (w 0x774005817e805f 0x9c01682af002a 0x5c01780c3001a 0x772005c61f0c32) (w 0x9c016800b00b2 0x5c00680c3055e 0x3c441a400b802a 0xaec05f82af08fa))))))) (q (q (q (q (w 0x30c00586110c4a 0xf7422d400b8052 0x189430884790ed2 0xaf415d800b076a) (w 0xac088801a801b 0x11ec39f40158732 0x3431280bf0ed2 0xaf415d800b0c22)) (q (w 0x3649d80ac8017 0x1efa00bc03d110d 0x216200dc78d08f6 0x15b43df40278e02) (w 0x15b440240298422 0x2232016c8b70ff2 0xaac1eb402f803e 0x17c201ec46f023e))) (q (q (w 0x197c284405186ea 0x16626c84de80af 0x11e40c180031195 0x18623188c280bb) (w 0x24ca047c3410e59 0x16bc04981d10b4a 0x17ec35b80090432 0x82c39f841f00be)) (q (w 0x1c00a83dd1182 0xcb4143886b02ea 0x5641a83210686 0x19408d83f71265) (w 0x231c17a80b480cb 0x9d41e689b08133 0x2b62b080990c52 0x123c23987f71185)))) (q (w 0x8b422c87bf096a 0x158403280990c52 0xaf40d989490152 0xb0c0cc80ad0e7e) (w 0x32c2d10542 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2576175532481312576006844515188742),(1,72844901795638525223673900),(2,810740302977589293),(3,102815277228076),(4,128657491853445),(5,12550824093),(6,1032479774832113869522515369990),(7,9445818454209524400224),(8,128657491853459),(9,128657491853475),(10,58337312187280075732262956),(11,1153038065725816916),(12,309504959495711182305943158790),(13,128657491919052),(15,125358553686081),(17,1387146622408237061),(18,9076883580980194254950),(19,117661972742198),(20,1053967671761666153),(21,995364242830393397),(22,15302197353),(23,1026937276158959716),(25,73753367372096929588084780),(26,1098999269787607202),(27,73752334174211689033408556),(28,1053963819376672864),(29,89070240825351),(30,1071984266005733478),(33,974901),(34,2080894),(35,4612149944718035689517),(36,132506789388390),(37,1153043564357484640),(38,1396185707433091094),(39,954832945695694908),(40,77380144848956862405927014),(43,9445881516150118727776),(44,9445723878068264894560),(45,86321394720812),(46,7121006209139384688684),(47,86321126219820),(48,117654120103959),(49,112710479093804),(50,28136281810712585940288104257135369243576949448748),(51,9445818464106941358256),(52,106115556016156),(53,125358553686100),(54,9445881514499106922592),(55,9076897086833690034331),(56,1823983139865886726),(57,1630311),(58,4624936623207699470296688542236717),(60,1144045712696524903),(61,15369789542),(62,106113677393948),(63,11678236816),(66,16107094057),(70,163421989087109479419942584324),(71,11363757329598632009769),(72,66499000599488435621961876),(73,56825786176067840299278380),(74,38388006945207401595723824),(75,1153043565162668128),(81,93696104951670452951334959),(82,9003074083387744747622),(83,959374481158840413),(86,51179598468864706252677216980194263093),(87,9076897086833958805682),(88,15301681255),(89,11363649259700249534493),(90,93094003481829544296939573),(91,207993875130472236912331505668),(94,604171263131810597752248008732),(96,8117526774613701574788),(98,116555279802452),(102,122060220588179),(104,103915996905512),(106,8322359397),(107,125909316288644),(109,100066833268776),(112,77380144817418470874751020),(115,140203907735654),(117,896309245452107913),(118,10805313564),(119,100067035119783),(121,57728051781671),(122,11275083816),(124,1753173),(125,70730204146705235390537773),(126,1148550411902967904),(131,117110539018387),(132,9113777069680456179756),(133,309516445619311716127276900393),(134,9076870068534930620518),(135,75565907353110007013204012),(138,2535571102215730766344075073740806),(139,9076843043636752203878),(141,15301861479),(144,11437553318590417379366),(146,12214509622),(147,869294787197820956),(149,6912811061),(156,5071211541165059897263096381726852),(158,124524045456307010006327346),(161,945881095376874730880709836831),(163,12913288357382577635351),(164,517282369375181913734801562681486497546246),(165,633898146455026638637543243872),(166,1031427680908894356),(167,6267839036691043417734326883115061),(174,14462684238689358585862),(177,1711436584656003117),(178,285857938298936282707347226200775570227977466122092574),(180,77380144857962411922866220),(181,88521357631584),(184,106113677910112),(188,11437512780695071793171),(189,77380476912861037133086816),(190,141304358510688),(192,10805715040),(193,12953329760),(194,106113677795424),(199,4949504701422895359772427023614054),(201,948335822426856595646787330108),(202,75566940623001156505100451),(203,14020097521898660306997),(205,9076870068534930358374),(206,1071984267951915110),(210,846776789799190556),(212,63478344428853673239700496770534850605),(215,14228693133),(216,38388006945207401260097577),(217,117112149655684),(219,631422265749230542536049918048),(220,98967388340276),(222,69218825407645030770286653),(223,92919806599212),(224,125905424130092),(225,98960409075741),(227,604179122256532828507451064364),(228,1031427131152957484),(229,125905155432492),(231,6641584561993418833965),(232,4888600513163336113429556461928492),(234,163424709428498568361369796612),(235,6912647209),(237,4686036000205548462125),(239,51676273875043498235111130035552231430),(240,92919941062758),(241,1736828),(242,100616656707686),(243,96218475946086),(244,100616522457190),(245,100617059360870),(246,819752450236145826),(247,8523653161),(248,100067035111527),(250,130870831952070099880812585),(251,1612349146651205702),(252,328070753968893827861003805155597111189545),(253,8523423785),(256,89464348029142593159110664),(260,1067481769849749549),(261,527419283148896830507585789996),(262,12147294262),(263,1396185707433091110),(264,1053967671761666148),(266,102816082649132),(267,102815814148140),(268,129205167022124),(269,9076870065234516426854),(270,40047415401358169547111606724557111340),(271,70730314867715268433149992),(272,609136625364710828609026965549),(273,4462595634781988611275725697155116),(276,1396146124611698710),(277,12147294272),(281,92366023991336),(283,1044943977483362406),(284,1015893),(286,1908863),(287,6936768498718703976492),(288,584376917405054700216334442540),(289,8707655929794820931628),(291,1950094376739184676),(292,8707709976288884260908),(294,562167572986611031660386899395931000709126),(297,16577388646),(298,128108473950310),(299,945881095376874730880709836847),(300,15301861417),(301,63473212966842433501781209536843579458),(305,864791196093284397),(309,609136625364764877852272533606),(313,11806479192865353621549),(314,125908377288837),(317,8043699253276222578732),(318,11341987894),(319,19344621101943064459608070),(322,132503030710316),(323,1277980),(325,97318121644076),(326,132503030800428),(327,114859316629765055612149813),(328,132507057823788),(329,9445818464105128927276),(330,105560163524672),(331,132506788896870),(332,120960574709908),(334,6912663593),(338,207993875831552098353216012292),(339,15302434957),(341,16577650790),(342,9003096604688443056292),(347,118209782374532),(355,7919689801),(356,141303418986592),(361,9408965510004294336608),(362,8670816494189718749228),(364,8377167544905018515577380977172533),(368,11363442076524667445268),(369,63144820938417280139994100791842889734),(383,1044943972651024423),(385,17114783846),(388,1130529414847176891),(390,11806208973589176516653),(394,15235047526),(397,633902378027490720863659294822),(401,4612154448317998604333),(402,1053963823134769180),(403,8634071641874781667424),(404,4686036001307274682413),(405,11364032074464669016093),(407,869298640253304876),(408,633898146676459638311309901921),(419,633899053481513820926045339853),(421,959369537115201580),(422,116555279663145),(423,103916399468588),(424,332150985069918488399423640402719389761596),(425,103915996815404),(426,1393934065102628254362415282727498128373710854),(428,132507192090726),(432,819752450236145829),(438,140203773485158),(439,12885598272),(442,132507191599206),(443,1966120),(444,792376832662921319723829747718),(445,1966292),(451,4685765761137155350569),(452,9003074083387744739430),(453,141304358903904),(456,8892285521561193054304),(457,11275149415),(458,8449428533810962776118),(459,121509793472608),(461,517249968874817763061610332816706338160646),(463,72846414689909184872054868),(469,89070240825411),(470,1603406818917769252),(471,77380144830940816575168608),(474,108312768168068),(475,109412279795844),(476,116009349562500),(477,124805442584708),(479,121510330736736),(480,1071984266945257574),(481,117659019059240),(484,1148550411500175462),(487,116561924366468),(488,128108473401384),(490,234991013240874057862871503236141138340979123733987358),(491,1753287),(492,9003096605238198829158),(495,1765436344710070278),(496,7084360440960562659373),(497,1837526928123854914),(498,1769972933713297474),(500,116560447184980),(501,604187585586018543077418508493),(503,120407396073604),(504,1058471817587605548),(506,75566940623005555088785586),(507,1085496715362746412),(510,140751716122676),(513,38388006873147058308923428),(515,1040488),(516,1966185),(519,262472305979671137239836409884),(520,4612140932570844381229),(521,8892362071208106967084),(523,633892401400624418990288535605),(524,141302211256416),(528,105557210341421),(530,12913288357382577635358),(531,140202699579488),(532,1085493416425209900),(533,89070979162236),(534,132505178087520),(536,8377244297794979301006968348926005),(537,842266049990410284),(538,9003074085041038983270),(541,12215287927),(542,9076784490794282647605),(544,9003096601385881092140),(546,140202699612256),(547,435579043897361967101744708191226041860102),(548,122610244640864),(550,140202699120736),(552,122609976205408),(553,77380144857966260213563436),(555,120960574849172),(558,135254830145683),(559,9076883577681122500710),(563,122060220711071),(566,102266661511229),(567,9076870068531105128550),(571,37782916828106973583417380),(578,1153042464845971552),(579,140751716917332),(584,116554742865992),(585,604187585659791991528058142822),(586,37782916796561984982482973),(587,14811038588914364519153670),(588,8892375604550803300396),(593,11806479210458210877469),(594,16107618408),(597,1648378493828644910),(598,9261364529220120387771),(600,8782585447488825119798252865511430),(601,12952436776),(602,121510733455456),(603,121510732996704),(605,122610379268192),(607,141302076940384),(611,995415378107793505),(612,9003096601385545547820),(613,1153061708313116862),(616,4827797863493787298636242756108390),(618,9003074085041038721126),(619,100616521982053),(621,1153042464845856864),(622,9445818455309573267552),(623,1153043565162791008),(624,9445732885816805687392),(628,1966165),(630,1144036915529629793),(631,1144036915530088606),(635,121510329843740),(636,58493130969887786238063657035741003806),(638,141304291393633),(639,14227873876),(640,1085493417432391724),(641,11363649248705267540013),(642,1720444882952609847),(643,1720444884026351671),(646,4888645092304410363104644838506592),(647,106390084249006641032732701),(648,8634071639123921993782),(649,1085496715027341408),(650,13134568228071808999492),(651,9003069581441411350572),(652,106115557187628),(653,9076883580983482826854),(656,98960409075757),(657,3624206343),(661,1157541665419558996),(663,72846340952480173322043436),(664,72846340952480183121256612),(666,309517654545023244365528997924),(675,131957100593356),(676,1966294),(679,520014597561169296016584266218486792421420),(680,132504104607902),(682,118209178165392),(683,1032479775533247787902085439517),(684,11678261344),(686,105557411676200),(687,77380144857966262831538337),(690,122060220809366),(698,106114751643692),(699,132503030800542),(702,108314177724548),(704,108312969625746),(706,100064081780790),(711,4686036000204541804589),(715,38388006895662307666591773),(719,2028404381750012634529708617285636),(721,132507057872940),(723,73752334255312772049027204),(725,132507057627180),(729,1053962173935091785),(732,729665063049199700),(733,75566866754954021261688934),(734,14020097521897922011165),(740,8892402609102311964774),(741,77380144857964063808102558),(746,1049437680566042676),(747,117661971939401),(751,12952600628),(753,596759038729728513003729838177),(755,9445818455306016006240),(766,4612235513111291207721),(768,117659824365620),(769,106114550341728),(770,14362771575),(771,963859390498111561),(775,77380144857966262831267884),(778,4612122903329330618397),(784,1720444885033271358),(787,16107700404),(791,116559507873876),(796,16175145129),(800,563000534916046884),(802,14227923028),(804,16107700277),(806,75566940623002805772705955),(808,596759340998076885566317953173),(810,1711436585059000380),(817,132504104607788),(822,9003096604688644874404),(825,1966249),(832,12885696576),(838,11585127268431583174698),(840,125356406022196),(842,128657491853511),(843,14228553780),(844,125905155678252),(846,1085496718383169638),(848,8117414155483744444460),(849,8412679115213833052197),(850,1085497816954929196),(852,1157550457016320096),(853,1387141674270367780),(855,5071211541165355067697820354396340),(856,8707894651364685422636),(857,3481897),(858,3547421),(861,633898146676459623464479490092),(862,14056968488198980911154),(870,3350811),(872,105557411668009),(874,6778429481),(877,11806353092075317469213),(879,125908847075461),(880,819750800968704165),(882,1387177408666705940),(883,125358687707222),(885,11274985512),(886,7919689769),(888,6778445865),(895,102261628657722),(899,1085497817693896828),(900,3547447),(910,3547457),(911,135254360244371),(913,3285359),(917,2398355981899552628777),(918,11363464595622852927529),(920,1607818055877279780),(923,122608030015634),(925,852021),(927,89070240825416),(929,3514721),(932,1032479775680835256241600561188),(933,3449189),(936,3383655),(940,3383611),(942,843849),(944,1098999269787607188),(949,810737003167514676),(950,864780198695960640),(951,819744202422255670),(953,89070240825468),(958,1085497817693896837),(961,3137845),(966,1053962173800874068),(976,1396149973036736534),(978,138003005153428),(979,16106987561),(991,128657491853384),(995,9003078578194030895252),(1004,8560320698775009304709),(1006,1400655222401368112),(1022,1053962173263708200),(1043,12080390196),(1052,1053962173263806516),(1064,74357608907455764484284594),(1066,1026937274548166740),(1076,105565599014965),(1080,11806479192865823367209),(1090,1053962173263904832),(1105,1053968221517553861),(1113,124809335447700),(1115,15301681193),(1117,767573907634747666451237625906),(1131,170428463505415),(1140,128657491853436),(1169,9113790576080688160972),(1172,14362091606),(1173,1753185),(1177,16107995241),(1178,1108007019066613958),(1182,7919689829),(1185,3449141),(1187,11437841596249796960306),(1188,1387141674270367764),(1189,3481957),(1191,1736801),(1192,3383607),(1194,75566940623001157109244051),(1195,852071),(1199,15301787689),(1202,11363649245956488470569),(1203,1015905),(1209,15237560108916392214578),(1211,14295408668),(1213,134155184283795),(1214,4686035998006323896349),(1215,1711498158918287420),(1216,1108007568553976006),(1217,3547445),(1221,1026941675614929037),(1224,3383679),(1228,11843341154166113714198),(1234,128099816112168),(1235,7859114700806403817619),(1242,8707908163813708046500),(1243,1860056473011773490),(1244,1098999270056042644),(1245,52894600262762031548563522),(1247,1396149973036736550),(1251,6913040439),(1252,14020097521898190503981),(1255,852023),(1256,309517654655852345188011122724),(1257,843877),(1260,4612235504314862706717),(1263,116559574630452),(1267,74357940935341590908985522),(1268,73753035317191154599231620),(1270,12214665288),(1272,2251600032976984778332598683672619),(1273,1711436584052031539),(1276,896319142197739652),(1280,1711437685778645052),(1284,1396180759362289671),(1288,100063477801014),(1289,12281511976),(1290,9003096604688644874436),(1294,11806488200064943972400),(1300,15301640277),(1303,11437512782895236112425),(1304,12080291892),(1306,7919673385),(1313,138003474981060),(1317,11363757329598632009764),(1320,1711436585125814331),(1330,1053962173263822902),(1337,995415378645057565),(1339,1860053724232704050),(1343,14362787959),(1346,1711437685778513980),(1359,8322359337),(1375,124808865546388),(1380,9003038049645876625612),(1384,11806353092076122857503),(1395,1098999269787607221),(1402,1711436584387829820),(1405,1711436585058664493),(1406,843817),(1409,837725059920863261),(1412,107598382910851808959569961),(1417,118211795796151),(1432,12214607926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480637 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfc03281750415 0x66405689490152 0x146416882a10586 0x46c21980b480cb) (w 0x1e9a04cc2d1118e 0x149c120859f0522 0x1c14380ab0132 0x225c3d48065030e)) (q (w 0xb0c0cc89490042 0x26d446340658542 0x266500828f0b26 0x22cc04c824d0ee9) (w 0x1944358001093a 0x2a42b088970f52 0xa8416181991292 0x118c2a583d480cb))) (q (q (w 0x50c12b85070a0a 0x1361b9804d041e 0x1cfa04cc2f50ff1 0x1b7c4bd84d50d32) (w 0x26445b85690c52 0x2a14500849d0b26 0x230403289430ef6 0x101c2b0801500ba)) (q (w 0x18412d4015906a 0x3ec15d84810b76 0x63c256873f078e 0x1b7c4bd84d5086a) (w 0x20d402188970c52 0x11c40b2405d80f6 0x167402e88c10922 0x2bec43581450b26)))) (q (q (q (w 0x83c11482d71402 0x25444c8877b093a 0x68437a89430806 0x1e9c2b480f30e5a) (w 0x194c021889703e6 0x163c46383410ac2 0x5404c88350542 0xbac4294015880e)) (q (w 0x1cfa02ec2c1002a 0x11c446140618176 0x15441d787be80cb 0x39c1eb806d01fa) (w 0x15e164831b00ae 0x11432989d90bbd 0x158445b856900ae 0x101c46681f305a2))) (q (q (w 0x6dc03240579196 0x11408984430306 0x214a02bc8cb00ae 0xcec297406d8ae2) (w 0x2ae4668099866e 0x15841a6804f09d2 0x2b62b4807b0ae2 0xa8c201849d0069)) (q (w 0x15f42dd830910d6 0x20d421a86b10332 0x126414884c90d32 0x1ec04c8629008a) (w 0xfac33287be816b 0xad40c785bb017f 0x7cc160838710d6 0x2fa069c62900f6))))) (q (q (q (q (w 0x20d205fc62910a2 0x233405a80d305d2 0x15a42b885610f4e 0x15c44638045015a) (w 0x12e414340ad8ade 0x15c405688c2816b 0x34e2b888c2815b 0x15841a680ab009d)) (q (w 0x2ae2b4807b0ae2 0x20d40cc814f0d55 0x1ec1b484990992 0x135412586e081cb) (w 0x3940d885930956 0x66c23f87330e46 0x233404c81f90b6e 0x1ec155804503e6))) (q (q (w 0x1882072c6290886 0xa1c063819306a2 0xda4329897d0132 0x394466862900f6) (w 0x15840558437008a 0x2b403680d30ae2 0x15c446580450ad2 0x2ae2b78571118e)) (q (w 0x1e9a056c54f1509 0x20d4063c5690852 0x1e2c38e81f510e2 0x2b2072c3690ae2) (w 0xa840fa872b0f02 0x18c444b8099106a 0xe64313836900f6 0x3a6238834c815b)))) (q (q (q (w 0x15a42b885610159 0x1342056c0e50ade 0x164c2bf859d1376 0x31c44b83d70362) (w 0x19d426985b7015a 0x7cc32980e50c42 0x18c42b485710ac2 0xda405588b708c2)) (q (w 0x15c44298a9f008a 0x31e15a89e6815b 0x19d40c980c900c1 0x10e4063886b06c6) (w 0x146c2db83eb0f7e 0xf5c04c8237021a 0x15c42b086290f4e 0x94c05584610c62))) (q (q (w 0x194c2b4807b015a 0x2a7c05580e9008a 0x1862b8856f118e 0x11204cc5a10f7d) (w 0x15c4115405d80ba 0xd044bf40ab80c2 0x20d2056c4c907b2 0x15c444080ab00ba)) (q (w 0x2fc2dd405d80c2 0x2ae383892080c3 0x1762b8805d1199 0x2fe1b085e30dc1) (w 0x10b403f844909bd 0x180c45184b50a1a 0x18a421a837506b2 0x2bc06640e58592)))))) (q (q (q (q (q (w 0x3a609b8286819b 0x3c621c84b508b1 0x18b422c8299038d 0x3f619885ee81e7) (w 0x257a088c63712bd 0x11f4463411b8086 0x48e2138044823f 0x10c32989730279)) (q (w 0x4be35e86688253 0x10c32c82a314ed 0x4fe1c58044826f 0x4ec12781890119) (w 0x26fc044809f0042 0xe844a486ab0f42 0x1c744c18709143a 0x152c0d4402186d2))) (q (q (w 0x19d415089bf0146 0x226329863106d2 0x22427981df081d 0xfec2a7857f0906) (w 0x65c33586750c42 0xda401087810f16 0x2162044c6530c62 0x22743d8808905da)) (q (w 0x1ffc4ef852711f2 0x176203867100ba 0x17419b81bd1075 0xfa202ec06b11f2) (w 0x20ea035c8f305da 0x273c42c82e90e76 0xb2c15282c2811b 0x1ac42a808c813f)))) (q (q (q (w 0x5c1c5837a80d7 0x17402283990cc2 0xb4c1eb401789fe 0x1ac27f837b0792) (w 0x5e00b805d008a 0x5a02ec34f050d 0x7c412140178c8a 0x1e04113824680d7)) (q (w 0xde418682e305f6 0x23632c835d0552 0x282416b824f02b9 0x4ee23c80168147) (w 0xfc02082290f31 0x14741ac819a807f 0xfb41f540418092 0x74449041438c52))) (q (q (w 0x16ec1eb41458126 0x1dcc02f8144829f 0x86416a827b0202 0xc8416083ed07e6) (w 0x2c19b8333000e 0xe644348335050e 0x18c10e807e828b 0x1a8411188e90202)) (q (w 0x2c003842b0122 0xc9409d80388123 0xc8416080910073 0xcd414383370666) (w 0x24840a2839910d2 0xffc4744091866e 0xa2c096809b020a 0x16c02a86a102e6))))) (q (q (q (q (w 0x24a02ac0070856 0x1dcc03f805f042a 0x24e00381030202 0x15404980390445) (w 0x10ac00581450122 0xc841cc8869000e 0xcd414383370666 0x38c2288468800f)) (q (w 0x1114022400b8c96 0x15600b88868073 0xd8200bc04f002d 0x94c012404f8406) (w 0x2461488108804b 0x302049c62d15cd 0x1c355409b8366 0x38e31484ac8183))) (q (q (w 0xe4a070c28d01c1 0xaec087410985da 0x4b63328954821f 0x19d20a2c3410645) (w 0x15bc11941518ca6 0x42e1a0810a82af 0xda0aec049031d 0x18a401940378842)) (q (w 0x59600385348067 0x320b3c33d0929 0xae4066400d8682 0xda43ee8120819b) (w 0x1984022416d800e 0x5de321804482df 0x1120bfc65d0089 0xc0c02241878cbe)))) (q (q (q (w 0x63e34980448313 0x1120c9c6830089 0x16fc02240e781ce 0x6a62e380448343) (w 0x1120d8c3810089 0x139402241b786fe 0x71e1c18044837b 0x1120eec3850089)) (q (w 0xe3402241df871e 0x7d61b6804483e3 0x1120bec17d0089 0x132c02241f9889a) (w 0x81634380448407 0x112105c6890089 0x1a3c022420f8d0a 0x86633884ee808b))) (q (q (w 0x13b203cc67100f1 0x19c427e421d8ce2 0x40e08182868447 0xa1a080c101050d) (w 0x13041434105820a 0x18e0318286844b 0xa1a05cc0b9050d 0x5cc143417582ea)) (q (w 0x33e067828682e7 0xa1a061c0c3050d 0x16c143405f80be 0x89e25b828680b7) (w 0xa1a114c397050d 0xd4c143416b82d6 0x4c609882868457 0xa1a09ac135050d))))))) (q (q (q (q (q (q (w 0x44c26341338266 0x10b42af84da8227 0x1644102826500fe 0x182c304860d0342) (w 0x8be2d1860e845b 0x137c04b816b00fd 0x5ae08182d4812f 0x54e23581530439)) (q (w 0x85c08781050639 0x13dc22b410580ba 0x2d44dc410f92ee 0x69c3988b08842f) (w 0x8c64bb8760843b 0x8d64bb84f708b1 0x1592099c05b0265 0x172211bc4370246))) (q (q (w 0xc540ca423b81ce 0x1461448050832b 0x5fc120c6950219 0x9160c4861b030e) (w 0x8460c3817f0421 0x9140bd81890481 0x5542e54241827e 0x62410782050976)) (q (w 0x71c03f4155852e 0x11ec1fe424783ba 0xa74073424b906a 0x12c24487be849b) (w 0x93e0d4855908f6 0x4c00883b90b4d 0x12d4065862d0012 0x5c19c829084b7)))) (q (q (q (w 0xeec10d425d803e 0x2434a80130022 0x1fe4058815484bf 0x4fc31a84750c9e) (w 0x83a130c5890b16 0x5540c488010246 0x2c43274155827e 0x9840aa82658c66)) (q (w 0x26020aac5890b16 0x822130c12302ee 0x181a0aac40b02aa 0x4c00887bf04c2) (w 0x9a62d186950012 0x55625a840b02aa 0x9a625a840b04d1 0x274c137c475118d))) (q (q (w 0x11d42ef888084f7 0x42c2ab871710e2 0x624102835b04de 0x22dc09f849d04f6) (w 0x16242c584f702aa 0x9be20582690412 0x1c5c17888711111 0x23fc4e88749107a)) (q (w 0x814091835b0d46 0x164c24e8189041e 0x8242c4858b027e 0x98437342098816) (w 0xd14137820900e6 0x55445b84f704d2 0x48c0bb820e82ab 0x9a623a89048413))))) (q (q (q (q (w 0x23a42c585890412 0x102c25a8155119a 0x91c1014155827e 0x48c02585dd085a) (w 0x11ec47780550306 0x9be0aa813f08ea 0x9ee0c3817f0f7d 0x8242c485dd049d)) (q (w 0x230409f84711186 0x9bc127c40b04f6 0x11ec127415582aa 0x180c025424f8886) (w 0x4fc24484b500aa 0xa0613085b284df 0x1684205826f0f1a 0x230425a87be84df))) (q (q (w 0x1cc127826f0507 0x102c2ee81a901ce 0x175a137c1550b42 0x4fc24684b50412) (w 0x5542d0828304de 0x1a54140426f8816 0x1684141826f0f1a 0x556127840b02aa)) (q (w 0x1a54091817708c9 0x9be088885e849f 0x5a140c4b503c5 0xbc44408287867a) (w 0x37c42989d9106a 0x11ec23888c30aca 0x12240aa82810ca6 0xa0611384b50916)))) (q (q (q (w 0x1ffc2b2845f0aa9 0x15c447782ab11e6 0xa0c23a85670ada 0x60c203804b085a) (w 0x554205828100aa 0x12d4245848907e6 0xa261b780548503 0x89c12e82810592)) (q (w 0x7a12ec155096a 0x11ec44087bf0b42 0x9442a428180aa 0x1a4403a802b024e) (w 0x6c2d085a30162 0xa041cc8a7305e2 0x102c0aa825d080e 0x1d636887f28037))) (q (q (w 0x26605885670131 0xec1d580211071 0x44442825b14ca 0x1df417683450026) (w 0x13dc3c082910b42 0x97432986670036 0x5542c9849d0816 0x8417983e08027)) (q (w 0x1ef4454885f0077 0x214a093c56d111a 0x220444b87a90076 0x168c0128345024e) (w 0x13dc3c080130052 0x199c20380990036 0x5542c9849d0ca6 0x214a009c40b04ba)))))) (q (q (q (q (q (w 0xbd4009401b802a 0x1efc2b887fc8027 0xa42d0802c8053 0x55420584070026) (w 0x15b4203401384ba 0x2ac014c917119a 0xb612e801302aa 0xb42f884bf0be5)) (q (w 0x26613488cc8077 0x17d424482190325 0x193a025c02d0096 0x18c40da880b153e) (w 0x40e08181308157 0x49e08782a701d1 0xc5a098c98b01d1 0x30c0744155842a))) (q (q (w 0x63c10240c380be 0x8241eb419381ce 0xaec3b54215821a 0x2d409a4219857a) (w 0x1f1c2d183110012 0x6fc1468249047e 0x17c06786250c22 0x17e25a83268013)) (q (w 0x39a067c1230415 0x80c1e985b703ee 0x4d609f812304c2 0x64a0dfc1f908cd) (w 0x6240738247048a 0x1ac409c83f083ef 0x180209cc51d0d32 0x8fe41a82030246)))) (q (q (q (w 0x217c01288b71009 0x1c3de88a90112 0xa4327801f0886 0x9c401d40258086) (w 0x185c4298ac902da 0x146c0e984d70c12 0xd641f683d70d3a 0x11cc2b68561003e)) (q (w 0x10c012864f08c2 0xda4218813c82db 0xaac21b88530542 0x5b434e88c309ae) (w 0x194c2b080250ada 0x7c01480070c9e 0xa5420340258086 0x1fa012c025111a))) (q (q (w 0x40418c416d80b6 0x7c40aa410180ba 0x77c080415582de 0x9bc402410182de) (w 0x97617982e90493 0x1fa108c4dd0421 0x822134c5590bce 0x84647f81230422)) (q (w 0x18e112806301d1 0x9be27080130be9 0x9aa025c04b09b5 0xaec082426b87ae) (w 0x13dc4bb8126820b 0x46e08d8804824f 0x9c600380890e75 0x1ef4446802f0886))))) (q (q (q (q (w 0x97442089171152 0x2102017c24905ea 0x8da08dc25d0236 0x11d4108424981be) (w 0x28a4479891501ce 0x210439d88c70162 0x217c01786a904ba 0xe6a017c11b05da)) (q (w 0x1dec36d84a304f2 0x47c01740b18e32 0x9b40ef807e805f 0x47e0c3817a8237) (w 0x4040aa816d01d1 0x77e36a8a3082db 0x15bc4e7847b0419 0x1814124843a841b))) (q (q (w 0x7e425d822e8423 0x684104425d8342 0x77c02a426d82fe 0x83402a41df805e) (w 0x1aea0efc1df005e 0x11a4352824f01ba 0x5dc104861d030e 0x96a06ec26d0246)) (q (w 0x844327420d877e 0x93e0ef802f0ade 0x29fc28985110125 0xba437888630c9e) (w 0x77c017824f0ade 0x77e53f864e8127 0x193a127c233139d 0x200431a825b8466)))) (q (q (q (w 0x15412787ef0492 0x24e01780930dd6 0x114a06dc2e901b5 0x4fc339424f81ce) (w 0xa0631b855c84f3 0x82a145c5950a29 0x5dc0b782090236 0xa04327411b8246)) (q (w 0x22042b6809303e6 0x55403f4209805e 0x1efa080c05d0202 0x168c2d5827b02f6) (w 0x77c2b1856d049e 0x55613c82ed0ce6 0x21aa0c0c1810bcd 0x214c3d488970032))) (q (q (w 0x19cc0c0811b08f6 0xbb4091805503e6 0xf7a0efc15504f2 0x1cc0df415b82b6) (w 0x6040d480e700fe 0x9e4091867301ba 0x24c104815503be 0xa5c2fb40dd805e)) (q (w 0x158c258415581ce 0x58c4e786590f02 0xcec42987a910d6 0x19cc09f81810236) (w 0x48c104802f08f6 0x8e404980f905da 0xfd206ec0dd00aa 0x39c14b851b00ce)))))))) (q (q (q (q (q (q (q (w 0x1834311817b0312 0x554200810d048a 0x62412780e7052e 0x19cc14683d7138e) (w 0x1cc08f869480cf 0x48c130826d09ba 0x24c017867300ce 0x19e049827901ba)) (q (w 0x5241f2815f02b5 0x59432b83f9081e 0x19543378669075a 0x252c0d5859b04e6) (w 0x250c3bd87190df6 0x140c37a8951007e 0x4d207cc2d1005e 0x46e31b8237128e))) (q (q (w 0x25443a880f90132 0x140c15086730dea 0xbc03382630a42 0xb4406e84430126) (w 0xbcc04940678412 0x7940bd8a6481f3 0x8ec20085a3048a 0x93c073829702aa)) (q (w 0x4fc14683d7127a 0x47c1248a10823f 0x374049802f0ce6 0x3e403380dd0422) (w 0x5142b6827c81bb 0x4d61768864823f 0x19c0dc80dd023e 0x19e049802f01f2)))) (q (q (q (w 0x1a4033807d024d 0x21c13f409380ce 0x2e439b8096810f 0x25e02d80e90266) (w 0x10b4077822f04bd 0x8a41bd81d1049a 0x71c02d8097044e 0x5f40db81dd048e)) (q (w 0x624034807d05a2 0xea4331837a80b7 0x1a403e817d00b6 0x91c0e3809680b7) (w 0x1a403e817d036e 0xea43318376812f 0x1ffc3f6802b012e 0x5f41cc805b0057))) (q (q (w 0xaa02dc06900fa 0x5f41cc805b053a 0x19c034809300fa 0x15a015c06705e2) (w 0xe441c405788f6 0x10b4149822f04de 0x12a02dc845049a 0x12e21681810246)) (q (w 0x15d40c2805711ee 0x19c0be81dd048e 0x230409185d68127 0x15c47b824d0406) (w 0xac033809302fa 0x24c37587fe8127 0x84c00e828a8127 0x75413f86e90402))))) (q (q (q (q (w 0x3dc0a0818b00e2 0x235c4df87a1145e 0x1acc4a582fd05f6 0x196409b89510eb2) (w 0xcac58186f50df6 0x61402d83430542 0x77412385750102 0x5f41cc835b036e)) (q (w 0x152200ec56f0c6e 0x7d42a3405b8246 0x137c1df84b5053a 0x5f402d80718406) (w 0x7fc1b8808680b7 0xb4401f89bf03fa 0xf5c30d821a8103 0x74c0ec8189040a))) (q (q (w 0x16c126811b0102 0x25443a886b3145e 0xcac58186f50df6 0x18dc1cc81a70542) (w 0x5f41d485190ade 0x2114126823e80b7 0x7402d817d010f 0xac03380930306)) (q (w 0x7e4038405b805e 0x16c2ba866302e2 0x19c0be802f003a 0x91a00ec0930056) (w 0x60c0be81dd0096 0x3e1df800e8057 0x68411689230409 0x1ff40bf825d0b46)))) (q (q (q (w 0x5f400781f90072 0x68410f404b80ce 0x3c025820309be 0x60c1bb86630056) (w 0x19c0be8093003a 0x2482007c06705e2 0x760ee85750056 0x6240bf81f50409)) (q (w 0x16e09180988097 0x17e02d805f09bd 0x17c02581d90101 0x1bec4a886b3145e) (w 0xc8419789650dea 0x15bc31b817d0732 0x12c474405f834e 0x137c1df84b5053a))) (q (q (w 0x17c1d4857503f2 0x211c00e823911f2 0x3c405818305e2 0x3e033817d005e) (w 0x211400ec5510055 0x19c0a281dd05e2 0xe7a015c02f0ade 0x137c26d88f70072)) (q (w 0x12c24e821d0896 0x11c150810b0682 0x92c025c56f0b36 0x17e017806702fa) (w 0x1d3c4c1808f010d 0x17c08783bd0a6e 0x15bc2cd817d05e2 0x19c03e802f0346)))))) (q (q (q (q (q (w 0xff202fc00f0056 0x77400e405780ae 0x1c61788844803b 0x15a015c02b001d) (w 0x60c017817d0096 0x290c0c9404b80ce 0xef426f81230a92 0x42c0c4821d093a)) (q (w 0x166c0be80470542 0x15e0c183450ade 0x8fa038c07100cd 0x15c038824d05e2) (w 0xbc033817d0096 0xae007805f0056 0x80c3fc81230785 0x11c1bb80e7003a))) (q (q (w 0xac178817d0fda 0x3e0078067005e 0x80a015c01d1241 0xac490824d00b6) (w 0x3c033880b02fa 0x6c400e8862801f 0x48c1758026803b 0x105c1758858804f)) (q (w 0x60c0be8399004e 0x216c23a8852804f 0x1442015c12305d6 0x137c17588630342) (w 0x5f4013802b0406 0xbac41540278306 0x19c178801d004e 0xbac432401d801e)))) (q (q (q (w 0xbd40078067003a 0x5dc067400f80ce 0x9e23c8054803b 0x20ba015c1730201) (w 0x1b5441340478e76 0x3ca025c00f005e 0x27b202bc22b0196 0x3c017856f08fa)) (q (w 0x96a02dc04b05d2 0x16c01787ed0086 0xabc0b580bc80bf 0x2d43fe80190fe2) (w 0x1e3c3fa8057044a 0x34417487ef0c5a 0xbc11980da80af 0x5b202dc05b00be))) (q (q (w 0x1a04007402b8056 0x25dc14c802a80bf 0x1334287406780ba 0x1f631b827c80e3) (w 0x862040c39d0145 0x20b402e802b0012 0xcf4337400992ee 0x1f4327402b8952)) (q (w 0x3ac103407d88fa 0x2740bc81d30476 0x21e0c480e708de 0x67c0438897016d) (w 0x25240608199035a 0x1e044a88983007e 0x1c02184430eea 0xef4053408785a2))))) (q (q (q (q (w 0x19c435408f82ca 0x29443378067893a 0x24e003828d010e 0x24c04bc2ed1661) (w 0x1ce404084f88127 0x19c040c3e5088e 0x2b442398897022a 0x25443a18719007e)) (q (w 0x2bd437a86fd1286 0xb4415080870182 0x165400380430886 0x164c2f984230b32) (w 0x25c14680e70126 0x158c2b080930a5a 0xfdc41c40678ada 0x244168225016a))) (q (q (w 0x1e540dc88310032 0x19cc0f982f300ce 0x22c03840098ac6 0x128c1ad8355008a) (w 0x254438e8743007e 0x1dd43c0877f112e 0x6240f981670056 0x5bc168867301ce)) (q (w 0x202033c6151606 0xfc5688af5112e 0x1d0c38c877b08e6 0x1bd437e894312a2) (w 0x14b42f980c10846 0x19c2c985950b32 0x15b42b082d10542 0x12a4339856301ce)))) (q (q (q (w 0x19e04b8043067a 0x2a402287a50489 0x20c287811d099a 0x58425481890116) (w 0xd2c3ce4045867a 0x11424b40718f2a 0x2b44022c35b04a2 0x1c7435a87430946)) (q (w 0x59c01587810efe 0x28407f402b867a 0xe6c041811d0232 0x1ad42518ad10746) (w 0x18540b084a90e3a 0x2662040c33d15ea 0x10940a38ad106ce 0x1ce404087470a1e))) (q (q (w 0x27cc1f183e50d9a 0x18dc239833d15ea 0x1141d140818952 0x1ad43a184a315a2) (w 0x2043c0877f0e3a 0x16642f98423112e 0x1c401585930b2a 0x39c14681f30c2a)) (q (w 0xae19e81610ce6 0xac0dc82e710a5 0x19cc146800900ce 0x1f42b685630ac2) (w 0x16c007802f0276 0x259c007400980be 0xbb413140098012 0xa8404784108057))))))) (q (q (q (q (q (q (w 0x11604b859b0356 0xac02280d5139d 0xac02281350276 0x16c007802f0276) (w 0x1a0402d82f30012 0x1fe417a8009801e 0xbc4025800f08fa 0x3e01480098012)) (q (w 0x22022c4070011 0x17f2025c02f03de 0x113c04f405b8682 0x260c0ed82cb0046) (w 0x1dec3a583ad0f02 0x6ac1a080091392 0x292c291802f0b36 0xd044e487811306))) (q (q (w 0x24329805b0356 0x101a011c00f005e 0x8c02fc0090d22 0x19e5098b308047) (w 0x292c329847d00b6 0x242de87811306 0x8c007802f0356 0xefc1414071904e)) (q (w 0xef402a80a908ae 0x76c05982cb0ada 0x260c2cd81ab08ee 0x9419f89c90f02) (w 0x96004802f0652 0x9417582f50fdd 0x1e041bb89831496 0x3c32989c900b6)))) (q (q (q (w 0xbc0d580710012 0x8e02f8023067e 0x141c267825713e1 0x9628282a90d1a) (w 0x101a011c2f30045 0xbc004802302ae 0x16e13380788047 0x1c649a815308c9)) (q (w 0xbd4440856d0089 0x3b40934079805e 0xba03ec321067a 0x4f2040c0090b0a) (w 0x2041b482a105b2 0x194c017826500be 0x542041c00900fa 0x25444c8812105fe))) (q (q (w 0x2041b482a1027a 0xf5c132829700be 0x24318802f0106 0x3c03c82f300fa) (w 0xba02fc2ed06ee 0x2402f863104b6 0x7c144405f8096 0x1a4200fc00900be)) (q (w 0x60c01189330006 0xbc400f800f008a 0x14ac2434003803e 0x7e001805f003e) (w 0x7c41d80c50e75 0xe001805f005e 0x253c001401f88f2 0xfdc17a87f0808b))))) (q (q (q (q (w 0x1c4000869506ee 0xaac098849d016a 0x18c0018009086e 0x8c0ba806912ee) (w 0xc23980451252 0x417a880a8003 0x1a41cc81a50966 0x1ea2000c0230096)) (q (w 0xbac001800108fa 0x11f444b400184ca 0x44442740458006 0x602280008097) (w 0x1fb2022c2f30d21 0x15401187f300ae 0x193a00fc01f0002 0x24318801f008a))) (q (q (w 0x1e0c0a84045801e 0x214c31883690182 0x8c22985b71102 0x3c00480030446) (w 0x164c2b6852d0ff2 0x114327802f06ee 0x8e00080090c62 0x254401f8021012d)) (q (w 0x1c0cb87750f02 0xc34080030012 0x8c0008045001e 0x65c010878080af) (w 0x1fcc3f7878f000e 0x24011804500ae 0xbc51a8001001e 0xbc4e980090c62)))) (q (q (q (w 0x8e17381b88043 0x11616880670005 0x8a02bc6810005 0x96400f402385a2) (w 0x2400780210046 0x1b542b68044801f 0x24017800f080e 0x12c3fa400f8042)) (q (w 0x7e00782e905e6 0x4a43fa82a1012d 0x7c41880070daa 0xec41d9887d0052) (w 0x240178001001e 0x11f42ef40018006 0x2332007c0570006 0x11f41608009002a))) (q (q (w 0x11f400d401f8006 0xc00f8b308037 0x209a007c057001e 0x3d200fc00305ca) (w 0xbc00186d505da 0x3e02b800f003e 0xa4000897d0005 0x60018b310012)) (q (w 0x41768a350ff1 0x24318802f08fa 0x149c000c00f0006 0x18a407185ba8007) (w 0x14c2004c00100f6 0x1dc37083d7037a 0x9140cd810d041e 0x624073818f03ee)))))) (q (q (q (q (q (w 0x403d80490286 0x198c07285f0801f 0x416480490522 0x21ac1578060803f) (w 0x10dc024807b0c52 0x1a72010c0010556 0x146c120402383a6 0x1ec024814301ce)) (q (w 0x1292014c0010312 0x124336402f8f4e 0x53c08640458002 0x1240738143048a) (w 0x40c4807b0c52 0x61c0bf88388097 0x17e2b889ce80af 0x20ac17a87ed106a))) (q (q (w 0x18a4220862680c3 0x2fc0cd40638002 0xa4407384c90286 0x62403d86290092) (w 0x17c3f640678002 0x184131883500c6 0x186178805f9056 0x1fcc3c780190fe1)) (q (w 0x7241798863010a 0x18c402f80cb0852 0x8200cc00100c2 0x1d644c880d3004a) (w 0x1c54327847d0b3a 0xcec13b8871012a 0x1a04239863106d2 0x8431880848043)))) (q (q (q (w 0x8659882f301ea 0x1a741ac81ed0075 0x20043fe8761004b 0xddc1e884750286) (w 0x18a406887f9029a 0x832031c00100f6 0x7340dd809b004a 0xbcc03d80490a62)) (q (w 0x4065862901e2 0x18c40428062804b 0x6401080f1004a 0x18417980cb0c52) (w 0xdda00cc00100be 0x9d41db4021805e 0x43431282b30562 0x1ec02480e70096))) (q (q (w 0x84017c0010312 0x9200cc05f0032 0x211c49088cd08fa 0x10e406340198032) (w 0x42010c0010c52 0x2ec06c89a700de 0x1ac4249857d0a36 0x50c148853d07ae)) (q (w 0x94c03d86290092 0xbac00c40118002 0x1fb40fd8834804b 0x16ea02fc2ed0097) (w 0x4340cd83d705be 0x1240a180e700ae 0x4129807b0c52 0x64012805f0c4e))))) (q (q (q (q (w 0x15e3148000804b 0x202fc2910001 0x14fc00040618a3e 0x1a629e800080c7) (w 0x2037c3cd0001 0x14ec00040718a72 0x1e61e3800080ef 0x203ec1c50001)) (q (w 0x150c0004081836a 0x21600189a48107 0x2043c7d90001 0x228c000408b8e0e) (w 0x24e13a8000811f 0x204ac9e90001 0x1b7c0004099872a 0x27628080008137))) (q (q (w 0x204fc5170001 0x124c00040a181c2 0x29e1ec80008147 0x2059c4130001) (w 0x10a400040498092 0x2de1c48000816b 0x203dc07b0001 0x95400040a5814a)) (q (w 0x2fe50a8000817b 0x2062c15d0001 0xc2ea40c789aa 0x33e29880008197) (w 0x2068c1690001 0x193400040d3868e 0x366220800081ab 0x206dc6990001)))) (q (q (q (w 0x24400040dd8d62 0x3860e080008123 0x2071c1cb0001 0x132400040338066) (w 0x3a6156800081cb 0x222020c0410001 0x50c00040898006 0x2b6056800081d7)) (q (w 0x2001c00304e1 0x35c00040ef8272 0x6055800081af 0x6600c82e90049) (w 0x20a00dc2c10035 0x352012c057047a 0xd449540ab8cca 0x35602b8403093a))) (q (q (w 0x3c200dc01b003d 0x544a4847d0152 0x33c05687811306 0x194c160807b00ae) (w 0x2002079c3410092 0x2040c887f10012 0x11f42b883b5009a 0x11d4034809b12f6)) (q (w 0x28042038593002a 0x25443ac89910ef6 0x100c37a8943093a 0xd0407981991496) (w 0x1ec02b82a10036 0x6e02480430582 0x214c17a81fb0fdd 0x672026c0190036))))))))) (q (q (q (q (q (q (q (w 0x11241eb807f03ce 0x3ce02b821680ff 0x27c04740f592ee 0x3d411e80570106) (w 0x1024203408380f6 0x25ec1da8454813f 0x8d41a18403093a 0x15c06d80e30366)) (q (w 0x13404f40e38332 0x259c00f8920809b 0x177403f85b8803f 0x25ec02c84df085a) (w 0x33c01680f10296 0x110c02482c9014e 0x24840c1807b00ae 0x185c038826a80ff))) (q (q (w 0x8d427b810f0462 0x1c603d805705ea 0x14434e88bb0dc1 0x3ac164808b11d2) (w 0x3c40c1886500f6 0x2544490804900ae 0x1c419f82c30dea 0x66443282a10086)) (q (w 0x164482405180fe 0x233407d84b508ea 0x12407582c90d3a 0x16e4040818d1242) (w 0x7c03f80510176 0x110c02689670306 0x7e00c82c100f6 0x20c026c97d0d01)))) (q (q (q (w 0x1a0400380d480a3 0xa84028819901b6 0x11431340518032 0x1344bb80f3011e) (w 0xb0403d8057004a 0x101c0448888804b 0x12744a88231007e 0x165c52584030dea)) (q (w 0x14421080250332 0x15c22182a108e6 0x965988019003e 0x15c07180e50c4d) (w 0x189a022c2a10582 0x252405480f1019e 0x164c50087811306 0x8f403d8057018e))) (q (q (w 0x2dc3b6404d8582 0x2804001859300ea 0x1dec04d897b007e 0x1bd44a1849d12a2) (w 0x1340cc8a4b0806 0x15c22182a1008a 0x212c14f8008807f 0x11d437282c510b6)) (q (w 0x1e0407889830152 0x29c056802d019e 0x15c42986270092 0xfc32982c100f6) (w 0x1dbc01d897a8013 0xd64037818d009e 0x3ac53280bf0d3a 0x189c03d80570092))))) (q (q (q (q (w 0xee160805701e2 0x2643f7806d0e75 0xfc004803b0176 0x7c02b8025006e) (w 0x194401e40098032 0x3c44bd85b903c2 0x110c06380cf005a 0x23a2012c07b00ae)) (q (w 0x254407881210046 0x3043b986f50176 0x21c01281990002 0x3ac4b38a9f1016) (w 0x224c39d85610c4e 0x15c00f800910ca 0x600c82c100f6 0xa4120826d07ad))) (q (q (w 0x1ec07580e7027e 0x7e31c86728013 0x3a011c0b51161 0x960c780e701a2) (w 0x1604014c0cd011d 0x3f403480db06b2 0x1ec02480eb01ca 0x33a01bc25300ae)) (q (w 0xf5a01dc0c501f6 0x15c03d80690052 0x6c458402984a6 0x22d442782ef1062) (w 0x101c2b888968037 0x6e00d803d8fea 0x164c06081990149 0x1c4db812f0dea)))) (q (q (q (w 0x15c17988310542 0x22d432983b30762 0x18c400d887d007a 0x28a000c001109e) (w 0x2002c0a7000a 0x20c400c401b85d6 0x4402f8036807b 0x417482230c4e)) (q (w 0x12ec2fc40378036 0x11a414280350832 0x37c21b800b01b6 0x124008805f01ca) (w 0xdc313825300ae 0x2e00082e90036 0x102008c2e90079 0x33c34a81cf03d2))) (q (q (w 0x11a404982b7015e 0x15c58980df086e 0x1ec07582ed04a6 0xb0449580358092) (w 0xde00882c10c4e 0x17742ed80130909 0x45c086800503d6 0x1ec024803507ae)) (q (w 0x189c176825300ae 0x1600882c1006e 0x1ec02480eb0075 0x84313801380ae) (w 0x14405838710f2 0x4416082ed00ea 0x4129801b0016 0x8c01e400180f6)))))) (q (q (q (q (q (w 0x27e42dd40058032 0x46204864e8017 0x137a00dc043004a 0x19a010c039096a) (w 0x6c313805701b2 0x8e00282c10002 0xfba004c0490011 0x10e409680ab0126)) (q (w 0x24313402580ae 0xb04000801b0046 0xbc401e4005800a 0x4417a800e8013) (w 0x2600080090086 0x6401e802f1161 0x11bc00583d6801f 0x1ec0868057010e))) (q (q (w 0x2c01280128017 0x62403d80e70092 0x3c160862702de 0x1abc03b85908017) (w 0x117422d81bd019e 0x65411082bf0176 0x9141eb84370b76 0x124075810d0336)) (q (w 0x62402b807b01ce 0x3c160800b0c4e 0x1600280010012 0x12004c001001d) (w 0xa41db400b85d6 0x43412280dd01de 0x3ac02f80e50782 0x15c03d80e70092)))) (q (q (q (w 0x2c00086270312 0xf5a007c00505d2 0x39c024810d006a 0x1922008c18900f6) (w 0x2416080110016 0x60008005001e 0x44a740058d2e 0x2e00080268013)) (q (w 0x252007c0b506f5 0x4606d81050c16 0xdea003c007002d 0x4e000805d0166) (w 0xdbc00cc46d002d 0x4e00080550026 0x98c00dc00706dd 0x417a80550026))) (q (q (w 0x39c09f82148027 0xdec011c18900f6 0x34c12240258002 0x182c03d80e7027e) (w 0x96012837b004f 0x92011c0270045 0x400480bd0026 0x89c11488388027)) (q (w 0x403d8010804b 0x49423d80148023 0x4c000862f0472 0x15400d804a802b) (w 0x4e0098001002a 0x561bd80490045 0x4c004801b8002 0x194c4ec81248027))))) (q (q (q (q (w 0x1544ec884c8047 0x1c009865305ea 0x40f18001000a 0x4011862e804f) (w 0x4c000802703c6 0x16004801b000a 0x1541fe82c906f5 0x12009c2c10002)) (q (w 0x5a007c001001e 0x3c1b7801b8676 0x24000801305e2 0x40f14005800a) (w 0x240008015000a 0x40a004c2eb000b 0x30c008876b0172 0xc8402483f7004a))) (q (q (w 0x13a400c801b01da 0x211c417800b002e 0x1d2005c00100aa 0x4005800f800e) (w 0x2e00282ed0012 0x3c4238287105d 0xbb400480010016 0x4ec00a400b800a)) (q (w 0x46000882f001f 0x2c008800f00e9 0x14000800905da 0x2332000c00505d2) (w 0xe4c32740058256 0x18406d80628013 0x3e1c989568017 0x4e17a80118002)))) (q (q (q (w 0x9a200ac081019d 0x187400e4017837e 0x66091817708ca 0x6e0378abf01b9) (w 0x116c06b80150769 0x10dc049871f042e 0x4039805702ee 0x4c01587ec802b)) (q (w 0x24438f83b4803b 0x230c3fc80330016 0x15c239847d010a 0x41bb807300be) (w 0xddc02f801b0047 0x9600988808037 0x5403c843d0225 0x1d84001845b02ee))) (q (q (w 0x1ea44618b31086e 0x7c1768073112e 0x11f423980570886 0x743fc80010026) (w 0x6c1bb847d004a 0xb8200ac00115fa 0x1ea404b80b11286 0x9400e87f9112e)) (q (w 0x25dc06480a90046 0x400a8afd08fa 0x6e1798008802b 0x259c0008633002a) (w 0x384074808e802b 0x2afa011c0570066 0x3c407480cf011e 0x189c00f801500ae))))))) (q (q (q (q (w 0x159c02340278026 0x960098001004a 0x15da014c1d70001 0x68437f85f1020e) (w 0x100c3278641027e 0x1400080150c66 0x400f86270542 0x1d7413e402b8026)) (q (w 0xb41da808f0056 0x6cc22c845b093a 0x20403e801d0842 0x7c01380230332) (w 0x54313805701e2 0x18cc00480130002 0x8e0008afd0002 0x32c3b5805f0015))) (q (q (w 0x522005c7ed003a 0x843378159095e 0x1dec2c9805f0902 0x4fc03180cf0e32) (w 0x252400180811286 0x9f444b87a90e7e 0x35c05480570886 0x25dc0e180bb0192)) (q (w 0x7c00a86270046 0x18cc1638013004a 0x2400080050002 0x18cc02b86270016) (w 0x401180bb0192 0xe0008afd0026 0x400186330035 0xc00980548007)))) (q (q (q (w 0x81a004c479000b 0x384029803100d6 0xfb402d400b8002 0x40d783cf0486) (w 0x2842f9813f0006 0x274004800b0722 0x17c00f80e1051a 0x4007800306f6)) (q (w 0x408489568013 0xdbc00240098012 0x7c4435400b8026 0x2340918019002e) (w 0x1c5c381806504fa 0x4fc319800d08f6 0x40028073000e 0x11ec3d440078006))) (q (q (w 0x11ec44b400d800a 0x14006837b000e 0x1421082390006 0xa437540078026) (w 0x4ec0038005800a 0x4c00482630016 0x1bb400e40038006 0xbb400280010c66)) (w 0x4417980090006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h28 h44 h56 h58 h60 h64 h76 h92 h100 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480637 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3991,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z996 u28 28),(R u101 Z1934 101),(R u57 Z2923 57)⟩,⟨⟨Z334,(R Z4067 u100 100),Z334,Z334⟩,Z1209,Z2276,Z3253⟩,⟨⟨Z628,Z4142,Z628,Z628⟩,Z1474,Z2475,Z3572⟩,⟨(R u76 Z802 76),Z1586,(R u37 Z2706 37),Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4011,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1070 u69 69),(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z392 1),Z4087,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1239 57),Z2335,Z3317⟩,⟨⟨Z683,(R (R Z4163 u56 56) u126 126),Z683,Z683⟩,Z1500,(R u121 Z2525 121),Z3635⟩,⟨Z875,(R (R Z1629 u28 28) u64 64),Z2780,Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4028,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1124,(R u121 Z2109 121),(R u121 Z3036 121)⟩,⟨⟨Z476,(R Z4105 u100 100),Z476,Z476⟩,Z1288,Z2373,Z3388⟩,⟨(R u7 Z716 7),Z1518,Z2590,Z3757⟩,⟨Z903,Z1726,Z2836,Z3929⟩⟩,⟨⟨⟨Z291,Z4045,Z291,Z291⟩,(R u71 Z1165 71),Z2170,(R u121 Z3144 121)⟩,⟨⟨Z535,Z4123,Z535,Z535⟩,Z1384,Z2415,Z3508⟩,⟨Z774,Z1556,Z2647,Z3825⟩,⟨Z947,(R u37 Z1879 37),Z2893,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3995 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,(R u101 Z1938 101),(R u121 Z2930 121)⟩,⟨⟨(R u7 Z342 7),Z4071,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1217,(R u101 Z2304 101),Z3260⟩,⟨⟨Z638,Z4147,Z638,Z638⟩,Z1482,(R Z2484 u108 108),Z3579⟩,⟨(R u1 Z814 1),Z1591,(R u101 Z2729 101),Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1080,Z2052,(R u121 Z2980 121)⟩,⟨⟨Z440,Z4091,Z440,Z440⟩,(R u57 Z1248 57),Z2345,Z3324⟩,⟨Z694,Z1505,Z2542,Z3665⟩,⟨Z881,Z1656,Z2792,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4033,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1128,Z2124,(R u121 Z3040 121)⟩,⟨⟨(R u76 Z481 76),(R Z4109 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1313 u58 58),(R Z2380 u126 126),Z3422⟩,⟨(R u71 Z739 71),Z1529,Z2594,Z3776⟩,⟨Z908,Z1756,Z2843,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4050,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1172 71),(R Z2219 u108 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u92 (R u76 Z580 76) 92),(R Z4129 u126 126),(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,(R u92 (R u76 Z1423 76) 92),Z2427,Z3524⟩,⟨Z787,Z1560,(R u60 Z2656 60),Z3837⟩,⟨Z958,(R u37 (R Z1888 u5 5) 37),Z2900,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,Z1957,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z362 71),(R Z4075 u56 56),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1223,(R u101 Z2313 101),Z3298⟩,⟨⟨(R Z651 u69 69),Z4152,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1490,Z2488,Z3596⟩,⟨(R u65 Z845 65),Z1597,Z2748,Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1105,(R Z2059 u100 100),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z458,(R Z4095 u56 56),Z458,Z458⟩,(R u121 Z1270 121),Z2351,Z3333⟩,⟨Z701,Z1510,(R Z2563 u58 58),Z3710⟩,⟨Z891,(R u37 (R u1 Z1677 1) 37),(R Z2803 u126 126),Z3921⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4037,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u7 Z1137 7),(R Z2142 u58 58),Z3105⟩,⟨⟨Z485,Z4114,Z485,Z485⟩,Z1341,Z2388,Z3469⟩,⟨(R u71 Z746 71),Z1540,Z2618,Z3784⟩,⟨Z914,(R Z1761 u100 100),Z2853,Z3963⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4057,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,(R u60 (R u44 Z2226 44) 60),Z3211⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4133,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,(R u92 (R u76 Z1432 76) 92),Z2435,Z3548⟩,⟨Z794,Z1565,(R u60 Z2667 60),Z3866⟩,⟨Z969,(R u101 Z1899 101),Z2907,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1058,(R u37 (R u7 Z1974 7) 37),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z370 71),(R Z4080 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1228,(R u101 Z2322 101),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z676,Z4157,Z676,Z676⟩,Z1496,(R u57 Z2503 57),Z3616⟩,⟨Z864,Z1606,Z2770,Z3905⟩⟩,⟨⟨⟨Z87,Z4024,Z87,Z87⟩,Z1112,(R u121 Z2096 121),(R u57 Z3010 57)⟩,⟨⟨(R u76 Z467 76),Z4101,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u121 Z1277 121),Z2362,Z3382⟩,⟨(R u7 Z707 7),Z1514,Z2583,Z3752⟩,⟨Z897,(R u101 (R u65 Z1703 65) 101),Z2817,Z3925⟩⟩,⟨⟨⟨Z285,Z4041,Z285,Z285⟩,(R u7 Z1148 7),(R Z2166 u108 108),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z522 76),Z4118,(R u76 Z522 76),(R u76 Z522 76)⟩,(R Z1364 u28 28),Z2409,Z3500⟩,⟨Z758,(R Z1552 u126 126),Z2643,Z3820⟩,⟨Z926,(R Z1814 u100 100),Z2858,Z3970⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4063 u126 126),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1196,(R u60 (R u44 Z2235 44) 60),(R Z3235 u64 64)⟩,⟨⟨Z609,(R Z4138 u126 126),Z609,Z609⟩,Z1447,(R Z2459 u64 64),Z3566⟩,⟨Z798,Z1572,Z2686,Z3875⟩,⟨Z977,(R u37 Z1910 37),Z2911,(R Z3987 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,Z997,(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z337 7),Z4068,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1210,(R u37 Z2278 37),Z3257⟩,⟨⟨Z631,(R Z4143 u56 56),Z631,Z631⟩,Z1475,Z2476,Z3574⟩,⟨(R u76 Z803 76),Z1588,(R u37 Z2710 37),Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1072 u69 69),Z2011,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z398 1),Z4088,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1242 57),Z2339,Z3319⟩,⟨⟨Z685,(R Z4164 u56 56),Z685,Z685⟩,Z1501,(R u121 Z2529 121),Z3645⟩,⟨Z877,(R (R Z1632 u28 28) u64 64),Z2783,Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4029,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1125,Z2117,(R u121 Z3037 121)⟩,⟨⟨(R u76 Z477 76),(R Z4106 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,(R (R Z1310 u28 28) u58 58),(R Z2376 u126 126),Z3390⟩,⟨(R u7 Z720 7),Z1519,Z2591,Z3762⟩,⟨Z904,Z1728,Z2837,Z3930⟩⟩,⟨⟨⟨Z293,(R Z4046 u56 56),Z293,Z293⟩,(R u71 Z1167 71),(R u44 Z2177 44),(R u121 Z3149 121)⟩,⟨⟨Z538,(R Z4124 u56 56),Z538,Z538⟩,Z1393,Z2418,Z3509⟩,⟨Z778,Z1557,(R u60 Z2649 60),Z3830⟩,⟨Z950,(R u37 Z1880 37),Z2895,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3997 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u101 Z1939 101),(R u121 Z2931 121)⟩,⟨⟨(R u7 Z344 7),Z4072,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1220,(R u101 Z2307 101),Z3261⟩,⟨⟨Z641,Z4148,Z641,Z641⟩,Z1485,Z2485,Z3589⟩,⟨(R u1 Z823 1),Z1592,(R u101 Z2734 101),Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1089,Z2053,(R u121 Z2981 121)⟩,⟨⟨Z446,Z4092,Z446,Z446⟩,(R u57 Z1250 57),Z2346,Z3325⟩,⟨Z698,Z1506,Z2545,Z3666⟩,⟨Z882,Z1659,Z2795,(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,Z1129,(R u44 Z2128 44),(R u121 Z3041 121)⟩,⟨⟨(R u76 Z482 76),(R (R Z4110 u56 56) u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,(R (R Z1314 u28 28) u58 58),(R Z2381 u126 126),Z3446⟩,⟨(R u71 Z740 71),Z1531,Z2601,Z3778⟩,⟨Z909,Z1757,Z2845,Z3937⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4053 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1174 71),(R Z2220 u108 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u76 Z583 76),Z4130,(R u76 Z583 76),(R u76 Z583 76)⟩,(R u92 (R u76 Z1426 76) 92),Z2430,Z3530⟩,⟨Z788,Z1562,Z2657,Z3841⟩,⟨Z961,(R u101 Z1891 101),Z2902,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4002,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1962 7) 37),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z364 71),(R Z4077 u126 126),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1224,(R u101 Z2316 101),Z3299⟩,⟨⟨Z652,Z4153,Z652,Z652⟩,Z1493,(R u57 Z2490 57),Z3613⟩,⟨(R u65 Z849 65),Z1598,Z2753,Z3902⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1107,Z2064,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z459,(R Z4096 u56 56),Z459,Z459⟩,(R u121 Z1271 121),Z2354,Z3335⟩,⟨Z702,Z1511,(R Z2565 u58 58),Z3729⟩,⟨Z892,(R u37 (R u1 Z1678 1) 37),(R Z2804 u126 126),Z3922⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4038 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u7 Z1139 7),Z2148,(R u57 Z3106 57)⟩,⟨⟨Z493,Z4115,Z493,Z493⟩,Z1352,Z2394,Z3472⟩,⟨(R u71 Z749 71),Z1543,Z2639,Z3787⟩,⟨Z917,Z1765,Z2855,Z3965⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4058,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1184,(R u60 (R u44 Z2229 44) 60),(R Z3232 u64 64)⟩,⟨⟨Z599,Z4134,Z599,Z599⟩,(R u92 (R u76 Z1434 76) 92),(R u44 Z2436 44),Z3550⟩,⟨(R u76 Z795 76),Z1566,Z2674,Z3868⟩,⟨Z970,(R u101 Z1901 101),Z2908,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4008,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1060,(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,Z1231,Z2325,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z677,(R Z4158 u56 56),Z677,Z677⟩,Z1497,(R u121 Z2516 121),Z3618⟩,⟨Z866,Z1608,Z2771,Z3906⟩⟩,⟨⟨⟨Z88,Z4025,Z88,Z88⟩,Z1115,(R u121 Z2100 121),(R u57 Z3011 57)⟩,⟨⟨(R u76 Z470 76),Z4102,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u121 Z1279 121),Z2366,Z3384⟩,⟨(R u7 Z710 7),Z1515,Z2586,Z3754⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),(R Z2829 u56 56),Z3926⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,(R u7 Z1149 7),(R Z2167 u108 108),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z523 76),Z4119,(R u76 Z523 76),(R u76 Z523 76)⟩,(R Z1365 u28 28),Z2411,Z3501⟩,⟨Z761,Z1553,Z2644,Z3822⟩,⟨Z940,Z1822,Z2887,Z3971⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4064,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1199,(R u60 (R u44 Z2237 44) 60),(R Z3236 u64 64)⟩,⟨⟨Z611,Z4139,Z611,Z611⟩,Z1469,Z2463,Z3568⟩,⟨Z799,Z1581,(R (R Z2699 u100 100) u124 124),Z3876⟩,⟨(R Z991 u28 28),(R u37 Z1913 37),(R u57 Z2919 57),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3993,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1004 92),(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z339 7),Z4069,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1212,(R u37 Z2285 37),Z3258⟩,⟨⟨Z635,(R Z4145 u126 126),Z635,Z635⟩,Z1478,(R Z2482 u108 108),Z3575⟩,⟨Z804,Z1589,(R u37 Z2712 37),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4013 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R Z2032 u56 56),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z424 65),Z4089,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1244 57),Z2341,Z3321⟩,⟨⟨Z687,(R Z4167 u126 126),Z687,Z687⟩,Z1502,(R u121 Z2532 121),Z3661⟩,⟨Z878,(R u92 Z1639 92),Z2786,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4030 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1126,(R u44 Z2118 44),(R u121 Z3038 121)⟩,⟨⟨(R u76 Z478 76),(R Z4107 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,(R (R Z1311 u28 28) u58 58),(R Z2378 u126 126),Z3397⟩,⟨(R u7 Z722 7),Z1520,Z2592,Z3763⟩,⟨Z906,Z1734,Z2839,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4048 u126 126),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1169 71),(R Z2217 u108 108),(R u121 Z3150 121)⟩,⟨⟨Z545,(R Z4125 u56 56),Z545,Z545⟩,(R u92 Z1421 92),Z2420,Z3512⟩,⟨(R Z780 u12 12),Z1558,Z2651,Z3833⟩,⟨Z952,(R u37 Z1882 37),Z2896,(R Z3976 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,(R u101 Z1940 101),(R u121 Z2932 121)⟩,⟨⟨Z360,Z4073,Z360,Z360⟩,Z1221,(R u101 Z2310 101),Z3262⟩,⟨⟨Z644,(R Z4149 u56 56),Z644,Z644⟩,Z1487,(R Z2486 u108 108),Z3591⟩,⟨(R u65 Z840 65),Z1594,(R u101 Z2736 101),Z3898⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4018,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1098,Z2057,(R u121 Z2982 121)⟩,⟨⟨Z450,Z4093,Z450,Z450⟩,(R u57 Z1251 57),Z2348,Z3328⟩,⟨Z699,Z1507,Z2554,Z3670⟩,⟨Z884,(R u37 (R u1 Z1666 1) 37),Z2798,Z3919⟩⟩,⟨⟨⟨Z153,Z4035,Z153,Z153⟩,(R u7 Z1132 7),(R u44 Z2130 44),(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z483,(R (R Z4112 u100 100) u126 126),Z483,Z483⟩,(R u92 Z1325 92),Z2382,Z3449⟩,⟨(R u71 Z742 71),Z1532,Z2607,Z3780⟩,⟨Z910,Z1758,Z2847,Z3938⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4055,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),(R Z2221 u108 108),(R Z3183 u58 58)⟩,⟨⟨(R u92 (R u76 Z584 76) 92),Z4131,(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z584 76) 92)⟩,(R u92 (R u76 Z1428 76) 92),Z2432,Z3545⟩,⟨(R u76 Z790 76),Z1563,(R u60 Z2661 60),Z3854⟩,⟨Z964,(R u101 Z1892 101),Z2904,Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z368 71),Z4078,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1226,(R u101 Z2317 101),Z3300⟩,⟨⟨Z656,(R Z4154 u56 56),Z656,Z656⟩,Z1494,(R u57 Z2493 57),Z3614⟩,⟨(R u65 Z851 65),Z1604,Z2758,Z3903⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4022 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1108,(R u57 Z2067 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z460,(R Z4099 u126 126),Z460,Z460⟩,(R u121 Z1274 121),Z2356,Z3339⟩,⟨Z703,Z1512,(R Z2566 u58 58),Z3745⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),(R Z2805 u126 126),Z3923⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4039,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u7 Z1141 7),(R Z2164 u108 108),(R u57 Z3110 57)⟩,⟨⟨(R Z515 u12 12),Z4116,(R Z515 u12 12),(R Z515 u12 12)⟩,(R Z1362 u28 28),Z2404,Z3473⟩,⟨(R u71 Z751 71),(R Z1549 u126 126),Z2641,Z3789⟩,⟨Z919,Z1787,Z2856,Z3967⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4060,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1187,(R u60 (R u44 Z2231 44) 60),(R Z3233 u64 64)⟩,⟨⟨Z602,Z4135,Z602,Z602⟩,(R u92 (R u76 Z1437 76) 92),(R u44 Z2442 44),Z3563⟩,⟨(R u76 Z796 76),Z1568,Z2677,Z3873⟩,⟨Z971,(R u101 (R Z1904 u69 69) 101),Z2909,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4009,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1064,(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z387,Z4085,Z387,Z387⟩,Z1233,Z2329,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z678,(R Z4160 u126 126),Z678,Z678⟩,Z1498,(R u121 Z2519 121),Z3619⟩,⟨Z869,Z1614,Z2773,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4026,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1121,(R u121 Z2102 121),(R u57 Z3012 57)⟩,⟨⟨Z472,(R Z4103 u100 100),Z472,Z472⟩,(R u121 Z1280 121),Z2368,Z3385⟩,⟨(R u7 Z713 7),Z1516,Z2588,Z3755⟩,⟨Z901,Z1712,Z2833,Z3927⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,(R u71 Z1161 71),Z2168,(R u121 Z3142 121)⟩,⟨⟨(R u76 Z526 76),Z4120,(R u76 Z526 76),(R u76 Z526 76)⟩,(R Z1366 u28 28),Z2412,Z3505⟩,⟨Z768,Z1554,Z2645,Z3823⟩,⟨Z943,(R u44 Z1833 44),Z2888,Z3972⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4065,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1205 u56 56),(R u60 (R u44 Z2240 44) 60),Z3240⟩,⟨⟨(R Z621 u5 5),Z4140,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1470,Z2464,Z3569⟩,⟨Z800,Z1582,Z2700,Z3877⟩,⟨(R Z992 u28 28),(R u101 Z1932 101),(R u57 Z2920 57),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R u101 Z1937 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z340 7),Z4070,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1215,(R u37 Z2291 37),Z3259⟩,⟨⟨Z637,Z4146,Z637,Z637⟩,Z1479,(R Z2483 u108 108),Z3577⟩,⟨Z811,Z1590,(R u37 Z2716 37),Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4015 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1077,Z2051,(R u121 Z2945 121)⟩,⟨⟨Z436,Z4090,Z436,Z436⟩,(R u57 Z1245 57),Z2343,Z3322⟩,⟨Z688,Z1504,Z2541,Z3663⟩,⟨Z879,(R u92 Z1650 92),Z2791,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4032 u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1127,(R u44 Z2121 44),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z479 76),(R Z4108 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,(R (R Z1312 u28 28) u58 58),(R Z2379 u126 126),Z3412⟩,⟨(R u7 Z723 7),Z1528,Z2593,Z3764⟩,⟨Z907,Z1755,Z2841,(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4049,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1171 71),(R Z2218 u108 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R Z4128 u126 126),(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,(R u92 Z1422 92),Z2424,Z3515⟩,⟨(R u76 Z785 76),Z1559,(R u60 Z2655 60),Z3835⟩,⟨Z956,(R u37 Z1885 37),Z2899,(R Z3978 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u101 Z1941 101),(R u121 Z2933 121)⟩,⟨⟨(R u71 Z361 71),Z4074,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1222,(R u101 Z2311 101),Z3263⟩,⟨⟨(R Z647 u69 69),(R Z4151 u126 126),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1489,(R Z2487 u108 108),Z3593⟩,⟨(R u65 Z843 65),Z1595,(R u101 Z2742 101),Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4019,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1103,(R Z2058 u100 100),Z2999⟩,⟨⟨Z457,Z4094,Z457,Z457⟩,(R u121 Z1268 121),Z2349,Z3331⟩,⟨Z700,Z1509,(R Z2562 u58 58),Z3690⟩,⟨Z887,(R u37 (R u1 Z1672 1) 37),(R Z2801 u126 126),Z3920⟩⟩,⟨⟨⟨Z154,Z4036,Z154,Z154⟩,(R u7 Z1135 7),(R u44 Z2132 44),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z484,(R Z4113 u100 100),Z484,Z484⟩,Z1339,Z2385,Z3458⟩,⟨(R u71 Z745 71),Z1534,Z2615,Z3783⟩,⟨Z911,(R Z1760 u100 100),Z2850,Z3960⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4056,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1177,Z2222,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u92 (R u76 Z586 76) 92),Z4132,(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,(R u92 Z1431 92),Z2434,Z3547⟩,⟨(R u76 Z791 76),Z1564,(R u60 Z2662 60),Z3861⟩,⟨Z968,(R u101 Z1898 101),Z2906,Z3982⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4005 u100 100),Z35,Z35⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z369 71),(R Z4079 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1227,(R u101 Z2320 101),Z3310⟩,⟨⟨Z661,(R Z4156 u126 126),Z661,Z661⟩,Z1495,(R u57 Z2499 57),Z3615⟩,⟨Z859,Z1605,Z2762,Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1109,(R u121 Z2093 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z462 u12 12),(R Z4100 u126 126),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u121 Z1276 121),Z2359,Z3341⟩,⟨Z704,Z1513,(R Z2567 u58 58),Z3746⟩,⟨Z895,(R u101 (R u65 Z1698 65) 101),Z2806,Z3924⟩⟩,⟨⟨⟨Z284,Z4040,Z284,Z284⟩,(R u7 Z1145 7),(R Z2165 u108 108),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z520 76),Z4117,(R u76 Z520 76),(R u76 Z520 76)⟩,(R Z1363 u28 28),Z2408,Z3488⟩,⟨Z754,(R Z1550 u126 126),Z2642,Z3810⟩,⟨Z922,(R Z1813 u100 100),Z2857,(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4061 u56 56),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1193,(R u44 Z2234 44),(R Z3234 u64 64)⟩,⟨⟨Z605,(R Z4136 u56 56),Z605,Z605⟩,(R (R u92 Z1442 92) u124 124),(R u44 Z2448 44),Z3564⟩,⟨(R u76 Z797 76),Z1569,Z2680,Z3874⟩,⟨Z974,Z1905,Z2910,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4010,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1067,(R u101 (R u71 Z1999 71) 101),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z389 1),Z4086,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1235,Z2332,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z682,Z4161,Z682,Z682⟩,Z1499,(R u121 Z2523 121),Z3620⟩,⟨Z873,(R (R Z1628 u28 28) u64 64),(R Z2776 u56 56),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4027,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1123,(R u121 Z2106 121),(R u57 Z3014 57)⟩,⟨⟨Z473,(R Z4104 u100 100),Z473,Z473⟩,Z1282,Z2370,Z3386⟩,⟨(R u7 Z714 7),Z1517,Z2589,Z3756⟩,⟨Z902,Z1724,Z2834,Z3928⟩⟩,⟨⟨⟨Z290,Z4044,Z290,Z290⟩,(R u71 Z1163 71),(R Z2169 u108 108),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z529 76),Z4122,(R u76 Z529 76),(R u76 Z529 76)⟩,(R u92 Z1369 92),Z2414,Z3506⟩,⟨Z772,Z1555,Z2646,Z3824⟩,⟨Z944,(R u37 Z1873 37),Z2889,Z3973⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4066,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1206 u56 56),(R u44 (R Z2245 u12 12) 44),Z3247⟩,⟨⟨(R Z625 u5 5),Z4141,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1472,Z2465,Z3570⟩,⟨(R u76 Z801 76),Z1583,(R u37 Z2703 37),Z3878⟩,⟨(R Z994 u28 28),(R u101 Z1933 101),(R u57 Z2922 57),Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
