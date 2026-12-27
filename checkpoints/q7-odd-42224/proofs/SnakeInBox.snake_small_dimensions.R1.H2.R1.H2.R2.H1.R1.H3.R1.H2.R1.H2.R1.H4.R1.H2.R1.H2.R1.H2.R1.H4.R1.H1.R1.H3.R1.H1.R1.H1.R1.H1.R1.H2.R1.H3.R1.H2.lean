import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2192087 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 102816082649251) (lf 105785658228184424664121374) (lf 13087719478)) (node (lf 3288473609) (lf 106115288719513) (lf 13503584176538449985582) (lf 17047347326)) (node (lf 101715094446217) (lf 1728707) (lf 1810621) (lf 101715094446217)) (node (lf 123708011454609) (lf 51132995510293) (lf 15436144742) (lf 123708011454609))) (node (node (lf 4630814725) (lf 35737416622125) (lf 123709890961617) (lf 117660227125306)) (node (lf 5704425491) (lf 9224218816401005428890) (lf 1007667) (lf 5704425491)) (node (lf 120409073885339) (lf 98530627489893313900199942) (lf 3252619) (lf 120409073885339)) (node (lf 6778331173) (lf 122610110881943) (lf 10201366552) (lf 6778331173))) (node (node (lf 1237127) (lf 3959873587) (lf 57181383442468) (lf 13422362691)) (node (lf 954846693886673028) (lf 140200686117051) (lf 2056371) (lf 954846693886673028)) (node (lf 2080595991) (lf 12175328519692063703106) (lf 3211591) (lf 2080595991)) (node (lf 100616656707747) (lf 123709622395033) (lf 126454307012636) (lf 100616656707747))) (node (node (lf 7379382255801213173892) (lf 34638307680279) (lf 1908841) (lf 116561655005256)) (node (lf 100615985488019) (lf 1581121) (lf 17114783959) (lf 100615985488019)) (node (lf 53330676293657) (lf 123709085524113) (lf 12483354682) (lf 53330676293657)) (node (lf 92919941079177) (lf 51132995575837) (lf 12214255660) (lf 92919941079177)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 140202833862871) (lf 116560447045686)) (node (lf 10805715081) (lf 101717040758936) (lf 140203773452463) (lf 126458065109076)) (node (lf 7969714099905612644488) (lf 55530505183301) (lf 140204310388927) (lf 7969714099905612644488)) (node (lf 11208532131) (lf 50583239688212) (lf 92369177608216) (lf 11208532131))) (node (node (lf 10000375941) (lf 106114751783081) (lf 1013431976714764448) (lf 139650460008506)) (node (lf 5704458261) (lf 12685107357) (lf 549504032302579762) (lf 5704458261)) (node (lf 837756402579759250) (lf 8486466157489704943750) (lf 3211529) (lf 837756402579759250)) (node (lf 6778298373) (lf 9076770979996205891734) (lf 10469343260) (lf 6778298373))) (node (node (lf 22541666164741) (lf 12282388643) (lf 1892455) (lf 14228676692)) (node (lf 30238247673875) (lf 140200686117039) (lf 9224480056518695862450) (lf 30238247673875)) (node (lf 12819112095) (lf 1695823) (lf 3342667) (lf 12819112095)) (node (lf 127005875314855) (lf 1794139) (lf 102265856147496) (lf 127005875314855))) (node (node (lf 9664831620) (lf 531454995955236886) (lf 7047274569) (lf 126457259802696)) (node (lf 7895918115861830975622) (lf 106115691421857) (lf 16577650871) (lf 7895918115861830975622)) (node (lf 106113677910169) (lf 1728595) (lf 13422362631) (lf 106113677910169)) (node (lf 128104447402121) (lf 14832853205) (lf 1597484) (lf 128104447402121)))) (node (node (node (lf 1597587) (lf 12819243183) (lf 140202699612319) (lf 126456051843126)) (node (lf 7674638256168252833928) (lf 549473243359494170) (lf 1958065) (lf 126458199326806)) (node (lf 7969822190145161560200) (lf 55531042086981) (lf 1148555359906676926) (lf 7969822190145161560200)) (node (lf 1351717) (lf 9002984002601856041108) (lf 105563317338136) (lf 1351717))) (node (node (lf 13221666949) (lf 12953460905) (lf 1859683) (lf 12885549120)) (node (lf 83418980732527781374738436) (lf 35738356244535) (lf 2007251) (lf 83418980732527781374738436)) (node (lf 144131132739452940) (lf 468418346611163144) (lf 3260687) (lf 144131132739452940)) (node (lf 11275640964) (lf 119311441764553) (lf 13087506460) (lf 11275640964))) (node (node (lf 79790579942186610048679940) (lf 837769598262853778) (lf 4353927054535982366758) (lf 15033983072)) (node (lf 47832447000599) (lf 140200551866551) (lf 974951) (lf 47832447000599)) (node (lf 14966579355) (lf 909391) (lf 3252619) (lf 14966579355)) (node (lf 6715398561535624495238) (lf 16846151899) (lf 11274936360) (lf 6715398561535624495238))) (node (node (lf 1187975) (lf 135802505322647) (lf 7047258153) (lf 14362001487)) (node (lf 17593863946260) (lf 869299194305118368) (lf 8255135803) (lf 17593863946260)) (node (lf 106113677893785) (lf 14430150867) (lf 14227767303) (lf 106113677893785)) (node (lf 8560118009301034123428) (lf 123709890928797) (lf 14227767340) (lf 8560118009301034123428)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 9371950412022486253726) (lf 109963645616186)) (node (lf 7748434236364146507923) (lf 7010609527555859234970) (lf 1712305) (lf 139653010145376)) (node (lf 87421711769747) (lf 109964384813188) (lf 794689) (lf 87421711769747)) (node (lf 6778298403) (lf 531476438915366982) (lf 13892780056) (lf 6778298403))) (node (node (lf 188423) (lf 450611) (lf 7181492323) (lf 123158187999296)) (node (lf 117108525703317) (lf 96114251527134608588390430) (lf 2023635) (lf 117108525703317)) (node (lf 103914386137229) (lf 8560226109437932765320) (lf 3211559) (lf 103914386137229)) (node (lf 56628540137507) (lf 119311441666201) (lf 116558702215196) (lf 56628540137507))) (node (node (lf 110511187370117) (lf 3355738132) (lf 8781695141208057757862) (lf 17046683715)) (node (lf 118207768879251) (lf 140200551833759) (lf 7986798679) (lf 118207768879251)) (node (lf 1318945) (lf 1958095) (lf 11275395112) (lf 1318945)) (node (lf 468396903785332744) (lf 53332555817045) (lf 123156577386536) (lf 468396903785332744))) (node (node (lf 1433735) (lf 9076626847213796245654) (lf 15638257833) (lf 819279)) (node (lf 88520954929301) (lf 581699) (lf 17114816731) (lf 88520954929301)) (node (lf 123708011454621) (lf 14430134419) (lf 15033171975) (lf 123708011454621)) (node (lf 8560118009301034107016) (lf 53332690034775) (lf 15435874348) (lf 8560118009301034107016))))) (node (node (node (node (lf 1106053) (lf 11678343330) (lf 123710025195735) (lf 109963377180726)) (node (lf 9731940489) (lf 101717107875993) (lf 17114718439) (lf 117661971955796)) (node (lf 119307280490633) (lf 1859779) (lf 137455329837244) (lf 119307280490633)) (node (lf 7084274890716363292816) (lf 50583239802948) (lf 17046683655) (lf 7084274890716363292816))) (node (node (lf 10000343173) (lf 35737416605737) (lf 123709890961569) (lf 123157785346106)) (node (lf 15944596496389) (lf 9224227823600260169882) (lf 811091) (lf 15944596496389)) (node (lf 102815008776339) (lf 127008023060679) (lf 3326211) (lf 102815008776339)) (node (lf 3020201989) (lf 9076798002144061571270) (lf 126454038577176) (lf 3020201989))) (node (node (lf 1368199) (lf 3691405331) (lf 468429893160960036) (lf 13423370312)) (node (lf 954848892909928580) (lf 106115691372719) (lf 1859795) (lf 954848892909928580)) (node (lf 4228112411) (lf 1794255) (lf 3342663) (lf 4228112411)) (node (lf 127004935774371) (lf 1008925627905638600) (lf 139648446742556) (lf 127004935774371))) (node (node (lf 7379454317793297612932) (lf 30239992635415) (lf 7047274597) (lf 117661166649416)) (node (lf 118209782145171) (lf 35738289045536) (lf 17114783927) (lf 118209782145171)) (node (lf 88521357631641) (lf 14027399313) (lf 12885426183) (lf 88521357631641)) (node (lf 128104447402149) (lf 123709890978005) (lf 12482723884) (lf 128104447402149)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 123710025162911) (lf 117659958689846)) (node (lf 14026940553) (lf 105565532782744) (lf 1144045712428351662) (lf 139652204838996)) (node (lf 7969822190145161576596) (lf 55531042054213) (lf 1148555360443678942) (lf 7969822190145161576596)) (node (lf 11476967587) (lf 9003002018649834406084) (lf 10200907800) (lf 11476967587))) (node (node (lf 11074117765) (lf 11879702697) (lf 1013431976714698912) (lf 12885450816)) (node (lf 1946329093) (lf 12953559197) (lf 2023669) (lf 1946329093)) (node (lf 981871590655615122) (lf 1646665) (lf 3227913) (lf 981871590655615122)) (node (lf 88255274378863047984037892) (lf 9076798002144061472918) (lf 100066027552796) (lf 88255274378863047984037892))) (node (node (lf 40133852209157) (lf 12282388627) (lf 4353927054535982596166) (lf 14362001475)) (node (lf 47830433718291) (lf 140200686117023) (lf 2007253) (lf 47830433718291)) (node (lf 14966595743) (lf 663631) (lf 3277151) (lf 14966595743)) (node (lf 100617059360931) (lf 14967087323) (lf 105564391079976) (lf 100617059360931))) (node (node (lf 10470162573) (lf 105015642841255) (lf 7047274537) (lf 139651399532616)) (node (lf 7896026205551422750854) (lf 106115691389089) (lf 974953) (lf 7896026205551422750854)) (node (lf 123705863954585) (lf 5839167571) (lf 13422878792) (lf 123705863954585)) (node (lf 97318121808009) (lf 121510733455517) (lf 13422362668) (lf 97318121808009)))) (node (node (node (lf 1597603) (lf 16040468655) (lf 140202699579551) (lf 139650191573046)) (node (lf 1204243) (lf 549473243359428634) (lf 16040927409) (lf 139652339056726)) (node (lf 1269787) (lf 55531042021381) (lf 1148553160883421374) (lf 1269787)) (node (lf 24741763391523) (lf 9003002017000365523092) (lf 13087473688) (lf 24741763391523))) (node (node (lf 13221798021) (lf 11879653521) (lf 6913040483) (lf 13893107776)) (node (lf 86321931657363) (lf 35738356211743) (lf 2007219) (lf 86321931657363)) (node (lf 103914654638235) (lf 128107668906183) (lf 3326223) (lf 103914654638235)) (node (lf 1368103) (lf 119311441764505) (lf 109961632350236) (lf 1368103))) (node (node (lf 79791760605864921497911300) (lf 3355738132) (lf 131407143526599) (lf 819267)) (node (lf 47832446984211) (lf 140200551866543) (lf 974935) (lf 47832446984211)) (node (lf 12819095703) (lf 1712335) (lf 3187075) (lf 12819095703)) (node (lf 8486322024707295297670) (lf 14967070875) (lf 13892911144) (lf 8486322024707295297670))) (node (node (lf 1302673) (lf 7010591510958326464662) (lf 57731139051561) (lf 14362992726)) (node (lf 13745371906056) (lf 869299194305052832) (lf 2089211) (lf 13745371906056)) (node (lf 123705863938201) (lf 14698586323) (lf 14228185172) (lf 123705863938201)) (node (lf 8560081976655523119240) (lf 15101304989) (lf 14362001452) (lf 8560081976655523119240)))) (node (node (node (lf 2483101701) (lf 16040583343) (lf 1843297) (lf 12482895930)) (node (lf 1220629) (lf 9224227824150620029098) (lf 130857454665904) (lf 15435874404)) (node (lf 102815008792731) (lf 116561454579844) (lf 3162371) (lf 102815008792731)) (node (lf 3020234789) (lf 531476438915366934) (lf 116558433779736) (lf 3020234789))) (node (node (lf 319495) (lf 483379) (lf 6913024035) (lf 12885721152)) (node (lf 117108257235077) (lf 106115691405495) (lf 2023603) (lf 117108257235077)) (node (lf 8117414157133615939732) (lf 8560262138234951729288) (lf 3227943) (lf 8117414157133615939732)) (node (lf 56628540203047) (lf 123709622493385) (lf 117658213859356) (lf 56628540203047))) (node (node (lf 92919001391241) (lf 3355738132) (lf 9076843046387410583718) (lf 17047249022)) (node (lf 100615985504407) (lf 7084410014100092207262) (lf 7986798647) (lf 100615985504407)) (node (lf 35736342732825) (lf 1712209) (lf 360455) (lf 35736342732825)) (node (lf 468400752277372936) (lf 51133398294557) (lf 11275108392) (lf 468400752277372936))) (node (node (lf 1433759) (lf 9076653869361651826838) (lf 128108608430249) (lf 1695844)) (node (lf 88520954929289) (lf 811075) (lf 17114816699) (lf 88520954929289)) (node (lf 106113677861009) (lf 14698569875) (lf 15033491552) (lf 106113677861009)) (node (lf 32438747504683) (lf 69825498701915) (lf 17046683692) (lf 32438747504683))))) (node (node (node (node (lf 1204357) (lf 26941055082509) (lf 140202833862875) (lf 12214460470)) (node (lf 10805715085) (lf 106115288604825) (lf 16040911023) (lf 123159530176596)) (node (lf 119309428007061) (lf 1613893) (lf 2089087) (lf 119309428007061)) (node (lf 1335331) (lf 50583239802900) (lf 17046757502) (lf 1335331))) (node (node (lf 11074084997) (lf 26941055115281) (lf 123709622460577) (lf 12483067962)) (node (lf 1946361877) (lf 106115557187741) (lf 811059) (lf 1946361877)) (node (lf 120409073901723) (lf 7896134315035445444742) (lf 3350935) (lf 120409073901723)) (node (lf 6778363941) (lf 8191327264458147414166) (lf 139648178307096) (lf 6778363941))) (node (node (lf 1630343) (lf 3959840803) (lf 55531914428452) (lf 1695811)) (node (lf 954848893111279748) (lf 106115691372703) (lf 1859763) (lf 954848893111279748)) (node (lf 10805829787) (lf 1794243) (lf 3195211) (lf 10805829787)) (node (lf 100617059377319) (lf 977398781112287384) (lf 11274649640) (lf 100617059377319))) (node (node (lf 7379454317793767399558) (lf 531458844581576742) (lf 57731273498697) (lf 123158724870216)) (node (lf 118209782210711) (lf 106115691421881) (lf 16577781975) (lf 118209782210711)) (node (lf 106113677910173) (lf 15101206673) (lf 12886007872) (lf 106113677910173)) (node (lf 101716705222823) (lf 15101305051) (lf 12885426220) (lf 101716705222823)))) (node (node (node (lf 1335431) (lf 11879702699) (lf 140202833862815) (lf 123157516910646)) (node (lf 11879587985) (lf 279255615845777434) (lf 1958121) (lf 123159664394326)) (node (lf 7969822186296669536392) (lf 46734143692805) (lf 1148555360443678910) (lf 7969822186296669536392)) (node (lf 11476983971) (lf 8117540287063797563540) (lf 100065759117336) (lf 11476983971))) (node (node (lf 13221601413) (lf 12953460911) (lf 1013431976446263456) (lf 13087801408)) (node (lf 5704491029) (lf 105565801365660) (lf 2056437) (lf 5704491029)) (node (lf 981886983952629915) (lf 40136939708425) (lf 3162383) (lf 981886983952629915)) (node (lf 11275640994) (lf 9076798001593970114710) (lf 102265050841116) (lf 11275640994))) (node (node (lf 22541666230281) (lf 12550824099) (lf 4353927054535982596134) (lf 14362894422)) (node (lf 30238650343447) (lf 105015911309487) (lf 2023543) (lf 30238650343447)) (node (lf 10671579287) (lf 647239) (lf 3244399) (lf 10671579287)) (node (lf 127005875298467) (lf 14832853147) (lf 13087604776) (lf 127005875298467))) (node (node (lf 10470137988) (lf 105015642841239) (lf 57731273269289) (lf 14227767375)) (node (lf 1253401) (lf 7121298999747529801888) (lf 8523833403) (lf 1253401)) (node (lf 123708011454623) (lf 5704933395) (lf 1695751) (lf 123708011454623)) (node (lf 128104984289445) (lf 14832853149) (lf 647212) (lf 128104984289445)))) (node (node (node (lf 873787397950718084) (lf 11745452199) (lf 8265145767599913156766) (lf 105565599039546)) (node (lf 10134659219) (lf 549471593488007194) (lf 1908945) (lf 15033204832)) (node (lf 32437673631771) (lf 117111478853765) (lf 1040481) (lf 32437673631771)) (node (lf 55528088969251) (lf 9003002018649834291348) (lf 109961363914776) (lf 55528088969251))) (node (node (lf 7231862348606289805445) (lf 12953460881) (lf 7181475939) (lf 116561118134336)) (node (lf 117108257235091) (lf 69823350956087) (lf 2056439) (lf 117108257235091)) (node (lf 103914386186389) (lf 128107668971721) (lf 3178773) (lf 103914386186389)) (node (lf 30239321546787) (lf 123709622509769) (lf 10469629980) (lf 30239321546787))) (node (node (lf 92918464454789) (lf 409636) (lf 9076870068535266394310) (lf 1597540)) (node (lf 47832447049751) (lf 140200551866527) (lf 974903) (lf 47832447049751)) (node (lf 14966579351) (lf 1695943) (lf 3219847) (lf 14966579351)) (node (lf 1384489) (lf 9224371956933029675162) (lf 116559507521576) (lf 1384489))) (node (node (lf 1433745) (lf 9076653869361651925158) (lf 7047028777) (lf 15033172047)) (node (lf 17593863946248) (lf 869299194036617376) (lf 2056411) (lf 17593863946248)) (node (lf 106113677893777) (lf 14295916691) (lf 14362001415) (lf 106113677893777)) (node (lf 8560118005452542083208) (lf 14832803997) (lf 15033172012) (lf 8560118005452542083208)))) (node (node (node (lf 2483200005) (lf 1450033) (lf 123710025212065) (lf 13893058618)) (node (lf 1677893651) (lf 9224227824150620029082) (lf 974947) (lf 17046683748)) (node (lf 120407194837147) (lf 1630279) (lf 3195139) (lf 120407194837147)) (node (lf 24741763391493) (lf 531472590289027094) (lf 117657945423896) (lf 24741763391493))) (node (node (lf 581639) (lf 417827) (lf 15504007331) (lf 126456722931776)) (node (lf 702645114753925252) (lf 106115691405487) (lf 2056419) (lf 702645114753925252)) (node (lf 8117414157133615939724) (lf 8560262142083443769480) (lf 3244351) (lf 8117414157133615939724)) (node (lf 88858040197222780681601030) (lf 123709622493337) (lf 123155772080156) (lf 88858040197222780681601030))) (node (node (lf 110512261177481) (lf 294932) (lf 9076870068535266164902) (lf 13422420040)) (node (lf 118208171548823) (lf 9371810785588751483038) (lf 7986667575) (lf 118208171548823)) (node (lf 53328528777241) (lf 53331750395977) (lf 1105964) (lf 53328528777241)) (node (lf 468400752277356552) (lf 53332555767885) (lf 126455112319016) (lf 468400752277356552))) (node (node (lf 927837191354318982) (lf 9076653868811560468630) (lf 15638012073) (lf 15436734566)) (node (lf 119307817394327) (lf 1614019) (lf 16846119099) (lf 119307817394327)) (node (lf 123705863905425) (lf 1744981) (lf 819207) (lf 123705863905425)) (node (lf 32438613270563) (lf 69825498701911) (lf 102266795671606) (lf 32438613270563))))) (node (node (node (node (lf 1335429) (lf 1433647) (lf 123710025195679) (lf 13893025846)) (node (lf 14026940557) (lf 105565532897432) (lf 17114718383) (lf 14227898452)) (node (lf 6789122479188201341064) (lf 46734412161093) (lf 140204578693311) (lf 6789122479188201341064)) (node (lf 2617548835) (lf 46734747664404) (lf 85772107743256) (lf 2617548835))) (node (node (lf 13221568645) (lf 35737416605713) (lf 1013431976714764496) (lf 126456320278586)) (node (lf 46731190542357) (lf 12953559227) (lf 679987) (lf 46731190542357)) (node (lf 120409073868947) (lf 8486430125394151096454) (lf 3178761) (lf 120409073868947)) (node (lf 55528357404677) (lf 9076798002144061571222) (lf 92369446043676) (lf 55528357404677))) (node (node (lf 1122313) (lf 12550856883) (lf 57181383196708) (lf 14227767363)) (node (lf 1237015) (lf 140200686117047) (lf 1728691) (lf 1237015)) (node (lf 10805829783) (lf 14631420098) (lf 3244363) (lf 10805829783)) (node (lf 127005338443943) (lf 1008925627905540248) (lf 100066832859176) (lf 127005338443943))) (node (node (lf 86321394720901) (lf 531458844581576726) (lf 57731273498665) (lf 13422592072)) (node (lf 6715326495144419672198) (lf 106115691421873) (lf 16577781943) (lf 6715326495144419672198)) (node (lf 123705863954589) (lf 1008921229322158224) (lf 1597575) (lf 123705863954589)) (node (lf 97318121824393) (lf 123709890977949) (lf 548908) (lf 97318121824393)))) (node (node (node (lf 1335443) (lf 11879702695) (lf 140202699612375) (lf 12214632502)) (node (lf 14027071633) (lf 549473243359494186) (lf 1958097) (lf 14362116182)) (node (lf 7969822190145161576584) (lf 55530236715013) (lf 1148555360443547838) (lf 7969822190145161576584)) (node (lf 12013854883) (lf 9003002018649834406036) (lf 102264782405656) (lf 12013854883))) (node (node (lf 11074183301) (lf 106114751733905) (lf 1013430876934635680) (lf 109964048269376)) (node (lf 5704425477) (lf 1564735) (lf 2007267) (lf 5704425477)) (node (lf 1286173) (lf 468418346611163204) (lf 3211535) (lf 1286173)) (node (lf 11074289796) (lf 123709622509781) (lf 105563585773596) (lf 11074289796))) (node (node (lf 40134926082057) (lf 12550824083) (lf 4353900032388126785574) (lf 15033172035)) (node (lf 47830836387863) (lf 105015911309471) (lf 1040503) (lf 47830836387863)) (node (lf 12819095707) (lf 778319) (lf 3285391) (lf 12819095707)) (node (lf 127005875364007) (lf 14967070931) (lf 109962437656616) (lf 127005875364007))) (node (node (lf 9961593105864873607174) (lf 105015642742935) (lf 7047258185) (lf 14228774996)) (node (lf 13745439023113) (lf 869299194305118384) (lf 8255266875) (lf 13745439023113)) (node (lf 88521223381137) (lf 6107619411) (lf 1695879) (lf 88521223381137)) (node (lf 6789194545579406164104) (lf 15101305045) (lf 1695788) (lf 6789194545579406164104)))) (node (node (node (lf 1089541) (lf 12819226795) (lf 9371954918371161129118) (lf 13087752250)) (node (lf 10403111059) (lf 105016045559963) (lf 1908913) (lf 126458870415456)) (node (lf 32437539397651) (lf 116561655931074) (lf 1040449) (lf 32437539397651)) (node (lf 55528357404707) (lf 1761367) (lf 10201194520) (lf 55528357404707))) (node (node (lf 73735) (lf 1466419) (lf 6778806307) (lf 117660629778496)) (node (lf 86321931657349) (lf 69823216705591) (lf 2023651) (lf 86321931657349)) (node (lf 103914654638229) (lf 8560262142083443769540) (lf 3178789) (lf 103914654638229)) (node (lf 56628540153895) (lf 123709622509721) (lf 13892812828) (lf 56628540153895))) (node (node (lf 92919001325701) (lf 409620) (lf 9076870068535266394278) (lf 15436636262)) (node (lf 100615582834835) (lf 140200551833775) (lf 8523800631) (lf 100615582834835)) (node (lf 14966841503) (lf 1827023) (lf 10201653272) (lf 14966841503)) (node (lf 468400752277372964) (lf 1810525) (lf 117659019165736) (lf 468400752277372964))) (node (node (lf 1302663) (lf 9076653869361651925142) (lf 15638257865) (lf 15034081376)) (node (lf 17593863929864) (lf 869298094524989600) (lf 2056379) (lf 17593863929864)) (node (lf 123705863938193) (lf 14698602707) (lf 14362402902) (lf 123705863938193)) (node (lf 8560118009301034123400) (lf 1826911) (lf 819244) (lf 8560118009301034123400)))) (node (node (node (lf 4630683653) (lf 26941189365801) (lf 123710025179297) (lf 116560715481146)) (node (lf 46731190509587) (lf 9224227824150619963546) (lf 974899) (lf 139653412798566)) (node (lf 120407060603027) (lf 56630687899719) (lf 3227907) (lf 120407060603027)) (node (lf 55528357437477) (lf 531476438915268630) (lf 123155503644696) (lf 55528357437477))) (node (node (lf 1122439) (lf 417811) (lf 57181383442500) (lf 139650862661696)) (node (lf 954848893111279762) (lf 106115691405471) (lf 2056403) (lf 954848893111279762)) (node (lf 8117414155484147122316) (lf 8560262142083443753096) (lf 3350935) (lf 8117414155484147122316)) (node (lf 88859811120685952352403462) (lf 119311307448473) (lf 10469802012) (lf 88859811120685952352403462))) (node (node (lf 110512261243017) (lf 1499191) (lf 9076870067985174806694) (lf 13893173320)) (node (lf 118209782161559) (lf 9371806279240076607646) (lf 17114783975) (lf 118209782161559)) (node (lf 53328528744465) (lf 15101206729) (lf 12214919222) (lf 53328528744465)) (node (lf 97318121824421) (lf 53332555767837) (lf 139649252048936) (lf 97318121824421))) (node (node (lf 1187857) (lf 106115288719529) (lf 1957999) (lf 17046683727)) (node (lf 101715631349909) (lf 1630403) (lf 2007229) (lf 101715631349909)) (node (lf 123708011454617) (lf 46734814781461) (lf 1106020) (lf 123708011454617)) (node (lf 58827831877675) (lf 69825498701855) (lf 105565330604086) (lf 58827831877675))))))
set_option maxRecDepth 524288 in
private def p2192087 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbf400a430386060052000c53f0001148e2a8853a8a3b155428e40018a460002389c2830e251ec63d887b68f1f00e43c7443985f610e23b4c4cf0ed11f9e23386ba8a4f00dc293473989ca1ce2383c2470e0d1e9623e87a48f230dcc3c84059877e016239dc4630e791cbe17f873a8e43091c39046ed84821cba240c27f0dd906fe01d81be837b00ec0de440186a21202190c34f0801014e01b805280a300dc028403d807a0c823d3c4790f4d084e1ac82128eaf0d5c3ab475589961d52030c03f00c1019601f806486cf0d4c1b340e9808203a2075c04101d5039e02080e683a3010c0e841d38086074a20bc357082d0c5e17e831686330bf418c441986ae106220ac35708290ca617f8328864b0bfc192448b86b2122a193c2ff064d018e01f80628d9b010436647e5858e0bd23f1c43308991f8620484288a630dac068839a80df14c4037451d8a3a00023efc1b703b1079613e81e505151bd604686f48aa712f422b4537894a110228dc0e304ed06ae00081ab0a36154c29b47dd88821f6e25282588fb3016c28981110faf00a403647d589d2039413b47cb8982143a3d4c0df07491e2e30e87a88e9702a43c5411b854a046c3e5418f831e13222a7c2c10a210dfe1bf8382823713ec16082a5045a1d1408d8299053a093410143ab80ea01cc16f43a5874a12e41d545318a9e14c214fc4830e961e7a14cc29f09820a623bec4cf0ef91f4e0c881f28fa306842fb47cf84721d823e6c4d309aa182a3dbc7b7068d0c6e17e831a8f970b0417947c988ee120c24d47c7850a0bda3e2c2390d790dfe251837f08851c4e13b827501b61c4a3e1c02f01851dbe267876e8f830b14161807c8f7f0a942d547bd86b20d5c30385d30cfa144415787608f7706940cd85da8f7308e436147b785fa0bfc19b46eb845e1baa3dac2d705b201f23d9c0df021d144e02d80908a23144c25a85108f630d641a9849a8f5f127c12b47ad8906142a3d5c23105e91ea62b0807c8f4f12ac25781c7090a115a3d2c2330f4701740fb43f986de0fe41cc47a180be07da295c5510a551e7e26f848308a91bbe13f86ee8f3b0ea41d58377082d15260568385870a095a1a0c54906811e5e12087968f3708ec12b4799847209a23cbc2b10f111e561fa838e8f27029412b479187d20f52379c27904ee08643794395814a03da1c6c38d09620e5221cc43908761aa23c7c0cd01921ada3c6c1a10e011dee185877a8f1709641c2c4a707091e2606884dd04cd1e1e18f844e8f0b08ec129c1a104a51e0e0e482748f030dac1c2477f81c609e23bec4d50c25151e2a383408ef710cc21f477981be0ea23bbc1b303ad1dd605683df07111dce22184a3070d1b9618586e487130c2c1c4477181be09da3b7c4d10d3d1db605483868ed703ec0f7454589e6196c34085448ed3134426a869f0c26037c3844767838209d23b2c23b0d8514b60b5852c8ec7037c13c476189b606dc132475f88ce06dc0eb412b85360a6427e814d02551d561f487548ebb02a412e41b1848e0aec14e41ad835a001c0d8475b879a04aa3acc17b045e0a1417a4757829614d6046807c81630004058851b0aa614d23aac3730725037606e83a68ea7100c1bb83a28ea30dcc1c5474f81760e4202cc059062a0cea3a6c4830392115a3a5c4bd0a191c36279870c8e93120c3a3c4f30a1516de1af84268b6316dc2d883468e8b08d4116807c8e870d8c03e4213811a084c03e474181be0c8c1d4473f8476095239ec43308811cee194847b06491ce619187090986116a39bc36b07351cd6054873384ae129c1c3473189da0a3a397c4d7056e099a396c2d305aa01f2395c40909c2143a394c3f509960dc41c7472785520a7237dc2bd0df51c4614e82a102921c42392c2a90a051c8e16882768e43071416682728e3f132c38ec3f50556140a38dc3f302e60d7c1e0842e8e330b24165807c8e2f07dc0c481f88e2b070413c4713838a01f2388c21700f91c3e26884d30bba0c8c2eb470d89061432385c4fb05451c2619184e507511c1e13b8705896a0a72381c1c1049209e2380c23904b11bfe16384e30a191bf600a82fd05fe0cea37dc2bf00f91bbe0e286ef05861be625d827a8def070412482728deb0844379c14900f91bc6115807c8ddf0b0c13946ed845207140fb46eb845201f2374c1f903ee06240d746e786e60e3a372c36b070d1b8e27083a68dc30c8c22d46df8462179236ec3bf016a043236dc4330889192632480148db30d7c21746d786ea026230bc6170ac2005236ac3c102fe043a2a2c4f5068d14be03783410a5e15542a246d387ea140a368c3ef071d1b3e1b883a88d9b053404b80e68d9706dc22646c986e20e8a363c0b506ea0e3a296c17d00f9149e03780530a5a154c29346c582360a72299c4db089a1294134452580de149429946c383360952360c1a504a91afe0b6818100f91af60d082548d6b0d9421546b38d6a138c35946bb88661ae60cf84408d6f0004037851d0aaa14ba35ac6b50a1d148611d82390c320b44301451f8002148428f46b58d6a1ace30182390d651ad6168861904761ace12a85eb034a199a358c23904ad1abe16382d105591ab623186668d5701cc03a82da8d5300041a0851f0aa2151a353c3650466126a352c17702ce01f2351c479039207da0c5c18b04051a861cd84a704cd) (q (ReplayFast.packedGroup 6 0x225239ec4e90e791bce43a86f28e830ee43a0402584fe009214fc4df053d1da611d87928e0b1da4382412789fa049a232c4650ef51b4626586d0908f1384423477989d21de2397c72f0ef91be627486f8911b13a44464567808a159a194c04506510c9e0228326849f1a04004824e912f0f2c20c483f886611941ff479581721e523eac1b7107d1b860d285fa857b0f8c009424f8d02004c008855484070af40c582a0824f049c127800f000a1c1410182a0896f0aec1238274862711ec27381c906460c4c22d822f04521f52199c3ad06660e9a189c1c908f61b8426284b7039211ec1894895912220943e047d5898a1f52012c481038a08a444a802503e10c960228324912b01d403084808fab1f043ea807c91270e2c1c78031012a0c0a448c2ef05e208a40b2488f86320e4a446c37901c60eb23c3c46508661e1a445c27902a609d2245c48b0935222627d82d10a19221e0d285e4910b009c0f7488386320e4243ac041008609e2405c1f1004a07da3b3c2490ecd149e405839c812f025c43a4313910609d40fb805d0f81085e18985268407085c1014883807e010c0fb488185760bba43fc2bd04060a8243ec2c9090e143243dc35906ae142a43cc05f03f121de02e81f890eb053407446d1875e1b42439c40509f2143a011c10b0046043a438c24905fd1dfe05680a50b351be6125877e84e71be4139479d86e20ebc3ce4535828a14d222ec4e508f60c8c22e486f868e0044009830105fe173420484e1075a0e8c1db80e684a3004c128486d8336171a128c01100120d1c12887fc90d702b43c046d987761b6204ec1a1047e027412c4387870e128c21f486984721b0228fc4350a3d09ee142822f04521f0403e80db04f5219e06b86dc90cb069439d486381be13a41d986ce90b7137c42d4861834a20d242fc1a108e21102386c4f3108a137c386874505921d0a42ec47103421af4220485b89120b242864859834a097242bc1a104b920f61ef85488ac320f42b048558506036c087485385061a8a426c111028e04322b0c853109a18742b0825504ba08dc11c80a50bfa163c220846108e2118c2e486270506072402f84e704f207dc06d86f090a720f430c846f109a1102428c4df0e191af625286bc909f02b412b484d894a20f412a484b84aa1294221416582ea0592424c1a50c4905960b2807c8e871f2442287428f9705c43e34213858e138c17882ef0f96084a423c4090a15211624184df0a16055c28648438ec206dc252844c908308e412a483f89b6034418f839d094e09a241ec1a50bc520ee25c839090730554075481587ee205241bc0a504b920d629b82548f97051c0a587ca9067008c01781f490630c1421f47cb8f9609da3cec4cb07de1ada1d2c3a507521e7426381570fa920be1b8838a905b02ec1c88027021920ae1f4838e8e9f0c543a7482981a21e24253839a8a5f0684297482784721fc2062c4f507d2140a05fc0bf000a0312412c175045e0bda411c30b088d2086239830b0fb51d7e111875e8fb702a43ed481f82ba03c240ac8150a15207628e85410079063610a818c903706a412c418d831a080a378c2330de11f6e0d087db0342110a40cc35f067d1ade1c580a3871e00c418c40498092028c07b40cf8492092c17e40cb819e032c35b475f833e1d7a40bc4090d91205623f844a9027038c1bc87089023133c26986990cd61a4c1af83b5085d0db61b68386901f10d435c480d886a10fa405c4a3089d147e2a384370a3d0736273843d039a115a404c2410ec1065621b8194900f11c434341fb8cde07ea3f7c4f50b3200243f748058fa21f72401c4f50fe5156633d80130012156239bc4d30e6d06560ca84408fdf166427a87ee900308ec148401b83ae006c0ed47ff809e07623fec301060613223fdc0a90f3515462e98009002600442a847f9829a04f20fdc00903f51fce31987f28fa3066c3e8473d8e7a0ea21fdc61d07f51fde06380f28feb181c0098009002217a239ec0e5082e0e8a321c305088514be233873c87ff0c2c22143fb8012190a0afc3fb07fe14ba026c04d02be03da29fc5ef001214fa2acc0110ab11fce0098011001215923f8c0a904ad14fe00880130a7d1fbe00980110aad190e00980110c2d07ee0098642836b07ec35b4193836a064c0ec47ed833e077226bc4d704c91fae34a84710bb104060f9810103e11fa6256829c8f6f13f41ea4791874a0e9c27283268e17091c168870a8ed3093c12683448e5f133c3b781cd0aa91c1627e86490539196e12382d109f60a6a02ac0550121195e25d87048cab169c0d085be8ca308e4133464d8472099222cc459096e1172324c1270689190e00885728c5b0bf41c9460187721da22c9c4dd0a6100562bd80148aaf155c2c945e98abe18022b2c5650c5915ce2b986488b9b15dc321456b8b0217a22acc57f0b9915562c285548aa315642a8453f8aba14fa29dc56b0a7515be27a87908acf0d5439743478ade0d1a17fc04505fd0ca61aa8328864b0d54192432786aa0c9a01ec34d05f200f21a3c567068d004e0098346801300241a3401180220d1a00ac6510029164e2c980148c03180400a462d8c5a0052321c64d002917a632b80148b9b195400a45558cb600522a8c5cd002914fe2f480148a77190c00a4345868a005217fc2ff00290c06180801485fb) (ReplayFast.packedGroup 6 0x1c143e683b1858e21421abc4cf0d1615140b084cf09a61a4c34c876f0efa133426583570cd6013c0ae871d0b850d5e265837106ae0ec419184c910261cf412483e90ba61552382c323090611dc42d46d18906211a0b0c1610ee2134c36885d709a217742418705108d1b460b087710da21c42391c2470e451c4626986370812134431e84cd0e911b4636886d981521eba368c1610ee203b436c84d101da133427986d109a6198c23a804f0e2217ca36cc4d1099a13cc36c86d18812142c36880958996025236cc4d309a21a0c3e6869107760fbc23b885106be120c36c82d70f92109c44c87568da3120c344409589e610241b883af07de1b4437185d30a0610a404a813701791ed604a80bc82c3135426881610ee21ef42ea85dd0b8e02a43da879b0b911ef626a81610ee2127c3e087f10d0e1ef43edc1a10e7d1f06268868904a71a6c05482528f7b182430f87b585a221423cec4f30a051ca627d87288ef7004c29d4729848e13220b0c1610e1f172c28c85d882c3127c0b084d10e1322a412a416182c21c2431c86650fd6013c38885f48e131dc426984f3099a146431b84830a16103c3f941618ee213340b084d30e1e175c1b883b10746103c2a8416189961dec1b883b109a2058434d88a90ada094c1fa80a50b81058626a87710ef60ec41b884cb093e133419187090d92031c20787290fe6058434a81a10ada0fd42de8643814a09620b0c1610c851ca623084710c1e2144241826f08b1190e1b884cb093a03c404d80a50e520e442df86550c851dee24e84d310be1a3a3b8c4cf0bbe1db43b887130eda133c26986930da2026c3a24771899e1dc434584cf09a61a4c1da876f06460cdc182869d08e21f6a3b8c4cf09a61a4c1b883b509960fbc34e81a10ad91db6267863f0a321a623a2c69d04a7127c1294743815203c2022c041008a0ea2209c6a50a1e1434209872d890e01f2389c7130cd5084e10986fe8e33010402182728e27177c34e88210d151c460cd822303b91c3624184568e0b13e42a846fb8f761f442e2404980922092189c04906251bae02486ea857b012415e4535809214d213dc04904f51bd6024886e84a3012412846f380921dea378c0490e850e9602483a482cb01240b246bf80921c3235ec0490de1002602480088023012400840138092004a35dc0490f811ae602486f48d4b01243da468180921cb233ec0490e3119ee02487128cef0124379467380921d12296c0490a5919be02486be8cbf0124388464580921bea03ec04900f918ce02486a48c3b16a41f6853e8c0f17fc26d863c804f009c18c45ef855222822e9c38b00620e3a2ccc3d1099115b624f838f072b026c12c433788ee0d7c19b40cf871e00c4067435987ea0fa42d84357887a130c19183b10e121b2439e80410796224a1aac30b0ed90d4e056879a86930c1419c429d860a111a101c203053905760ae839486870c7c1cc432d897e0eb2126c0d704f1090e0cd825c82bf13a43b840f584820932024c6bd0ba619ec02486330bde067c33d846106aa0d64111873b0cfa075c35c81b30862117c26f84e70e09012633d86bd08c2174c322834906860d4c1ab853f033e090c44a86810d7619f423b865f104619bc0af88910f3a0fbc2d88673084e10ac1de81590b32013c3f680f50092065410f82250195057e0cf865f099e208c33784e70c8a15b41aa83590cee203c35c84470862128c184845f0366075c0ec821f044a013c196815f0b320e644318672848719ec0cf846103aa181c121861d0d011c163408607033e118430ec70508ee197c223830b0cde187428a86768c3b0fbc30e47058d7619f2121c87b09be090a30ec35306ae109c21583af077a056433987050b31090e30382430f7a090430e489586ae0d6445546bd8ba619ec1a98359093608742f7819f0d7a19ec2388777112922ae16385108ba7174c2f7835306b222b43198231093619ec23c88aa915b19ec2f785170d0221ec26f88aa90f713cc43d48ab90ca19f235ec73b0cf9153e35e86b884870d5c1ac854e8193090c0648268912305e41f9842a904b0a9441286fb112122a60d0869a900f201c2ea48a788120c92452c4a5093a0992450c4f70da7132c369489d84721e22382c0d11139135e09d813f010a01a2126c2b709ad06fe29c81be8237181c08d81750abe093437d88a4849b09344524299898221f2126c11b0abe181c0b2824d053208043fa88a10e09093609087f48237157c303824d0c26046c452c5fd0bc2183c44fc1a50e7d0936126889f114a04ec11a850505e61fd409083aa914b026c2f088590c1d21fe237880186160e1a126c5e11002026c12685fd0c1e08ec0d28258849b157c30386fb04991b16090813c849b157c30384f705e621fc3a2824d0d89200644f813b0226157c30388a50e8a0bcc15787190df6184c2fe84ed1001229644f813b023a1fd2451c4fd02420a72450c00710ff13dc3fa83ed0242140c259887f0539227e1f687f4856b1a7415a860e913b013c07a485b89be116422a84bd087a1bfc42d81d08fdb11cc3f647b782421eda44dc28500b6041a449c4af11251d062748740824f002c09346d186e21b4244cc043008a116244ac35506b21162350c4dd0d4120a626e88289087136c42140cb8072032a0afc34f02bd0c4e13f83129127130c449477b84fe))) (q (ReplayFast.packedGroup 6 0xe622b3c5150acd185e1ef87808c0313a406f810d0216022433b4243848616a22b5c4c704a61de22b3c5170c7114e635e81ee8a0f147429c81bc89d711a4356416380ae02dc0b7810702c601f2267c3010c5905be02d816f020d0c4e38c831304e513363ba863a89870fb409d43fd87fa1cda24fc49f0c7e145431c449f8a3211ce28b8698883b02b412e83a583421a521c4c5610c490dfe3cd861684f313d400440cf86160dfc1c44095816602dc2e6403f819e1a4426884d50c2202542d184cd04f20e94344869b007e0ee4334830b08de11cc0d285f8807f033c26884cd0d2202542d184d50c2209e43b7849f007e0f8e04d8256807f0a0c06f8507021a00fc02d8412874b0a0c06f83b310c60c9c02f86dd021a02ec12987150ad509e626880cf093e1c242ee40cf89aa025426680cf074a09e41f187cd0b1a171c2af80dd876e102424184790da213243538511097e086406e807c87c71334067827907c610740e484c8883b0f8c13c80cf09a60254266859d0506072424184790ace1a9c26285b687c709e41d280cf09a602542c485d701be10241db841c84f3033c26a84cd04f21f3424186f50fe909e606784f309aa0254261870509d60e9426984cd0db2037c3878283039209e437c84b3098e09243a084cf0c0214642b2800307c51b6631b85190d19130e2cf84c30a321642300c6850cca1a5418584730adb06942fa44cf81be0ecc431882d05fd130e382858c893b002400986d8883b1b8c25f86d0874b127c1c6c7d104a9058620787ae819f134c2678095099a1df42d28693019e05842ef40cf899e02542d284d30d26033c24e84cf012a169426986930efa037c2c284cd074a14b40e7869d08e206842398305071a1a2c185866b0c020c8c26184c708be086c13e438d899e134c349877d01be13341b883a7083a0e3407f80bb099e134c349877d01be133443180b504a61cbc13c449d899e134c34980950b4a1df426681610bbe1274067c3b307721a2c067866a82c3037c2c28283039211e40b087bc893b133c34e81a108e20e9404a85a509a61a4c3be80df0ada1a2c24e841b099e134c349877d0cd6204423b88130e720f94004872e874b133c04a85a509a61a4c3be80df0b0a13343e085df0506072423c816107491f06267869d0342127c12a47bd8df209e41248554874b0e941298278819f033c34e47ad85060724139479386c61f223b8c1c904f51cf60e4827b03ed1c760bd816900f9033e0d080ce8deb13e4207850a8de7071c03e46d98022155a364c0090de9141e26084bf04ee141c1d3466f8d7a1a8a244c4890acd16de43a86a50cf512761858473893a110a1ffc3ed049d0f8e23c816180ae0a0c0e4827304f21d1441986b9020d057602b8023021a1ae401781ee819f127423983fe812b127c04a84d1019e1fc434440e5876a10242db40cf812a134426a861102ba1dbc348840902c213341d783710d9201141d3832701ca11f41af86bd084e0f8c3d84095893e033c04a84d50fe2182204ac0cf0efa03b40ae80950f99132624184790991159e22f856708ad0af61f182bc8aa711e436c44c98aa6211a067c15d099a033c279866f0992058236cc48308b1033e2678545099e127c36c84cf09a61a4c2c2815d099a0fbc26583af06e2033c41785d3087a0bf440986b68db31fc4345466f88121eb20aec15d09a219bc36c421389e6084a337c4d502ba1cf433746d98db21a22337c6d90c11073615586f282bb05740e6866f09a2127c27984cb0e3a1e4c2e0469189a2134c348466f8cde07340ae84cd0e7a13cc265848310a2142c160840f04a11d1626281c908b6202c129466f839a05740b084cd0f9a0724163827f04ea13043b841cd89aa134c268815d02c213343a2863d0c6e17fc0e484f308f2120c44c81cd0cdd1d16268849f0e8a1db634d86c10bf11d1626a873d0a32183239ec16102ba132423c8483113213340e481cd08ae12f4337c4130a1608cc207849b011600240d781f2899311e424188990f9a0724279885108b2211416b83250d7a1bc21b0c2d1048e09f219bc3050ea90c4e0e2807c82bb133c26986930b0a1dbc3be81610eda0c4c13f81c901da1a6423c823103ee202c02380610112057417b82ab0b85094e125887082c3094c26785df02c213542e382c709a221442ee42bd875e0af4004801105fe1b22129c25302c20cdc26a80ed09e6132420480950e560b1c16582c90c1e18242af88210cde01f430183610e270ed4216433784a6133c3b7869d09a6068423886930ada1a2c38980a90ee60c8c1da8305066d15b61f784cb06e20ebc2b644c989a613343e682c7076321cc1abc0090022004c2e640cf87de0dc41d784c9019e20ba129c3b109e613441ab874504a60ec426a873c8f5f0044004801300291d161d884f302c20d5c1d8874509aa0aac382811a8e8b0df43e043b186ae02a4267874486af0d5c27983b08f0b11d4238866687630d5c26a84d102c20ec434487050c111dc638287cc8eaf0d1c3a4c01100260bf21d8c3b106ad1c1624186fe8763135426881610e0a1a5c1d8860c8e0b0584265871d09aa1344382873d0cd21704027815c8e7b058439e80a50906214437f82c10c1e1e142fe473d876216aa382c16109aa134c26884cd0e0a184434882c70a1e103c388c011002600242b5470582c2) (q (ReplayFast.packedGroup 6 0x26c0c8825c85ab137c38642bd875e20ba158c40507ca1ad2122c4e308f21d32067c30b08de1dcc05080af0262033a110c4790f3d085e31d85e5033e172a102c1c7091106a6158880881d3051c07441a78db618920adc4f907a904fe0be871d093d0396269831f08d2113a022c3af08120dc437184e1008a04fc15e815b01ca109c0a3832706ca1bcc26441978496146a0adc3af0fc1054e05286b0828307242a9413f875e205a098c3dd07b20e041224085827e021409d40f386161cd201bc0370a2e1cb2065c3d1083100de065803705a2085a01bc0370a321b6406540818c5a17e201bc0f301021a3c28c868d0aee12b406586c900fe192c05487f10eba1fec42b81a90c4200dc16887f70cb5032e06583b1026222742af860f05c203b414380a90fe21d7442b86e50bfa14840c885c705a60b5441540cb81e61f3404080cb076204c444e855f0c1e0b840768287015212b4255850d10a2103423f86110dca118c2198603089a215c0d987a50b8d04c607988270c15032e28c83b1019503ce28c87fd072e020425684ab0762102436888470a1e050423f848702a6031c020807d00fe1944098815b05a203cc3fd862681e702a401f846305f2215c3f8875d01e606a401b415b890e01f4424882d114104c620484ad0da20504063860f105a04c20a0c4b10956152a098c847090e10242df857f0c66104c35a83e70ab1032e455860c810322b416d85170a8a029c0ad83b105c6087428c864f0cea15ec09884e30102214424182d70d4a142c378807f07ee199434a87af061611bc2fa86f50ee6088434681a7032e0dac26980cb073504c628c82db0a2e151427d860d09be120c26a850b07ee1ebc37a85310d19020645680a702b60ec417185190cea1a5c2fa86950fce0884231882d01ee1cec1c382050102050409844fb915a0b6c0ad83b105c6146434b860d0cea029c0ad85f50d2a1f9c1108463105a03dc1c380cd01010b6e456812f05b6145c2a284e3014e13ec1f288730d5e140a27dc4e30e1613ea364c4e30d4a10322a5c77d07590cce1d68333064d0b6e16d87cd0a96183c31685e08a9708e41d8826701a21a3c36085f285b7145c17085450e561024270874704361b44364889b05b6152c0a98327075a131c1bb84fa8d931024395839705aa1b241f2837707aa0a5c281477d8efa0e9a456c8ad115e14642de48af815222bc1eb8384915f22b439287fb0a32188a456c8ad0152145c2a2838507ae1d743fd85030b5a0d5439e48ad83e2085a455c89d0d19228641385aa8bfb08e411d85fc90df0ddc207886e9137052416d471380ba0ce22a5c35f08121c4a190c54b064122561688274909318cc35a83e70d910ec628b83b10e5b17ec34e862d834a1d721d8c3b1055e209c28c862d0db30dac01f85170a8a138c28783f70736031c32d86d9080a1fec31146d98a2e15141b5803f09c6143c1fb839b018e196c36c470b846e095a36cc53f0ab2227c1fd465b89c6143c1b0865b07a61b6232dc65b06c11b660c6870a8cb7091c271818d09f613fc32d462d855e2144308860f08c621842f043b18c5a0abc17088270c16138c1d886d88c5b146415785170a8a05822c9c3f70b2513ee1a380110c59058639584e102c2143a206c50f0a1a103439644438d7a225217dc4fb09fa093a122c2fb0885085e3fd875d1092178a0fec24503fa1cc2040c08108ca085a44cc7bb0eb9225602e80909127215c2fb489187ca1ec2445c311087d21ee056825c90ef11c441a41bb84ca099c0dd81b90f1d21d63b785028eaf174c3ab838a90e3002418c486f875a1b341ea41cb839609ca42fc03305f9216e25c851e8efb0ed4193462d801218b239ec2a90b511ade27386b688cf136c23345b789c616da029c4f30e3d00de01b80528a7321d429c46b784fe1cf228fc4cb0d6d0bee17d851e82bb000c0ae441389c6104a06ec4e101b91b162f786c482c7000c0b1446788ce1df22dbc2830b6d1dc627387708e8b12ec3a244c989c213223ccc03f0f31038612580e08a530aa4294482189b220823a7c3bf0e9d1e1e26c87868e4f13dc393472989c61ca2425c17b1135194601f86508c9b00fc32640e389d2038a3b7c3ef0edd1bd627086f486c3138c1b0472389c61c8a419c05b03dd08fe050823f04ad20b60ad80a701e11d8e27487628ef70044004877a83e30fcc39241db809e076a08cc47d0d7a20ac0e281f081c3038408c8098905711f435e887700f9209602d81109047119434742f985f20bec225482186d60d0a1a4c349087d1e0e273878290370b842b340e386f2038c1d341dd809e11d40ee4539911614e2409c18d0541204623885f6901f140c27b85e28f2b13d429f472589ee1c92362c4f705521e52294c3ed0d890d560d285be80a7129c11e823f06aa147429480528ffb02a412e856d8ada1a523f6c4cb06e620aa051c0a3105d1f8e23788608fa311bc06747c9815e206a1b6c0a106d91f060d2873889870aa426147bd871e0dcc29f47958a061e061f681fa8efb06dc3f1476f87d21eba3a0c0ad0d610a7614e87548e7311bc41144c38242130a1c8c88300660e4239bc1a510951cbe42e869c8e3308f411f80b08e2b20fc34e470f813617ec42c869c8e1315b412e46dd8dba02ec17f470589961e52356c31d0c7610cc231844e8c5b004c3fe436986d2) (ReplayFast.packedGroup 6 0x14d221ac59f003e10d42ec464f86220bbc16186428af306d402d86068883181c17a44358462152c2de84350d090a661638298886b1a54056870886230a0417880a185ee08d4303401f83aa1fac34a8685074a15e43278675032a111c22087dd0f5e007c188843501420f24354465b81b609ca24fc2830392127a32bc1630ca3036c03e44f985e2083c0a3808d00f908be11785128007000c27c41cd8006073208bc003022d0ec600183b0879b000c1e640af800602ba0a6c003029905d60018174857f000c15f457b800615ea14cc003053104fe001813e862b000c18a439b80060e6a324c00310bd110e00184428c8b000c415411980060462109c003042514b6001852c8c87000c38e44fb800613ea06ec00301b9137e00184de8c7b000c3754535800614d213dc00304f51216001848482cb000c0b24479800611e2319c0030d7918b6001864885fb000c17e430380060c0a1a2c0030689189e00186fc8603000c180461180061e42303c0030d7517e600186b88bd3000c35245dd80061a022e0c0030cf9168e001867a8b0b000c33945818006197a2bfc0030c8901f6001807c857b132c1f782bc823717fc08d85aa899f029440f437f806e15cc17084cb0aca00dc2b984cf06fe000c2b280370ae6133c18083030a2e155439486b10bd1133e001809b014a0d64267456788fa0d8c389455f88aa0f7c0e481f08893121c1648510844311242b3404984420122102c2050091127e24f8048836b06d40244245848a012216ac2d500910cce224833282830504024455d90a60122245c449091514b63b880488a431124348451b8f26012227dc66f0091139e3d6804881bb037402444e58892181a26fc6b70091117622e8048890b1bc4024429f853e0122241c851009111ee422804888f31afc02444778f4e012222fc79f0091073e0e78048838f071c02441c383860122191c3230091116e242804888a7114c024443d887a01220e4c1c90091116626f804888af1394024445588f201221f6c47b00910f7e273804886c311dc02441d38892074a194c45f00910c9e22c80488563115c02441f188b60122040c455009101e6241804880ef1124194407188920c9a021c6a30091010605481a50e01002e04d879a8007000c11c800a802b013c3ef400d89c221ba001c0030476002e2ae86c10afd000e2af807900ee01c43c580150082010c1b08585001a002c001824704fa0aec04040158abe0104021807700e201e43c58361002a0aec15840158abe12d4255807700e201e43c5800b07be005415385030eb6195a00ac07700e201e43c58015095607c21efc04100860d84158c585001a002c0018080802b157c020804300ee01c403c878b06c2161400680030016145400a40818a2e1592024c0490d2e0ac431e808102fe160434d851b0c4e045c2ee88a910ed045e14282a7022e0bc41178644856317e415885170d3d0ac615880490d2e0fbc04083bd0a0a0d1c42d808100921a5c2c083b10e210ac634485170d3e14841ef85c105621d0430842b180921a5c27b80810b020ac21efc08100921a5c38d869b0f8219a21d8c3e5080a0ec4243848f0a5a10aa040c08100921a5c26585a30a36189c0f885c1014a17e442c869a81031a242d180810d350f3602f80df045a1bbc38e42a589c613cc163850e81fb0aec123829a815f1c7407e86ee804302bc399802104b9053609d82ed029a1baa116c3b90f65012602485dd0d3608b43ed862682eb0a9415f817502ca191427d42bf85e20afc17b422d8a3218f42c08049045a0f341ef8645054a0fb21efc2a5046a05d417b82f305760a221e6c5190c7a08b415280490bba1a6c2c08171079a0a04308878d0136130c38843cd822e0bc415fc2350c8908b628c863d054e17041ef83cd0a3218f42c08673057e08b434d80490bba0bc429a871d028e168c38380a50f1a18421efc5c10d3601242ee81a10a3218f42c083cd1102045c30885a30472190a1e6c69b009217740d0862d0b460f34265868907be1d2a316c69b0092177428c863d05021f1430843cd8092146431e80ed09ee140c38883cd03620a222bdc285022d13b61f4853e87db13b425983ed0e490126024861104721db22bbc05f0e9e1ba22a5c2ab0f95012628c863d0d3601242e0854b0b46146431e827f04621da42a98626809309fc2c080490c4e227c2fc456786c601d423e848a8a97146431e8567058e152a2b3c5190c7a16042a5829984fe08c43f284e30eb21c7414c85b68aa70a9c440454b8a2a1a7a14ac23b05291486313851b8bf2227c34d43ed87da1c4227dc22d05dd13e617b82f1058a1baa158c6c902fa0ac438844ed91461c42269c2830492070441985b6893f017c23d81f48753017c1d9828309d2037c43187030dba0432148c37707461d4c207849e805b00b418d41b588f21d143c140d986f203641d4411785ee0bbc0bd8644822b13b41488731022a045c0da44c98fce17c218ac3150e910d1e1f783bb09960d1c26487ec868f0d1c009800900220bf4180838a89930eec1f7835f084e101438744ad8d3a026c42c448985560fd436984bf09ea21c41c9441384aa097411d80a50c2a0aa42d741db88da076a206c88704b50f761b1849a87b311bc41a43d189c622521d8c4050e8d0e6e27182750f4a1a921c3c5670a890e0604d825c85b7)))) (q (q (ReplayFast.packedGroup 6 0x67c3bb410986be04220aac89f0d3904260b9839907c9040608485df0202093a084c5fb0d3a0694084873f0c5104261ff869d05521c942598471049e021404d880482030ffc08482a90bde040439281210c7e12cc39381fd02ea021417581270a51042631481090d3904061ff85fb0a8a0aa42f7868b006e169428184b30962093c4518121010a1edc1508157031a18cc34e81a5106a1cec230847703160402084c89f0bf5027e237830b087e2004223880d094610dc00e809f070600041ed83e10681038606b80b302de038403e40318d3a1cbc2ef851907021a2c01b85a5021219ac1cc8030821314641c0868b08de0c2c39b85fa80631a2c1af847d00be0cfc2fd8305034a15e41f2801f07761ec418d863300620554084457982d604fc0b9863300fa170c24d80ad08b6118c3b943818bf6093c0d2883508de19ac0f883810fd915b61b8851e8a8f187c11d85f10d821a1a298c469063e112a0bbc17700f90a6e2bf829a894f123c288433d8c0e06040014225873e0f9a0cec16d030201f20c9c35f0679013e1b2801e802b06dc027801503b6064c0ce821f044a129a27ec36506d211021dec179077a0fc202ec05d03e5021627e8121010914961dd81fa8a370f4c201450786be107e0c0816d083d045622c851a81bb037408a413181ba04c226fc0dd0d51033e06e80ce868303741a044db81ba1492037c0dd00dd12f606e85468873037421c44a781ba1e3a236c25504ba08ec236447b81520962236c61f015a16b2188c5170fe505a60b48310824f00a406081270021110e1e78598885f162c01b85e4885b13841a583b1074510ae0b6807c81470dc4051442986ca1702047c3ef011e0f9a213c76f07ce0d7c247851f0972142a212c4630ab1108e1a587a888430d2c28541a1834221d220fc07d0b0a106e22d849a83770e640bf83e4819f136c0dd4045808a033a00ac46d002900ee01d8506882f0a142bc4043850a010a0b4c28102d11056140864e868713641a1440b80e6110a204c47d0b45101e14285bc880b0ee42b6422f82f608ba1e6c2810799000e13f8002834307c40d0413f80ea04fa1e1c41b07850f1e20d83c686cf106c1b344038836105a1f9c41b0829007e216801e87e310ac00f43ef8852007a1f3c427003d0f96217801e82fb05f400f41818302007a0b3c167003d05ae0b5801e82db05b400f43c18806007a1dec3e7003d0eee1f2801e876f108c00f417f82fe007a1dac41f003d0ebe1d7801e87630edc00f439f876a007a1ccc3c1003d0e2e210801e86d3109400f436586ca007a1afc35f003d0d46205801e869f101c00f434d880a007a1a5c409003d0d1e1f8801e82e705cc00f417782ee007a15ec3f3003d0a7e1de801e82f305e400f41f18776007a06ec67901ba21742e840dd81ba007c0f880dd003e011432e835108f2145433f41fd854e08c42bd41f18a3218c208bc2d10905037606e81170a2e18c208bc0dd008a19741a7803f022e165c0fe860503e20ed41dd86710a6219b20fec0450cba0d440da41f181ba045c2cb8351008a19741f6860503e20d7c1188891085d07c60bc81530b69045e1a880450cba0fb402f828502fe137c30286d5022e031c376861a834312fc27a81fc81df115c19181f081bb011432e83470cda19fc1a8845907da037431880370b2e0f0402f88190762002418d40dd808a197433f835108f101161b4801f03421744195835108aa03bc33f80790d4e0a7c2e08631008a0c9422f8327097a071c23d807c808b037402286230b2d0a7e03c829f114e1442077c03f06d2007c1a7834d069619e42378331065e0c14185866d07160af42cb86710bda0e641cf81a5094e03bc12c43698a2a19e433f83510a3218c424182c10c7106861a6834b08ea19942cb832f034219b41858678834300fc18281a106d2007a0d0c38b0cfe0d4428c8631090619e416081a10cbd0e2e01f83690a2a007a1b4c4cb069e0d341de82bd07de19c41b4838a8ccb11d402783308cbf1cfc30d46398c36227c2f6435186a210cc33c4623806e19b21a8c67908c600fc1a845a38462168a1a8c34d06a2112a05ec00f000e02f22c0c4ab107515e632181c50ed61bba021c5790085021604285810275183606b87228beb11f443c424d849609322ecc3df096d16f60bd8824886310fc21884330091121643e847b0b0a121226fc05f09bd13ee141814109f6017c19241b5839209fc11887a50c0e06d22d1c2850f4105a632781690b0915b619180d88a3701e4285438788aa0c9a00fc01f070e1ebc2fa863907d213d42658503054e1a5444f862288e709fc27b82a70aa60aec0d882f1045214d20fec4cb0ede1d5a08ac1fd022910d625c84c70c8605ec16185a2883b190c08743a9875201c44314387870e1a543f586fb10690e962718888870f0e1c2fa88650d290e1e00f84cb0f5e1a543b7838708e617d40d284f505c2120c23d879d0c660ab42ee851b07b219921c3c5f50d2a06942f7873f0c45007e1d28639070e007c2ec868510361a642fa8695113e069431188350e72118c332848308f61774319851a874b1a1421a80a90ada17641d2860d0f1a1a521d2c56d086a176434280a9074a10742de8259055608dc11d86230f5e0aec451456d886a1a14118856d0c1a073413f85bd0aa61da4311456d815215b4380459f841a) (q (ReplayFast.packedGroup 6 0x1cfc01d801d0b8602ac3498059030e06ac23280b08157092c141876306f20714070403b8cb2160c06b824b0126000c141825f03aa02b4055868b07521b5c34980590366061c139803b029e081c16e405981ca1e1c21d81aa80a3092c02840218cb2160c049809b016a02cc34585c310f6008402c8256815f092c02a85b7095a092c02a85b701ae0a0c057862900a31c84028807d01320b3c25c8276815f092c02a85b702a9015606b828300b602bc3068055020e14640be40af8bf604fc256810680b321fc11e81aa80ab026c059879b05410146091872100f9013e12485b68087092426982330b6d001e33385eb09d62182001c283000e04e400181eb01f6128a003c00300860a0c02c8185000e0f3406f84e90ec61be403881e7028609cc38184c7075a00bc1d882c7068a100a003c0590506061431e81f708fa016414181850c7a000c021829900a2013c003814301ae031c0c88055022205c405785bb0d1e198c056830b08e60372057c0af0a2a1c52057c3fd0cd501561be854b0f85013e00380590506061431e817f0532013c12784190796181c1b283e4800f015405780590506061431e805106fa001c20483c3049e13f430385130a9601b202ac0af00b20a0c0c2863d03ee01441be800301b60154303824f08fa0f0a02ac055066a0f0c1b240db835e000a02cc05106fa000c0218283038a07040ef805901ae036c06f826f0c9201f403b81890006071402c804301be01dc0e080d70c92031c0f181b30676165c01785cd0b3214ea02ac02b00a906260de824e80b3079c0018283005e077c0f186e880a30a0c02884810c86062402c81a70ae6035c0f3809b03c207b413941e18006064415d81e10c3d07b600181df05060bd20d3c0510902000c14181a6837b159c1e1405983121204001828300b2069e01781e701b618f403e81f704de1d620c4c0030506062438b863d030b0b1432d4059846201640c2829f050607dc0d9826d00860ea42e6853b0b32031c0f382990af5061602c826d00860ea424086430506050c42a80c70c7a1c5c0fb853b0b9a06cc2cc405980860ea403b826d0902190c14183bf00b22154313863d0e2d014623e805082870a0c11040dd83c2069a028c00303da0a0c02880dd005e00ac14c868b0a2a05fc12781110c0e13f428940dd800607b414182990d1614541278607039a0d94036822e80a30374136805104e2050c14c85548287010c038886304f211840c282990bf61a740de81430c5106f600181e303da0a0c15d84b70dee0bd425584b9015e03e4441414380861344170825f03aa08ec219831f0f0e112c10581bd0a4614f42a6840109de07fc147829502860ae213cc2990d2509c61418515053e09c405c8278809f05fc127804f0c0d09e60bf800303da0a0c127860706ca1f62028c0dd00060a0c01781e704e2010c03880c700060a64017803310c6078c14185150d2605a40288435015e0ba41c88581096609d2028c0430532000c34e8433063e17ec32c802b002e07b423084d1050603b40ea82f5055e181c15d807f00aa18a41ad823b04f209ec02884ef03fe0a3a028c31f097a14ac028833084f70c2421f427986de0e72138c17f053e044206ec0dd0cc109b606b80b503cd037600181ed0506037425584b904da079c1c8827105cd09b60c8809b03fa078430c40dd853219ac00181e303220a0c25b86190476093413d80dd0a761d9c303826d072a101a136c515053d037600181e3050612dc30c823b053219ac320856903da005c01785eb099609e438f85b304da09d4157860700fe0372136c0030506131c136839105cf02bc17a427b80060a0c38181e7005e14ea110c6ef0839079e14186ef0c86041a0f0c23b04b504e6001828303c2016c3038272812b02d405d85cc80070cf42bc828303ce041c04d827b04620bd415d80030c521a7411d86e104b5000e28a8283067a14a40e0857903ce043c083800304620bd430383b109fa025422040038b460cf400182830af2079c083810f04421eac1738607027213f411745a383ce0a0c19e80030af2041c08782210f560b9c30384fd08831f5c28941e78a520cf4141805b03ce110220bc05f0732043a110c043067a000c13d8283082e1eac30382e70441105e1cb8579067a0a0c20b85a30c0e016c1e1810e8b4715e4294833d05061d6417a831303ce0f0c42a4417882e14a22bcc529038a168a294c33d00060a0c294863d05ce196a20bc33d04f60a0c0e281c1082e15e402b81070b47036c137875900f915e619e827b050615e406b82311096110220bc0bb0af50cf619e841684f709ec2db82c70eb1166618f846909a2149a2cbc6430506101c328810a8af702d42bcc5150aa914b61e583f284f70a0c13d823103de105c13582f4897715842d6427b897614b40f3827a8a5b016c3038283082e0bd2021c52d008514a614181ef082e128e02d844082d705f40b5807c888f145c2a241c389c20ec40b0850b011e070c1f74437899621d21ffc17d00f9086e285850f038717a42ee821b113503be21e81c301dd0f862ac88690a7d0f6e1f883ef06be0f121c1c1f106be0f9219fc2390b7e1b042d4433d8452190a19cc6fb04a90bae09d802902790a861c485ac849f05fc17a422384fe08c419e82ee810f09fc0e485d88107021c0418338831715fc179416f8446) (ReplayFast.packedGroup 6 0xa9c00040938002024c12b823b054e178a049c001002e02b415585a88053005c04984c1096a09d413b818d0246024c26084b504ea000413b810f05da005c1be80e1036600a408c85c480530bb4001814d0c7a030401487f88233087440881d50231043e00b8001018e05640878215024605c43a1858a824716a409580ad01b5043e3218165033a162c26785a8815713e417740938002005c04985a9015a0bbc17880ab01b71e6c2f140cb82da1612055c1b10b3e03f2049c001002e024c2c580a9015609cc06380f102b20bc2055c00105de0bc41078164812700040b882f080f7118c2fb40178be2005c03d85fb00020aec2f18607058a0b0c28a876f033a0d9405583e5053e0ebc2c580cb0ed2024a055c76f033a0d941f840938e3e16a202bc607058a0b0c31e805706c611f4245405783920fb402b407b802e17ec00085f105c2132c06d810f00061b7c13f81cd05ea02ac28a876f03e2024c03d86ee821f171442e85f681b7000406d85c5021e0a042c587950e3e16a40528892821f17ac06d85c50002043c10e85850246162c37d81dc824717ac2e28475000206140d981198df6075a087c0010aa6178c11d833881b700040018473039a036c2c5404f87c60e4a01fc449033a0fc200bc001058e00fc27982a509061bfc23f85f708c610cc29f840f082217cc29785310b8a20d42f5827f002d00062fb885d0002179427b85170a3200c427182d1021d001e28b85fa800317142f285e3023217c428b842f0bf6001c1cb85f7000217ac192846502810006217800704760dac3e4803f0bce156c02f804f04aa06440cc849f047e10cc00084a909e213bc4458340809f118c02782330ab904662f285170a3200c42a284370ede138c156853f069a142c2b7848f02660fc2087c50f021b0d3429f40fb89da1e72077c76f03e21ef2072c3ed01dd038630e85f107ae152206ec3bb0a7d036e2d487690bc5028e1a380a281b3055c29640d789ba149c1fc844f01a610e205bc53f01670fa41b9851e81630fa43a840af8ede147a055c4c709720dd41b880e904ed02561d786ce8127024c21582f48127060417a407b8ba61ed41c7406184fe09cc17a80e90302051c002800f035e07bc08c806080cf0d3c1f840598066221202bc27f058a181c31e87a2808711f40214055869a0eec1f8405185aa01e41b083250651013e0e483df000e0e5c14185b70bd2131413982050ca1010e02f8399032500ee14684a10525008628b8030802f064408c4007802e008400384e901be0a0c1d8803b0ad61d8c0e281c9008619dc03e841702ae01c43d4404380b605f4087403b800e0ec401084e901be0a0c011815d02fa09ac33b4021800e13a406f828302be131c00b83b10ad60e9c011835102fa0c4a00bc5190042000c003804f0762005c14184e901be1c0c01d8565017618d4021862f016e1dd42d7404f8006001c14184e901be1c0c01d8565008618bc00b80bb0c6a02dc2d78057021e013c0ae8149038a01f40be87750041013e06f828302be139c26380710ef1010e1418057045a005c1dc802f09d2037c021815f098e0e9c0a5811880870a0c2fc85f48077001c001803f09d20a0c37c81b3039200ec1dc86ad01b100ee0018007002e02d431a80b30b5e0a0c37c81c906f218bc0388779099a0ec2010c0030c75005e14184e901be1c0c00180170aca092c37c81970c0207140e483b900e2008200bc0030ac613a406f8283002e015c083810d07620ee41d9862f0c6a00ec03a807b038a19dc1898237042207bc0fb819108c218ec18587d104b60db4098403b80060a0c06f81630b5e010c1238057021a0ecc31a80ad0075010e00180df0506015c08683b30c6a02b408384e90cee04fc391803b8c2a08ec206863a80430a0c30083b101be0de40708099111a053c1e9851b0e4604b2003c04f09c60a0c003800f0492070401d83d10c4214e40c8873e800f001c02784e305060084126803b0c9207d40f784e3046614e424985e909821432010c5f30d1e0084123889f0c410086003804305fa005c0e485f300a200843474051809e16dc03980070086192414181188087001c0278283049616dc02d80050632219c18d40078be60a0c02784e30d1e015422a847d000e093402180510b99010e141804f0492010c1e881910e7e1882028c0550d1e115423e80170043069405540078cc6013c28280030c6e07140e081e903c611943418095000e00842e685bb006a019c028405580aa0164049804f0b6e17cc057804f0b6e01cc319805b05061ba2057c05b00e60a0c00b863303f20644055c68f0cc6013c00186370c9615d4076802110b2095441f87188127013c2db807309f501662f9868f046e1b0202ac04f050601542db839b0ace01dc0e4405580be013c14184c5046e12cc263824b049209142e680770e9e0cec2b386830732095441e81910b7607e40fa820f00a30a0c32b404f800618dc28b8692804301c414180210752037c391804f107a151a027c3b108450086275804f0a0a001c12b809b015a1a0c12a81910a3200ec141829f109a0082027c4d1050608dc252823b0c420f440d9844d08fe0e92010c29f004100ee02b805b009e1732010c2830c66010c2e6805703de04440e283fe800f001c14180ed03aa024c12580d700aa16dc2c18659015e008402886290f36))) (q (q (ReplayFast.packedGroup 6 0x4261dd87f281f713cc00c80fb0cc6044408440fb86fa0d7c27980190202044401f80dd0c6e0e6407d4111869a13cc00c8356821313cc00c8823022904061dd835681df044408383a1107103962e388690bb5036e26582ad034102b60d280ad0b9620f428b8447106a00c423180db022902b60d280ad0eba1622056c0ad025e069412d823b047212ec2e382a702d1035605c80310a2a0352026c3b908ae0c8c0268291001103560438517057a04243e0862e817302b442c401f87ca225c00f40a98172021a02fc3bb0251013622b805e80631a740a6872f0c260134018863e809b0b84080804c814311f41ee409381aa024a043c00106aa095412e84a5013616fc04385b9088a0cdc2d8405f87da017c07284050c4d021e07780a1067e16ac08b85af054e021c2d381690b0e02a4121411781420cfc2d580ef0a2e045c2e140ef81de16bc28c80ef0b5e145c2e180370b0e16fc2d8846507760d342d9839901b903be2df80a102ba07f4239858701de050423d415d8b7e195439d40a18b7e02842d6415589661fa2087c3e507e20f041e24101821e040428c863e820304042e181550bbe02943b486b10c5211cc30941558202170c05288570d39043e087872d0d15043e1c0869c81eb01c423b40ef85c208e42fe87bf023503562bf8181057d02ae06a80aa81b70d342a840cd81de07da064c0d10f31013631f85a50006177a01cc013007100f62ff8609006e163200dc01b0d0d00e6008800906fe155a00ec43301b5006e087863a803313842104017802e12941c6401582aa00540db846b09aa097c421853308ce114406380d1063a1a3c00c8037056a0074343401982aa005423381b708d614cc4218261002e075412f863b02be03d431282a70512057200ac1b708d6135406488430a660be400b845100720344066843b0036082400c8015007900662a085430a3a136c00c804c802b06dc29980150001057e0db846b09aa1294219869d114a09a422882af018e034418e868f02c213841a5832c8037076c00d881c82bb1d8423382af012618ea0aac4670b4104a61e083ee81c70f041bb80e307aa0fbc0b68128828705442d285170b2200042d08143054e227c2c74061838a01820a1c0010b421fbc0d284370b36050c1af87390b29050e00085a1034a1cec0a187ef0a0610dc2cd84b302a2169428b8591000216840d2849d02aa1154118822308ee107c17983f102ae1ce41e9807d05be1654101881300b9055600085a1034a21dc2c4415189e61684000849d069a219408a414d90d200020a1c3bb093905060d28000827f0d2c08a413990ca0002098c68f0c161f142eb412d899607c43b7888e82571164242412386be06ea08cc0130012004417f410f806e1682086c43d060503ee2ce80370d0503be38b81d281c30af42d840dd86be0f9a06dc4d9063e205441040b78bd2143a04ec285013a190c164822905dd028644f8000813b0bc417b82cb0c7902163b48388805311cc13f82130006169431481010ed2170a005c16702ed001e0008029010a001c04e862f0bde02dc0058618813b02141fa85ef0da613d404e800b07f5027626584bf09ea0c541c940858c6a000434381a50e761a1c00081a5010a18240e6880710690216000825f0d0e069444f87010c3e026c0ba86c501ba03b4144847703f6059426140078002001c31a808501b6175434384c90baa1d9430f819f08ea15c432387dd0e6e065418780dd01da077404e80a10512087c28e825f037d037604d859b02e2130c0fd40db800e000404286350baa066c0ba873f0c3d021631a8085039a1822042c78104720aac34381a5113e187c39284b304b2026c04281fa800f0004003802985560aa430a889f0c75001e003832b005202de265848880530004014800b0da601ee27b86248053026c0d2846f0fb9001e40186d28003001c2f280010bc217dc3e285c5005217c436f8741104e16a42a5858a80a70f4c0a883f2805302dc2fd80290bee001c2f28479086601ec26580fb0002178411c853f0a020dcc02940cb8ede141c1c140b78052132c00085e10d62026c28a80ee805313b401440ab8566099a029c831009d001e00385e30a32145c27b85fb00a617c43b7810d016d014e28c80070bc6145c27b85fb00021784170842f00a61d042d440538552014a003c519000d00a601485ea800f037400384f30bee14fc1a680ab0be202de014842703e217aa055c11500021784170842f038601dc23285eb0352010c2e2405380a605cc255853f069a0154051c48f0a15014e15e8502805300042f080290b16132c02985e30156203a029c4cb00021784014858b06561da42d480a30bf6014c2f286b10a321e5c04d83e10be60ebc3f640a38002178412082b70a2a1e242f983af014502ae0a9873c80530cac0148325000217842fb846f0f8a1714358809b015617ec28a829f016d02ae29f8755060a10c2014c32b005102560bd8235012100a61d9856c803b138404a4019803200740ec401789aa11ac3654001802e000401482810b1602a413f88930b89028623a87fe81270bc406582ee8053024c01480a100020b1c2fd86070a2a0602050c001014200a600b837d0052024c07080db096a02aa06dc0ab0956140a055c001049609d405582768053005c014810f0b5202b406d410f8556000206dc02901b6) (ReplayFast.packedGroup 6 0x1de05c801880eb005c1a7800d0062006401f803d002a01241af801f0016218402ac46108c6106a024c01900921f8c33040498032145c03b403f801a005c0a18049079e00fc000870500a900fe00b8049079e0d3c0a1803d001a0eec01f835f003e05ac000805509961b1c06d86e70ba60b3407c80ff03960d1202ac075006100fe01f80308093050c0068031002e0eec1f3835f007f02cc024403d802e0f041bb84e9007a050c06f83b1074d00f6006803f000200f402a407781e618ba02ac01707760f0427a837707aa13a41f783e70746002c099835f00e2116c0e78503092a12bc158403f81da005c1dd83c109ea0ddc1ea805507de051401f4055801a000401ec39f007900fe1f7808f030500f60188019034a0f6428b862e802b00040068031002e0eec01f801900aa03b400a84f500ee140c2488499092e12bc255810f07ca0e7c01e407f900e218203bc00d0062005c1dd803f0032015400a80210c6a03cc317804306be019c319403f80aa005c1dd800d0062005427a843709320fc41a7803e80ab005400b83bb028601541b9829f070602ba02ac143001a00c4024c0190a2e18d401dc0d5000100560068031002e13d401d84370002006400a80550285005600b83bb09ea00ec28184b1095612bc0068031086e006424b8491000201241e083d50a6a08ac10780150fce0ac2024c019007b145c076863710c2118c23882b10b9606cc0e480c9007900ee2fc800d006200ec0b58173000208341568049053e01d600c80558a2e035431a4049802e0eec27a800d0062015415183d30091015612380190a2e014643485fe8077005c1dd800d0062050c01d803f0296012624c83e6807f18cc28b8042807702342fc8017077613d41da803b007e18cc0c1807d051604cc10783d504e60ddc1bd80e88087085c209403f8bf205140a383d5098e12e40f2827680770ed40068031002e145c31d85ff0f8a172c319814502ce15bc0258086802f003401880170621006628b863a802f156400b801908e2154200bc019084a005c00c8461019600ec2ac40178032005c2ac81fb00260024008810d05fe0004237853b0abe010c3fa8041028500ee237877a80731ee40ea80378bfa21b412a401d82fe1f1a00dc085028500660008559002e006c004801300220bfc18185590002157c2a78550802f04e42ac400d801a000400b834d0ab20064430401b90d21fd200bc017001a00fc21484a6803313cc2ac846f08c604ac3bd4017802e05441dd876f0a4a03841eb80a70709005e1dd80090026004417f83010ede10b41eb83bb01c214944358100802b172c01b85d4801b005c268800d0002069400b84d10e76003600684f30ab20d341dd842701ba0f9c1f7808f094e1a1c333835b002a177400c821a802f00042798459022a04fc1a687f30ab2004c004801106060bfc22f80510092118400b400d801a0d2c1a680010fe615640098009002200e418182ff07320a7c3bd81fb08de02ac22c804900a2005e0b78550801b13cc08a801706b60d941af838b002a003414f83b10d66148425385dd0a8e028c00cc2af09e6045425c850901f60004232860f0afa194c312824108d20c7c05583c902b6044c133826500760cbc06981b903fe0c3418384de802b138c05b400d82a213cc00b838b06be0d941b48115001a11fc00c850b0a220f6c25c85dd0002126424a801507aa00e43f94015886e0df40a7807d04320ab41438135000e04b4405813101ca006c3ea875f0ccd00362798017071604541af8071002a18ec3f9862f09ca10cc298800d0c6d00562798115002e0d7c038838b0072003400b803909e60e2c1b28369022a0f6c21b80010ade0dcc2478499092a14442ee814f00fa08641568287026a04b440580e5002a006e3f3860e802f13cc00d81610a1e144425c847f090e007400b807d00aa0edc0b5814507aa00e202ac4f3022a14841f88055020200e41cc86b30a6210cc2ac401789e6006c0b0850f0a22007423f84e3022a01d41f88055057a00243fa8039002e1544119806d0a2501d6279801b0a1e144424384e3022a002c0b5808d0112021c0a88001091a0a1c06680e500df066c41b404b8efe1ac200ec48708fe12e4279811500ee1484084863b0c6e0fc421984630fe612340ad81450a6201f431780890691006e279806f00ea006c08483f102b205f4005801d0c6a1fcc088809e803b021c0a884f3022a18ec231843309a218ac03f82af06fa029c00e82d1007a03c407b80d101f618dc23f839f089a18bc131804b019d007604381510ed2185200dc06f09e6045400d803702860e641d8817d0d660fc402a80e1020211a408b86ab09c600742ac411785a21d043fa401b80de006c14f817d0a4a0fc200dc06f00ea13cc000803900aa002c04f82d102221824434801a822310dc14b856e813f13cc2a382ad086d01be27985dd00de151c21b876f053e0fc40a481830266001c2b7803880df13cc08a809f006e050c1cc86b300de0eec055c4650ab101be2798115013e00dc0a183b10a420e6435985e90bba0abc28283f102b2086c44d8509040e03ec000836b08ca183c2be862504820d0c05582e3044e156403783c90641027e2f485dd055e13cc31585630c2a17fc120863b02120fc410d84ab097213843ce86370fe61e240ad814302660e64043809f0c5d)) (q (ReplayFast.packedGroup 6 0xc41385a08007001c015857d00060a140fe860f0bfa0054000850109fe00343438005046215641b980270cce02cc27583b304aa013c34781a3060a0c6418f8059065e06cc1ae80d6801b00ac00680148057176c2fb87bb005616843ae868704aa08ec312807b00de003a015c5f70f7600ac153873f0c4900ae01585f6804f11f42bb402380da1562009c18d04e900460128054801f132c1ac805f0a05002600e803f00a90016002806b004a007c2a28055008e1614021807d00ae00b401a82af006200241e580390002140c19284af01020ca422a81b30c9a00da004c06b004a007c2a28055008600b400481190022004c0868081065211540e8400580d6009400f854500aa00d4017845500e600bc22a806b003e1514012805505d20b9402e8001008e1614021807d00ae00c41fb802d006a0abc00383cb07a60f3c01c83250046001400780610632074419484c5092a02440318027026200dc35080c70132026c30b803a804f02d43aa4023800e03ac011851f078e12540198755004e041a019c0bb0206018404a4023878604c401b88290066042c0118064806716243b2858e805f01ac00f8545004a015417482e500ba011c2c2804300fa015c01680350062126c27f808b04a20f3c01c8325064e01c40e886e903f20014019802f01de1d5402586030c12183c079858c80e70fec2a887db0ab101c621e818e80db132c062406b8a2a001a02bc36107b9002e00586e680a7014c02b4069913e1852033c12f0559019609780c280c304bc036405f8552021a02ec2ab010d00c6285803080af143c01840558a1a00c2024c2d30061011e165803080870b24018403f85ae00c201ec2d9006100e62078030806b0b04018402d858e00c2012c079006100861688030803f1164018401d89c600c200dc2330141006631a80178a32001a00ac09d0061003600382ab107a021a005c3eb010d001e00e8143002e13d41dd800b0032001c04380a5005a006c1e2800d002a0a9c049857f0a0612cc255815505360f4c04b8125031a0f6c1f3858504fa056424a8289007603dc02387d30eb9003600c802d003a006c1e2800b001a01cc1b28181003d005600e8143000e005200dc02d000e021c00e8143002e13d41dd800b07820ddc1ea801b06ca126401086cd0c220da404282a70315008600380170776002c00d836500d60ddc27a83c107aa00640168317003a02fc01082a7024a03f4239807d040206b403280350c59008600d800b0932005c1dd84f5003200740a180070002038c27e827f0041006e00d800b005a005c1dd8019003a043c0ac837709ea0f040038087028600040108455014a03c406383330956140c15380848037002c01680170776006400e810f033a0ddc27a83c107aa050c00380870002107c0388021004a1b341d684ab0a060a9c00d402d802e0eec1af802d07820892016c02d00720d7c00e800b001a08c423e81b500ae0184245403b8d62182201cc019003a050c0038087014a000401c88590d0d00e61af8017077600740a18007010e0294000803b0072034407881590b260fc201dc0010c1621a434740398172183a016c01d028600640008021913201fc3434007801a00740a180170776002c00c800105c20aac0bc8007005a0d7c1f8834f07a61614010813b027a0bcc09383ab044600e40d2803b08e214dc23d403b8ff6172201cc1430ff61892016c017077613d400582ab0a0612c425581790072007400c800d021e0d9424c802105e60f4c090811d023e181c1ed82df01ce0a2407a83ac803b005c27a83bb00160004170817f024600741d88325005a04bc15580070a0605a408d8039095e12ac142810502760f4c08e83bd0b0a125424782f301020abc01d87cf0bb500ee3f384650b9d00b601680868073002c00b83bb05ee161424c8066805b005c1dd800b02460064000802d034a00e439f8560807306940fe8835100e1e14056402d8016000400c868706a6189415381fd005705a42ed87b90c1d007600b83bb001605fc00c800107ca0fbc1b2834f07a61614010802d003a1054179857f005600e42ed402d802e0eec0058001003205fc091805f07de0d3c1f2836507a6008403e83f7064a0a9c01586870cce1894347823b06d61b0c1a185db08b6071c1c3402b834a11b2010c2ab027a0bac03440198016005c1dd801902460a7c05940198286005c27a800b086e0a9c38f8015810a021a005c00d0062145c00b80190002132c00583bb002a18ec0d2883508de11c431785cb06be07c41c1805507ce1b9c0b5834f05b60a1c3224019801a00c400c85170c6a00ec005800d0062145c2ff86350032050c0208000801700340188517000200f40108635001a00c400b83bb003200fc00a80d5078a0d7c430846100aa118c238849b07be172c0e4800b069e0f4c1da807d0816017401680830056114c12981af00da110c00784ff0182135a005c00d0062005c1dd8021003218d406a803d10c2005401f83c506be01541ed800b0172021a010c03f03e20004010863b0fc618ba010c00d004100fe00b83bb001a00c400a84f5007e03b402484cb06e610dc05980b10dce174c000835f07060c141f38137069e02f40c181af0112145c31d81a510c21b6c0218461039207ca024c001007e00340188017077601241af83e700ea021c03b85170c69) (ReplayFast.packedGroup 4 0x70a2a000400180050011000e43280028013005c00180090002002c2c880a510b1002e0118007002e002c00180010a8a0034008801f004a00c40ab8633002a0d9c02d855d00a100360118007002e000c00480010a8a00ac00c802900ce069442085ff003a0a0c1d482470042014c006400b802e008c00785910016009400f85450022006c01882af02ae01f401f8049043217fc30a845d04821e2431b400f8046002400385450016007c012804d0022006c018802702ae01f4024847700ce140a005c13900050026003800b002e000401180030a8a002400c800f00d100260d285630a8a0114317802d0bfe1cec012801100360024009402d80821642005c017005a132c00080a9000606943f98755001618bc237829c805b0064015c0030002005c0118007034a158c2a280450c5e219400f80250022006c018815700fa0124034400b81520efc00583148047008c00b85ca805301b43f94027804a004406c80308023007c008402390ba000a00ac02508aa126a009c03d00f9003600e82fb0042004c15140038006005c31d400380d600ac00185a1001a183c2398029010a0172006c00d0d0e000c2d0802302a60172006c02b001a183c2398625047600a4427805c801b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2192087 : (runProg 6 (evenMask 217) (s2192087,get4 s2192087 0) p2192087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h60 h64 h118 h120 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2192087 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1060,Z2406,Z4037⟩,⟨(R u7 Z340 7),Z1426,(R Z2830 u56 56),Z4131⟩,⟨Z586,(R u101 (R u65 Z1703 65) 101),(R u126 (R u118 Z3204 118) 126),Z586⟩,⟨Z804,Z2135,Z3930,Z804⟩⟩,⟨⟨(R u1 Z45 1),Z1184,Z2472,Z4057⟩,⟨(R u26 Z450 26),Z1498,(R u57 Z2925 57),(R u26 Z450 26)⟩,⟨Z635,Z1787,Z3322,Z635⟩,⟨(R u26 Z879 26),Z2203,(R Z3954 u114 114),(R u26 Z879 26)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1248 57),(R (R (R Z2563 u54 54) u58 58) u178 178),Z4079⟩,⟨(R Z490 u90 90),Z1583,(R u121 Z2941 121),(R Z490 u90 90)⟩,⟨(R u7 Z716 7),(R u37 (R Z1888 u5 5) 37),Z3644,(R u7 Z716 7)⟩,⟨Z945,Z2267,Z3975,Z945⟩⟩,⟨⟨Z189,Z1353,Z2647,Z4105⟩,⟨Z531,Z1606,(R u121 Z3037 121),Z531⟩,⟨Z777,Z2055,Z3908,Z777⟩,⟨Z999,Z2347,(R Z4000 u86 86),Z999⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1137 7),Z2414,Z4041⟩,⟨(R u71 Z365 71),(R (R Z1444 u90 90) u124 124),Z2850,Z4135⟩,⟨Z594,Z1724,Z3255,Z594⟩,⟨(R u65 Z840 65),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3940,(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z66 65),Z1213,(R Z2484 u128 128),Z4064⟩,⟨(R u26 Z456 26),(R u126 Z1536 126),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u26 Z456 26)⟩,⟨(R Z646 u69 69),Z1817,Z3352,(R Z646 u69 69)⟩,⟨(R u26 Z884 26),Z2220,(R Z3961 u86 86),(R u26 Z884 26)⟩⟩,⟨⟨Z155,(R u121 Z1276 121),Z2594,Z4086⟩,⟨Z496,Z1588,(R u121 Z2945 121),Z496⟩,⟨(R u71 Z739 71),Z1958,Z3670,(R u71 Z739 71)⟩,⟨Z952,Z2276,Z3983,Z952⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R (R Z1365 u28 28) u155 155),(R u60 Z2655 60),Z4109⟩,⟨Z541,Z1635,(R u121 Z3041 121),Z541⟩,⟨Z790,Z2064,Z3915,Z790⟩,⟨Z1006,(R u126 Z2361 126),(R Z4004 u86 86),Z1006⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1163 71),Z2424,Z4045⟩,⟨Z386,(R (R Z1470 u30 30) u157 157),(R u120 (R u118 Z2889 118) 120),Z4142⟩,⟨Z598,Z1729,(R Z3261 u128 128),Z598⟩,⟨Z864,Z2167,Z3945,Z864⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1226 120),Z2488,Z4068⟩,⟨Z462,Z1554,(R u121 Z2933 121),Z462⟩,⟨(R (R Z673 u30 30) u142 142),(R (R Z1843 u44 44) u164 164),Z3386,(R (R Z673 u30 30) u142 142)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z2251,Z3967,(R (R (R Z916 u86 86) u90 90) u114 114)⟩⟩,⟨⟨Z162,(R Z1282 u90 90),(R Z2619 u179 179),Z4090⟩,⟨Z503,Z1592,(R u60 (R u57 Z3001 57) 60),Z503⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),Z3854,(R u71 Z746 71)⟩,⟨Z964,(R u101 Z2316 101),Z3988,Z964⟩⟩,⟨⟨(R u71 Z319 71),Z1386,(R u60 Z2662 60),Z4116⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1655 u128 128),(R u57 Z3124 57),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z796,(R u121 Z2093 121),Z3921,Z796⟩,⟨Z1018,Z2368,(R Z4008 u86 86),Z1018⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1172 71),Z2434,Z4053⟩,⟨Z436,Z1494,(R u120 (R u118 Z2901 118) 120),Z4152⟩,⟨Z626,(R (R Z1761 u102 102) u114 114),(R u64 (R u60 Z3283 60) 64),Z626⟩,⟨(R u26 Z873 26),(R (R Z2191 u44 44) u171 171),Z3950,(R u26 Z873 26)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 (R u26 Z1239 26) 57),(R u57 Z2499 57),Z4072⟩,⟨Z479,Z1578,(R u121 Z2937 121),Z479⟩,⟨Z695,Z1867,Z3500,Z695⟩,⟨Z932,Z2258,Z3971,Z932⟩⟩,⟨⟨Z182,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2643,Z4101⟩,⟨Z523,Z1598,(R u57 Z3013 57),Z523⟩,⟨Z758,(R u101 (R u71 Z2000 71) 101),Z3900,Z758⟩,⟨(R (R Z994 u28 28) u148 148),Z2330,Z3992,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z328 71),Z1391,(R u120 Z2680 120),(R Z4120 u114 114)⟩,⟨Z573,(R u37 (R u1 Z1672 1) 37),(R u121 Z3143 121),Z573⟩,⟨Z800,(R u121 Z2106 121),Z3925,Z800⟩,⟨Z1022,Z2383,(R Z4012 u86 86),Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1072 u69 69) u86 86) u117 117),Z2409,Z4038⟩,⟨(R u71 Z361 71),Z1428,(R u120 Z2837 120),Z4132⟩,⟨Z587,(R u101 (R u65 Z1704 65) 101),(R (R u126 Z3207 126) u128 128),Z587⟩,⟨Z805,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3937,Z805⟩⟩,⟨⟨(R u65 Z63 65),Z1193,Z2474,Z4058⟩,⟨Z451,Z1499,(R u57 Z2926 57),Z451⟩,⟨Z637,Z1799,Z3327,Z637⟩,⟨(R u26 Z881 26),Z2217,Z3955,(R u26 Z881 26)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1251 57),(R (R Z2565 u58 58) u178 178),Z4080⟩,⟨(R Z491 u90 90),Z1584,(R u121 Z2942 121),(R Z491 u90 90)⟩,⟨(R u7 Z719 7),(R u101 Z1895 101),Z3651,(R u7 Z719 7)⟩,⟨Z947,(R Z2270 u124 124),Z3979,Z947⟩⟩,⟨⟨Z191,Z1355,(R u60 Z2649 60),Z4106⟩,⟨Z535,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u121 Z3038 121),Z535⟩,⟨Z785,(R u120 Z2056 120),Z3909,Z785⟩,⟨Z1000,Z2356,(R Z4001 u86 86),Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1148 7),Z2415,Z4042⟩,⟨(R u71 Z367 71),(R (R Z1446 u90 90) u124 124),(R Z2858 u117 117),Z4139⟩,⟨Z595,Z1726,(R Z3258 u128 128),Z595⟩,⟨(R u65 Z843 65),Z2164,(R Z3941 u86 86),(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1215 120),(R Z2485 u128 128),Z4065⟩,⟨(R u26 Z457 26),(R u126 Z1542 126),(R u121 Z2930 121),(R u26 Z457 26)⟩,⟨(R Z647 u69 69),Z1818,Z3353,(R Z647 u69 69)⟩,⟨Z887,Z2221,Z3963,Z887⟩⟩,⟨⟨Z156,(R u121 Z1277 121),(R Z2615 u179 179),Z4087⟩,⟨Z497,Z1589,(R u126 (R u121 Z2978 121) 126),Z497⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1962 7) 37),Z3754,(R u71 Z740 71)⟩,⟨Z954,(R u101 Z2304 101),Z3984,Z954⟩⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),Z1378,(R u60 Z2656 60),Z4113⟩,⟨Z545,Z1638,(R u64 (R u60 Z3057 60) 64),Z545⟩,⟨Z791,(R u57 Z2067 57),Z3916,Z791⟩,⟨Z1008,Z2362,(R Z4005 u86 86),Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1165 71),Z2427,Z4049⟩,⟨Z387,(R (R Z1471 u30 30) u157 157),(R u120 Z2892 120),Z4146⟩,⟨Z599,Z1732,(R Z3262 u128 128),Z599⟩,⟨Z865,Z2168,Z3947,Z865⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1227 120),(R u57 Z2490 57),Z4069⟩,⟨Z467,Z1559,(R u121 Z2934 121),Z467⟩,⟨Z681,Z1852,Z3390,Z681⟩,⟨Z917,Z2253,Z3968,Z917⟩⟩,⟨⟨Z164,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2632,(R Z4091 u114 114)⟩,⟨Z509,Z1594,(R u60 (R u57 Z3002 57) 60),Z509⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1988 71) 101),Z3866,(R u71 Z748 71)⟩,⟨Z969,(R u101 Z2317 101),Z3989,Z969⟩⟩,⟨⟨(R u71 Z320 71),Z1388,Z2663,Z4117⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1656 u128 128),(R u126 (R u121 Z3132 121) 126),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z797,(R u121 Z2096 121),Z3922,Z797⟩,⟨Z1019,(R u126 Z2371 126),(R Z4009 u86 86),Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1175 71),Z2435,Z4054⟩,⟨Z440,Z1495,(R (R u120 Z2910 120) u128 128),(R Z4153 u114 114)⟩,⟨Z628,(R (R Z1763 u102 102) u114 114),Z3317,Z628⟩,⟨(R u26 Z875 26),(R (R Z2193 u44 44) u171 171),Z3951,(R u26 Z875 26)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 (R u26 Z1242 26) 57),(R u57 Z2503 57),(R Z4073 u114 114)⟩,⟨Z481,Z1580,(R u121 Z2938 121),Z481⟩,⟨Z701,Z1868,Z3501,Z701⟩,⟨Z935,Z2260,Z3972,Z935⟩⟩,⟨⟨Z184,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2644,Z4102⟩,⟨Z525,Z1600,(R u57 Z3014 57),Z525⟩,⟨Z770,Z2011,(R Z3901 u86 86),Z770⟩,⟨(R (R Z995 u28 28) u148 148),Z2336,(R Z3993 u114 114),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),Z1392,Z2683,(R Z4121 u114 114)⟩,⟨Z577,(R u37 (R u1 Z1678 1) 37),(R u121 Z3144 121),Z577⟩,⟨Z801,(R u121 Z2109 121),Z3926,Z801⟩,⟨Z1025,Z2385,(R Z4016 u86 86),Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1088,Z2411,Z4039⟩,⟨(R u71 Z362 71),Z1437,(R u120 Z2839 120),Z4133⟩,⟨Z588,Z1712,Z3211,Z588⟩,⟨Z811,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3938,Z811⟩⟩,⟨⟨(R u65 Z64 65),Z1194,Z2479,(R Z4059 u114 114)⟩,⟨(R u26 Z452 26),Z1529,(R u57 Z2927 57),(R u26 Z452 26)⟩,⟨Z641,Z1813,Z3328,Z641⟩,⟨(R u26 Z882 26),Z2218,Z3959,(R u26 Z882 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1253 57),(R (R (R Z2566 u54 54) u58 58) u178 178),Z4082⟩,⟨(R Z492 u90 90),Z1585,(R u121 Z2943 121),(R Z492 u90 90)⟩,⟨(R u71 Z733 71),(R u101 Z1898 101),Z3663,(R u71 Z733 71)⟩,⟨Z948,(R Z2273 u124 124),(R Z3980 u86 86),Z948⟩⟩,⟨⟨Z192,(R (R Z1363 u28 28) u155 155),Z2650,Z4107⟩,⟨Z538,Z1633,(R u121 Z3039 121),Z538⟩,⟨Z787,(R u120 Z2057 120),Z3910,Z787⟩,⟨Z1001,(R u126 Z2358 126),(R Z4002 u86 86),Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1158 71),Z2418,Z4043⟩,⟨(R u71 Z368 71),(R (R Z1468 u30 30) u157 157),(R u120 (R u118 Z2886 118) 120),Z4140⟩,⟨Z596,Z1727,(R Z3259 u128 128),Z596⟩,⟨(R u65 Z849 65),Z2165,Z3943,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1217 120),(R Z2486 u128 128),Z4066⟩,⟨(R u26 Z459 26),(R (R Z1547 u86 86) u90 90),(R u121 Z2931 121),(R u26 Z459 26)⟩,⟨(R Z649 u69 69),Z1822,Z3382,(R Z649 u69 69)⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),Z2222,Z3964,(R (R (R Z912 u86 86) u90 90) u114 114)⟩⟩,⟨⟨Z158,(R u121 Z1279 121),(R Z2616 u179 179),Z4088⟩,⟨Z499,Z1590,Z2999,Z499⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),Z3821,(R u71 Z742 71)⟩,⟨Z958,(R u101 Z2311 101),Z3986,Z958⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z1379,Z2657,Z4114⟩,⟨Z546,Z1653,(R u57 Z3118 57),Z546⟩,⟨Z794,(R u57 Z2074 57),Z3918,Z794⟩,⟨Z1009,(R u126 Z2365 126),(R Z4006 u86 86),Z1009⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1167 71),Z2430,Z4050⟩,⟨(R u65 Z415 65),(R (R Z1472 u30 30) u157 157),(R u120 (R u118 Z2897 118) 120),(R Z4147 u114 114)⟩,⟨Z602,Z1753,(R u64 (R u60 Z3270 60) 64),Z602⟩,⟨Z868,Z2169,Z3948,Z868⟩⟩,⟨⟨Z87,(R u120 Z1228 120),(R u57 Z2493 57),Z4070⟩,⟨Z470,Z1560,(R u121 Z2935 121),Z470⟩,⟨Z684,Z1861,Z3412,Z684⟩,⟨Z919,Z2254,Z3969,Z919⟩⟩,⟨⟨Z179,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2641,(R Z4092 u114 114)⟩,⟨Z512,Z1595,(R u60 (R u57 Z3003 57) 60),Z512⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),Z3868,(R u71 Z749 71)⟩,⟨Z970,Z2325,Z3990,Z970⟩⟩,⟨⟨(R u71 Z321 71),Z1389,(R u60 Z2667 60),Z4118⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1657 u128 128),(R u126 (R u121 Z3137 121) 126),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z798,(R u121 Z2100 121),Z3923,Z798⟩,⟨Z1020,(R u126 Z2374 126),(R Z4010 u86 86),Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1182,Z2465,Z4055⟩,⟨(R u26 Z443 26),Z1496,(R u57 Z2920 57),(R Z4157 u114 114)⟩,⟨Z629,Z1765,Z3319,Z629⟩,⟨Z876,(R (R Z2194 u44 44) u171 171),Z3952,Z876⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 (R u26 Z1244 26) 57),(R u121 Z2529 121),Z4074⟩,⟨(R Z487 u90 90),Z1581,(R u121 Z2939 121),(R Z487 u90 90)⟩,⟨Z702,Z1869,Z3609,Z702⟩,⟨Z938,Z2262,Z3973,Z938⟩⟩,⟨⟨Z186,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2645,Z4103⟩,⟨Z526,Z1603,(R u57 Z3015 57),Z526⟩,⟨Z771,Z2022,(R Z3902 u86 86),Z771⟩,⟨(R (R Z996 u28 28) u148 148),Z2340,Z3994,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1393,(R u120 Z2692 120),Z4123⟩,⟨Z579,(R u101 (R u65 Z1692 65) 101),(R u121 Z3150 121),Z579⟩,⟨Z802,Z2117,(R Z3927 u114 114),Z802⟩,⟨Z1028,Z2388,Z4034,Z1028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1129,Z2412,Z4040⟩,⟨(R u71 Z364 71),(R (R Z1443 u90 90) u124 124),(R u120 Z2841 120),(R Z4134 u114 114)⟩,⟨Z593,Z1723,Z3253,Z593⟩,⟨(R u1 Z814 1),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3939,(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z65 65),Z1196,(R Z2482 u128 128),Z4060⟩,⟨Z453,(R u126 Z1530 126),(R u57 Z2928 57),Z453⟩,⟨Z644,Z1814,Z3351,Z644⟩,⟨Z883,Z2219,Z3960,Z883⟩⟩,⟨⟨Z141,(R u121 Z1274 121),(R (R (R Z2567 u54 54) u58 58) u178 178),Z4085⟩,⟨Z493,Z1586,(R u121 Z2944 121),Z493⟩,⟨(R u71 Z736 71),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3665,(R u71 Z736 71)⟩,⟨Z950,(R Z2274 u124 124),Z3982,Z950⟩⟩,⟨⟨Z284,(R (R Z1364 u28 28) u155 155),Z2651,(R Z4108 u114 114)⟩,⟨Z540,Z1634,(R u121 Z3040 121),Z540⟩,⟨Z788,(R Z2059 u102 102),Z3914,Z788⟩,⟨Z1002,Z2359,(R Z4003 u86 86),Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1161 71),Z2420,(R Z4044 u114 114)⟩,⟨(R u71 Z369 71),(R (R Z1469 u30 30) u157 157),(R u120 (R u118 Z2888 118) 120),(R Z4141 u114 114)⟩,⟨Z597,Z1728,(R Z3260 u128 128),Z597⟩,⟨(R u65 Z851 65),Z2166,Z3944,(R u65 Z851 65)⟩⟩,⟨⟨(R u65 Z69 65),Z1225,(R Z2487 u128 128),Z4067⟩,⟨(R u26 Z460 26),Z1553,(R u121 Z2932 121),(R u26 Z460 26)⟩,⟨Z652,(R (R Z1839 u44 44) u164 164),Z3384,Z652⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z2250,Z3965,(R (R (R Z915 u86 86) u90 90) u114 114)⟩⟩,⟨⟨Z161,(R u121 Z1280 121),(R Z2618 u179 179),Z4089⟩,⟨Z500,Z1591,(R u60 (R u57 Z3000 57) 60),Z500⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),Z3823,(R u71 Z745 71)⟩,⟨Z961,(R u101 Z2313 101),Z3987,Z961⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1384,(R u60 Z2661 60),Z4115⟩,⟨Z548,(R Z1654 u128 128),(R u57 Z3123 57),Z548⟩,⟨Z795,(R u57 Z2076 57),Z3920,Z795⟩,⟨Z1017,(R u126 Z2367 126),(R Z4007 u86 86),Z1017⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1169 71),Z2432,Z4052⟩,⟨(R u65 Z424 65),Z1476,(R u120 (R u118 Z2898 118) 120),Z4148⟩,⟨Z605,(R (R Z1759 u102 102) u114 114),(R u64 (R u60 Z3271 60) 64),Z605⟩,⟨Z871,Z2170,Z3949,Z871⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1235,(R u57 Z2497 57),Z4071⟩,⟨Z477,Z1566,(R u121 Z2936 121),Z477⟩,⟨Z690,Z1865,Z3488,Z690⟩,⟨Z926,Z2256,Z3970,Z926⟩⟩,⟨⟨Z181,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2642,Z4094⟩,⟨Z522,Z1597,(R u57 Z3012 57),Z522⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1999 71) 101),Z3896,(R u71 Z751 71)⟩,⟨(R (R Z992 u28 28) u148 148),Z2329,Z3991,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z327 71),Z1390,(R u120 Z2679 120),Z4119⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1658 u128 128),(R u126 (R u121 Z3138 121) 126),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z799,(R u121 Z2102 121),Z3924,Z799⟩,⟨Z1021,Z2382,(R (R Z4011 u86 86) u114 114),Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1183,Z2468,Z4056⟩,⟨Z447,Z1497,(R u57 Z2922 57),Z4161⟩,⟨Z632,Z1773,Z3321,Z632⟩,⟨Z877,(R (R Z2195 u44 44) u171 171),Z3953,Z877⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 (R u26 Z1245 26) 57),(R (R (R Z2562 u54 54) u58 58) u178 178),Z4078⟩,⟨(R Z489 u90 90),Z1582,(R u121 Z2940 121),(R Z489 u90 90)⟩,⟨Z703,Z1870,Z3613,Z703⟩,⟨Z943,Z2264,(R Z3974 u114 114),Z943⟩⟩,⟨⟨Z187,Z1341,Z2646,Z4104⟩,⟨Z529,Z1605,(R u121 Z3036 121),Z529⟩,⟨Z776,(R u120 Z2054 120),Z3906,Z776⟩,⟨Z997,Z2342,Z3998,Z997⟩⟩,⟨⟨Z334,Z1425,Z2806,Z4130⟩,⟨Z584,(R u101 (R u65 Z1698 65) 101),(R u126 (R u118 Z3202 118) 126),Z584⟩,⟨Z803,Z2126,(R Z3928 u114 114),Z803⟩,⟨Z1032,Z2392,Z4035,Z1032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2192087 ok2192087)
