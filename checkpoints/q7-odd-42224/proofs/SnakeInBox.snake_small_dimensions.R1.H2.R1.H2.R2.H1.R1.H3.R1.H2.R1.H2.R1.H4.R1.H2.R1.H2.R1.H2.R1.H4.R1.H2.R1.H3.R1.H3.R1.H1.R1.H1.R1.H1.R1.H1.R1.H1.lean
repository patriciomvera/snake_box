import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2483619 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 9445881521099734106302) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 15301640232) (lf 11476983971) (lf 11476983971)) (lf 9371810785588483047582) (lf 8265136760400524181660)) (node (node (lf 1302673) (lf 3375413) (lf 1302673) (lf 1302673)) (node (lf 1053944578930204834) (lf 14228652116) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128107132035271) (lf 130307497681093)) (node (node (lf 6641530511650192507012) (lf 3490145) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 139653278580836) (lf 12282388627) (lf 12282388627)) (lf 123709085524113) (lf 68726792478821)) (node (node (lf 88521223397525) (lf 1695879) (lf 88521223397525) (lf 88521223397525)) (lf 9224227824150619963546) (lf 48933972287513) (lf 1859763))) (node (node (node (lf 4630814725) (lf 3293443) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 126455380754476) (lf 55528894275589) (lf 55528894275589)) (lf 1153027620231053472) (lf 140202833862871)) (node (node (lf 10805715085) (lf 3391803) (lf 10805715085) (lf 10805715085)) (node (lf 130303739076749) (lf 15033983072) (lf 130303739076749) (lf 130303739076749)) (lf 745551) (lf 13208364209916567142438)) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (lf 103366241173668) (lf 48933972369429) (lf 130307497500845)) (node (node (lf 4228128799) (lf 94568200896536) (lf 4228128799) (lf 4228128799)) (lf 106115557187757) (lf 1008925627905638600) (lf 2056315))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 138550545711156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926681079912863791333380) (lf 141302345490653)) (node (node (lf 10403111059) (lf 3375433) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 139651399532616) (lf 11745452199) (lf 11745452199)) (lf 5436448781) (lf 7047274537)) (node (node (lf 84122774184073) (lf 3391869) (lf 84122774184073) (lf 84122774184073)) (lf 855784546461073558) (lf 990910679573217476) (lf 1144045712696983758)) (node (node (lf 14966841503) (lf 139648178307096) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 1810525) (lf 16846250171))) (node (node (node (lf 24740957921293) (lf 3178789) (lf 24740957921293) (lf 24740957921293)) (node (lf 89464347826477860678565896) (lf 12886425658) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 98531217785703672605851654) (lf 15504023779)) (node (node (lf 86321931657363) (lf 3424599) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318457409680) (lf 123159530176596) (lf 97318457409680) (lf 97318457409680)) (lf 909391) (lf 15638249672)) (node (node (lf 120407060603027) (lf 10470088732) (lf 120407060603027) (lf 120407060603027)) (lf 11511025036863824265240) (lf 9076798002144061472918) (lf 1657384043480219696)) (node (node (lf 106113677893785) (lf 126454307012636) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405487) (lf 139103322218715) (lf 139104127525053)))) (node (node (node (node (lf 1335429) (lf 9408965512754617893054) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (lf 141300197744829) (lf 9298167940976408625308)) (node (node (lf 1433735) (lf 3506485) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307651596) (lf 15436611686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 114912455598217) (lf 128108474179749)) (node (node (lf 1237015) (lf 3391845) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 5839167571) (lf 7315693645)) (node (node (lf 121508719763613) (lf 14362402902) (lf 121508719763613) (lf 121508719763613)) (lf 33539064504365) (lf 6510288921) (lf 17114783959))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 102266661453876) (lf 125906229436579) (lf 125906229436579)) (lf 680003) (lf 140202699579551)) (node (node (lf 11879456905) (lf 3277119) (lf 11879456905) (lf 11879456905)) (node (lf 8707709974640019669132) (lf 15436636262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1679555) (lf 9076870068535266394278)) (node (node (lf 118209782210711) (lf 3441009) (lf 118209782210711) (lf 118209782210711)) (lf 103366241058964) (lf 12544200349672429731908) (lf 1135037413930401964)) (node (node (lf 4228112407) (lf 12886147096) (lf 4228112407) (lf 4228112407)) (lf 103916399665309) (lf 6376104027) (lf 8389615675))) (node (node (node (lf 22541666164741) (lf 3162391) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005338427555) (lf 12214362166) (lf 127005338427555) (lf 127005338427555)) (lf 125908377215173) (lf 141302345474209)) (node (node (lf 1220629) (lf 3293515) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 14362992726) (lf 16040452263) (lf 16040452263)) (lf 14832771277) (lf 860261)) (node (node (lf 720660063086346376) (lf 3506557) (lf 720660063086346376) (lf 720660063086346376)) (lf 1107989974220062870) (lf 990910679573102740) (lf 7449976937)) (node (node (lf 53328528793629) (lf 100066027552796) (lf 53328528793629) (lf 53328528793629)) (lf 9298010295745849426076) (lf 51133398294557) (lf 1711436586065690716))) (node (node (node (lf 95117487743109) (lf 3309863) (lf 95117487743109) (lf 95117487743109)) (node (lf 58827831877675) (lf 13893058618) (lf 58827831877675) (lf 58827831877675)) (lf 8486466157489704943750) (lf 15504007331)) (node (node (lf 117108525670547) (lf 3359067) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 139652204838996) (lf 3557187619) (lf 3557187619)) (lf 1958095) (lf 7181459499)) (node (node (lf 981871590655615122) (lf 12080021511) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665770) (lf 5973401685) (lf 811091)) (node (node (lf 106113677861009) (lf 12080021544) (lf 106113677861009) (lf 106113677861009)) (lf 106115691372703) (lf 139103053766813) (lf 1139548160517701820)))) (node (node (node (node (lf 1335443) (lf 141304224555201) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 13087637548) (lf 55528894275619) (lf 55528894275619)) (lf 106115557105825) (lf 53332690001951)) (node (node (lf 927837191354318982) (lf 3424567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390292621) (lf 1695811) (lf 97318390292621) (lf 97318390292621)) (lf 8560262142083443769540) (lf 8707908163813707907236)) (node (node (lf 47832446984211) (lf 3539301) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782356) (lf 14430150867) (lf 68726792429613)) (node (node (lf 121508719730829) (lf 15301927012) (lf 121508719730829) (lf 121508719730829)) (lf 68723570860077) (lf 119311441764505) (lf 16577650871))) (node (node (node (lf 13221798021) (lf 3178761) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 109963242962996) (lf 125906229436549) (lf 125906229436549)) (lf 1728707) (lf 1843297)) (node (node (lf 7674638256168252833928) (lf 3195205) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 13422420040) (lf 3154468903) (lf 3154468903)) (lf 1925327) (lf 9076870067985174806694)) (node (node (lf 1253401) (lf 3359091) (lf 1253401) (lf 1253401)) (lf 34638441930791) (lf 12544200349672429617172) (lf 8523735143)) (node (node (lf 10805829783) (lf 10201194520) (lf 10805829783) (lf 10805829783)) (lf 106115557138605) (lf 16846135515) (lf 8255135803))) (node (node (node (lf 79791760605864921497911300) (lf 3408153) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 13893025846) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125907840311429) (lf 9445746397715736690848)) (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719405) (lf 15302516836) (lf 3288719405) (lf 3288719405)) (lf 13758931085) (lf 7047258153)) (node (node (lf 972865490711134344) (lf 3408255) (lf 972865490711134344) (lf 972865490711134344)) (lf 3825655861) (lf 12617969311018801217558) (lf 7449747505)) (node (node (lf 10625473221738958618640) (lf 13087506460) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216705591) (lf 53332555767837) (lf 1711436585126035516))) (node (node (node (lf 112711552966797) (lf 3522857) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 125356808634426) (lf 102816082665643) (lf 102816082665643)) (lf 48933703852101) (lf 57731139264549)) (node (node (lf 117108525703317) (lf 3244383) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840803) (lf 138552827412566) (lf 3959840803) (lf 3959840803)) (lf 5436448785) (lf 16846266603)) (node (node (lf 1286173) (lf 12483354682) (lf 1286173) (lf 1286173)) (lf 94905178124557991190806554) (lf 53332287348761) (lf 2056439)) (node (node (lf 8264866511433774596240) (lf 548904) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911309487) (lf 139103322218701) (lf 1720444884832075870)))) (node (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 55528088969221) (lf 116559775957036) (lf 55528088969221) (lf 55528088969221)) (lf 869299194305052832) (lf 105784551419033653416149022)) (node (node (lf 5435957257) (lf 3277113) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577765) (lf 14228676692) (lf 130304007577765) (lf 130304007577765)) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 84023517546408279781031942) (lf 3457383) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996995749) (lf 14430134419) (lf 130307900350637)) (node (node (lf 8117414157133615939724) (lf 16912539772) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570810909) (lf 123709622493385) (lf 852024))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 117659824472116) (lf 30239321546787) (lf 30239321546787)) (lf 55531042054213) (lf 12986944728738332016672)) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 123158724870216) (lf 11879702699) (lf 11879702699)) (lf 1053962173398220994) (lf 57731273498697)) (node (node (lf 84628054252200188107210772) (lf 3449251) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11437233557518980268054) (lf 121510330785941) (lf 110621361574202983892762670)) (node (node (lf 12819095707) (lf 123155503644696) (lf 12819095707) (lf 12819095707)) (lf 139101174472877) (lf 14967070875) (lf 16980598971))) (node (node (node (lf 110511187435657) (lf 3490077) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339370061861) (lf 125356540198966) (lf 31339370061861) (lf 31339370061861)) (lf 8412670172895966150788) (lf 7181475939)) (node (node (lf 46731190509573) (lf 3473749) (lf 46731190509573) (lf 46731190509573)) (node (lf 3288670225) (lf 16913129596) (lf 3288670225) (lf 3288670225)) (lf 8707854109071898083468) (lf 7047028777)) (node (node (lf 32437539397651) (lf 3539327) (lf 32437539397651) (lf 32437539397651)) (lf 31339638497305) (lf 9076798002144061571270) (lf 1657385143260479536)) (node (node (lf 106113677910169) (lf 116558702215196) (lf 106113677910169) (lf 106113677910169)) (lf 69823216672799) (lf 51132995575837) (lf 139105067180221))) (node (node (node (lf 647199) (lf 3440941) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 1597632) (lf 129205167022243) (lf 129205167022243)) (lf 99135754527527676485877828) (lf 13134568226422340206660)) (node (node (lf 99516339626117) (lf 3342687) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 138553498501216) (lf 12148170915) (lf 12148170915)) (lf 101553310987325458780586000) (lf 16846250155)) (node (node (lf 51129237020685) (lf 1597575) (lf 51129237020685) (lf 51129237020685)) (lf 138001528610971) (lf 53332287332425) (lf 2056419)) (node (node (lf 11208532131) (lf 1695784) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 121510330736797) (lf 141304358887615))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9445881521099733975230) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 15435874344) (lf 12013854883) (lf 12013854883)) (lf 9371806279240076607646) (lf 9298167940976811344028)) (node (node (lf 1433745) (lf 3391797) (lf 1433745) (lf 1433745)) (node (lf 1053944579064422562) (lf 14362869846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 114912455614601) (lf 125909316706469)) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824099) (lf 138553901154406) (lf 12550824099) (lf 12550824099)) (lf 941365585509941392) (lf 59930565189677)) (node (node (lf 121506840682651) (lf 14227767303) (lf 121506840682651) (lf 121506840682651)) (lf 9224218816401005428890) (lf 5973385241) (lf 1728691))) (node (node (node (lf 10000343173) (lf 3326211) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 138550008840236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1153027620096835744) (lf 123710025162911)) (node (node (lf 11879456909) (lf 3440955) (lf 11879456909) (lf 11879456909)) (node (lf 6936768500368374268044) (lf 15301640259) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 876623) (lf 131407277777063)) (node (node (lf 118209782161559) (lf 3309935) (lf 118209782161559) (lf 118209782161559)) (lf 103366241173652) (lf 51132995624981) (lf 139104127393965)) (node (node (lf 6375612447) (lf 98966247473176) (lf 6375612447) (lf 6375612447)) (lf 106115557187741) (lf 1008925627905638552) (lf 8523849851))) (node (node (node (lf 1368199) (lf 3326223) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 139650057355316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747322053) (lf 123710025212065)) (node (node (lf 12013756563) (lf 3457353) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 14227767375) (lf 12819226795) (lf 12819226795)) (lf 6241755205) (lf 7047274569)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (lf 1107989974220161190) (lf 990910679573217428) (lf 1076488969238724782)) (node (node (lf 8191210140627843104918) (lf 10469310492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905906333) (lf 53332555817045) (lf 16846119099))) (node (node (node (lf 24740957888517) (lf 3195173) (lf 24740957888517) (lf 24740957888517)) (node (lf 1400875) (lf 13087752250) (lf 1400875) (lf 1400875)) (lf 127008023060679) (lf 15772459235)) (node (node (lf 99516071190675) (lf 3473751) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 125358553464916) (lf 1466419) (lf 1466419)) (lf 1712335) (lf 15638233288)) (node (node (lf 120409073885339) (lf 327687) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 9076798001593970114710) (lf 1007715)) (node (node (lf 123705863938201) (lf 138548935098396) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405471) (lf 123709890977949) (lf 1153060609606910172)))) (node (node (node (node (lf 1597573) (lf 141304359002337) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 100067101294636) (lf 55528088969251) (lf 55528088969251)) (lf 106115691323553) (lf 1826911)) (node (node (lf 1433759) (lf 3522869) (lf 1433759) (lf 1433759)) (node (lf 90673421238057828838834188) (lf 16913006716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 128107668906181) (lf 130307497435301)) (node (node (lf 30238247673875) (lf 3424613) (lf 30238247673875) (lf 30238247673875)) (lf 33538930286629) (lf 6107603027) (lf 7315693613)) (node (node (lf 103914386137229) (lf 15033171975) (lf 103914386137229) (lf 103914386137229)) (lf 33539064504349) (lf 5973286937) (lf 17114783927))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 12886376500) (lf 99517413499013) (lf 99517413499013)) (lf 811075) (lf 8265145767599913156766)) (node (node (lf 14026940553) (lf 3350935) (lf 14026940553) (lf 14026940553)) (node (lf 8707709976289488437388) (lf 16912449603) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1794253) (lf 8781695141208057757862)) (node (node (lf 6715326495144419672198) (lf 3457393) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 12544200349672429731860) (lf 1957999)) (node (node (lf 6375596055) (lf 10201096216) (lf 6375596055) (lf 6375596055)) (lf 139100906021045) (lf 104576584825608357357961242) (lf 8523833451))) (node (node (node (lf 22541666230281) (lf 3227927) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875298467) (lf 13087719478) (lf 127005875298467) (lf 127005875298467)) (lf 117111478853765) (lf 8302034753247350751392)) (node (node (lf 29138736029715) (lf 3342667) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 15033172047) (lf 16040583343) (lf 16040583343)) (lf 15906513101) (lf 7047258185)) (node (node (lf 7969714099905612644488) (lf 3539325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653868811560468630) (lf 1761367) (lf 7449976881)) (node (node (lf 53328528777241) (lf 102265050841116) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 68725718605853) (lf 1711436586065690684))) (node (node (node (lf 95118293082253) (lf 3375401) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994736874783114616866) (lf 116560715481146) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1646665) (lf 15772442787)) (node (node (lf 117110136283283) (lf 3473755) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (lf 1712209) (lf 109412288176133265261609002)) (node (node (lf 981886983952629915) (lf 12080701492) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124558541550665754) (lf 48934106603545) (lf 811059)) (node (node (lf 123705863905425) (lf 12214255656) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117047) (lf 123709890928845) (lf 1153060608667254972)))) (node (node (node (node (lf 1597587) (lf 141304291885280) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 109962706092076) (lf 29140078370853) (lf 29140078370853)) (lf 141300197728433) (lf 69825498701855)) (node (node (lf 1187857) (lf 3473719) (lf 1187857) (lf 1187857)) (node (lf 130304812884139) (lf 1597519) (lf 130304812884139) (lf 130304812884139)) (lf 7969930299079227113608) (lf 1044961022799544484)) (node (node (lf 47832447049751) (lf 3359079) (lf 47832447049751) (lf 47832447049751)) (lf 11363446580124630417428) (lf 14698586323) (lf 59930162339885)) (node (node (lf 6936696433977169445004) (lf 15435874311) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860061) (lf 123709622509769) (lf 1144050110474928310))) (node (node (node (lf 7231862348606289805445) (lf 3211529) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 810742502000967812) (lf 12080242740) (lf 810742502000967812) (lf 810742502000967812)) (lf 1859779) (lf 53332690018385)) (node (node (lf 1543675923) (lf 3227973) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 13893173320) (lf 7449468971) (lf 7449468971)) (lf 1794243) (lf 1908841)) (node (node (lf 18143619768341) (lf 3391859) (lf 18143619768341) (lf 18143619768341)) (lf 34638441930775) (lf 121510599237843) (lf 7449927727)) (node (node (lf 12819112095) (lf 13892780056) (lf 12819112095) (lf 12819112095)) (lf 106115557138589) (lf 14832853147) (lf 17114833147))) (node (node (node (lf 84122371432581) (lf 3424537) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035927981531652230) (lf 116560447045686) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 125908377182341) (lf 9445746396616225063072)) (node (node (lf 46731190542357) (lf 3375445) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719401) (lf 15435874383) (lf 3288719401) (lf 3288719401)) (lf 15906611405) (lf 57731139051561)) (node (node (lf 972865490711117960) (lf 3441023) (lf 972865490711117960) (lf 972865490711117960)) (lf 31339772715033) (lf 12617996333166656798742) (lf 7315726417)) (node (node (lf 10625756950164884619280) (lf 109961632350236) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 69823216705583) (lf 53332555702301) (lf 141304224768237))) (node (node (node (lf 918828891648401540) (lf 3195179) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102815948431523) (lf 126456320278586) (lf 102815948431523) (lf 102815948431523)) (lf 57729796874309) (lf 59930430971973)) (node (node (lf 99516071190661) (lf 3277151) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959840787) (lf 139652339056726) (lf 3959840787) (lf 3959840787)) (lf 6510223433) (lf 15906726059)) (node (node (lf 18143888236565) (lf 1572999) (lf 18143888236565) (lf 18143888236565)) (lf 105016045559987) (lf 5973401673) (lf 2023651)) (node (node (lf 1335331) (lf 1597480) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 123709890863261) (lf 1720444884832075838)))) (node (node (node (node (lf 4630585349) (lf 3195139) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338053) (lf 117659287601196) (lf 29140078338053) (lf 29140078338053)) (lf 1153027620231151792) (lf 105785658223678075989245982)) (node (node (lf 5436088337) (lf 3309881) (lf 5436088337) (lf 5436088337)) (node (lf 130304812916909) (lf 14362001475) (lf 130304812916909) (lf 130304812916909)) (lf 8560262142083443753096) (lf 13208364209916567371846)) (node (node (lf 100615582834835) (lf 3506535) (lf 100615582834835) (lf 100615582834835)) (lf 103915996995733) (lf 14698569875) (lf 139104127639725)) (node (node (lf 8117414155484147122316) (lf 17046757502) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570745373) (lf 123709622493337) (lf 720952))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 123157382692916) (lf 30239724216359) (lf 30239724216359)) (lf 55531042086981) (lf 12986944727638820388896)) (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (lf 1679437) (lf 57731273498665)) (node (node (lf 84628054252200188107210760) (lf 3187075) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11437260579116744491030) (lf 121510599237829) (lf 140203773485287)) (node (node (lf 14966579355) (lf 125354526933016) (lf 14966579355) (lf 14966579355)) (lf 139101174472861) (lf 14698569883) (lf 17114816747))) (node (node (node (lf 684626317392527492) (lf 3522845) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826477860678582308) (lf 126456051843126) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1630279) (lf 6778806307)) (node (node (lf 46732801187861) (lf 3490133) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 17046683727) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 663631) (lf 7047028777)) (node (node (lf 50031738724379) (lf 10200743943) (lf 50031738724379) (lf 50031738724379)) (lf 3825639465) (lf 8191327264458147414166) (lf 13577299093589848621104)) (node (node (lf 123705863954585) (lf 117658213859356) (lf 123705863954585) (lf 123705863954585)) (lf 11732412989545260630046) (lf 68725718556701) (lf 139105067049149))) (node (node (node (lf 647215) (lf 3457325) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 13423345736) (lf 837765199746654370) (lf 837765199746654370)) (lf 99135754527527676485877768) (lf 13134568226422340206628)) (node (node (lf 117108525670533) (lf 3375457) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 139653010145376) (lf 12148170899) (lf 12148170899)) (lf 123709085556937) (lf 9224444023324234498218)) (node (node (lf 85837127663781805736280084) (lf 13422878792) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7010609527555859234970) (lf 6510288981) (lf 2056403)) (node (node (lf 11476967587) (lf 14227767336) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 139103053717661) (lf 140204310257855))))) (node (node (node (node (node (lf 1106053) (lf 9445881521099197104318) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 16912449576) (lf 12013887651) (lf 12013887651)) (lf 106115691421873) (lf 9298167940976811278492)) (node (node (lf 1695889) (lf 3424565) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 15033958496) (lf 1417261) (lf 1417261)) (lf 119310502125705) (lf 130307766132933)) (node (node (lf 7822230218758660702340) (lf 3342691) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 139653412798566) (lf 12550824083) (lf 12550824083)) (lf 1008921229322190992) (lf 68726792478765)) (node (node (lf 121506572230805) (lf 14228185172) (lf 121506572230805) (lf 121506572230805)) (lf 9224227823600260169882) (lf 6510288969) (lf 1126035161941164210))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499043) (lf 139649520484396) (lf 99517413499043) (lf 99517413499043)) (lf 565315) (lf 140202833862815)) (node (node (lf 14026940557) (lf 3522875) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486564) (lf 15302418532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328519692063703106) (lf 131407143297191)) (node (node (lf 100615985488019) (lf 3375473) (lf 100615985488019) (lf 100615985488019)) (lf 99517749035156) (lf 51133264076869) (lf 1135037413930598604)) (node (node (lf 2080595991) (lf 100065759117336) (lf 2080595991) (lf 2080595991)) (lf 139101174472891) (lf 1008925627905540248) (lf 8389615723))) (node (node (node (lf 1630343) (lf 3424531) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 102266795671606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125907840344261) (lf 141302345474265)) (node (node (lf 14161240211) (lf 3195211) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 14228774996) (lf 16040452267) (lf 16040452267)) (lf 5167947789) (lf 7047274537)) (node (node (lf 119307817394327) (lf 3441021) (lf 119307817394327) (lf 119307817394327)) (lf 1107989974220161174) (lf 972894631594852500) (lf 1144045712696787118)) (node (node (lf 1318945) (lf 94568469331996) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 53332555816989) (lf 9372081034554964132026))) (node (node (node (lf 42334217805837) (lf 3211559) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747504683) (lf 109963645616186) (lf 32438747504683) (lf 32438747504683)) (lf 7896134315035445444742) (lf 15369789603)) (node (node (lf 117108257235091) (lf 3490135) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 126458065109076) (lf 3691421747) (lf 3691421747)) (lf 1695943) (lf 1925227)) (node (node (lf 102815008776339) (lf 1105960) (lf 102815008776339) (lf 102815008776339)) (lf 34638576050203) (lf 1777753) (lf 1007699)) (node (node (lf 106113677893777) (lf 139648446742556) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117051) (lf 139103053766869) (lf 1153060609606910140)))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 102266124582956) (lf 29140078338083) (lf 29140078338083)) (lf 141300197744817) (lf 69825498701915)) (node (node (lf 1695903) (lf 3359031) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307602444) (lf 17047224446) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 128106595131529) (lf 1062977070778040516)) (node (node (lf 30238650343447) (lf 3457381) (lf 30238650343447) (lf 30238650343447)) (lf 31339638464533) (lf 5704933395) (lf 8389500973)) (node (node (lf 121506572181645) (lf 15033491552) (lf 121506572181645) (lf 121506572181645)) (lf 68723570860085) (lf 123709622509781) (lf 16577781975))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 12080144436) (lf 125906229502117) (lf 125906229502117)) (lf 1614019) (lf 9371954918371161129118)) (node (node (lf 11879587985) (lf 3547567) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 16913031292) (lf 1433647) (lf 1433647)) (lf 1925325) (lf 9076843046387410583718)) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638441930803) (lf 12544182333624451366932) (lf 7449960551)) (node (node (lf 6375858207) (lf 13087473688) (lf 6375858207) (lf 6375858207)) (lf 103916399599773) (lf 14967087323) (lf 8523833435))) (node (node (node (lf 40134926082057) (lf 3277079) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 109963377180726) (lf 127005875364007) (lf 127005875364007)) (lf 125907571875973) (lf 9445746397716005191840)) (node (node (lf 46731190509587) (lf 3211601) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781505959783715651750) (lf 15034081376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738501) (lf 7047258153)) (node (node (lf 972865490711134356) (lf 3359103) (lf 972865490711134356) (lf 972865490711134356)) (lf 31339772813353) (lf 12617996333166656897094) (lf 7449944145)) (node (node (lf 53328528777233) (lf 12886179868) (lf 53328528777233) (lf 53328528777233)) (lf 34638576148527) (lf 53332555767885) (lf 1711436586065559612))) (node (node (node (lf 112710479126669) (lf 3408169) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994736881380318601250) (lf 117660227125306) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 44535120453701) (lf 1876069)) (node (node (lf 86321931657349) (lf 3490139) (lf 86321931657349) (lf 86321931657349)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (lf 5436448841) (lf 16040960235)) (node (node (lf 981886983818403986) (lf 12214255623) (lf 981886983818403986) (lf 981886983818403986)) (lf 94905178124558541550600218) (lf 53332287348809) (lf 679987)) (node (node (lf 123708011454617) (lf 12482723880) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117039) (lf 139103322218709) (lf 2089087)))) (node (node (node (node (lf 1597603) (lf 141304291885248) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 11543371820) (lf 55528357437477) (lf 55528357437477)) (lf 141300197728417) (lf 69825364451359)) (node (node (lf 5435957261) (lf 3522871) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511141) (lf 1695939) (lf 103915728511141) (lf 103915728511141)) (lf 8560226109437932765320) (lf 1062975421309026468)) (node (node (lf 84022336846697872777953286) (lf 3408231) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363464594523139899412) (lf 14295916691) (lf 68726792233005)) (node (node (lf 8117288054694580748428) (lf 15436144742) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33538661785629) (lf 123709622509721) (lf 7047159865))) (node (node (node (lf 1105927) (lf 3227913) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 13893009460) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1613893) (lf 12986944728738600517712)) (node (node (lf 1812127763) (lf 3293509) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (lf 1925315) (lf 7047274597)) (node (node (lf 31337759301641) (lf 3424627) (lf 31337759301641) (lf 31337759301641)) (lf 11437260579666835947558) (lf 119311307530437) (lf 8523735087)) (node (node (lf 14966595743) (lf 116558433779736) (lf 14966595743) (lf 14966595743)) (lf 139101174472885) (lf 14967070931) (lf 16980599019))) (node (node (node (lf 110510650499205) (lf 3473689) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833174565) (lf 117659958689846) (lf 31338833174565) (lf 31338833174565)) (lf 7822338331541218279556) (lf 1859683)) (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703017) (lf 15436734566) (lf 3288703017) (lf 3288703017)) (lf 14832738445) (lf 860233)) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (lf 3825655849) (lf 12617996332616565440534) (lf 7315529777)) (node (node (lf 88521357631641) (lf 10469629980) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705567) (lf 68725987057693) (lf 141304224768189))) (node (node (node (lf 385041) (lf 3309867) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 138550948364346) (lf 129204227498147) (lf 129204227498147)) (lf 48933166948361) (lf 57731139018789)) (node (node (lf 117108257235077) (lf 3293535) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 125359358771296) (lf 12282405043) (lf 12282405043)) (lf 53331750363153) (lf 16846282987)) (node (node (lf 18143888236557) (lf 1597447) (lf 18143888236557) (lf 18143888236557)) (lf 105016045559979) (lf 48934106505241) (lf 2023635)) (node (node (lf 2885984291) (lf 13422362664) (lf 2885984291) (lf 2885984291)) (lf 140200551866551) (lf 139103322218653) (lf 1720444884831944766)))) (node (node (node (node (lf 4630618117) (lf 3227907) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 123156845821996) (lf 55528894341157) (lf 55528894341157)) (lf 1153027620231151776) (lf 123710025195735)) (node (node (lf 5436219409) (lf 3326265) (lf 5436219409) (lf 5436219409)) (node (lf 103915460010125) (lf 14362894422) (lf 103915460010125) (lf 103915460010125)) (lf 647245) (lf 13208364209916567371814)) (node (node (lf 118207768879251) (lf 3359083) (lf 118207768879251) (lf 118207768879251)) (lf 99517816152213) (lf 8043744303020015894674) (lf 139104127590605)) (node (node (lf 8117414157133615890572) (lf 85772107743256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11658617006051033448476) (lf 119311307448473) (lf 6980042808))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 125356405981236) (lf 56628540153895) (lf 56628540153895)) (lf 55531042021381) (lf 123710025212121)) (node (node (lf 12013707411) (lf 3260743) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 126457259802696) (lf 12819243183) (lf 12819243183)) (lf 5436448837) (lf 860263)) (node (node (lf 84628054252200188107194376) (lf 3219847) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015642742935) (lf 119311307415701) (lf 140203773485231)) (node (node (lf 12819095703) (lf 126454038577176) (lf 12819095703) (lf 12819095703)) (lf 103915996946589) (lf 16846119067) (lf 17114816731))) (node (node (node (lf 900799099506311300) (lf 3178785) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 89464347790445215167578120) (lf 138550679928886) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 56630687899719) (lf 6913024035)) (node (node (lf 46732801122309) (lf 3359063) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751783085) (lf 17047347326) (lf 106114751783085) (lf 106114751783085)) (lf 647239) (lf 128108608659657)) (node (node (lf 102815008792731) (lf 10201653272) (lf 102815008792731) (lf 102815008792731)) (lf 3825639449) (lf 9076798002144061571222) (lf 1657385143260282928)) (node (node (lf 123708011454623) (lf 123155772080156) (lf 123708011454623) (lf 123708011454623)) (lf 11732696719070832476190) (lf 68725718491165) (lf 141304224653501))) (node (node (node (lf 9961593105864873607174) (lf 3522861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 1572943) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 99135754527527676485861384) (lf 13134550210374361710628)) (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 126459138850916) (lf 12550856883) (lf 12550856883)) (lf 114912724066449) (lf 1941613)) (node (node (lf 85837127663780156267462668) (lf 1695751) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 9224227824150620029098) (lf 53332287332377) (lf 2056371)) (node (node (lf 12013838499) (lf 14362001448) (lf 12013838499) (lf 12013838499)) (lf 140200551833759) (lf 139103053652125) (lf 140203773386943))))) (node (node (node (node (node (lf 1204357) (lf 9445881518900173848766) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 17046683688) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691421857) (lf 9298154428528259072156)) (node (node (lf 1302663) (lf 3473717) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307651620) (lf 15302393956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128106595147913) (lf 130307766132901)) (node (node (lf 7822230220957683957892) (lf 3375461) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6863008549520194945170) (lf 139654889193596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1728595) (lf 8389501029)) (node (node (lf 121506572230797) (lf 14362001415) (lf 121506572230797) (lf 121506572230797)) (lf 1548349) (lf 53332287234073) (lf 17114783975))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 100067638165556) (lf 125905692565667) (lf 125905692565667)) (lf 581699) (lf 140202699612375)) (node (node (lf 10805715081) (lf 3326269) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488486540) (lf 15435874371) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1695949) (lf 9076870068535266394310)) (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (lf 846776247694688404) (lf 51133264076821) (lf 1067481769849749676)) (node (node (lf 6375596059) (lf 102264782405656) (lf 6375596059) (lf 6375596059)) (lf 103916399665325) (lf 1008925627771322520) (lf 8389615707))) (node (node (node (lf 1122313) (lf 3178773) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 12886392886) (lf 100617059360931) (lf 100617059360931)) (lf 112713432342661) (lf 141302345474257)) (node (node (lf 7748434236364146507923) (lf 3244363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 14362001487) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 57731273269289)) (node (node (lf 119307280507017) (lf 3473789) (lf 119307280507017) (lf 119307280507017)) (lf 1107986125593821334) (lf 990909030104334484) (lf 1144045712428351662)) (node (node (lf 18144022470681) (lf 98966515908636) (lf 18144022470681) (lf 18144022470681)) (lf 9298023808194401632412) (lf 68725718605909) (lf 2072701))) (node (node (node (lf 9887797112474236461060) (lf 3227943) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 32438613270563) (lf 12482895930) (lf 32438613270563) (lf 32438613270563)) (lf 8486430125394151096454) (lf 15772475619)) (node (node (lf 99516339626131) (lf 3539287) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 138552693194836) (lf 3959857203) (lf 3959857203)) (lf 1827023) (lf 7449960491)) (node (node (lf 837756402579759250) (lf 11543830572) (lf 837756402579759250) (lf 837756402579759250)) (lf 94902964506261946789871642) (lf 53332287348821) (lf 1007667)) (node (node (lf 123708011454621) (lf 11543085096) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372719) (lf 121510733455517) (lf 1153060609606779068)))) (node (node (node (node (lf 1335431) (lf 141304358772929) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 12886310956) (lf 55528357404707) (lf 55528357404707)) (lf 141300197744801) (lf 69825498701911)) (node (node (lf 1695919) (lf 3408183) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 13423370312) (lf 97318390292645) (lf 97318390292645)) (lf 128107668971721) (lf 1062977070778040484)) (node (node (lf 47832447000599) (lf 3506533) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608782372) (lf 6107619411) (lf 7315497005)) (node (node (lf 121508719730837) (lf 15301640199) (lf 121508719730837) (lf 121508719730837)) (lf 33539064438813) (lf 119311441764553) (lf 16577781943))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 13087703092) (lf 125905692565637) (lf 125905692565637)) (lf 1630403) (lf 9371950412022486253726)) (node (node (lf 14027202705) (lf 3178821) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 17047249022) (lf 4228259887) (lf 4228259887)) (lf 1794255) (lf 9076870068535266164902)) (node (node (lf 7896026205551422750854) (lf 3539313) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772796951) (lf 12544200348022960848916) (lf 8523735147)) (node (node (lf 10805829787) (lf 109961363914776) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 14832853203) (lf 8523833403))) (node (node (node (lf 79791760533807327459983364) (lf 3375385) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 12214460470) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377247941) (lf 9445746397716005126304)) (node (node (lf 46732801122323) (lf 3244369) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 15301640271) (lf 1450033) (lf 1450033)) (lf 15906480325) (lf 7047258185)) (node (node (lf 972861642219094152) (lf 3383707) (lf 972861642219094152) (lf 972861642219094152)) (lf 31339772813337) (lf 12617996333166656897046) (lf 7449944113)) (node (node (lf 53328528744465) (lf 10469531676) (lf 53328528744465) (lf 53328528744465)) (lf 34638576148511) (lf 68725987057749) (lf 14020088513050138345532))) (node (node (node (lf 95118293049477) (lf 3457321) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218878664867) (lf 123157785346106) (lf 96218878664867) (lf 96218878664867)) (lf 57729259987013) (lf 57731139264581)) (node (node (lf 99516339658901) (lf 3211615) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405331) (lf 126458199326806) (lf 3691405331) (lf 3691405331)) (lf 6510223437) (lf 15906726115)) (node (node (lf 981886983952621714) (lf 12214919222) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178115550791936065562) (lf 6510288983) (lf 1666398938913718322)) (node (node (lf 123708011454609) (lf 1572904) (lf 123708011454609) (lf 123708011454609)) (lf 140200686117023) (lf 123709890928797) (lf 69826438225983)))) (node (node (node (node (lf 873787397950718084) (lf 141304291655872) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 13892943916) (lf 55528894308389) (lf 55528894308389)) (lf 141300197630113) (lf 69825364418591)) (node (node (lf 3288473609) (lf 3178809) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 14227767363) (lf 97318390243469) (lf 97318390243469)) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 84023517438318590189256710) (lf 3424615) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464596172608667668) (lf 14698602707) (lf 139104127639781)) (node (node (lf 8117414157133615939732) (lf 16912449543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 119311441666201) (lf 852056))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (lf 55530505183301) (lf 12986944728738600517664)) (node (node (lf 82814444134824463330082835) (lf 3162439) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449600047) (lf 117661166649416) (lf 7449600047) (lf 7449600047)) (lf 1925339) (lf 7047274597)) (node (node (lf 84628054144109948558278664) (lf 3252619) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11437260579666835947542) (lf 121510330785989) (lf 69826438291503)) (node (node (lf 10671579287) (lf 117657945423896) (lf 10671579287) (lf 10671579287)) (lf 106115557073053) (lf 16846151899) (lf 16980599003))) (node (node (node (lf 110511187370117) (lf 3490073) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339370061863) (lf 123157516910646) (lf 31339370061863) (lf 31339370061863)) (lf 8412634141899923931268) (lf 6913040483)) (node (node (lf 29139004465157) (lf 3424597) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288702993) (lf 16912449615) (lf 3288702993) (lf 3288702993)) (lf 15906480269) (lf 860201)) (node (node (lf 32437673631771) (lf 3506559) (lf 32437673631771) (lf 32437673631771)) (lf 3825655833) (lf 122609976533143) (lf 1657385143260479568)) (node (node (lf 106113677910173) (lf 13892812828) (lf 106113677910173) (lf 106113677910173)) (lf 69823216672815) (lf 68725718556749) (lf 139105067180253))) (node (node (node (lf 647185) (lf 3326251) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 139650460008506) (lf 129205167038635) (lf 129205167038635)) (lf 48933703852041) (lf 59930162274341)) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550840499) (lf 126458870415456) (lf 12550840499) (lf 12550840499)) (lf 6510223377) (lf 16040943787)) (node (node (lf 51129505521691) (lf 1105987) (lf 51129505521691) (lf 51129505521691)) (lf 105015911211163) (lf 5973401625) (lf 2023603)) (node (node (lf 6644080675) (lf 647208) (lf 6644080675) (lf 6644080675)) (lf 140200551866543) (lf 139103053717709) (lf 1720444884026638398)))) (node (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 55528357404677) (lf 125355869110316) (lf 55528357404677) (lf 55528357404677)) (lf 9445602264933595480224) (lf 140202833862875)) (node (node (lf 9731940489) (lf 3359035) (lf 9731940489) (lf 9731940489)) (node (lf 130304812884133) (lf 15033172035) (lf 130304812884133) (lf 130304812884133)) (lf 745549) (lf 13208337187768711561254)) (node (node (lf 100615985504407) (lf 3211631) (lf 100615985504407) (lf 100615985504407)) (lf 103915996881045) (lf 1744981) (lf 139104127590573)) (node (node (lf 2214846487) (lf 10200875032) (lf 2214846487) (lf 2214846487)) (lf 106115557187765) (lf 123709622395033) (lf 6980042808))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 126455917625396) (lf 56628540203047) (lf 56628540203047)) (lf 97926090784102505085681668) (lf 123710025212113)) (node (node (lf 14161191059) (lf 3342663) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 138551887888456) (lf 16040468655) (lf 16040468655)) (lf 6241787981) (lf 7047274569)) (node (node (lf 88520954929301) (lf 3375485) (lf 88520954929301) (lf 88520954929301)) (lf 135802505322663) (lf 121510330671253) (lf 140203773452463)) (node (node (lf 14966579351) (lf 138548666662936) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 9224371956933029675162) (lf 17114816699))) (node (node (node (lf 1155085) (lf 3277089) (lf 1155085) (lf 1155085)) (node (lf 89464347826474012186542088) (lf 139650191573046) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 98530627489893313900199942) (lf 106993846205060452603936802)) (node (node (lf 83418980732527781374738436) (lf 3408215) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766673) (lf 117661971955796) (lf 106114751766673) (lf 106114751766673)) (lf 778319) (lf 15638249700)) (node (node (lf 102814874558611) (lf 10469212167) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 9076770979996205891734) (lf 1657385142991847472)) (node (node (lf 88521223381137) (lf 125354795368476) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405495) (lf 123709890978005) (lf 141304224522429))) (node (node (node (lf 1187975) (lf 3178801) (lf 1187975) (lf 1187975)) (node (lf 1053944579064430763) (lf 1695936) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128106595147973) (lf 13134568226422339960868)) (node (node (lf 117110136283269) (lf 3440993) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 138553766936676) (lf 12282388643) (lf 12282388643)) (lf 123709085556881) (lf 7315742821)) (node (node (lf 85837127663781805736230924) (lf 1105999) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9224227824150620029082) (lf 5973385289) (lf 1859795)) (node (node (lf 15235063971) (lf 15033172008) (lf 15235063971) (lf 15235063971)) (lf 9371810785588751483038) (lf 9298167940976811344076) (lf 9445881521099734106334))))))
set_option maxRecDepth 524288 in
private def p2483619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33163bd87711987048c2af4cc188721b2c33f4ca78182329a65fc657197b1c2c33d4cbb82460d1265cc0d50a5932de36a879e98371ecc60d8a42996b1b0c3ce4c1b8f66306c5578add18321ed465a879b0af6160c2bf8afb13822b045928a8c996b1ecc60d87d3155e2b7460c87790f3615fc56087990d661b2458084450d19306e3d98c1a99670d743cd4cb187960b3c20c4caf8d922fe260dc35b140d2c9659281ed0b3e306a62dc7b3155e2b7460c87b50ef6316a656c44f0d2932ae11d83cd066932a63bd84430b1e1502653c1b702dd3296226869299471f3c3b1867a99430e241738b5096b3076c5ac4c9f80462de264ec35506b60d7c52f8a4313820bd464dc123068d32662c5879e992f19843c684630dba1ab264ac23d0669324e1a88c918b0a1e72647c6d50f2d323601c803b0671322e3c7879115ca15a45774c898cf61d8c3e54c878d7608f412d4c8586fa0dec3e181b702d131ce2f28c729907253c46e4c8185fa0f7c1bf4c7f872e0c3a63ec0bb0b6605a263dc39f05ee0c82454c83f124222a263cc6c90f2d211e056809081bf000c06f88191276211a63bc22f044e005a635c77b18d531d6227854098e7144c2a34c71876a2e5a637c3b50fcd31b633084490dba1a4a635c5410f6a1edc22784b898cf319c3cc4c698c3a145c2ac4c678dae270a632c11f01212d8e5b1889e98c72d246294c618a26150262fc0f50a89317602b844b092d316e5948c5a8aaf155c2494c5b8886150262cc0ad057e024262bc12308c6157a62ac6570cf5314e3d187ca98a30b9c1c68315189f2d243e54c4d92722512625c6ed0e8a0b2c162837c9893118c5fb877f0d59311e284854e988b1ebc1b44c438ece1fd2620c6db0f3d30fe4a28c3d9272235a61dc3d1066d078e2cf81e290b309c4048815d07e60dfa138c27110b130e6224868c986f1cc43ab4c358d921e725cbc80d172d30ce332868e918b2314252485987e20df2415c82b10b130c63c58344985f0d443cc43f98d661e5a1fbc3f707f20242616c6210f12200a5bcc2ff16f130ae2bd879a985309cc1c14c2781e217ec288854283c7078c0a54be187c22f82612c60f0fe9308e359879898430fd41a24c1f8efe150a60ec1e103c62a1260dc4fb0ca530663da87b70971305e2fd83bb0fcd30562b7879a98272e0c49f4ba587da0fbc0484913974a244a608c3df0689303e5b0852c981b2d8418a4c0b860a0c0c00b4c098cc21a32603c3bf180b08941934c03844a2ff2600c78b07fa0d125ffc4cf099a1f8a5fec3bf06412fee3c38802917b248445e4bf98ad21e5a5fbc4630f1a157a5fac7a30e221f2a5f9c5150a892fc63d487cc97df0d143b8837e97db1b243cc487b851a21ec3e54beb925a251a5f4c4490d252f9e1f5878b10012f9600b842d085e125a5f1c42308320fac4094be187c602425eccbd907ce2f7e3bb834897bb240c4a44bdb836602425ecc3e70681216e4148886905b20b442d487b928e24b443d4bd78ec219fc5eac9271213250c4844bd38af61e725e8c39b071e29d25e7c2f906412f36289854297971f943f587b516512eee3bf8665177615125e4c3210646038c5be4bc781d62eda5e2c3b506452f0e17d80e306452e465c888d497831c7c3f24873927a21ca54cca99002d2efe2b4879a977b1af43cc4bbb81ca005a5dcc5090ad214b25dbc515018d242e49c890a976b298c4b880169767202c5424bb18b3e2ebe0f68150975b27bc0f689fe97571e243ff4849927621225d4c7f1170623ea435cb3910d52e9e07b877706452e964a7892497470f443fa4ba180fa129441d893d11892e7e1a18347037a04b25cec4350a892e6e3bf85350d252e662fd87e6972f1ecc3f24901920624025cac637172725045c8c94311f92e3e288855e971b2cfc4934b8b8eb21fc45c4cb8312492e1e17d80eb0645245e49c8916970b046c1a24895905a22525c1c94f12992e0648b893912a52dfe0db80c102552df61148231002d2dee30587f096f30c0400b4b738ef21ed43db8b7296ef17ec3f4489192a624e44484b738fa62dcc25c4b7592a6238649c88e096e7113c3464b718be6178c25c4b6f8aee2ada5b6c82d11152dae288855896d3220c5b3c94310a12d963b787cd12622d8e4a7893e96c32d1c4444b5f81ca14542a14b5d8ad22ada5adc5db0f992d660f58090905f20bc2838b5792621dba418c07d00a220e449d883096ab03f4193482580fa20944214b538baa18da5a8c213061d2d3e1cb8b4d843a0c3a5a5c4350a592d264138944968f20ac46d4b4585ce0c425a1c04701612d0615582a703f60a0a59fc94312812cf628d87849677253c4894b39929e223259bc01704a202e41a34b35800e004411a4b3382fe05ec031815902ae207e001807d103624f441d481d8006207c40e4b318cf62cbe4438b2d925a2432595c2e506212ca62f285f709712c9e4a188d4964b17842f884b89647000c252881d126e231a590c3b50fc92c7e25b8606904f209c4424b1d8f521f2a58dc943110521fe41c893b10fd1cce3dd87bd097112d625a8016847f08fc399869c96332c642b78585156d2c66575857315712c5e2b78589136d2c5656f856f15c12c4e35e8a5a962315945878aeb15c215cc2a0844915712c3e2b2856f0b0a2adc56f8b0d88921502585c6c90d7a2bf2584c6c914b1) (ReplayFast.packedGroup 6 0x83450389f10d7a148406d80cf00061e8c6af88230ede1b9445589050cbd00ce62680330c62063c6ae8d651a8a27e44cf89f312ca2eb43cd85650afe15a44fa89fd0e67203c3c486210ca2132428087331aad35a66b28d679a8a27aa6b2c35106b627aa6b1c56915d935861728b509abf27cc5b889c28c13182436d86c3140518264fa86c51579063e0198609031e35764f78d5586b635126a5cbbf1505063e3c582850a3e1f1c184880f03da0fac20e818f0efa0d140918d4b09d2139c4024d4b850a1f1c1848d4b13e60d6c5df8a9c831f0fac40781ed083a10843c58803100218fc31e8625057e3554054815302a2063c05c83c9163e31f408382fd070a002413e46098f1600cc62683970b8226a44cf880f07d60d6c6ae88030f421efc30489a69abb0d6c3108bbf136d356e1fd83fd0121356609181509aaf2e944014bfb97f61d0a6aac65109ce18940488041007e05426a9c5650ad2194427386210c4a26240484d4f86a2201e2b2879a900b201c3b888049a971efc39985f307912c7e2568b1e8067350c0198d4a9a9b31e45434d4b8af634a44f74d4982aa064a019cd430af634a46268033133d34ae35e879697bb15ec3cb48db91b62f743e840339a8615ec6948033116f1e5c282c6c91401064628485508067350c2bd879b06a234a44f58d430f8e147c30181e1050a35246a883eb0f1614146a687810cca19841a283430082048c08d801701da22dc34b803300ae1b82019c1e101da22dc019819108320aec12848b7804e352a282c7c70a3e0a146a48d510b8215ec6948603072e353c1a2834307f204240208123023607e400b80ed004a00c44fc89f113ee258c4fe81530e1a14242d087d108d624fc4a08945129e250c49c88dd11fa235c62385510f2e33fc308845b0d7a125423084eb099222dc31d85051276024c42e8d2a9a9f1e043cb8d4f0d660104346803116f1354625484b30bfd353e1a4804316f203b401281489a9b15ec3e3851f050a35241fc868e9a9711342d081529a93134c39484b70bfd351e27987609a8b1b5c3cc4609910a3282301c6090956180a6a1cd4106b627fa6a0c7990dae27fa69fc885062134f64b880909a771c3467b4c4d8b0632ca442c885189a1f3269cc7910f0934de173838d062934d61a8879a9a671e8c3fa4d3180d6077c0ce4d2f9276206400148b3926e22ca696c351148d34ae06a80db03a134a61ad879a906b24dc41a4d278ade31e2692c7870cd21e12691c5650f2d34862af85610a2e18b268fc69f167624fa5b0c31116c214aa689c7a9199317543e64b679a261572465c8cb0949220e2be80d50b9e04f45b38882990f195c35d8c87199219ea68ecb790689346e17283389a331dd42a04d178a22163c2a14d158bca16fa689c78306892f6e1a38345058e2f6a242c55d090a158a688ccff187e1f32687c38d17e134362a28783064d342e1928d098f061512683c3b30651341607680e1002d340e3b3876b0f9e3406486867a99ff173c2954c6988c631a43538667097133f63b2852a821b0b9463f410b821a042c40f4cfb842e2d16172831291ab0e345a2488391062354437c3130eda14aa42dc85b10dd33de3e78ceb987e14aa671c7cb19c32e343b04cd7821e0cda666c3e302ba0dea43fc2df05ba024216dc2db10fe01f2635c90d0cf12fae0e5863a921b2fac48645878b0e335a62dc3b10641215e5ee885698331c1c3e548539272214a5bec6d10f3d2dce2b9879696532f2c3e987b315ba1ed45578b2515d22ca460c899b0ef61de45b9844f18d61a5435985470aca2df46758a4296fb03ac5be4bcb8f662c945748ccd18b633845e58ac1148627041ae858b196d33363d98bcb148633dc57d8ce113822c9457485650b322b041ae8cb697971ecc67b8afb19c2270456e87b5155e2c945748b2918321dec6668bcb099e1504503835f19c520ee41d807c99ef1ecc67b8b010d921ecc67089c10b12336c5034cf98b121e7a67bc7b319c227042c48add0f6a2abc5928ae9165230643bd87790e3a113c3468bcb0a8e1a54359831f148633b61ae879e99c31ecc5578add18322c945748a8d19da2b043da8b2919c22bec67ac585191d33ce32b869a99c307b46704cf1876a33be07b832299db1ecc5928ae90b3a316a675ca0719d30d6c3ce4ce781fa0c8a671c5650b3231045604ce18ef6166c32984c70a812c963d98b251519332e0dd816e905320a44374c9d823a031a60dc2b904fd2c963d98b25140d2f2635b8796966f1df43b8801101722cdc1a382c706892c9660d877d076a2c941908323005a1ecc5e48b010da22abc4cd877106be2704071801703f232745fc8af2964b1ecc5e48b010da21ecc67187b319962b045578add18321ed46738b2519c1339e3d989c119cb160c3ce4ce3902233865e98afa9793306c1da87b319962b045578add18321de438e84450d1a1acc3cc899b155e0d7c5e489c09997306c3d9899b155e33645808ccb0faa337c5e489c106be281a66fc57f196d3376116832699971ecc60d8ccb0f662abc56e8c1919b22c0438e8c1b0ef21fac266868d0d66281c2bf899b155e2f244e08cdb86be1e725e4c77d179133663678cd099af13cc31d4cd5824e0d1a669c57f0f3933462bf8796918f231c2524ccf86ae1e72666c7b319970ed45464cc9921221b2663c6570cf1)) (q (ReplayFast.packedGroup 6 0xedc3e3851f1b1a061c5fd879a9a7f1f1c28f83b71b1a0fac6ab81e51b292fee2b2857b1b1e364c5fd8123183a1064682c15100b2355a0f1c1e318d30d6c4f741e398562a120c3c1e30066061c509857f1b4130b6101878492630e641c689ca90bb05a41bf46918f3615fc5324187830e362c0f18cdf0e6626ba0c3c1e3030e19c652685218afe323a0c3c7c70a3e21746bd8c6903c617041a882e51a6a15942bf8ab3151e061c53287a9071a343c531893f129617cc2f183b716e2253c456893111161e6446a830f0d66032429082090ede19543388abb0e321a4422a806f004e064c653814a830f15fc2b48ab705ca0d443e3851f1af617040c389d312821e843d18c2d1581061e1d0857f151e25ec559818705ba0b7c5f08d9c830f15fc5598a8f16e225ec1a881870e322fb455d418796e209dc3e082a7075a061a634c1e317f631a41a88c8f149931a60f18bfb0f350e061c0807c88db18d4236854c97f715fc2bd8ab890bb078c5238a7b06a2337a0e8c07d03a20e0641c893b10b9078e0198d5d0702078c5fd4c2d901e0f94616429185be0b741db81e701222f840ae837b04ee0a445b881930026002c0824bfb9b1622363cd858311a11cce2c1879a83c7078c15844838e762002158cd5513cd078e6b287c70a3e35ec2e08d6f03c62c7c53182b10f3635a44b885690e662232158c2b105be078c24187c70a3e2c7c2e08d7b1ade0b743cd8bfb18d235a25fdc80f0f7e354c31f8bfb100931a61728da70f46319c4a0c39901b634fa241cd6d18d1078e2e087c70a3e35ec1588d6f05be0b7416781710906078c6b4879b0ad234144078d5309d618fc4028d5f128625046878dac9abf1cac493875f1a8a1af46af873b140534162b48d8683c70ac416e82df09060edc2cf87c70a3e35ec09881e301223414217879b0ad22a7409086230ab5078e0b8897903c5120e2cf87c70a3e35ec2068d6d0ac202440e081bd0ca22ec4241855b1b5f1e6c3cc856912431b5c4fe456189ce138c32842b18f8e147c6bd85c10562158458f8da512420e843cd85691ad222345318dad92e21cca531cd0f129622b44458c6701b62352399ca630e6629b2446c2e50ad2167c4468b1292431f1c28f89209b4f355450341e383c62dc40c2827706f5361e2cf85c105ca36b4446c93f129e22344a687991a8a1acc36486bd13fa27b45038a0314021ea461d81091ae115863e3851f1af60ac41db84188ab7156c3ba85608563167c3e3851f1af60c2403482b118d200340208005007e041c0a54c698f8e147c6d28b1f174a2f84589894b115a222c633839901b60c4446a82e514892c4e2e08d0f1b0e29dc1cc88638f461f32158cd6d0be61e6c2b483090f8e147c03483cb0b3e17046d382b11496294452a8a45174a1ea46878a5f127e253c4a687f30f321cac3598b130f1a31a2158c3cb0b820b946d6893f1296253c456888d113e222c19a8c8d0f32351436486bd13da1ea41c6836911aa0c3c0fa82b101ba090c1118865127a218a6d6cd0f1b5735544f64da98f1a118c2b04da786121f1c0348d6f17c1369625384af0c0d368e084814c80d3167c6bd850100b202c403580691762054c05c81069b4334d45054d9f9b161e6a6cec0911a0b05741bd8273052234140c949219af610621eec3dd115322a403e483f924220fa6cdc98d12ca36662bd8d978dae1e726cac81308450e066b2879b0af635021bdc3810efa0dea6c9c57b0b0626e26c8c2e51929363e2bd856915d5363625384af0bfd362e1a8835d1349116621684589b130e841f2841e9b0f298c5b889ca83c7010401f896103c625726c2c1710c0d1cce2c9873298170d445be418780de061c60583829b0704742ae4d818a1214aa6a4c109024627f4284855108de14a204fc9f907960f7c6ab840913da027c6a4836a9aff03240a64d7d823605225a8c35b16a122163d188849af707840f68602999b0e8c666403380663136626857f1af335544fa4d7787961cac3f94c4d9aaa210e3cb818f8daa27d2019c5c1072e1c343e88941128623f449f894f129a00cc0c788430ad235543cb89ff140e1e8c30787f10e9a18d247cc1bd0121210e0c788430af6350a421c5c1189a00cc0c787c70a3e210c69488f913fa0fe42cb878d08c635cc2ff8d758b5e16b42ac48f99a52267a421c46b072e1c343e889411286249c49f894f129a35d4421857b11f1210e386898b15962bec57b87a3108535d62b488f99aaa1e5c35e8a02831f3134468818f1ab923466aa899e90871cc435e87f10fe61d5c3ac81ad013a0b4403e8843115623e44688619093e13e26b9c4cd099212426b8c78d08c61984353856116f71cac5bd418f8b820e5c38687d1128a24e446b893f129e23740f6859f1ada35bc0c78d6b0a1215a46aa879b0f2e14ac63c86b30d7a03240a68153021201642a88d651402280c22d811f0cc21e3c04886a705921ab26b5cd5513f9063e6b78d6d1ad6063a6b7cd5513f135b6020803f176135ae6aa89f2831f00cc2cf81ed031e35943c88123029a0544011805916f20d146abc3e907ce02420c7c59f03da17041cb870d0fa2252c456888b031e35a43c8812302a2053402b80c916f2235418b834504262d3e1ef89ec831f17041cb870d0fa2252c456888b127e253c498888d05ca3234086879b1a8a1e645a783110436) (ReplayFast.packedGroup 6 0x48c682881a913f1cc432b869c9117121444f85db01b60d6c3cb86b313da343c69586c9129625145018a01115a24e4330888b11ae34dc2988209115310d434948a199fa1f3244fc485107f0d6c4e1481b8b2a1e440918151029a327c1a2448598ce176c24241f59aba0e845b381f48e4b1e3423186a683eb35741d081f507be10620fac06903ea359c3d182e50446319a1b8c83f00f9088e2ed894083eb35743cd857b1b4e36244078d4280d33574019851f06120edc034837106ba362c20c89b303ea088a293c78b0f7e20221edc8a907b5088e1db83e707d2355c0358199033a02ec082816f001200b425b822286e301a43cd858318a10a0e40d800284470a0c15141f5876e088c5f040699aba0edc142803300d20d441ad841907960dc427384e312fa2a445288b4f03ea2b3432585650b3e323c5594371876e10641e5835b0f8e2fec6b28d5707d60f9c1f4806b1a62066407080ed02aa05bc25584b7096616f42dd8b41002e2de43928c770cca0a8c1318527140e27b450187a305ce1cc41b887f31142250c4a841f5871a1ea417385cf0af6343c49f894b128a253c4568939113e222c46b836b06d205540fa80c9032d2fee1db8b6788320f7c6b24069806601a427384e30f3615942bd894d8c962b32293c78f0f0901a66ae83b700d2106212fc23d04bd01a66ae83b700660f2c5b3806905ce1ea4293838d0f520b9c46a8881129e227c1b5836902aa098c0cb82a501c22532034c0691b55149e293879a96cf01a41e583b70dfa36ac17387a9071a1f2c4a588ad11161e6c46a8527871a032429381971a1e05544a5836b114b22b44524b578aca1e7a589c6311025298e4a7889e80d30edc5f08d3101c201ac034894d9a8a27cc3cc8c770a092416332820690c3160c6cb48198ed619ea33ac1270689088e0358069033a0664016815f020907d62e78d3719fe14c45ee81f50a1a19d401080030446206449d88608cbf1b0c3cb4649929e2d5a301c6d50f31102e001865f104622ac482437784e60df214ac7c106f909d613a820680d30eb40cc8377054500ce01980690561061e2b48d2a82cb182c2ac409f8dae2f72034c1870b82027c6ae816516e21924034816516e21f1c28f860305ba0b7c14a8da506c60bf46ca879b02520a6e2b48583136d04a63c8812906890a562058d8682cb01a416f82dd0f8e147c6d28603061235ec3488d870122047c0b282950c8a19040a681c30b6602ec0b642958612147c3e3860300d20b746bd82df1b0e3694348809102ca047c20e829b052a2534184851f0d221f1c6d28b1f0c06170458989451272235c242835b138627cc06d8a630aca15a40a8814d13fa008c3c88d1c94c71e5c2988c790d6610d434b8a00929b1e2c3128c0112631df44014165823e1a441d082fd083a2fbc1a283410c8a05943c78251029a002408346478b6216b440141e389a61354153406980d2170432381e28c93298c6a9464780d2191c3e3851f0c060e8420c86490835191e2e083df03c72dc424240698f8e147c6d28b1f0c0617046bd8069083210841d0880f0c8e19143208b13128a24e446b81e30ad212141ad89fd0f22048c5b3448594c62fea0f1c79b0f2e0d6c35989c301b61b5435e852b0a62078c50185070a1210d43c789fd0936048c24241e383c623761ad89f480d30c2428f87c71af61a446d286030b820f2c1f583df1262355c0348d510f461f340f1893f128a0d6c4a78939138627d446e894d11ae036c2bf8d330a561e5c30585070a12352430489fd0f1e16542ae4d51940e2b04675c35b12e315fc6204691801a0104002803f020e05220f1ca630d21063667587cc813f061c0f18d5d03ce0edc04f82dd05be361c0c68d6f0b8225c46a88b7186ba0d6c4cf497183ce107432286411ada3634048418d9ade0632148c1230ab506360f3809f05ba0b7c6c383b7031a0244148835d083a2dc432286411b1906364bc818d12e10a461db81e7013e0b7416f8d870a3e0c2420e86450c8236540438d8d05222fea6cacd3d01220bf402080430681363608f81c3030a05326c3c40d1ada355c2b089f90aca34a26b6c041007e25941ad879b0aca160c0a8895c9a7b29a469e409f876e079c04f84189aa3343c4a588ad1116235406a8c519a8a267a5fdcd4513d92dc64d389ad031b2fec5b8409f876e079c2e083cb1aa20d741ad84230c8a2d3c17387a9071a343c49f894f113e0dac1b4815504c63144035818d1ada054c01f809e9abf15a46474c518f52064c15382a301921bf41048c509aa30f2c1db81e70b82354417387a9071a343c49f894b129e22b444f888b06d623540aa80c901aa064c0358d5f1adb26cc4ae8d569abf108c3228153029a00fc0918d57177e2b226a8c3df1aa2354e39989a69aa30f7c53489711aae147c3e3830900d21a4269fcd4513dd2fee17e87c104ee0df21a4cbed150d078e0c3851f0f8e35446c681e3076e2fec16e82df1a7e0d741ad8965133e02446ab8d7b069134fe6cd82df05ba0edc3e3851f1b1a35440488d5703ae1e6c6c9834986921a96409841c86931e2c08f8349068a1df43c182ff16f2094403780ed029205340c980570376168440486a50ac52fee0f183b7030e147c3e38bfb06ba34fc4ae8d7b17c534fe5fd835b06ba078c1db87c70a3e061c69f84191af6267a5fdcd9b03c6))) (q (q (ReplayFast.packedGroup 6 0xad415b825b0cee1d626f9c35f0f3537c61da83bf141d14b656d880d14f9130e29584c30a5910a621484250a5936b63c686dd1b5937be38f87e89bdb0d7c39945a98a1616a42954deb8a16170c3068840834706840d187f49bd3138426f87f09bcf10a421586489bcb1ebc1e987350fe5378e37f867f087622c26efc9f91bbd1dbe3b789529bc308ac1944ddf8016005400989029b970ee46e54ddd8c16376e39887f08dff1bfc32c867a9bb3142c2e1852a9baf111436e868c97171b043988b8a9bab1cc46da8dd397121d626e8c7b50e2e1fa26e7c16f0332040a4c2c00b130937361e087e6997319f4488890f16da2d1c189876d1971372e211841d07d221fa6caca7f1b2937263588ad49aa3002c6a84dc788b61cac3534dc58cae1aec33d4dc38e3a1c5c6cdca351b35370610a867a9b7f294400a800b002624e26decbd50eb136ee16382509b731ebc6124db7870e0c8a6dac7af1b4d36ce17a83209b631a9c35682c90e8936b62318661192e1a9c1648745049e1bb40fc868e96eb1fc45ba854c97af0b5438584f317ad36ae15f87429b4f1cc43f94da1904222ec2134d9d83fe1e126a9c00b1aa504f630686131741042e02686d904c1012e1a9813d0272012c0854d71801635c26cdc0150026002c49a4d95802a004c005893699831c2c6604d8f85f2363611283209b130bec07383229b0f13bc5d04d7b800621d41354d718026005447b4d6f88c61a9c3bf85589adb2e0c3f94d67802a004c49d4d53802a004c5da4d51802a004c4954985802a261269bc23b1a6d3526132881e9a6f08e40854d31842a321a68ec2d50ec132fe10a8cbe9a2b1a4c34784cf08a9341604082e0993f1e1c39d86a6993b2bd436889fe98fb27dc4f8881e98ef0eb403582a298bb1dec2a14c598e76199c37d4c5187be0e8420c82dd10fe047c17e8341068a1dc43c7837d04e6094214ac273052a0052625cacd0b1226ca5ddcbbb1599312628080b0987724ec2bb8932980f005c2c4893a935b0b944d683111636223a5ddc56f15912dbe526858b13492cde59b8b6f135d2cde2b9858b136d2c562c48585135d2abe2ad855d0f1a119a556c6630f09155e2ab864a95530c1418184b2954b039464e42e985d20bac40e4aa19532078c1538a9d89a2151a54cc4d3099e151a54ac15d07e60dea549c2fd07ea2a3e3df837c94f30e8416e82df145d292e3838a00945f2f84048815d06f52846181838293e71dec2a249d18f06151a4d6c2e5066d1abe17283348d571aac3b986ae930b004c4a749818f060c0c4bcc42d0a8d25d60068b3690b30eb442c49678b0a32da4b0c6db1775005e4c68016927b266449e493b92ba24ea49cc96f127124de4b98936926b25ac49a494f930a2a62499c989126524b64ca892c92572584495491d9322247248cc99b1231240e4b2890291ef259c47b48f592f623d24a1c7b7162912e64c084b891d725fc47548ab806a22aa217c045085d23b61658c0688d31394234446589ca1192233c4e508cd11864c088ec884f1374213445f89ba117a213c42708c1117e213845e897325e425c4015802a12e2005c00b0971004e00984b8802f2a8400b493d955a005a49dc9ad002d24e65258016926f29e400b4935945e005a499ca9d002d24b655480169257274400b491d954a005a48ccaaf002d240e4f9801691ef284400b48f5951e005a476ca95002d23ae5498016915725d400b44b38966005a217c42f002d10c62188016895312a400b442d885a005a219c433002d208e4558822914f22ac453489d9156227243bc8ab10ed129647b84a480fb23dc03e400391ee000a45ac8f71169231647b88f490cf24dc433484b926e212a45dc937117522c649e88c4850724f414148ad927a22c241cc93b107121c6456887090fb22b443e476f92721dba05bc939016d21164a18844907b240c41e48e592062392474c92d125523264968918918724b446146eb929e1baa420c94f10811dbe49a876e908b24cc3b746eb923a1baa2d5c8eb0b55210647485aa907b23b42d544a59192129205bc845016d01f6420807c907320e403e4821907a01f2001c8210005208e4118002980f1fe4376874496670e3c599446d8ada11b2601c6dd1ae12cde0098b36821700e4085485985fa21625fdc5690f392fbe2748c4a97770d7c64c4b7f88662eea588cd8f162120c601b8830961f15ec5874b798ade1e5a5b3c78d18912d3e17e8bee962b144c68a4ab38b3a3172548c6b718a909c617e827092fb0be4603494d85da30ea122c03b0489090601d8240822b00e408a42438076090a220c42508811ce627087388c37137c30d461989be186221fc425087d014601b8050809f00dc0274461807a118222fc03d08bd13e626d84f8823300e408c41178072045a293c3f50a4d25062748c5891af0be46014455885a115202ec03f00b9016e01f805a8a07138c281412d808204b2097c041025d04ae020812a84a7010c1294251808609423a1c4e90e85093e021824e9117363c58a462d89ce18b228ec4310a39115e21684568e8313a43a0474589d21d123a3c4e90e8d18be273862e8c57139c3154469885e11a2232c42f08c9119e21784669037061463e448580822dfa0fac4e709c62532034cd5d00d207d4242888b16e212142b4857b0afe15941ad8d6513f227cc4fe89ff13ea) (ReplayFast.packedGroup 6 0x73e0e782d902761d844748854847308ec11c881e9d1b10d42a0469f821e15d422e88e70aa21db43b483391d1a1a7a473c8e711c6225446483390ed61a7a76dc2f905f62ed26e9cdd30fe53b666d387311ba53b5e5c18da69dab0784078814c9da71dd42a24ec78e623b1a768c819061d3156383821718a924c60d881b512613af60f281d71aae3af2670cce10fa13b3e33c8ecd8ec61f22607c439181d3b2e39a872f1741344628485cf1a212e565ca87cc9d9313cc35f8c368ff31fe416583fe9d8f369c5c086a09d8b1f245c9863499e71ad43988cf2913f1ad444f4ec381ee08b474b4ec1886a19e275fc3b11b6524c649883449d7b21fc20d4ebb89e618e2753c55f0ab206fc05c812a9a431fdc5c48ea69073369c3b1869a906f156c2af8d210f0607040944067907220dc0334eb981ee150a5c8cb910a511eb63d587ac9d6f14242a64eb58a2215025eacbd50cf11eb63d68ba09d6703bc1914eb1924a1d7a757c6670f093ab607a8545004e053a755c5e50a853aa62258c5e9b0f13dc6c34dc5842e3712753c4f30db21d7a752c7b70bca1f9a489c9130d35245e34d891b122e23944a9854d0eca39a242dc5090a56216c2a64ea38a56216e59388de8217216c0854c0f81aa303a448c8911b4d3a866e98e689d3f089c11784b49d3b29a438b871d1aa53a5e1928d0b05f60be474b4e9b8f06150a74cc59d0a893a5e229842c9d2b29143d48a5c9d270e141be83a302d13a461608e9086ef0c0c1bb4e91840209f265cc02d0205304617e8c10981f0d6410b8cb90ed61da460783129973085c65c4e8f836204aa746c8c911253a2e2a18e89805e115a722c9f3099a3172632cd5706860d141268c648e071c0c7224e8785ea0d1a742c79102462e3a741c2ff060210b223ac21505aa1c2c643401b88ea006c2c4857b009e10fc45688329d0315dc3ce4e7f88921a4c73ec77f0a8939ee3078ba89cf30ecc4e54e778ef6156273ac7f11ce72e243ab4e7198a639be5c687589cdb39943888e6b965a251c3e54e698c1e1fc2733c7cb171a1d5a6e3cc83170615346e387f09c97034c2ed8e4b16b539963888dc09cc70b241274e618cf21da42944e498a16171c72487cc9cbf1c3416a8ce29c830ec47204ba9975218d2099c5090ad6173c3e4893f128a25246418c3d120214ac09980d5148539764e383b71411396e191832905f60be41168e59846223da72bc9c901f224e272ac1270a322fda729c353148d39462b58d80838f055c0e3817a8267173c284860f19fe153c09986369c9f0bb41e88c95112236d214bc6d7052d393628d82fb0f0937ae0ad8dea9c97251461e85309c93251461e85289c8f2ae42318aea9c8b19646e04e438c1634ca14bc2971c06104a720c41d08460b7c5d24297852e380c4ae89b5136626a43cb85650afe364c14d86530c9a26bc3118501012238f44d282f50f22355c1a182bb084138fe0cf81ab0c6d38f61aa87989c7703e4073894e96b71ea41c98b5a99570bb46554e398ed21a7a71bc4e109ba1954330869b15a537f64af89cf17410a5e14b8a6b1c42269a62dc78f0cd2092c35442978fa6380c4da8297082738344d1429793521ea43cc8355134a0bd414b84130e0e1c344dd89a10aaf08b462d44138f320d544d282f5136625743e5894711d237f420984090762268416a8ce30eb213ac3cb85650afe364c14d89af101e1e4409489c1068a0d0c3988127137a092c126893b01220154058802b0aad37f63e5894711d224fc5c182f5136625743cb85650afe364c14d89af101e1e444e08e3708320d141a18e2f059e0aec0938ce30eb20b842758731015226f42ab824b085a00bc0188328852f0e1c3cc8355134a0bd41c889a1072626744ae89b3052e36346fe4e378796355c3fa85010c16192a71ac3d10fe50a5e0ce806b1aae0a5a719c58b156938c639787f29c5f1064094887e98630fac61849c587660ec44e242979a0e0a5c20c4e2d89b6137c31a4e2b85f624e2646cc8d12d9389e26d84e10ead082e32d820a9b9f198436e868e954703245a5498f959e2a8c4c78ba08fa7373c4cf8a051c4e38ac1ae835713d227bc4f583b505ea0c843e98c6f0fd61ed43db86c91bbe1c7450047d3876a37e401682f50daa1b2435e89f51402280c6e882290cc21e3c48180bf0f0a1edc3e98dd71bbd38ae6e7899f0e6627ea714c5170f09389e4fd899f1c4b160c3cb472d8e5a1a6a69bc3351a6e0cda711c6650d29373e36b8dce9c430d7c6724dcf9b9e26fc1af8ce515cd378e37f8de30e1222c270fc78b1c3b0bd470dc3eb0685386656c80150016004c49e4dcf9b9e1b5c70bce031369385636b8e029c270ed45404e1186be33e2701c35f0f31261656289849b9f380c6f686d71b9e38443cc4dcf936625743f5879906b60d544d489a3134a108c20e82f51b9637e41f48d570fce0c8405187b71ace00b438e82350022373a6b3c7b70f6a26cc0058d669c230d6c4d18e0f876a26a2706cb710f31382e1da8a609c131ed43db8d949c0f2824391871b1b3538161ec83d71075082e105867a9c0737b44d488111b26380636b87969acf26cc3da87b71acd37fe0e6863a9bfb039c07c893a9bf70ed41e089cc9bf30bd41914bb3976620344088afa97672ecc5464df789b613843af4df5897e12f42984677886210cc3c242b585a6)) (q (ReplayFast.packedGroup 6 0x151272bc7e509a61f9a039c197033602840394c2985ee0c8a16cc5e50bee36fa169c3ad02c61f0c5548c28827b0b64169813c863b05c418e8a53170e03f47b483230f0638ac118803114b215144f586cd1a4538963668e24951f0f945474dbd8e6236f218ec1711b120c7419180ef134a395c7778a591edf160c63c431d82e236247b482f7063a38ac11580291ede295c0f3819d0326178c0b7808b010206e417084189edf05c46c48f691c5627ac1188a591edb15ec7b5c6cd0f2d3da6194832105f2395a7b3c45313a13d961e58d3284f309e45084f638b9e14c27b0c711042a21ea7afc229064d38ae17c8e2a856f1fd415b87f09dcb0d7c4f54e618e2210e47304da5964e2cfc7724a118f82284247cc03f0846107415e80a911f1360e28c8d8282330dc4426811883eb36940fa4f5d8cee12d425987c49eb70894115893c9eb322544884f2f8f821bcc1c24f278efe1a32759cbcb0bca1f8a740c7771d652f5e10a8bd698af0d5c74049318f22315a369c78b126111b63df87bb0f7a29a20d4c5cf0f461f3449f8b831cd2159c64185090c1e15344a28c3d0a522524480846d184a0adc62381a909c200e431b86350136208445d8731084d04ee369813a96f71e345bd4d3786a634da765cdfb1e4d2f5e36c8bd68ea3159c3a84ebd876e3af26c3c4e11d9508e626d8d86807700ec11c413d89be04f2092c00d024934462b38d1098ab1b0462a4dfd93aa37f2517c3a3145d31f64b18c7c852b0c0c14a4bdb9e362f6a62bc59718ad344e1c98d1292630ff4498481f8dba207a67dc34d19f539263d38e489bd71ec46f54981860a26024bac00712e91a7e1a9869e99871e446614dd78cc2375a72ec569188d2a9628c8aa499ab1e4466a4e3b8f223cba4e2c9c51cb935c607e8e3a98b31eec62c4c9f8cce327a6a9ca171ae129a65348d529db70bdc76d4469808a11a2233c04508cd3a4e56e800b1d2531260358c488e5b142c28688230e5922fe10082508e5b22fc465845f0e593d5e2d6862e90ab21540974f55814e017213bc277070538e6055805a91cf11242a248938e361f9219cc33911ce224c2a888c91c711a7e11e869e9ea71bf43e84f51825e054234fc6c70d3d3a4e56e8015002624620dbc385036e3a4a7a7c3e1070607ec13e47738ee61a3a7a6c3df05fa0d0a739ce730fed3b0637e8ec09e971e4477d4f4586be3d127a4c0fb01d224d279ec7070e163cf45204f478b121e5a7a2c35d13d13d0e38b87e4969719543b48b4b0d252e7e78d8b9e88cb01142324f419aae04a40484f3f87be0d0a79ec3b914113cee1a18f398f06156279bc21d0e162a4279ac35d06ae289a799ca01147a0d3452c49178d7e1cc448b4f3184121d526dacc131b693cbe28c81270ac513d627a86389e5b0d1c0de83429e571e8c3f84f298f7e0fd44004f27870e28ac4e68315043a0f0c5074f15895a3c52792c301025939863e78945187a242c7304f23872e087418a491392261d5a790c5450a8610d42e086791e3f24343e84f1d8a8a150c26684569e37010402183469727072c2ea863b17261f4278cc7071cd61d5277dc0c11df53c5e39887070d6a08ec3ac83cb124a0d0c59d82371df93a8638385cf0eb22e343e44b7b88c61c945bd8558861b1ad43988ea08617173c185830d0fa230fc67f423b8f461c1c11d4db987a236e278ac4b70c013c4e3838e708ebb1cac3ae48db81a6176c46d852a9e23034c787c5db03193c361d98df8839f1c1c0e787549e171064166884e9e13150c2a080eb08593c1e1ef841a8eab1c1c54847518c1e320c5c18c47066630923a5c7a30c1e1d5473487510e963b123aac95112ae2cfc48087c90eaa18d2780c7070f463c02092c30102493c1651b8a3b147228f438381329e033c043e441259aae0492781c20305f624da1a7c34f148d0496092809090af215c09b4f018e6224fc59d8efc9dff0bb41e8833a9dfb195c35a869c8ad73bf42b58ae10ae22b7a2b5c57d0ad62baa77ec9b51372159c4db434f94560d3c4d44125824a0d1277dc1b7025930de078859d0a9118ce4a388e9127e2e0c35a8731186e18cc3f84ef985fe092c1a34ef780ba054277ac14d00460542728c34d148d116601384589c8f176c7284c0f85fe10ba2c0ce4713722b844ff8af50b021b4c6074ef38baa2e526a8c399151533263d18cc899ab0c0466a4bdf8c1e2d4a4ebc9d71aa12e465c8863486832f7c1a0491788ba15b430789170ec61da45ba4847835e211a778c2c3058e081a714c7bd0f1238a2777c229179d3bb61c7836a9dd300547744eeb8026002c0804ee98026002c25c83070ced3b9e2258d0c9dcb33f43e448af877a2d52065c0cb0626007c45740cb842e0bac06583129dc71da433c4ee186a21e7276fc4f30c693b7609187910b222e3a75dc35d1d0b16243cd4d2f8e0e34045fa4cd78d9e1e5a461c7871185183647f89ec8b8b1714306863498cb1e3c63248af9a5e22bc21f48ff86b6214a461c73f07da200242ac1530362053a429c6d10f31213e0f281d70121207e3308c971cc61c9204bc09701321d822bac3eb0f16107420d8931128111f62318e8487bb1b143cc42b58f4a1c143e5423b8d6a3b620e7c90d18a504ee1a9810f009a15d427981cf0276213c42a8853167220a446188e911fe335c23e87571d760ad43f7861107b9) (q (ReplayFast.packedGroup 6 0x249c4a88d3716861fd44de813d021e2bda059c907170602cc51f8133148502ce4888b6d120e04e452d8b051f021e8c059413997062ce46c88a5f02671e8c6d340df910e209c5968945191103561d6800f00120b4c13982a11eee012454380d5009634b442940d5809227ba025c00f04e6012c7b98d55075a09cc007800905a60a847bb83030cd2092c1038225009228f47c489e880970c0c139824b0f1e0eb4549800f00120b4c1508f77054e012c37180d518b5012e1d68273060619a412582a1054e1e3c549804b08c61ac406acbef1f2e0b2c1a1404b8096037c18182730cd2092c10382250f1e0eb454a81810542003c00482d3002214743c280d507e20de4048819b03be041206fc273001e002416983ad03c6060c7ba404b84e60a841d682a70f1e092c33488af0f8e0604007800905a6037c0f1804b002a1f04376885918b61ac40998487189104ce1d6800f00120b4c13982a11eee037c0f18015054e1bb43718c5a821f016462440df875a003c0048273060619a41258207044a0a84153878f152a2a4c0c080110332067408280d507e20de40488bef18b61ac41a381230282119424080b081ab1e3c1258342809306041508273001e002416983ad002229e41518225009203541ef8c51052a04140f1819c81ab09cc15083ad001e06044578a790546089402480d513f601a44f440d584e60a841d6800f00120b4c7bb8a79054608946aa8a3d144e032e3668e3c8167032c172834d0d9a03240ce85c10546082415386fd0f923e1c4a2888f124e25444858e271ee23e3c212801f1f3234dc19b89c101661fd40d5803a81970b941a686cd0192064c0aa819d0b820a8c10482a70dfa05c409887c91f0e25144a4888f124e242c7138f711f1e109400f87691f32323419b80b301be208c01d843b035620f4465404b83c617fa024c3ad001e0024169827314f20a84151822504123ddc0c082a70dfa28bc1818ccd151e22bc1b181f3038a079c0f0884f0c5a0ab41f082cd06ee0a541bd872b0ef61dc43d084bb00963bec1a580488097152c0258af5147627fc4dc85810d9a0d64065404b8546082415386fd01aa27ec4f4899f1e8a012a06ac2a304120a9c37e80d512b626ec4e089b513561b342e78ea10f9224fc4a28b8312161bfc09e87f081ab035451e86cd1e8a1e6206ac35900962b8c1ac885281971e7c2b28558809703542e7857d0f92252c4a28b6d187a21ba024c56b1e0a043c025804915c626ec0998aec809727ec4cf813313f9012602583590091012e4e089b7136a1b342e7874b1d4101260248a9713062ba45618a5315be1b34172813b1cd225644a88b6d1212032c7b8404981aa04cc4418a9b0092012a087c56b15ea27fc5708a5713722bac06a834d021e33ec5b481388097173c0998da5158e2954428804a9e0b3c144d14f5984e60a841d682a7001e00241698015052a31647ac4e519ca228aa6e2c6cd1b7a37127ccc76b0669059659d8b8319e6376c22d81649f2f1f043df87449f2730bc5154b43854e0a8c37e82090ec209842758b42915f22bc1d6800f00120b4c13982a11eee2a2c54389ef1ef20aa41128f898d923cfe7bd8798915f0eb4007800905a609cc1508f7714f20a9c15182251ef2290457f834f91fe28120c0c2a1069e0c0c45781810dae3cfc51583df1c7a289a7c3cb1b167e33ec3e480c90b8206727bdc35b14552a861ad879883030c0c13983ad06ee1dec1bd800f00120b4c14a88af1e7e3dec55081811f1228aa7bdca7914553cfe1508d55069d0a86007800905a60eb403882a105290d3e00782731ee60c0c45789e9075a003c00482d304e63ddc500834f054607e436489ef0f3235943c78f3e869f09cc007834f1ee60eb4007800905a63e1c14a827306f60d3c1bb877b154206047c489ee9ee729e44f7434f84e60eb47c3837b06ee1de4007800905a60a546568f7303023e2454483ad1f0e0ddc3bc800f00120b4c14a8cad04e60dec7b981811f122a1c1d68f8706ee1de4007800905a60a54656827306f63dcc0c08f890f7e2a3418188af075a3e1c1bb8779001e00241698295195a3dec038827306f63dcc07881811f122a2c3b8834f068607e415182cf1e2d0d3e1a783dc9f1f0a9c15186fd041219ea7c4c273075a0dec0ae800f10fe10627b9c5f90ef631742a3856508863dcc3cb4f8785423dec1d6800f00120b4c1398f77060622bc7c782a304122c2c7c383df1f263e247ca8d55144d3e561aa83dc9f2727a47c8cc2f13d53e3e1d6800f00120b4c13982a11eee3dec18188af14f23e1c4f78f8d9456085c5434f8787963e1c1fa89ef15163e2e5158a8906b631527c4ca3f185e296a64acc9515193e1e5458f839f062a327c2c7b917313e0e5448c958f46369c4a889090eaa2a1a62aca2b150e291c64a8c549f032bf451f8cfb14b53dfe5008a070476280a7bec4810d5211a27bbc22707ee0aa2656c2270e4232b2200c7a318490fde38c8f76854309cc007800905a60eb4181807100d600545f083f70cd628443e081b910b2100477882cb05421bea7bdc00f00120b4c1d687b90bf61fa47bcc7230e360052457c225115d3dde39080149eb30af47bb4c9585ca3d6464a4f7794f210027baca1100293dce36686d915753dc6383867e98ef110c2fc8540945f07e4100824918ee28ba7b4c44b01f6) (ReplayFast.packedGroup 6 0x30f45dc848b0a4e2b22047c0d5094e12bc258835b146a0d7c4d9808d01de275c07b8ac50bb60214079846106aa294417a818314fe1b5c04787070f92251448580bb18f60c8475f8387142e09fc10a8e6d1522195456a824b040d02ee06a84a7095e12c41ad8a3506be26cc04680ef13ae03dc56285db06aa29440c187070f922514485808501e6118427284e9041207fc0fc8a9118f22b5464586b0811b0d6c51a835514a20bd406a818306be26cc53f8085011a0e1c1d880bb0eea0c940878ad1090231e40128565047607b40a940bb86aa29441ad8a3505ea021419280bb15a2043e118822908c102ee1ad8a3506aa294417a80d5030602341c38a7f0762285c38687cb128a0c94104890b07660d7c4d987c70dae19fc63c84350aca08ec2a2863103da07d2046c35b146a0d546fc8a50810b043c04286d709ca139c17d879906be0d544d98a510236038c71d8797176e2b242b48ac4810b12bc25884a70afa29a40428d550301021625884af094e15f4534808d010a05a418280bb1aaa0c8c51a4085810a043e6aa8a34810b12c425784a70afa29a40878d4506aa29fc52883df01de023c04281e10832341c0d582e08afb043c257808d06c605bc2be8d4506b62f0c51a457d895e0d8c046816b1a8a0d6c51a83b314fd043e36b89b306be043c3cf4181946a0e7c53f410f936613942738565030215dc242810e855b1c343e542a39e9e0dfa0f1c3551b2d035606a813d14a1035653f8ad90dae03541da8aa11469035606a877b0ee20a8c1568ac903c6138c56641e383c60a8a271c6d716f10ab627284e705590a8e36b857d1365035653f8ad90dae12bc25884e309ce129c15189d701aa08ec3cb42a38b0226cc56c86d7095e12c4253817103c608ec6748a351b662f0c6fc82a3005a03dc230860104521c9c3f441e394fe2b6436b88111a46078a2bec35f0af916061af86d70afb06043cf456b86863d2c1a0456181ee37e2293c4e509ce0a42291c0ef1bf112ee28880f70a89121e11482310a2a10c2240c20909ca13a456882351e3207e40ff8dc887e303cc194437988721c1c2948c3f0f910dde0778d0684030804127434d85ea0c921a5c11b068d0cfe109831686631e4465d431387560c8a11dc23b18950b4e2ce8b9c83570a3c112822b03560dea156c1230ac50aa607e8f0c8547089411584608303139427385650aee160c0c042a1876a36cc65c8df884771394273856504750a560778f0c84770a445dd41e383da15820d5c15f08c1060e25784b109ce129c27487a90f4629a42938adc83032b24562813b8f222daa099c6b70f31043e2ad8ac8820b0d346b040d59022079c2fa864e81671af4617404b8bea1f9a024c0b3009227bc06a80b3009601241d68e511ca6089419480ef1351035605980491a7d02ce1d683031b1a22bc1d68273020a2a4c00782a1016612b43a0810f01aa0b3c00482d31eee04cc7b941399b7a2a42099ca8715122a3409d8a2a81ab0eb413982a1020a03541e583770ee20c0c15181f9068503561d682a104e6041454980b3095a22bc007800905a63ddc3a0810f01aa089409982a281ab03547c14133859e2a1c544823b151903561d68209054603540c1410f87be0a52082c0b3095a22bc0c083ad001e0024169827305423ddc1818011021e29e454782a70546078c37e84cb041208943a0829507962f840f280b1033a03240828059027204cc52c413983562c2c1548a3d1e662bf4172831302722202154c2a9147e290c3988a910f4635b448342a9869a33ec440888716722cb46c8867f15ca10e455e429584e60eb4150800f14f20a8c0fc8f0a83572c2c5038a0113f6280c4f589e90f46195c3988a9105ca241c488890b16762e0c3248b6d128a1a743f987c90662148c5a2410f821e27ba0c1c2cf1efd043e1d683031b1a0eb4007800905a609cc1508f7701aa0eb4007800905a609cc1508f77115e043c15386fd16162a1c5448a471f162a4432b823d0796241c1bb8b3b0f7e1a743988a8c821f39441d6800f00120b4c13982a11eee22bc1678183021e0ddc3df8a8715122a3409dc7071b89043e1e58f8a816722bc1d6800f00120b4c13982a11eee005414a866b0f820f2c05982a9054e1bec1128a79057a043c09d874715263e2a0c1ca3d147e289c3838c86827702cc13983ad001e00241698015142205740258f58821f09cc1d6800f054202cc7b982a681670eb41508273001e00241698295079622bc7bb8303016628044f78a79151e01241518a071406082408740b3854209cc1d6800f016608941518a79060609cc007800905a6005433580b3044a081c1d6829505420a8c1678f77115e2a1c09d8155948e04f61aa8d4482770c0c549824b067e2a3478b8a8881670eb41508273001e0024169813b1eee0354059413b875a003c00482d304e60a847bb8b0b0d9a012454340d5875a08241518a791f1902ce1d6800f00120b4c14a83cb115e09cc1508f77016628ac06a8a89192a2a4c7288c548167003c00482d3002a1bf41d682a104e60a541e586e5115e06047bb830303e629e4547804907be2f840598f3306aa04ce52d8a5f021f1d543d18ed7120d02ce0598a3d14b22bf45808d910f462242059c1e5012602cc5488f8f0cfe2b4c52d8a3f15ca2a9c4c98b050ed61d8c21e843b08722af47c3888f10da))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2e28485690a553f26027825c9f8f279c1158225120530ce1148c329f030bdc7c04119874e08b41904039807204627e2c519024e15722fec5fd0e3a1fa27e1c35d1351192628686489f83198c3474fbf8bfa3ef639187e89f7716246c989b49f7303dc5e1832906461e0c17c8f1d1d5224627dbceef12323ed60798fb384620ca2243c449090e31b2686c4491a1a121e24385449f6303d45bf48398e622cec5c188389f5f0bec07183249f5b2f0c00b4c3f8cc630fa7d2c35118293aae2898eaa9d173a2c75a4f0589c2137c3fb4837906e2a1276fcf05065115b6307856d1dbd20de41b89ef1f3a3e947d689ef1f3a27bc1ee879b0f322a242c286d114f62a1c40f8c6d03f2325a7d6cc1515053e9e1be8fa707053eae1818f749f53361c3d687f29f4f06e40b44de181e6378259ec30516793e9641b89ef15023e74615467d843219f27d1c229046224b279cc7771e712d662f28b589f433e743cd4b2b81b62caa7c7c2291f1d00ae01584569f3f27bc7cec355148d0c4e17b83129f371ab43538f9983f2398a46cc6870fc9149e46c87630a4d19f621e867c9f2f08c411489029f1f08c449c4f1d9e3a00c42a24f8b8af634aa7c3c0e30236053a7c1c56f1a553d3e01f814e9e2f038c00b47478ece1d8c3a34837950a3d3c78b89ef15123e1c17a88371506027c54080f7064a15bc5bc8f6b0db62a1c7c18a7a8df3179437c483785ea1e3c0918f79106e3ba407180f3085d3e1e7a78a8913de3c5c7bd8f871f161e6a7c6c263040d3e2e2b78585150611f453d4f8793de3dec6158a809eff16ec28e4bef8dba2fba7a7ca851e9e27bc3628f7f01ee3e165ee8a809eff3dec1ee4f4f93de1a6478b8f7f150615bc7a74f83846208a42248bf3126d3dfe3c88123106e3de40a78f7f08cd399632b86bb1cc93e061d583209eff015c5db4f798f22048c053c14f029a029c4374f778c1e153a7bac7b90f093dce3c18bb719853d6605a8b2299f715946954979886225e20eac1d519f53d3e36287969e9708c411480169b7736ec743448185fa12046dd8344917f0b0445f4f41807200f42a94c87807e321a799c71f1c4513f627e81b903253c5e2b28e0113dd3c2e07180f3126d3c1611580169c6727b468989c29b033b5c19244f58ba2036c6c041cd839a13d20a2c1451c653bee3078eb69b4313746d04ef9807200f40c889869dd717942fb85331c5e1e1425c800b002a004c2194e4181e23902774c78f1df13b5e04081b302923af6012805c9d431ee43f24e9397fa08ac1128df91d13038c4a74e5393fa06a44fd4e4181c203b44a74e3383be21ba717c7b51d5d32e63348cb8959b00445664e2781d603fc33b48a9915214a26c8cd91100537fe09185911dba3ab421744478b2e111a6e5c5f71a0d37261ad8d989b8b16146204bc187722f02625c3eb151e312a683c00b002a341a314c7bb0f7a0052223c12308c624c472a86dd192e36a464f851700860934125862908620244223800a9b7b1c6434a4bd99ac209345ec4da58db633a262fc45318bd120e3dd84829b2318a4048470f8e1e01941464d019a021f2a6c6c4531adb08bc34a4d6183d207640484d5b80b205426abc0271e3934de0918c10984f16446134d07802624ea67dc1df012133360058013002a247265dc7bd089d32e612586ac992b2ab42274c8d80a6054a645cf1b110a0d0c1a2824d023e024263bc05918ed321e02c809098ef077c0a94c659cde1f2a62ac5831c65314639d86670d61312e40687b30ae931260068005001e24da61fc7170d2930867538544981f1eec5564b598bee2d625f7c661089230e463987170e3a2da25f0c5110b1e31da5edc5f70bca3a4a5ddc5190f092ede1808c0e974b15946744b9d99ca2ba25b4c00b002600544994b598026002c00a8016968b1b446744b43801608ca227c453089e2cc625c8add802600542164ad9901a305a56ac6650f092b4e17e8c2095a3037c1874acd84962e7a564c9ef158b16246cb4aa78896152254ac01511e92a4e02080450abd15d62ba8be6951f0104021834094ff2b842fa89d894f307e412746f98bee3652272c6f9040d021628884e48093021402448f9810a23e2534c0851ef10fde04283f6908f02144234a51810a3baa51ac0851dd104960428124945f02147a04a17810a3af241bc085106d213e042884e9423021472049f9810a31924d9c0851c5d264e0428dca801702140054013810a004a43fc08510fd00560428014915f02146284891810a355a442c0851ab5220e0428ba490df02145ed4859810a2d62411c08517c1024604280908e8f2cc418744fd832606742d9816e888f015422384fd09351a7601384568bff0ebc7c245818a8200bc2a1457d8a82150c5ff8e888a4f2cb433c44f78cc237446d844e98b6e1e12273c885061d13962c78b0c897f1b3433d44b1814e016a257c4490a91129e31b84bf0c71122e2fd85e50bee275a240c2fd068d11861e08522847713dc6ff41f5872a2caa0d5c58b0f2d060e1ae87988303159463c410f8d922f7206ac6c9185d02ee2b98d2a810b02144fc408f8a120632046c45d0a9902166a280d5094e12bc258835b146a0d7c4d9808d01de275c07b8ac50bb60214079846101920d5452882f5030629fc3e3808f15a208a477785570cca0e1c39487cd0d1e1a544a2843508aa) (ReplayFast.packedGroup 6 0xc3a826c7831fb12b76225844315b9412e38b871d1c69410679b8b2f208138d625c80150016004c21684310a811c4e3ba8fd8898b1c4c14684c50cfd34063bd87b70f6a151c54c800b08ad2b4656887470ed6340222ec7af1c69096e109825a8673117419c4c0585f230121d4c3a91399412617c893698d731ac3e44f218a223c82823c2f51ef11e96386839b0fa11c063d287010f9122ce45988ce91432c9c59f88a0a08b35c44ec4ff78f1a14443c282f91fed40066e587e69fc33bbc0d24f8d85fa3f8244ac78b20011fd617688a5112a0cd41b482371f19069e1ea836b034e1fd2821cd23092d3a861d28ea09b9717946e5504185ce08741c4830ea07f1b247b84c598ef61ed437c8483a05e151a1bacc59090607ec13dc375058609ea81ec6b3030540ee6ae8a2aa0733dec4f743d387a60da415987f2a06f1c8438c8012a0631b240c1502f93de3674811cd5514553d3e25584b70e4d3cee3dc87e69b3b03dc6444cbb93de1b348148798991327bc628d0291a8904e638581388fef17b42a047f18b123daa3d6cb3b1706227c6798da71bb608dc22d83cb0c163cea111c2e504450abe3f887f7055e1eb25cfc0fb01d224da42ac6cf06ba32620ead0191b6506563888c88831321540a7414780823d3a0a2c7871f3501b607e82f505521e2c0c48323064a3c6c1c383a907820ef40ea85470a921dec28885150a2614d40ca901f03f222141a38b9f028e30dc0a2846500da3f6462886091516283c5308a8713de2a243d486571cd9065607e82f5064a1e2c78d818903aa151c28a85350a92144c19183bd07520aa411a802500520d240a2c145032a052229ac231205d07563c582f51e3603f4192818903aa08a43418feb0a2a32ea0eac0fd05ea0c940188323077a075411a84430f160bd478d80fd064a004480f81f91b3a0ff444283470a2214d463b812c83ab03f417a832500620c8c1de83a90f163c6c0c482a90056115c2559023046a407c1fd81d5069132ee2a38c0f19761e12817c2290861403e4cf857713f914ce0ce81af02dd0656653819483131e2c17a85f90bce40c43bd8fd90a661454288902f031217bc15480fd064a3c6c81b8231201d40de3c58f1b206e19dc0128153069140de3c58f1b203e07e44428b9f18ee119458c8c51206b18243cb5031a05e0ef41c385f90bce17ec3c582a905ea03f48185033925a1adc48e50319516283c6ca87bb1d5e2ab43c28a89150e195435b87110f2e1594790502f85ea339a6cec6291b3940b66368229046210ba1a4d029069140ae0d8812ca05327bc1af89a8a04f1ea47364eaf8f763aba812c90d0cfd408e3c582f5032a067465383bd068e07e411a502181ee166c0a9501f83f207f41a1501d83d6358441b501b85ea0d0a80ccb871f8d405e2898fd89f831c647e04675860219d280ac70715c5404e2e08d0f80be05fa46acd0f16922352808c4d30e51403e1148676a01b16dc3174e4781a6391a805c2e505ce291265fc6c1197d40061fa8342858b1bdc16287429fb312e40098fe69bd3278c2f98af88e2b2b1c38a4a9b845a0a9241ec231064d1c5654d89871741175e2eb87148f831bdc74847158e2a1f422e3c7a70b8e20f2178c7a71fb10ba66f487a315ad09de17882671889086e3e09000841b1f0413b417782ee05cc29540dd841a037410d8316841b2074174820d18fd40263678b72a00f0034002893a9cff269c5368b3185ea0cc202dc5810a82110c59840238892125c24880ab00b600940118e7ea00b1dfc3348ff6a0071e8c60c4c438f5e055c3098c431dd9062e22784d90316151a800c6f307053fa63bd87b50f6e3fa2382c7150e0a232a7ffc5c70a1606327fec21d1a5d3fee3e187849ff302ac2814f5b970e3d6c5114ff78b023c227fac2f70752339a7f9c92b049627827f8c32906420be46b84fb197d23ec473f4fef848e0d02553c0f5154d3fb622980f50a913fae018842c9fd3113c2a04c8d81ea3232534ca690fd13dfe07e85fb0782150c3c18322834b03fc075893a816b03cc11883248073069405a8038818b03147bf4fe78016005433b4fcf990e124a728c0e311e920f6285883c8e1310ec3848e508e5b142439646bb85aa1aea7dfc6cf19a513d62b384f49df7159c77d4acd8f1e2b3208cc2f702313cce1138f329a6f1e4469b4ad98f662b627d4c4c909961faa782cf051f5136060de8d8082731ad409c46bb8d763f3a4d9ca8f13653b5e0de8ed69bff14446ff4acd85fe2b32645c78f19153df67be84649b430f0c7df403d807a3682754c59d1d5111f62c7847c863b0ecc18e4cad8cca32b27e2c7911f893eee3188fba96b317b45ac4ad38f162b4a241c787090531463c38c5099731e3c65c4e8187663a02015c4d10055080616082009c570bd4715452f8dae267a175c7690a5d033e06782eb062117662ec806502f93f9607980e312793f8e08481909fc31e3c1a14c9b8f22326a771c7210e32366a33cc01300162a52212c425085619e25c4cde9171237da735c6cb1cd535be3c68d6e9ca33b8c2974d2d9a5a39444f44fdf87f21aa242cc59f10b205340a9811f190d39ae21c87071cd63dc27eec3ab1f022f0c7cb4fdb8bb210ec2944fd98b8e1f327ebc7310d6a3c4a7eace9110bb12dc3e0885c9fa71c347e8c7311ce13f3e10a870b02713f3632b86bb1b81)) (q (ReplayFast.packedGroup 6 0x3449b896f00421e444c4878f038a00d45828d2a806b25bc010878f038a1e440078005001a30ec695402192de003c002800d1892008448c83eb151d008603f8c49011225ac449896f008a010c007800500820034010838707120e2c47b892b006a253c1a387810efa012c40880170af634ac4ca83f90d59012e6d087e7055e17a425c4035806a01140218041068e0d043c0877d182e012c5bb4035808a003c0028041001a15945c78ed518750086624808912de00d4010404b9a5623b43588994806b25ac022803512ba3b744c48b050f360d6c4b24035808a003c0028041001a04c41ae879b0aca2e3c61d402192de010c0078005008200344a783470f0600842b28a930ad22622010c08912d6003c3cd802106ba401a010c96f0082010c624808900fe0d041a3877d11260f2c007800d000a253c4b5803512561a4408380db03da00840a34035807e01041dd81e10292054406480211022012a010c7af05ce25dc4bf8035001e001400680170ebe2624284860f184a25644a8895716da2294593884511ca0c54622836b1bb22ee426181f71cba00843748f58931b15bc3ce489380fe26644b9808912d6224c4b780430082280c3c0834107960fac4cd838d13120114021803f001e0014020800d16062e8c0a48151178e26345d8859b12f6253c66886b30d861ab44ca4bc7801e001400681a9209e39044954ba3801e001400681ed03c2005c827892a960b00fc02085650ade05440f6898c9607003c002800d200e30ec6594a039e3625ba449c999001e00140068937001e00340028893129e01fc044896b071a25bc02280430082280c4ae834706821e0c7b983cb07d6158c2ca899b0c16005c6998c130399280e044896b06ba003c006800511261ccc4a74893811225ac4b78045001e01045c78edd0aca32cc803408992de00147158f1a80ff25bc043807f011234f40078005001a224c1ef893691272a3c4b7475f801e001400685910b2e253c290897a8c730d6c5fd42ad8f520ab22b5ce910ad517162b78f7684e30ee43dc88af04e235822b6c7070d922b421bec3df05fa0df2157c3b9112507362e78bf0839313cc2e2856d0c1e174c31c81cd0392361c157875e838b07145014a3f877237ba0e2c1c51aaa28fa57ec5971ab1208e211841d05be208a57bc7a71ffd2bbe4068be695cb1e244418d90957b14442c88542862f032407a831716fe209c34689451ea52a26224859d1f6129ce17d8bc694b71c3468e481b8f5e2e8a156c39105590f8e2c2879685470d5c5f6421b85ee0c4c7c083e31036086c1514a21810202a47a849e18da22fea4dec0ff065107160e28a02925b0d5c3cc48bf86ae1cca0e2c1c5027a296a42cc3571d0907ee1ab879a838b0bd454481c514e60f7c1cf81fb0ee231ec6fc8345203e00b405c892c83f70bd40e28a7315120f7c1cf837d117e0d0463d8df9017207ec016892c838b27844de81c510b2416a4f0c1c510b22a2458183b505ea0c845e18fa320ba2bf242ccb031e1e2bbc54482f50ad215dc5728cf1137907167878aef15120bd44ca81c50aca15bc2b485770ae62bdc57289bd157a0aa407b81ed10b22784192814d20420f9c50183930412366408d802514423e8c4968afd203e1b4438887750f1615145828435204a2fd20e2c79b206a251461e81c514063c3c5778a8905ea0d7c4de8377064a278406480f715ca2f7e2ed8fca838b1e5c54482f5038a155c57e86d114050716787879b206a1e5c4a4890115de2a245108391140618241af8f6b137a2bf47d182951b76046c07189e10f162c140e2814d0b3a167c57281a915ed07160e281ed17be2bda81aca03206a1ea4544835f137a417c3e687cb0b823664510871115fa3e8c14a89e116b6344c5728af70b362d7a6ccca8907622f0c6cc505f95120e441c98a2113c236647408dbaa06b0bd482f89e116b62b9419280f72069417e5448377206b40d44de505d9ed6280a82dcdf314053c3e78789bd1c2a280a81ac35f14053e861af88529e1f0bd47878ae50b2203dc7bc4f0f9e1e165c2b290349e1f2a2482a8b051a6e29cc3d7899505ea0cc444881e90f22048c1a38f7902a23bd406480ef01c6016449689e108ce2af40fc8cc30afe141c6d98387076a3c3c5814d7d81c635f26ddc2f50022046c6dd834498870f546214d99845608944964b6386d62d8c3e54c6398c60c5a651c4490bf630da645cdd108a631cc005483787ee388a0cacb3f121208540ca45d792122cfc65141df9aaa28ac82d8a871f4203bc2eb8a810c6236647ce82f5064a08a4118893702362f7436d86c5106e29ec5448c8b03be01640a4505b8bae3db45404fa18bae2a048148d988883007c22045d78bae3e84814879aa0b317e42218c369f43175c6aa8a2b0c6220dc0368fa0993f1e1c75745d79aaa28ac07e863112e615942c4856f0b0a41644d48a8314f62a1c28885430a8a179c2eb8add193e2a2441b806d1f3a04ca64fc463193e20da82cc5650b1215bc2c289a9150629ec078851111cd175e4f786b30b22144407b854508fe3b74178cf9d0f310ad615a85d705e2231a665c5b91995415e28c811d0abd41561f58b30a0a717543d24b8587d62e12828c423083607a44114d498f5e0dac622815702b2352277bcef51ded413e200839912a22cfc6644e8f827e02e4747500ba016) (q (ReplayFast.packedGroup 6 0x2bec5698295016a277404783cb07be0f9c4488a6f17ca024c00b814d029227fc2b280591572068e36d8796802f00fc6a18a3b0f4604c450e8acb153e262c06480e301ee005c57081f312de176c5ad893f12962e0c41687f30e6e2ccc0d1838103a5023e6a18a3b007e0bd46188afb052a27743d18b3115d62c4406480f715c2222c0474b119a8628ec17a83450cce1dd41a08b3115a60a5405a8325064627fc0fc839f0d8a094400b808b018e05ac2d98b110f2d2b4e57a8a1d007e36ec35b865713fe08547368d2f0f522bec5698a6e9b772bd46a18a3b12ba25bc4ff8f6b0aca3bd478b814c811f176c0474db186b61b6c3cc4dad872e1adc32b8ffc9b571df41a24da981ca15126ccc6650865364e0fb87849adf047c77b4d41871a2c7269ecc070a8933062ed8e609737145429a8b9a95f326444bbc0eb090d25ae10a8cc0929b070420e41ff90d6253201fc9ff007e26e41af8d9915c2364c6cb403f9a822a144bb8af5007e36644ff8d4314762be41aa8a571ade118450e8f1503fd00fe6cc8af91a8628ec54283b513fe00fc6a0835506be295c4dc8df905ea36cc5e18d6f12ee34f41048a1d15ea0b5409c81ff0cce25bc25b896b024614724bbcaf91a8628ec1da8bc31dde005c69e8fb2807f36645708a851a8628ec57c803f15f507fe4ff821505aa366457c8d4314762a141da835506be295c4dc8df905ea36cc6258d3d15f607e40ff81390cce1e1c4b7808302461d1444589769b3327fc5428af90dae350c51d83b51b3237e471e8a569b431b8c4b94d9993fe350c51d80f71b2338544dc4d7788c6415a6b7cd4314762be41df8df91b1e34f241ec0f310793586293866108c902d617a80b49ab316447bc4d498b1e1ab269ecd43147603cc7d64b598f3a19fc2b28e8c80b72d6402d4d2586b60f7268ec27716153436334866705fe1e12187c2e707160c3a423c78b1e510ae615c884699fb220c401425b85aa096a67bc11f068132e608f8090993f0e2c18a4c9784961cfc6bb834298db03dc55e4c6b8732332262dc41d057606c405680909807208c60181d910fd0126008827300923e9a624c5070a8d09c628886910f0900160028270904700144114ae5800a2b9218bc005062d2a260028a889813001480e4535800a14d24ccc00513312b760028adc980f00147f54c03800a41425fbc0051fcd25fe002897e890f00142434bef800a34324bcc00512f12f960028d6092bb00144ae4575800a15d25ecc0051c4d2f1e0028f5c908f00144234bb1800a3c22517c005145d285e0028a16975f0014761484f800a213a5d1c0051d052e3e0028e9e942300145084787800a1e1a5bfc0051d2d19de0028676932700144c94aa9800a2aa243fc00510fd26060028980885b00142164433800a10ca259c00509652dee0028be4896b001425a4431800a10c2254c00509512abe0028aae915f00144574069800a01a2448c005112122160028884910700144414941800a25025b3c00516fd0246002809096c30aec1274b4d81b6176c2b4850916c12cbe2b98cb496170e3c6a44b0586aa3efa581cf7302463bd219fc395067d184e30981a30c6d2b362c7855895271df449b83b506412a3e1d58f3a94070b543ac47f7800a24ec21684310aca160c60387f7129d27e62ed80db07321b2c18a8889104e2d1c4a28cfd0f9d1b2e3b3876d19ed012e2e786cb08721c1c02587650ed231aa34cc6991b55266e34c8dba858b1a6416241c59f1a07120a2c145038926667fb81c4932b327c0e24991a05a07121bac3750389262675781c492ff40140e2497b9ade07124bbcfdf0389121e24381c48c131a6430444818d3212024baceeb038925ce7cd81c488fb11f40e2496f9dd207124b5ce2f0389259656681c4888f111c0e2495d97b207124acccb9038924c65f781c491db36a40e244f789ee0712461cb7b0389229649881c49127230c0e247258e4a071240fcdb103891e4e60481c48f1f207c0e2478d9b8e07123c3c9f903891d7e72a81c48e87375c0e247419b9e071239fcc5b03891cee6d681c48dd3300c0e246e19a4a071236fc69912e91b7663681c48d63325c0e246ad97ee0712124c2490389093612681c48497092c0e2446388c60712351c6a303891aae39f81c48d531cec0e246698cd20712353c78703891a463c681c48ccf1e3c0e246618dba0712129c69904a5094634c82508af31a643a145278d620712261c6ab038912e635481c488d31ab40e244678d4e07121fcc6990e810de634c8b0a84bf199c0e241f78cc207120a3c69908d1022634c86de810f1a64233407f8d321b82026c6990f25012e21c85790b9e0de4022c5270a51010e2ea8ec480832d345978f36804315a461a4005800a1e6c010835512c900fe592800c806b013412f400f845a198c6de400d901a31ba002c087008a003c0028041001a159401a8043007e005c2b78585131225ec2888b8f0ab62fdc3c4862d0b5a02148198798807f010c01a8565001e00fc803858b12f6012c3cc403f801e001400689370aca00fc0208bae808700d40078005001a253c0218798806b1594010803f001e0014020800d06a20d5c4b9896b12ba054401a81ed129e15ec00b404b8d66011401f849708921b244c840438d66159402180410ad215fc4c4897b16ce1af40e2403581ee051a010c00f000a) (ReplayFast.packedGroup 6 0x127403d807900ee137c27084db0f4639d437e870d0e0e28544c783b103ee08b434a8453170e363c475452d8a222c445428ab10d2211e62318acc826b1af436a84631561003653e81350a5a2a1451983b51022003423c854d1a762ac468e8ac30b0626c40f684e109ba136c20e842307960b3c41c8eb08aa717c43f5400d826a20442968a8514660ed40068adb179631c43108cb50dda2eaa09ac52d150a28cc53e8c9d0a990036563800d0ade1532006cac7001a04d44d885770a9b34ac29641358a5a04d42b2859f0cbe2ac209ac52d150a28cc53e83b5102207b420e8423057a137c26e8d2f002e17042f680af158602442b481bd1afe216a006c00d102229f2006ca7d001a14b45428a33076a023604687e7201a06d44a6408d8bc2190c4a6862e801b2b1c0468ab108f2003409a447b89be1374570400d8f6614b45428a330ad22b0c2f6800d14f904d640587b309be137409a8915123624244728eb70a9a2b0c28387690b3217b458687e30a823b0456744798d7a14b209ac52d0946128424e807b00f201dc51d8657131e29f440587b30a5a2a1409a8a32811b189440587b30a5a2a1451984a30942127403d807900ee023447188c90d72263c53e8135876a31c438b8cb4811b136c29686c3158e15cc26e8ad3118211e421a847b09be154c04689b1026a2cba046c52d158e2a1451984df09ba023475b8507158603dc5c44ad389be320c59d8ad301192e2663985450c56166a296cc4f15622c445198c6d17122b6c3d98c4f1562350c29687e719ea17b2296cb890a59350e5c4852d094601dc03d849d094201e46278ab1158633644c78b8915b61ecc3f2871719ea32d2636c3b514f92e265c48c4f18da2ac269dcb11146615942c5857f13622b0c0f685ed1a5d31b64fb86cf162228cc25184a1093a01ec03c807719ea3dac66890090b162b0c38a89b10bda31b25d7cc2b15852e26251807700f612742508079131e313c5588a7d13ee1b646278ab1162228cc4fb83b51dde2e245338f81046223ac5e1896113612e266278ab1162228cc4fb87af175e0bd42ab8a1505aa2e225d7c7af13ee313c5588b111466293c5c4835505aa28543cf8cd1193215945618baf1361313e6278a7c996b1f9c72b85e116cd313e62c8cb5157228cc1da84a30942127403d807900ee137c27084db0aca327468e8ac30b0615a44d8871503da1a4420e83cb1a5e17c42f08b670f6a1f9462786fd0dda39cc56d86210ffd34be1da8c6f0ca619342db87b51f522d9a68ecaa719ab17b43f34c9d8aca0ed425184a1093a01ec03c8077193932d655c8a33076a128c250849d00f601e403b881118b2159464ec5890ade15ec4d88715158603dc6788bc30a220ca42a281fd180d31663cb8c4f8dae27da604c59f03da194a5b1c38f1a39062e2fc818a8d8f1ea45b143d38f5e0f4a0d0c1a103a1069e3d781a6806b1b1c01a4b4d87322d32601c3971ff9016e2cc805a835f06cc0d74b4f8b2e35da553c599169d29fe0418c08902f167455346318bda29fa2d0c6310b41169e31885a68b4718c42d141f18c6207c2302c6310c09180631886008b4b18c42d246518c62205a316c6310c5918ae318862a802f194400b464b8c96005a327c64f002d193632680168ca7194c00b41eb83d6005a0f7c1ef002d076e0ed801683bb077400b461d8c3a005a2f1c5e3002d17862f080168bbf177c00b41ed83da005a2c6c58d002d16562ca80168b27164c00b459f8b3e005a27fc4ff002d140628080168c87190c00b463f8c7e005a311c623002d189631280168c3f187c00b46218c42005a320c641002d17ae2f580168be717cc00b45f18be2005a27dc4fb002d17be2f780168beb17d400b463d8c7a005a322c645002d166e2cd80168bdb17b400b480b9016005a407c80f002d079e0f380169023204400b45998b32005a600c71718712f8e38e874296cf0054009800b11d52d3e3bd87b50f6e016a599c69108c611a258cc35d19c92c466d889f695f7173c7164af589be138426d87a31ce92bae32b89128d73195c35c8a3a95c3320c59d854d15a71da451d4acb872e313a55ccd5513ed2a1669289f694af162c65a4a3b89ba138434d49ff8f6e1ed42278c5893730e8460147f587a21fd2409c4490b3a2d9a352c0110012040201fc2f507620c8a00bc9ff0dae1e644ff8017007e1f1c1af835b06aa26e451d8a8514ae0bd41d8881310fe076408f83e918021a92409ca85002e0ec417a803f0f8e2f8c0f48be51122106c5e188130f1630c480d813f048e3b7a0eac285076207520d7c1b1035e2d3a54fc69108c63a9a1a5c301069529be3338f4c943b19d466a83e704a12776353824b1c39262e2b2854491670ecc6734895897a10fc45984f8802f27fc00b8d908e6f092c103438186be0f72047c59d090d005e00b8a57027a27fa00bca851a8628ec17a803f002e046c08f808f07021e843d487a314de2bec1ef839f112a3f541be4381943a00fc04789dd0736350c51d80170246047c08d82f507020c944ff8f4b15ea327473687370cae222e0f487868e6f39b432b87871ed6020c2b28b19190e054a1c0ca1d007e023c4ee839b002e048c5758d431476032407b8ae11116176c2848d3a811f350c14a8a3a802f350c51d8a1d007e005c1c8839b14de27747408c10802f350c51d82f51862)))) (q (q (ReplayFast.packedGroup 6 0x3612b80a5158600340c38ac6801b003403b862115b60ba44aa88c913ee095c5428a3309c2137436282c507ba1a84527835f046e0bd464d89b080ef137c03b84da858b3e5412b407b8b0634aa03bc07713ed01e628081ef002d01de2c98fc50f22095c36282c514fa095c5428a3305ea003427084dd00ee24fc59d8b830d420ba411b8e1b15b501de0068ad704ae2a1451980a5158636cc1cf8a67094601dc03d8079093a12841d98b5b1bf90b1612b8a851466003456b82c5159e11b448a89091cca2854112822b11d5095e2238acf18f2111c56786c9001a2b5c3838ab91466149412b80a51586128c250849d00f601e403b85650ad215ec2c1857f0e2a26c4558869108c6155447682910ab23ce43bd865f002e2bd453e850115b6224c572465f9d1e0c922aac4a300ee01ec03c849d0942029456185690e2a15ec2238acf0d92003456b87070c422bd456d4525888e2b3c104800d15ae0294561865f0e0e1b244938909167e3dc433d8c790a4a3b32162c2310589111e22384df8d722ac2223c9f7088e26c41af80a510c22b0a26dca4f027a27da223c447158e0294561856918b1111e0528ac30cc2118c35881f70e4a0b2426d87630af6003456b8afb11f62e0c2aa82e909be2b6c2238a4e8ec7165c3118091190e140424c4555814a2eba26fc35513ed136e2cb84630d22003456b80a51586137c26d88ed0ab204842838091190e125c24c84350a02173c2bd8b9084af29f42aa84a300ee01ec24e84a100f202945618c590af600344078adb05d22554474865f131e232427084dd0ec61af45de86a11bee095c4fb4763814a2b0c2bf8ab10b0626c4251807700f601e424e84a10ad21c5434884630cc207dc5a7881f0e4a1bb4619868f046223aa35cc0a50a422b0a25dc58519ad029625d8435014a195441c8acf13ee1b440068ad70e0e2f5432f40a590722b3c0068ad7014a128c250849d00f601e403b84bb0e0e1b2463c8cf515722bd435c856f156228cc56d871508961d8c3538e290a22262456e44bb90722b3c63c8ab9097628ca236c6b708d920e60068ad7014a137c270883914662c445428ab103ee1984224868d0dfa216c56d87a31e56254459f87c91d7617042ea89b1186e275242dc83914662c445588a850dba19840fb80a50946128424e807b00f201dc42d856f0b121c544d88b330e4a111c7cc485b907228cc69489f6907320e425d87970d66216c558891b15b622cc3c0876304621a4a459c85b15621acc25d800d15ae029426d891301fe08c4193869715120e1c37e89b1172629f445989d4923702940068ad709be138426e84db0f462ea42e085d5010a275456380fd18922dd2489c85b15621acc35e86a703ee1e4c36e822911d603ac28a8a99132a1e143de8b6690b71b6c4fb44bb814a128c250849d00f601e403b85650ade162438a84bb136120e60528449156216143cb844910711d8e17d82f911d502960068ad70946128424e807b00f201dc26f84e109b6029453e880f15b61e8c1748ab910b639d44aa8a330dfa1c3438388c9142a263c71b8557045a0bec17c869508a623aa32fc00d15ae138426d87070d921d5a052c0a50aab2ae451940a590b6029223dc1ed029911b632b8a3a814b02940068ad708f62b3c27084db0e0e2bd43ab86b915b6249c3108625167e2b1c3cb90090aca15dc55889b114fa03dc0f681531422321c50a8893055a3914236447b814a2ae442d8a330cbe2ac42cc8449054a153448d8ac714fa11ec50a822d07622dfc41b8b8701fe23aa23dc00d15ae137c27084dd09b61c343ab8913124a1d8c3b48c8308f6399c2aa8577073604244d88ed513a9246e2cc84490a9a2ae4519800d15ae144404286210a8a17ac56d80ff01d62d9c57a88eb0cc61bf4460c2290d29197e6918ab91466003456b84a30942127403d807900ee136c4fb89611362197c118822d045228544758a5b16be249c2e085ef167e230232fcab9146627dc4b089b101ee348c5bf454d8b5a16d42a042c5845223aa09ac5111d15029642d8d2314fa003456b813512362b1c42d8ab91466029456d854d05d22bd44aa80bb0dfa1c344648ab1142a38dc224822d0d29029609a891b158e216c55c8a33014a0a945b98ab0854b198432f40a5826a246c563885b157228cc26f84dd014a24946418b3b08f628ec2bb8769136215540f680f71b4502960068ad709c2136c3ab8df70dfa1c341678a15045a0ec415282ab058a201444181ef014a005a48dcacf001a2b5c383885b157228cc09a8ac70946128424e807b00f201dc27084db15ea1d5c56d8927167e31e42b28577136229f40f68a110c9a28542e085ef11831e946fe485b90b61b24567485b8d7a1acc55c8a330cbe20e636a8ab08cbf166457c84490dba121c24b8491046203dc71c452d8cc207dc61c41358a5a28cc0068ad70946128424e807b00f201dc53e81350eee1a443c486bd15b61ae457a898f0e1a155c50a41358a5a28cc2c685110946128424e807b00f201dc5b581350cbe021c35c898f010a11242f585df0a8a2d9c07f80eb0cc623ac17c8229155a1bc434a46b9801a2b5c27084dd09b61c1c575465f826a29f42968a330b1a118c55886b91932197c4d846b994fa14b4519858d0cbe26c41af89f68cbf07b407b864d002e054c2f58ff88a9b003456b84a30942) (ReplayFast.packedGroup 6 0x11b4251844709c2016c2418a370cbf1b145ee4347868e0d141f38554888f138402d8483093a111c3a1865f093a111c3a1846d09c2016c251835b0d72371455a46b99b92128a223c4e100b6120c24e81010f6e1ed43bc8985002600546cd8c070d1a1acc33084468cbf28dc51884f78db63342236c7b50f6e040424184e10772136c1dd87db0faa016c24e8b290f721e843be8d55145228dc4e3865f17c6111436284f7144e1ae44d1858308d91ae639886b903f2155411983e7057600a4198842109b228e40f684eb0ad2174473d46b9993634ac352c5691471197e24184e11aaa28c436d8a3100b616ee6688a368aab07e4128452587960f441a18a2689c3016c241849d0202082459487b90f421de429284e1070e1f543ed83bb13d227b44fd89c305ce036c18a8881170615545f184450d1a1acc3cc87971bb62dc42b2857b0c1607b4326455593ea1b5402d89fb19a227d22a9c007002208ca292c7b70f6a377a270c49d0946016c4fd857b1a561e5c3a1818e89bb22441a244a39022154a241c4e109ba120c25144e983de2242270c4dd09460ed408084e11f2e27d45e1866100f6267a270c3b502022ca43db87b50f7208a411884e117862ed4254842f11ea198427b8f8f1a5615942b48cc516d11386114823109d2269c49d89af0cc213dc27089a489ef0d5472744e98d66388226ec4a3076a0404114823100b62ca43dc8a6b13f6253c5e189b506be137455a86611c9e294c270c6df1bf11376080805b13f60ed41188229129e2f0c4b089b489470ed40808229093a016c3db87b50ef21a3460380131786133422287eb1022128c4fd89b512c22ad2251c52113ea26bc36b835f17a51276080820916521ecc3db87b50f721e843b886fd0e3a1f643438e9d0e3e1f5c3458013002a002c6a9842f09ee1cc425188f50d7a12746e18f9705aa3b643ac904307960f4449780471f1e21c412e82372035128e3da87b70fb2040434387b30fae1dc438e80130016005421784f700b6261435f8cd0893b04043db87b50e3a002c00a871f061208ca1acc3b51b65040602d810106b228dc3db87b51b361de46e18695088a28c434784838d6633421acc7b70f6a1de41ac8013002a002c21686930d661e643db87b506b6377a1acc3590ef21c7434a835b088a27d4347805b0d6633444fd43598ef21c74611868e867f022c682418b9aca1e62080c05b0efa0c841da8a810efa0c841da877902021c7434a84450a4229ea080c7b70f6a004c00a800b1525016e3db87b50efa1de4227805b0d2a1c743ec8d9506b20c846e1405b8f6a1edc227877b0a4a04042fb8547091e016c4f4835913dd016e08085f70f6a1edc22785250ef6151c247805b09060d640c584a901ca25844d1418b8f6a1edc227852502021dec2fb8547091e120c1ac818b0d0e0cfc3f5851f093a1ee451488111fd2016c2358b290ee21de479981f914120b544b089a30b22050c2328a3912de149c3078a270e560f44690448f845203ac2544483820217dc3da87b7089e1dec241433f93fe1ed43db844f0ef604042fb8547063e3fa42b2852503161acc3b8877d06b20eec1dc823303f21a940a18347144e0a761aa879e82031ed43db844f0a4a016c3be8013002a377c49b83591b3633c4080418b80b61ed43db844f0ef61de434684dd0e3a1f5c6ef854701ee04064b08d6680b71ed43db844f0ef2016c346869309ba1c74292822909c1016e3da87b7089e1dec3bc84a30d2a149402d818b11ea004c2fb854701d604020c5c4a300b61de43da87b7089e1a541148101867e28c202dc7b50f6e113c3bc86950a4a147c3d9877b0cc2016c14e8011045200542fb8fe90a8e16742478101031613a2292c7b70f6a1dec016800b0bee151a14ec7b70ef61ed402d86610ef2113c34a851f0f6613842fb84a91fd2151c24780eb09b208cc14e84e98fd619441ac849c89c31edc3da877d0026377c49b83591b3633c46b387f71be5128e59487b70f6a1e843bd86fd0e3a1c7c3eb8013002a002c6ef8d531fd223d416a866100b6163c499860f1715122e0b8810086b30d643da87b7089e0c2426e86b30916128a250cf350f350d663da87b7089e0c2426e833f02e20d643da87b7089e0c2426e86b307c50d662f683590b363fa21acc7b50f6e113c3bd87790bda20442a38a510d4a1c7434a87eb005a0ee4119433f8f6a1edc227877b0d660cfc2a285470aca17dc0098015001623d43ce859d16e10cfe3da87b70612147c359833f06b2005425085f70cc23fa45d289f4867f1ed43db86b301ca004c2fb8fe90aca0cfc67689ae86b31de43da87b7089e0c241ac817109c21a54016851f11ea128433044e18f6a1edc227877b0e3a1f5c009801500163fa42a388f50b3a04021acc7b50f6e113c3bd848b0a8e3fa42b2833f13a603c465989ae867f1984184851f0941042e1ac82d50426042c19f44df9aca1e72250c7b50f6e113c25084dd8f6e1ed43bc868d0d261c7438f84db802a2d0a250c7b50f6e1acc25085f71542377a250c6b30942128e6918fe8894334944fd449d8f6e1ed43598d9b146e17dc7f4856500fe16744d1846d9e8a1e7a223c7b70f6a004c00a800b06b6334c47a42e98a02124a162ca1704af107421183e910fd02962da84e880ef16ec2de8784801b02945618257001a15ec3cb86c513ed)) (q (ReplayFast.packedGroup 6 0xe4458e443f8c9a0b162648016854f17c43f140679706298c1c887a30e16085416a86cd1cbe39b47b087030416131433f8e710ed61da404a8de5003a069c6c380670fee13f42e587ef10810036571800d10d6294a0d7c0a115ce1ee4750821b18dd028e39c843f116a248a006c00d14d62b8c0508a1901462a041ef8f07083a06bc056894105c2211c4fd82bb15d21aec0e240a3801a29ac1cf8a80801b2b8c0508a19001a27ec54080cb14a60b5410a83870d921c2c4c18a9707660ed44ec8ae70f520ab47b08e6d1cbe2514032806100c61dac32c865b12163dac27e867f0d8e11c41e58895011b3eec2b782c4801b27ec57182a7150213341e583630d92028450c870b13062a5c16a8bed06be0d544da8a5307d6224457480930f5e1aec6e980a30e5627641c7808d15ce0ab47b08e6d127e018c3b58a630019023617a83591bf200b411a824b12de1cfc64d81430dc6023403c46339c7a294a27ec15902b61f6a266c9fb17da0e9e1af841d03da26d2162cb3115bd0a9e54082a7058a0e9a051c1e1083a108c1bb80ef05ea028c3c342c595c61b240508a19058a2b9c4fd86bb0196294c17a83591bf200b411a824b19362de456f42c58f5e1fb436480a114321c2c1568c790aca1614319856f156a2b7c26682c514a5133617a8787024629fc6ad43a7854e2b8c3648ae9058a2de4529905515bd0b1671e89fa8147028c59a84fc854f3eec63c8ae28143028437e82a715ce0efc3f587e50f6a1edc4c285f1142e26c2153c0a1054e0bd4540855720290b0e11687408557133430342a793aa294a131c6210ab102865408a17142a2b9c1d883a714d6028443f89fb1c7a294c17a82c504ae155c4ec86d315c60e4c4c440a1942a2b9c1d883a714d6106c21180a10726276416281e703c22532050c3cb131e285c50a8ae707620e9c53587a90f9624fc4a28a631216098c050888305862624411426385560a9c104822d04c62b8c40c8368858706cc1614a178dae27ea50ac98f077e1f9402d8ae30d920efc4c787e50fd61ed43db89850be226c64d88f47136928467dd8796931f263c57387230e3626143db83bf0fce178438f8ae315ce1b245088a53136226d41ab8cf893632a0446b89b094231b244fd89f713ff26d47dd8cda93ef0bd457383bf1d25263e4c7822d13aa294c75f8a8093ab04f44fd49b1876237844cccbc3129d263e54083b1131e26644da8a1117ca0fb416e841a93332b8c7d089fa929b2534529499588c61b8a4c7cae30d922a041d38a6b13120e4c4ec82c514a6263c49689b4931f0ec41bb81e10532108a4c4cae90d920e9c53587a920061e6463c8955136a262441ec83d14a526261d882f504ae07b40f486330f0d255670a89fa8f5b1e443d642c5877a0b124a6c9b51f7607ea492c69108c635d2411ca9b15c50e9e54089b9136a0bdc2ab8a81074e294c1ab8822874f0f7c1d3482397da2b8a1d3c3a71046106c0d7887e923707740f78090904b199c412486b97da20f61aa89fa86a70bdc1cf8bc3107a3bbc4a74035847a0bb41a9803510d60cd2161c2c30121232e3c48621100523261cc85d509cd231e2bb8ade91272b7c39587248ab7167c2ad47638dae224a2adc1230d62118c2ad824d0ec5224e54687971192159446588c7112638544e081ed12262bcc2b48ae90892355452180f7029a2dfc2a2811b0a6924560408d6e91972c047b588c7112638544e085651192232c574856915e62a34489c12303da054458188eb80b2224419848cb96021b4470a89c11196195c5468d450aca2c04368835b14863ee41d8839f070e28948138a76919723242b288c7112638544e08a8d03da1e641ad8a4301ee0bd40a980590f0d23262b288c7112638544e08ac10ae615fc5798ae902463b740438a8d03da25bc0a68ef501ca2462463c13d14bd22ce07b814c916303dc78e81531aae342a449ce15138238042b285850af615bc5608ae915e6224c52f835507ba1e643488b4f08c61acc3688ab31602246436e81f90d61224e28888a507ba0d6c52180f7208d21862dc862c90b7144c2ef8b0c90773554521410b81a2042a41cc3b31b1120c617a86670f09066e0398a9d0335208602d8dd10bfa004a26cc449180231cc00944a18b12128223cc6910a2211e224ecb091e8d11861da832888a303dc602444792fe2662080c5eb0bbe36fa02dc101088e016c23082292075016e3da87b7088e365424e810100b61de4014845104621a343598a81145627bc1ad879d0afe15ec53d85f109f61362230c7b50f6e111c6ca849d0f721dc43bd877d095220843a189ef10623dec7ce90290236118407180c7068a36040b54831888e12743da87b71b2a20843a18a7b13de1b6c02d8cd31501209608d8e869043111c4f784470f6a1edc6ca84a90d8a3cfc223877107ba3e744cd9028801b00345b141c9801a072215ac00d0569068600681a08fef00345854705801a1c123edc00d164500e6006803887b700341ed41d1801a0742396c00d0e590b6e00682da8077003401d4067801a019a3ecc00d1c091f5e0068ba08e2b00346f144a5801a129236fc00d11611afe00688ca8d7300344124371801a0dc2270c00d107501f6006807c894700344634483801a2082236c00d1061111e3db87b509061384223846d1a4a366a236c46d088e3494270446d893a) (q (ReplayFast.packedGroup 6 0x1fda2d6c5ad0c551b4e2ed88a08d9f1ea4688467d805e2e8a339c209019200b418a89348c8f0d444d642638b1a14443c4826283b707ac0ed8090856b145421840cf967e033c15a4633850a0f122e9c1eb0a02005a2e6c5010ca5170e28a844b0861168659988ed046e042468d454f8bde166c0788b5f0c9a332c0cb450f8f7218c43f344c38b3617b45af43d786aa319a197c0f308c108e61aa89c283a307dc261846714f21dca0c4cfa503c608e40c4832f182906260e881e3062608e40c483d10fda0f5c42c832c87af168c1eb89cb13b20f6617b8cee87af0f5c5358a6519ce16743c18f691db50f5e7fa85a0865b26d44d38ff51339077e0ef89cc83a315bc3cd835703120ccc196835504720f5c1ec8a050c1e15bc3d185d503a223ec47e8b83167e3cac3e487490f2d07462ea87a30c1e15bc04d86350b86320c5c18de71e82153c795850f03a1170e3d1893f0f2e1d4c3e445a793da270c7fa89fa8b47168c1d4c39f0751168e73c8a6083c715bc0f189e8894f167458644a381fe322a11cc56f0f2e08e442c818907a2305425386c90945129e11c835113d1128e4cf89ed1fba280204dc09b0c6d08e62b781e283a31cbc6c38239094e18d42e981d088830e9417b8cf10e050dde1d58e0a865f0d5c1aa899f13de28142d187a303521d441c3893f17863e5c1bb41899f0630541a8818906aa27a20c4c189182a0d542b78842831306242848c1506aa0d5c307856f0fda11ac4f789f1133e169c612875112a2255c46988fb11ca1e5c72e8efb0d660cbc22d8427108a22e445d8655115a11042e185cd0ba2128c4e186e51d02207a2d3c99f0ade1ebc2d389ed1fba22da2d3c7a31409110629585290c6a19bc25e84408b4714241aa856f140228143d185cf0ea2234c49f85290f2e19cc3e445a1962600320c4cc1506a20d540c489e8880328c4189c56f191d062660a835506ae06244cf89ef178620e41cf83b5070e270c4f68a051992304c6dc4189982a0d541ab856f0a960cac1898951167e1e5c200899f13f628144f780f706ee3e5c7e381891402240c5fa82f91b6d0dde63d83771c65062607b8f97004a28040c486cf0b3a27d2200c6b30656267c4fd89ef19e216841da87810eee1e0c17c8329120625cc7548464862736e42008a05062627ec2d0c0f7133d0c4e18989ec8137026c31a457581d603fc25443a79b1e2e1c495822b13790d4e513831d139106ce38881b285d70bec5dd42ab8e721d6a14ec0d9087a0bac33e429597ca054a0f8cbc31bc2363c48c41b3843a2b420d7c57b1689037657e812314fe21ba067c0cf01b902862f687e2811b23a4596867f112a1d82006ca81001a023457383b50e06016c6378e570fca1c5c4c285a7099a02840d7841b083a02b419f81f0835f00340468ae700b631bc1da87e50e2e133472b89850b4e1c0c4da8fbb0dfa0a5435e80a1143206bc14e8423036607c4041857905562f9c2d142ab94d60f2c57487af1db20b544fd429d811a2b9c1da81af14d60f2c006805b0fca1bf414a86bd059e0a746ea8ae8853b0234573800d00b60ed43f28717052a1a6463784cd0e063eec35e8be714a60a744fd408d93f6028450c870d0f8e0a5435e800d05aa02341d3835314d61ea41c88e3d18ca3f443cc8a530e562ba41af82f50da60fac3c58be7136a2c7c3238b850ef202d480882ab1182253a1a9c3531c2d02360508a19052a1af4006808d14d60d4c508408d85aa1c3435e83911c7a3f445298ae907d6023469543a7852a1af41d381ed1c2d0e9e14a86bd0142286431989d907360e9c53587ef09d633ec32943a78142286416a870d052a1af47e88ae9073e0f941d38798852b003414a8a1715020ecc3698a5310723fc471e8f96852b0a5455a86d5001a1e643cb856518aa15cc4da8adf107a0bd405a8c9b1ef2092c744429593f6028450c800d052a1bf43868ae700b6206214ac00d13b215d45738be300b60a542d085e1130a1c5c40cce130fc91686006805b18de2a022bac6d7001a028450c839b0b42249c59f82ad0f96314c71e8a6b0f422ba45298a81073e15d22d0c6d705aa1d6439586610dae38f46a2879714a62a041af856505ea1cfc4da8787016a01644114295801a07dc0508a1913f60b5436b85a115ce1c3414a8ab50cc220644ec9053128e23a45bc88930eb120665408633801a27ec36b86d30c650a5638686d705aa13cc3b08927167e414c4b08e3d13b22a044da829514a5168640c89fb0dae168400681f700b6384c3f38e57130a16bc4188a5306aa21046488ab49083016c0fb85af1062294c1aa86d7124a263456f4819801a12b425b881915ce016c38b87e30fca0f04300481993f61b5c0508a1905aa1684006870d10322a041a98a6b0fde38f43d4839109e6294c6328ab505ea1e1c05a872b0cc2016439f88239f0e253a40cc6d713fd169e2f48dcc8b47333c52945a1801a02842d085a308c62ad42d386d509e627ec50c8a8106a629ac3f78ae7076a1c0e77787028fdf1ea41c88e5e8b472b7c27189fa8b4327ec2b2800d0dae2a042d0829d14a5168617a87ef0b4616843c380b50cc207a402c89591afa253a3f7c2f50fde1e1c05a90551936048c040824b129e038c28c8e3b10c2031a3f7c6d70aca336c4da470397863ed44a746d387663c347778d70899b17842f88984898b) (ReplayFast.packedGroup 6 0x1e644dd86b504e10df6224854f01f617ec6518dd115b212841be805b0cce19840fb881f176e405c6c9437d994617ec04281e3962e34aa06ac50f03f617ec19580d51946021458b8a3b0f35035628781fb15b20df419583f903c6035457643f98656163c61389ff016621644d1437d86562b642a5856f0312078c50b8b0083f7143c2fd80fd0946345c0fd8ad9059a0df40c48aed019627f21becb010196281a18ec189136d0b36154831c83f7143c2518a870bf603f40b7cd171a4e2a0a036c50f17c241640b789a9150615dc166837d00da07ec523437d97c22a0c82c89a90aee2a9c2fe8d4c80db01b46598a2a80db01b432842cd97c22a0c82c89a90aee110c2fd8b99059a1e6a0b7c44320b22f842fd8a0d146605bc1668c168503362c79a89a282df17ec14084ad06fa05bc51d428181fa2744673416f95b212ac2fd82cd16ee135c140840f07d206740cc80e902dd0b363bd854716e2288a140c4ad09560b3414088b8859b151c430819c85030a04008896507f20b340cc8419067e05ba166c84f082e091c1664281983609fc14084191fde0044815437d8f723fd451d8c8106fa0bf41ef856a9477362c0f1ca3903c6289a519d05917c22834301cb170f35143e540850f0a4735144fd40318062148c3014a258f6a3d0a291ca810a1f27ec1dd835b06aa0d7c51b8a530a4626d2018c031077633d42874a2381fa03c47a289a2806317ec2358a23145603f41e08ce71fe200c44e84a2398d2180a4d8c573196d128e02d8b770bf637442fe80fd0946153c039844f0d1605845aa82f912f120863c889b08a9f17ec6458dd118e6151c4108015086114ce2fd88f70fd6340460b44a189422692268c21d0cfd066e2fe8dd11b2900c6018819b16ee133c3458456833700c42fd877b0f72382402d87b70336134459a85328a1f17ec0b8881103ce26b447b850f0a9e1dec3da87b7143e0054009800b12f203f46668d0710aa3d2250fc5fb0fd63ea454c84d70c9e03a46658198943715dc7b54a198ef2097c3f28e570e4d285e1a88c349197164c31088cb00f2220a50ac3570d8a3392509c59f03da054a508c5d517d5283e28a8511025d27fe2888a9f1d5627fa506c8111a39282e49289fe852b03dc02c82949413162469545b9889603fc2a241bb8b7206ec31549ff8d220b6a4f3c5110b1a150a42dc59910b526f607b854893431bdc293492390221faa3abc66506061e12242c1f70e521a52026c51308d60134764858d0c3a250c2428aae8c930d44301409d8eb202743ab40198032282c09e89e685df0bbc32448f780b61f9a472c6db07c523061da8df8912b016c6c944bd97ca0ae66438afc8033006470089e6856314242cf808300b20ba45518152839f07b42cf8913083a108c1f583e9112202bc2e98f570ca5006600c8a0f0aca160c2bd88e483633d1474241a398b6106a096c1b10121006e64082b906f9006650c82b11412279c50a82b11412283c4de801b20361e444f386671c3e28941a0801914320bd4096811b142104b61048923143e04b4677902b083104b61c383b5039e288a00dc9bd14320ac45048a0f003604b42b281a303f20c7c1638a1b0aee15bc25e89a0858f14443c886751a79068e1588a0913ce28641a680f701fe03ac4d088f706be2ef4125412d93ce04b40d18a12825b0ac450489e7143204b44d080f70b3a0b1c3cb44bd8e9211ec012811b11ed04b66f989e6812f2ef4152401b94320ac45048df91b6607e44604019859e279c4de8a0f0562282417a86d7067e27fc50f8a1704122cd40968df9070e0ed41cf8a23141a1c1c3d48f190f96338c333894b128a251c1a1901f10e2242c474823711ee31e481f825d003212f404b801b08ee2252096c9bd0562282450c80f7063e230480f81f90f2204b41a04a1793ce28641588a09142b0d3407b8a119c2a26824ffc9e70dae28641588a0913fe284c2248a1112460d3407b8e031341284636b851501d615142b2859d19b626824ffc9e70dae26f41588a0905ea25844d0833116e6286a4dec9e7141e0ac45048a1911220bd470a89a101ee356450d89bd0db6284c2ce82c6937b1e5c5bc85730e920164509474b8e7e265429342db8a22163c3a5409d813a0b6a4d8c2ff15a926b64088cd493132d5c2a049578b1a3ad246ac4490a2202142a285c1019223522e1c5c30a91248e1148e589233167c3fb48e58ad215fc4d08a1b1226284a3a5c4630d5a2dac0df862c861b1e8c3a5830c91832e1c07f88f6917303a407d84a88afb17943db85130af922d62f28c60915b14242b3860f0f190b1e36886c5090e287a0e0c1230b223b743c88511010e3ab42ae8bb70662326c06e82c70382321a3b1c763160d224e1c89003127e252c4a2887d1216019a23dc59b08f51b96031806105da1b92435c80f12361082430c7830eea1454288902b0689215e6da82ac89cb19ac2728784908f072c42b8cc88b7f01dc2df44f589ea036c60648458e563192420c71d0e2e004a41cc5e10c9d208e2cd84c30bda301c2a4481985ea16547bc42e98122321c0f582e902a2116c7f147f7867a0b1c0488c870fed029e17a80a68ecf0d041a285550ccd0db60ad81570fad0d9e1b3876706d91fde0f581508ec31acc5ee475b97f224ca3a9c3e919ed1d46317864a8e9307b42cd81528e730b9c64f46e584ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb43f240bd817a0c1a253c5e3094d15ae3d181cb0c1e15c4779456785ca23222a7c39107a21f4449f894b14c621f4372828c8a7b1c345658c7e85870b0c00c4227844e006229dc8e7095e1e0c28a851309a62fda299c6d9135d143e00a800b002610ba196c80f0f7a187c19644e18cd210ca26bc2d51fa50c36383830c89a31c3452d8b8d0fa112ae14d84aa89471b5c3d28b8d094512ae4fe899f140a270c284870d0736236a253c4a70be237a2253ce190bea275a251c70d0eb1127617683d118890596336858d0a222e0c0b28ddb0f22346430589e7026a2abc2638e8f0c95112e7a28bec87f338544f443c59ada00621e0c99300310e861d08018877f13ac329421989c2086414143af910a0d0a1bac8bb09050ce614187d8865b01e467e431b8ace14a2166c3b503da204420e4041870e0ee40208018847b0ee400c41fb8cae10e421d872c82fb0f4442b41618b1a2daa06acedd13f901ce19689a2809b0e3c3d78eed04ee13f201ac4fd02f900c6018807314f601342f687df0b0a00d41df8a2b1dc21b6c4f7404d80e629ec018805b0daa0132039c031089201cc3bf85110a2a3c9c34a8a830a6a1acc8178a2b1dc215942b785ed095d01ce018852d08921af481785450aca1674814879e809b147c3f1806d185e0efc51540318fc21c5c38e8d950a2607ec01880850dba216c2538b170d7a01ca018c7170e3a365428987e114f61b54018804d14560d444c4404d8fc21c5c38e8d950a2607ec06a80f7135229ec4b089ee80631f8438b871d1b2a144c0fd80d514f61c7c37e805b070e14f40178681006205841bb8bb101ee0c6c4d4878506ae01343c48a830d3e27ba026c32b151a0134166892e82c31b547c9403194f6147c018816114560f141a88aa9136209c4541416194f61b5422380f713522cdc66740d58e2e1c746ca85130a3e1c7c018805b0a8e2f3422986850d0208f406a8161078a0ce4348827105d6412219cca8308ca062419c86a7151905864c08f7504e21a9c0b040d58aca29ec36a80d486731e147818468847b2f3453d823d0b3626a41ab8a56847b1b5411e8c93145508f61d7832483f740bc3458546806b29ec02d80a10fc6161437c8663006a1a5434686b31dc228ac18c807f06ea09c40b0ca8d03122a0a01ac05b0fc61be433185e514f602842c2853b0a6e14fc0b0803506ea2a340c486d515063b841388319145500d61048453065629ec02d86c31dc228ac1bb8229063227bc25a8c951f3a0bb44f78a7b03f626a434f803515060f443c48a8c83f727bc11e8a7b0362042408e8339150506c60a68f55029d058602d87e30a7e14ec37c866314f60284347816116fe28aa0b0c6b3192501b601887df0fba01b454381b11456058453d864903f505861e0856502c10f0681784ae83f706c41e28a4705fa28ac3ea8a7b0daa0f0428887911b26021c76e81fa878329ec36a8b73150506c63ee87d50fbe36740d843af85f20bec4bc41b193de06c452382f506fa151c22483af0d060c921d7ca7b06fa0bd4418878500fe1e2c61987730ca2208c4b089a886fb0bd43bf87750a22145428985350d1e1a54227844908a612d4232807f0496268448241b193de1b5c1aa81b10efe144428a85350d2a2a0c2248a7b0ae61e7a166c7af0fe906c61aa86d716ae150a06ac59b00e71e7c1ab89a880db1f743ef806d14560eac03980d50337291c364816f9c7a27ba06ac6c9003219b417a80d5176605bc3bf877513de2fb419286bb2052208c0fc859b203e3cb42a487f90e7e149c23f86e282df348c2a140d5833612ec53d407380da28ac07b8cba80db31a45f64031803200c428785fb00da0ebc1e083bb145629ec53080d50b3205bc3ee81b1150e1c2c364807301e207ee7e187988363328c2968b71177905be06a8aa70b320eec2fd80a102de2a1c42d904a82df035455380a10dfa16641dd83c114560ebc53085fb02de01ce2a48435094224445b6807282df0eec1e08a2b043a035455380a10dfa0ebc53082e70bf605c406480f11d9626a47e18887165a30d4364857716b2144454140d583620eec1e08a2b0bf6035420b87e302de2a1c22487170e3a31cc6ca416f877617ec1e08a2b01aa05ba0d8c3bb078228ac2fd87dd01aa066e68b8a830ade058663c8d2b0a5a2a1a06ac0f113523f0c742407385ce0e1c5a889ee80db143c2fd803100da29ec0d8819b00b6128c6e885fd146203542a78c8b089e01cc2898eab02c215944bc8d35149a34ac68641b19022079c4d685ff0a661dec3da87b701f603a450f8a9483372aec0cd8a31059a032c4fa419b91ba2fb206ac0f11d7626ba036c50f00da28342cc80d5150e3dfc36490390f3103565538a0d0bf6216c0cd406d8a1e17ec0fd80d5145601b4651808516e2180a036c50f00da38245bb8a870e4e1b243778c2f150e291c25580f107f22e7a06ac1fb00da143c2fd80d506fa06c420b8b770e4e17ec20b8b770dde112c3c185fb1a2e12742558a5915da15bc75d8d2b1376167463b8786895717ec68b86c90f321e5c1ad856f13f9127651e8d271471112e20b85470a86112c2b2859d093a2e8c3c28d2b0ccd128636484d0893b12744d244178ef61ed43db8add0a8d06c61be80f10942105c0d88d66882f03a407d80f116ee1c9c37784b507f206c44d143f985fe2dc43cd8589162e) (ReplayFast.packedGroup 6 0x276a494c6bd1c7a270a47bc7ed162504e609c89c707af20fc63341398272016c6fd83d711ee289472b89d70d7a2f742f043d79f16204209cc9df0d6e04e45ee88108273270c09c83d7139104e64ef86b7149e267455782d5042a1c2c65f813912162794592892915de1cac5014aaf847a0f045f283e705ba106a527c9df0d6e3882486c2cb03b512fe3838c19121a12fa44dce53140d222e45782fd111520de6f886e51e160c8a2ebc2150e220e6c2eb4637844e20da15bc2fb01d6293a0d0c5cf0f46183c0d48c250c6e026c15b839b0341000e06d80d301b203341b080031135143628680cd0a552aa62198431096610b425a84a915523a644a78aaf0ec224747b68dde955f08b448e8fc7086210b45548e991eda253a3b0c7610d252ab6116871f0d292aa6217843101ee253c55489330b2e330c49c890306aa30aa554c42d0866349c48e822d0d261acc5bc41fb887a07ea551c9d1064e151a54ec0ff01d62f1a115c0ff04563b9a54dc22b044a0ad2193ca5715360c9a0d2c0f70349170e2e18542953708ac15a42af8f6a0aba1fbc3f70d1d11461128c06849329a47d7401984920062142c4510031022e142808a925f24bc00c48db91b600621dcc3b900312a56771801895270a147a7406d850a01b250cc28514311216142848495133ef400c43a7874e00624fbc9f7003107c60f88018950b363400c498f931e006219fc285067d26e64dc8018807f00fc00c4a7f9bc20062024c0490031095e12b801883ab075400c44db850a136a2a9c2850aa529f66c7801884370a1410d42af855e0062002c005003129de142901084f70a1413d4a69850a2cd2533d03700312996534801884eb09d400c4a57980a0062528cfc10031083610680188f830a143e0411982320062527ccdd00310fde1fb8018947f32b400c4a3b9d7e0062519cb8f0031155e2ab8018936726cc00c487f90fe0062457c8af003101a6034801894472ff400c497d92fa0062035c06b003109be1378018851f0a3c00c42dd85ba0062394c2850e510a4e149801885330a6400c471b8e36006238cc71900311c9e142872680df01bc00c427384e600621e1c3c3003108d6142823484670a1411942e1850a0b8213ec28504f909fe142827e943f2d0400c407180e20062390c72100311c8e3918018878f0a141e343c9850a0f2238fc71f00310a7e14f8018844b089400c422b84560062117c22f00310b7e16f8018876f0edc00c43ad875a00621dec3bd00310ec61d88018942f0f7c7a68c11073e068a39dc5790e75282e59389090a561da46e0466b8dc61cfa2bcc80f0d4e18842c984631cee232a24bc5950c991236165857884eb19ac13a424980b62f02110c5910a223ad45af85810859084610882211af505060a088bb177905062bd8a530ade29542888585149a16244d288bb0aca118c34886ad169e048450b893909c2125c0a08c8704922ccc293848d0d56282c2a44a1798be285a24bc585149a22ec24b8661142d125e2b2856f14aa15ec5298585149a118c45d84970892285e5f68a58917715bc2c2857b0aca0d6c5b889ef1aca07064fd89fd13ea1444091847d1d5a07047b98c308d4310b42a242419176219c22f82410d411eae3d58e3093ff03dc288854503da22cc5bf811d0452301a4d8c3f9134526863818bc31dde2324229842c88a30ec46f08451178624f24cac37111e2264e30d809a930307b42cd89811166271a4c0c59b0bde03c4329854902961224055802700b921ae0a880b902a5022e04583ef067e21aa497c92f146e0ec4381492f8b3e112442d8695206e232477148db80ba009c73e8d8c90271dfc754881291af003451b4837906e0062464c0f71a1614d42a248b98bd63862430c2f91ebd213e16d87f5934a04f44cf47dd8196267a396c66705b50ee61dc82af2001104e7dd8d2a85b71d2c16d8fbb0a5e1e5a122c2451f910b6e16d89bb135214bc39687f508251cb629783b508250b6e4cf89a905b60ed447f89a285b70b6c427801910c2267c4d4874b17da3dac5b88565162e312c4d1872d088e1aec4e042db909e00644cf821510c226a43a58dcb0bca1ed445c87dd0dda2bbc16a89c102720b6a45cc3b50fc31f844d147dd8bca1d2c5cb89c10d760b6e16d87dc91630ad41808784909f14bc4d484130772213a430c9af19ea1d2a427c8c11b1e06923facfe111811f7e51f80188fbb2c5c63c474b909e383c430874b179627043ef87e50fce33544dd87dd136a1bb44d4899f17ce26943648355160a26bc4658bfb136d1d2e430884f13520ed43ef87f506b237e4016874b04ae07740f7887f110b224420d474b933e26ec3648019166a08d438582d50d7613844b2824b0cce406c7a683cb134e1ebc6e9872b0e951fd64d287f506aa267a3fac861109e26a41da87df0fe9218640889a890bf362c3cc484f91a2268a40fcb711a891fe664789ae89ff13fc32947f597da26ea3f0c6c91c191d76275875c8fbf23dc51287dd8bc217c468347d98dfa1c3434a822d845a00623eac2310cc232923b9c59916191cb63da8d671b9632a2372c8d70031003e00780188d3f2bb451c8a55181627f2341d02f064506561cd81948d0317b43f44649935231ec4d345ff8b26188403c41d386e2217c0e945fd8b2a07b428888b08ae3097c34886ed0a4e265425c43078f6a)) (q (ReplayFast.packedGroup 6 0x310c04d89eb06c20bd45988899113a1e1c1e58705012609dc1b880030d960f4a04dc57b0f2e07344a28c3d127e2e0c22e881b0c161484264859713e9007e4fe857b0bb607344a28c3d0a1a2524480894b10fa24fc5318b39133e1ea44b189f10fda41544f582ed0f361e5c08b82b1079a0f3c00f836f02b608ec5a98635013605dc0b981750d721da46fa87050fae0a243a786ea84771fb430d88f304760dc200fc5db039a251461e850d129620b44a487a912c627c4133836504d20ccc174850b1c9216a45b2801f0cde102a174c61b11e223bc40e82e90dbd0cce48085db12c627c42e3809b18fa1f5c174c0d90bb10ac6176836906d60cec133826502b6055c1218869118a264c03e411785da0ccc71f811706d20dac426884b04ca056c4ca41458af6176c0e68945187a143449f8c8314c61ea44f7851f12c627c42a58509182a2de4688889b0a521acc06c8435031e11ac15889eb05da2d9432a866f14021a4c0a2845b03220ccc1b4826704d2102a158c30906560bd46188361021222642a888bd084d04564cf89ef076a28141cf89ed0766019c2ed83b1070e0c244b189f1175a0ba40f88863127e25145318c83187a153c4f582f50c0e293c3c389fd010215a42848bbf17be0ac43cb850d0a520d8400189f5112e09dc237884907aa04540c84607940a07c42a789eb0a4234ac4fa85650ad2244c4fe454f85da176c431893f14c61ea41e8836b02b2056c5c1881b0c1609dc0d3845d065625144858c3d12c627c4398852113ea167c26487970ad227f430c873b11e223bc500881d043e1c52264c52113ea1cc4386872b0bb6258c4f886b30d921d3c4bd8a010a9e27f40fb82090ad2142445442e9876a0ecc1d8880f140a019c2ed851f01161e9449f8945190630f417489fd0f1218842ca80170c9a13243038521065a27d2174c80f0ad2142463c85210f2e14a46958a0113ea1acc21a86a703ee167c15882e911061aac21082bb097123f62e787d08da7082465e8fc68c77174436988fd0c761e5c2398530875f1e2c0488247075d23ae0c489fc90eb21ac51044a5894a21d206ec8eb01b9241660e806691f323e40a648c98412097241fc1ad013920ee2e085d50a9203c60788066876f0edc03347638db638f2387c395165507c60f88a068bdf17bc033426f848e09bc48246d985aa1c3436c42a189e613420f8c1f11075084e16a82130e1d07c64948a8d054207c41da8bc31f6d0a8650389c106be1b5c1508a8d19f22042150c9c1151a281c36b835f03e2016c1da8c6f144a2f6c5ce41f1940e2c043688a8d054207c470189c085432c041508ac10ec610e45468929140e20fc5eb8810907f281c580821512521d8c59282a1158215fc21c8a8d076a1b443f387e50b821bf433f890f168e14c406488c1160a297a3b1c92916022ba43b189c11192257a3b1c2a11582258450342a1940e1d8c5808a8d140e0ed41508fa113810a86150898115d10a86580895f0a3e20fc580892b151a281c3688763076a2f74150483f9602281c4ce8763107e214a4cec95f160126062ce8fb892bf281c0658a5e92572a340f889c11f42281a0f8c3b103e124a63b18a0683cf079c03346d98db2351a464c2f519e22a3241fc35f06b62a344e08a4301de2302187c60d042e0c3a318c39317e1168e1c98b1c80cf019c633427b840a09ea20ac81101410e9e17c8ad484fb11242ce80f717e6232209cc34d0a8a145429a4067939a04e44ec883f138e019c4e1835f06aa26744e480f705ea35644ed856f1ed6277c495811b16f21b1436d878712ba274c02c8d7c80cf270c4e6806713ca203c1d3883f138e04e44ec835f06aa26744e480f703da0fac70f874908420aec05482e080cf273441f89c702722764033881113c609f44ef85a3082a270c1af8355133a27242cd80f70c6222ca13ec3a7135a251448589c3074e273441f89c7139e257c1af83551cca224c4ce89c904fa272a033c3a7107e271c09c89d91252277c4e1835f06aa26744e480f700ce37e2494c9c3139a20fc4e3813913b20d7c1aa899d1392260407b8631823624aa2d1c92913850e9e4e6883f138e04e44ec89c5074d019e41f89c70b4618c44f189ad128a242c4a5887d127e273c4af8066852b020c14a49ad8e2204e44ec883f138e2fd42628387139630a44e180f7135918c609c89d9139a20fc4e383b50c621f9c3be89c319e226b61af899c90bb0ed44d6448f8462123a1ebc5111a9109f61cf82f70cce0f7c7a68c110f0e2f0c126824b023e32140f4885d04fa22ba09cc9c30dae2f7409c42398dae2fe209ccc670472319c1eb89c702720bd44e1835f133a2ac44ed88191936038c0798ff2956315a470089c2949f0bd43338123103225bc07180f3178d280e0f688ae847308e44e442a190220d640e78a690541275e0fb805b06b237e441880bf0a6924a61ad835f138e280c4ce413982722732453c4fb0ca50e7604082b082fb0e7445386be82731af409c89e313ae0f5c4e38a4f1562277c50185a312522f743cb8cd10aca15a44e989db122605f44e44ab193ae24a435d89c29253293c1eb89c7138a280c4ef86b717ba1e5c2b285690afe276c4e9891312522722527c07b133924ae05a834d045224aa501ceef17863ed449549d793ca1af41eb89c7125227244e18bbd06be26743cb90550ad2) (ReplayFast.packedGroup 6 0x17a61ad8ca084df089c137404986060122208c1f70fa9006e208801a8bcf167c48945d38b3e174a2ecc6fd131d171e3318c008b530ad45d844cf8bc2133a2d2c05b0fbd162e3488b4e8b0f0ec453f45798f2219d22b5c357148d15462ba8a98848717b4121454f8b3626f2294c7751d7104de07281368a1b0ad46d4450b8c3e07c2282c5b708f113c62fb8a8883470bd480d81a30689133e40887b718dd072e06981cb02fd1336267872887a726d475d8a36875b0eb4033417b8c4207c204dc5851b4900e64058750803b1e8c2c185cf0f9a2524480893f1706184c4a28c3d129620b45318c2b06be392c78880d303961db431d817b02fe0f4c01c801d01350c9e2a18e9b064d1326289859b0bbe150a0f5c59f03d506760ce806683d701640f581528957048c4b744a78e1a0e5c63144a58cca08a45f4449794fa125a24fc3b114f9125e5c38aa885530aa4033420184021bea243c0f70b362dfa241c11d036111be08d8409068911b628d866700ee031c08d8127136d117e3498325086a03247b1444381fe08d206ec59d01b9109e2f480668817114454d854487ab144c3db8830838f071c03343cf85fa3fea1e6c5e700cd0a26050871d0e2e0a221e2c667004e2f940f4824d0f0e1e043c1846918be1b8a013c0f5191a054c3c380271a110dd66bc8a3086e317ac63a436d849a12e2196c58b1c2a27d2131cd4513f9090607580ff12650006184800106da0902000c371061215dc2c5858902620004120c26303e1000635e87c70fda1e8c398832d070e0ec438684d71fa21f2c12082d705a224fc000865d16762e0c34d8ddb1b4e117c0d68374865b15946fc8b8701fe15d425a84b3085e0ad461d8e350f220cb43208558875f295452689390a2216e21b6c13113620db41b8cbbd06be0dbe1ab89ea86db07cc35e85770b16162470a82418552019c19587310f460754386839b1fa2399c3e582d705a224fc59d8b830482376c6d388cf11e206b427c849f0c310cb607580ff085e144475382f5142e2a72131c1311362160c2c48565101e235c1b785110f12098c043836d0b720cb43dd8add12ae15142f580eb0c5210ba1b7cbbd0aee0d7c4fe436d901e232a1b5c44d07890d961cf841c86c30da41b5826b02b61292145c61d092d099e62a879c82f3160c46340d98a1210e42bf867f1222243c43e8b4717723f6c29480d9019a05e4145826704d21f6a096c343068a0934096433b954e0282199ca53149a25c44f542e996061e1a158c9eb144e294c31c8a5484cb0da4776826506d90a262f6859b1c6909de2bb8cec8487133411dcbfb0bc217c45b440cf9636033a0e6cd551205071e0b884a682ef28dc0bacd5513f505ce6968d3e828b077c4f740fd967e19b45258c19070e168c1cd839913da27a417b81d519de27ac151899e812f03f4033407d80b62362001c00313f627bc0a2807d13ea1b543cb808b93ea16140ba407d93de0ed450283b1073e27b41568945121624fc5c18145000627ec1c3807d05ea05dc2dc81c71a5605cc04b899f13fa16243c8808b143a240a045c9fd065611ac4b181f3039a07c4407808b0bfe0eba0e6c6bd055a24fc5c18b3b0e1a215c6f287311fa20f5412082d70905071e33380dd038e27f423c875f0c16240c4ee824b03e23d9480d41c7933e152c2bb896518f2240c4bb8a0082ef0bd43ba877b0a2227f404b80dd133e25942bb8bd918f2121c50040dd85ea0a543c340979a5615dc4cf80f704fa0d347988a0080fb27bc1da8a0507620e7c4f682ad128a242c49f81450f52000c4fd89eb05da025c50086c9125a267c03e8657105e05ca03ec00313f627bc4f5809714021b24496899f01ee31e403e847b0ade0f5c4fe407d800627ec4f783b113d6025c06e8387076a2814500839f13da1b24496899f049203dc0a2810900fa07c40bb85b90a8a240c22182f90c521b820bbc511141e27f45bc808a80fb0bb4156893f1706298c59c870d12c627c46f283d1034e3bfc36382770f56090c0ad886510d21b7c03e85dd09e20b5c6704097800627ec13e899f06ae216404b417593ea15cc2c589fd133e27fc2fe417381ee09f42a28a01086a1c4435b8cc6828b000c4fd8565028a16644214145800627ec06e89ef076a28141cf89ed028a267c2ea81cb0c62252448081730b1e161c4fa417393fa2de428289ef076a28141c3800313f603740a2899f10b227ac4fe856b03e22de435985a517361af43c582f5181e07dc29686dd10620c7c7cb87bd1532004a0a2c5650b3a210a09bc11b0361045e288858f11cd0456224885b0c6d037603383b313dd0146043896e80070e1c4f783b507620ecc1cf8a0500ce27b4001813100a2152c25540518b0627f406e811500a234ac2bc4051822a11ac06e87ed01a6160c3d485db039607344508af7172a252c428882d117e071c0bf89eb0c36018403182f5186223c4084883500a204da08ac52113e9037606985830f52176c0f88863117e1e5c78888a1127e141c3b6895114c6069c1e9818f03e2218c4a5882d0f2e1acc4fe846b01ba164c69588c303ee22da06ec1cb02fe05ec03080630072026e2368846800727bc1da8a05073e27b41d9806707620e1c08a857b1a56000a00fc2f520aa1e4406e4003839a24fc5c18a630af6267c2ed89ef0612258c4f8814513fa007c0f88c2b1bd6))) (q (q (ReplayFast.packedGroup 6 0x28043b88d5514790a2e2f081ed051523be3e286aa8f73142c3dd477194021dc409e8a5884371ee4547821b1d411dc64778aff0ee22a1c40883b511820bd41ac802d09d208d40fc88f1137633c464d81cf15c62bb423286e30ad234ac4ac48f1950e23bc57f83b50ee22044274801b05ea04c44b08abb1a3a12443e9c5f503ce1f4a274c25709d223ca213c1e1033a05240338427194d23be4778771950e1dc44dd8cf51576244c2b78aed003e23c2489c9130f2d23be54387711376247407b8ae30a4223bc55d8a591226179c6b18796923b23c4543892b07620e7c53887a90e1a0e1c3b889bb03da244c40c8a010f2e2bb416a85650ae615a4632814d02a62aec571811b03d6015c06e891d11220d343988621203d24ae4778df914b123e60548ebc901307b42cf88f914250a562ce8294900b025c40485ef1546166440240718bf201c40ce4929812e37e2489c6d7140124463e388f6908b211435341a387d618840d1488584ae075c0f2887f110923ce20d841d05ba246a478ca5911df04f450047719c2a280200dc3df1e0e285c20e8771003523665498600919703dc1a6854f0b36301c294901e918f07ac04848c58c420fd41a248bd8f820d0a1a5c34b1afa093464348b98c66054c11a8c8707f6407a401c595100522de2898d9a8a1b28dc224881310b624bc1138a95150a143449a48b18c6a1aaa29bc3eb0c421aa2229c53708a62e8c64a48a98cc6089c54288b1146522862b78cda913b03bc194489b85f20bec216842f05ea1e0c3bb8565184230ea44cca5d0722291244bc17b0d55220e2ef88b890d31df46f887e690cb0c14181893490af18e433a86350402149a0c0c8ff1481014e42681e907d6199c17a901b068a092c08d893d01e602d40298aff0302054a428ca0510a2290406e8abf11ca2812428c35b01362afc23e8c1515e121363c382f51097210c5204849940a372457348478d52108433682e0908728141ad883f902a1e62418c1e9025914661f5869b084111b603780ed0339031e071851908da05ac063482f902a1e5a40ec5090b3e07ac2e986530192182c2e08ea31cb9206e6678a5c902b1b5c502480f900a08fa1e1c0f107863aac53244478b1e111c406c9250dd511fe293847f0971202e04b85ef1a2d202604b83bd0bde0c9a402c02b0339200e0bd801690031e742b48af088b335cc22c47ff904e242c76847fd8c420fec354412b8026143c0bd86290ab2158c2ca86a7037a36541f5812a8ff705ec31486b882c305ec314816084e7188413947f385ea34e23f7cc550afe26ba3f6c6390d511f7e5028aff160a2afa3edc5df0b3603dc0058015002610c435047d7827a377a3eaca05027a29723e5c1e70766108a3e2c3ef07da02423dfc15302921654097456b8ad626a21a8ca5d06a229023dec1f710611eee31083eb0d551ece6ef835f1a0d1e2e3c48ee513491e261aa8357133d1dd66b289e906aa289a0dfc58f037d12665d1878689230c845e28a69005a040a22cc49108b212623b6c57b0ade2b7a334c66918591bae1eb86eb08f11d4621381968e9f0d0c7968ef107fd1d1666c8a86833301ac0cc473d9352159419685830aee19845408a8308c6008a39dc59b01e217bc2a1471581e22af2246c5df17990eb6285848c87070f345e6427387ea1aa211fc0f10bde15220b1c731127e251c59d8b8311d208fc6ed883f1b4d01261d682730092058c1c145d78b82175c2f741f18c3e0fd40f841bb837607c2382ca65056906fe28883d708f22a7c0df8eab0c59157e2af86eb837e18b2106c15f04190dfe1bf87848637142418d437f818a0dfa319c05701da054a302c25f0cea1ae4293817b08c9123635c848d0d5505c60b88632878f05c41e3460182e218021e4c1710c09064e0b883c8820705c4081410782e2041a0b4c17102d105ae0b8816a82cf05c40b3416d82e205b2033c19300cd06660cc8066832f065c03343bd877a019a1e1c3c300cd17d62fa80668be717cc03345e38bc6019a0ebc1d700cd01ae035806680df01bc0334185830a019a076c0ed00cd03ee07d806681f303e403341e583ca019a0f0c1e100cd17ee2fd806687470e8c03343bb8776019a1d9c3b300cd0386070806681d303a403340e781ce019a077c0ef00cd01c603880668bf317e4033416382c6019a0aec15d00cd057e0af80668ca31fb432843ff8fda0ffa201c7ed08051b863f687c48dbf1fb440a462d8fda18b2365c7ed0e8918be3f6862e83e320240f846b98ffe07c2355c80303e11aa640081f08d4f20140f846258c4a07c234dc80f03e119d635481f08cdf1cf40f843ef87de07c21f6c3ed03e10fee1fd81f087fb0ff40f846278c4e07c2336c6ab03e10f961f281f087d70fac0f846658ff607c232ec7fd03e10fd61fa81f08c7720340f846398d4e07c231bc7bd03e118d63dd81f08c531e240f846218f1607c230fc7bf03e118763d981f084cb0e3c132461b85fe325a10dc3a5043500e601c865288db0c0423640cf872e033a108c21d042104de1cd8cc0800f001c09b44d78d82135a251c2d5094515c638b857080db147c03646198dae1fba056c0ad1441072e2e881ca8513016c144412d8cce04b2309c3b513ad084e1ca821287ef089c1fb44a18e1612822adc6610ab5181e3d187f283670e5c0d945ff822e24c22f8c7c31679) (ReplayFast.packedGroup 6 0x13c03289eb0896000c0d1406585461dc2030c92d13d5013e3b88fa1006d01162b28079065900de00487710426094401b880514ba1a6c1f581ed08421884502870b067e0d3c52082f520362cc41a282bb15e2042404880af0152013c00b860b0089013e2b2882e808b1b4432981530b82032407b8ae70ad2397450588de806f094410980090ee200dc4cf89a507d6188410a86d10e221a6c6aa82d51346068c50b901b07660e1c4d38237032a3dac3d482ad0c3221b4632887b128e0974395806300c211dc353808d02f60a6a01bc77104a21c4410980090d3607b401b89eb07d61074210838700060b3c0b489e90c9e255c4fd89ed00661ea43648c7919c615941df403780120944109877100ca09941cd82150da21c4434d8d5505aa0654436892714b61d64275872b0d4e05ec022862102d214dc13982f520361e8438d8345046e306425f887b1e32235c084825d128a1dac3b4842b0cb2196c0318caf1cd600dc02782831cfe03340ac80b6808b0e6c0f6869b144e2954022836517f2194c74a800d02023c64419426580ca1dc41288215001207b4109869b1aaa09943278957083a235c1c383b314521ea47358a310bce1a9463c4265891a289a032c77104a20854388821300121a6c1e583e507d622645228e9512da2924132848d05aa12fc7b0876b0cb2196c031806509fa1b1a022c5650b36167c46b80451499094610980090d360b14134880514ba07b431083eb08420b7c43f82dd109a047c3a9825105fe0d12162c69b13d6267c31083eb03da1a72134c21300121a6c3b88269134a1c043f0426980121dc4404826904ca20240f686d10d361c1c162835b0eea13a44dc8519070e28a4167887f0f52189442242c5901207b434d8217144e146416f887f177a0b063c386250efa1eea10bc217073215b2134c00910121dc434d83b711e609961f582c68427084c2c682c1100a00240f68771140a1b441aa832b0d3611d441982650b3621d47708a410e3609243df876484cb002434d8213058228141aa87710b1a11d44198805094207b457387df13c2167c2f48af1124a36140bd82c484270b0400483e514ea0bb43e280930b1a20142508bd107961dc450286d106aa2aac4cb832b04262904132888315cd09963b882c1140a20141aa80090d361f7c4f085d302f62bc2109c70b042a1ffc3a388a310f20da4109826904c912863b88009140a1a6c195848d094207b41aa84751066071c2f487df157e2b9c620859b10e917a60f6869b0b3e302432684fb0a163862250ca4107ca1f1453a85e9110e302c59685650fba2b9c11f843509410b062c6832b00121a6c3b8813d133e07b41608003083a108c1f787c5015e02a463c8565002e054443588a685830cac3ba82c113d1229e0bd812e910709243df487590ea220c326487582f6142c5788573157e38642f588a6906718e431a86750d511f762b2869b19d615a455f8af102f601e22c6c0090ee216343ee880987621a6c0f6892e8fb723fc51447cb8a0230222c6c77106560b1e3ba8bec8557163416341698d3607b41f58421083a18840c9833f0c3e0bf460882ab0f72046c0b447bf83da166c4598081052a17f409747658c721f14423471b81ee166c31a807518b9175e38882151212175c33f84350a9d1c061d881a2838718940e1469d8a3221fc312811f1b561eea1b2c3e506c9193e2f781e70b3603c411f86530e92131c244869c891b0ecc0f380ef06521f2c404841d14d23b5c47c87be88af02a443a443983ce0edc34d892e87fb21fc312864c87eb142c3274385877a2272094c3fd02510c962c1813798f21dc2022c5db073604dc3b28044858308741cb856c801300244f740998e36377a03ac5eb0fb5002638087710da240ec4ca8f9d20520bd43108099150600245d98bf91502166c07b8cef0f2e123419280a70ae6047c08d8a7b02d2102c0f583c70122187c1fa838505820d0a004c9951f3a1884380903b05ea40a403a859b01ee33bc2468325014e047c08d816908160aac1e3861d0bda208c2a788cb00122ffc1fd88c708ad0aae310861f04e60fd445e838480eb40ec4ca8f9d205201d404cc2f502f616544c7407593022a02022c71108720114730404f9066247c027807501320aaa4cac8530ee1264e1c98a60931f326c7bc8b3105223c2c1fe824b0fee021a486c0cb0ee122e65d9861d02f61fec326890d0d551c0638089ee8ffb0244337c66f0ff91c064bb8f7b205203bc7ce88191506188448287710da21c044c78a810b361e5c0a6834d0ae6047c45c8a7a931f25dc7bd902901de3e7440c898195061dc44bdc5691ed51c064bb835b0e0240a2402c74b137d05f659f817d0fa11e9e61a87708c0b18e431a860484e7187c1394745948e0e1c6fc4701920a28ac1de8805150203bc3b886d10e8a29ec2cf82f10c42029c53f83290236089449b417d967e242476787c90e0210ec3d387a902f925de5f68770838b0fd40e249718cda076a4b2c11f10fd257e196879a92af079c34d83e507461072498c7c50d5124be211841d07de21fa060c5ef0b3603c411f880f02a605340cb84890182332c325480f8bde166c078880e883f1aac20f862510fd24ae2fd85111a2e1bac07d87b71a1a12ca377c6ef0dda1c92024c30300912476196879c9227164c2d0c17b0b4123c61f286a88ee3)) (q (ReplayFast.packedGroup 6 0xb145184387856200840048771069e1b4471e8a2718f22de41f18565136228e451881e100810d3e15889e8866f0a043cd42f18c3e23c2158c03b0ee2056c00441f186ba036414041d787d60ac2099c62b0f8207c2087c7c503ae0ac2039c0090ee2043c099834f066e01cc178838680e70c241c38e651792242c2c4857b128a0ab403943878fe226fa1b4ca09137d079620d81e508450d3e099810f004200243b8863b076a068c19b87f10196269219bc7710012043c35b82959e8e267a0f2c1e50f8904ce3b8810f001209cc50489a2821f1dc4004810f052a04cc19ac5851ed504ce0438bc9026615ec2b78355156a2adc76e8a4c852b043c00482950ee10b1e1d9889c852b27d42c28bc8821f0084004877108d60b1c385810f1f9a3dac099890b0aca15ec2b78355128a0a5419a905315e2007c52e433586120ecc187c0ef1bf20d4a14ac63b076a068c0068bc319e20be41d7410f80121dc435a870b058e195c0878a05052a0e6c3cb85650af615bc4fd89fd01ee3c8214ac10f140a0b1c00180090ee21ad43858657113a29a43698bc9121615ec4a284c50b4d043e163800300121dc4010863b0c3a31bc08882950bf6043c4fd429582260a545d3893085e31c441cd85d51e3e3992163c02100121dc413989e91ed604cc2b2857b0ade1dd451b8a3907d60cc409185111d5a3dca162c04114710ac631d83bb08390a8e2fd87e685073e0c51c4277872e23f2139cbc9117604ca134c57b026d099e5e188f484cb31cc4e887130a8d0836182820c84bb18e428b862708c6158a128cd270ee1084e71f8611188d067e2c4813682b72fb4094c8bb0f2d026639180988227395c3f288d90fcd036631082da81af03bc6fc40a9950615bc7b5408985ea20da032c57b16f9013e2bd8ce8804327bc3b8802102620024368902919f1011651c847d1461008601080090ee227bc4d486d1008a3e2417a80f71ab22de4541404593de1dc436882f08083048c77a8f73066204a41fd82b8806f024464380b080432a0400487711eda27ba004c0370c3a002434d804f076a00840ee80450c421eec29b8625007601043a581131e8a0b24044891b012201943ce404180121a6c01b861d008a1eec312853703da146415f8091015e035c022800903da146434d80370c3a1eec3128537057e024405480af0076182c01081dd0ee2013c1d283b50776033411e8387008227a451689691e7a28e446b82150a12067c3e58a3112d6036459685c90f62056c2d5419f8c3a077451c85690c7a05440848cd9103a28c2020c0090d3600dc30e802103ba1dc4020835b13f605e665789fc80831dc401b8009009e0e941da80cd05ce011428c869b0c3a1eec3128537057e0244057803b004207743ce85650ca6090c020883282270d0c792834081af166c2f68652808b002434d80370c3a00843b8804f074a0ed4066823d0eea035c20a85ed15260114089891b208204be33687ec808b00dc30e8009008a013c1da869b004207743b889e9143628e2089c61d0425035e0228009006e013c1da87750d36187401081dd02250116004869b006e187401081dd009e08f43a581ed08420cfc022859b082a17b426184570ca604bc04884cb0a06054415f84891a321aa2022c0090d36008401b874b03da1084167804f076a1dd401d87710c3a077411e825105621d9402289e91e7a34c2022c3a5076a0334176804080431dc401b8009009e0ed434d83cb07d60fbc3e283ed080e101401d87750042011401d81790bda019434f8c5704ee289a010c3b50eea0e1c34d874b004218a40bd85950ba6005c45c80ab0bda05440a98333021203243238039827a27a2010c74b0d3600842cd85ed0986194c09780ab02a100861da8775007227ec01089fc80730e941da83bb0e961dd434d80390f96035c0cf81f399be28c20cfc79d19d62d7201cc2b10e961dd406685e1007227840cf404f806e1874004869b0ee2335402783eb07de1f1412e81ef164231bc00684231cae1bf416f872702221fec01d826503e61d2c0fdc7891dc907ce3fd80a90b822f0c22b812f0aca18f40a486b9019203cc3bb8639096a0c8432b81f3041219ec483890f19062cec5a38ef9085214ac0fd853084cb0994672874a84cb2d5c22b404f8c3a1a6c20e804f0d4e190c3f3425d80120fac3ba80090d3600dc3e281ef084602bc1f5861d19aa00ec128817902f6005c2c9826682f305e41588c570d3d0946057800903de00dc34d874b100600dc3a5803b00121dc40f7869b0562115c2b2859f1dc21a7c06b89e113d1084e8208c350c7220cc2b28a350996194a089c03b02f21e72044c0370bda002434d80370c3a0fac0ee8089106600ec121408980121a6c01b861d0f7618fc31e83eb03ba0de4044814708b2099a088c7e51cae1bb439340d791ae2b7c55a857309bd00ee364877080730bb4098809313f6235c56f8983152e0c3c1c588811112302c59c882b0aca15cc19b833519562ad4088811303a6321c280803b016200e406b9012833f0334098809313fa261c51c830f0716036c440888909be334c3238b391056159455b8cab190e1404058803900be17040bf819f03a507763148896808b05ec02240cd8c1a28a205bcb370ff102365b98a3080cb15942e6832c809f107420d81dd12810116022879c806f00dc004869b0ee2) (q (ReplayFast.packedGroup 6 0x27d20f8c9ef024e014419580090ee20af41b7412780a200243b881270d7609440f8890d052a2afc47b8a5d15e20ce4231800d0cce163c5b586eb0b6e111a14ac77100121aec14a83af0fe21cb21d7c90d04a21dc400486bb149a295419c81bf14a50a561da825117860a5417a8359118233c4016823503f2326c19c8ade852b24341288a4d14aa0ce42cb8a53075e0be467741f1824e09443b880090d7601445458a7b15060ce454086eb0f6e111a093c12700a200ec3b889ef13ea0a544f5801f1a4e27f2093ca050076049c09ac7890f31049e02889ef076a00240c48bc304d207c2028c0090ee2049c2358135148228ac139881113d2258466c89a3146e032c0f6859b0bda0144513438f874a3cea1c3c03b19a104d63b888ff0ee209cc09a8855100904d613987710012336423589ef13f607b42cd8387140a245440885ed0afa193432981350c5d0e1e17689ea826b3ad4263813484e712ec3b8412780121dc40938273148228c45158811070e1aec4868a27071e2fb451b835f0b3217b44d1881716be1f2c49a82ff0f0d0e3e4868a270ee228c471289a30bce25ec51c438784e627a21b7cf6f10090d3e5fc8a3884e71dc447f812705da09cc4fa877113d627bc1a7903110090d3e00489fb0b3607b42f38a05102217b419d87cb0c9a2a4c448862f05670cfc2104273824e0bb44fa877100762c6440289eb13de05e62f38178824f00243b882730d760bbc5208a31121a289c19c8a3704a228e4159847d0a220f5c375858f024e1794755858109150ce67b6877085df23fc3b8427393ea0cd417789e900761dc4139826904a20ce44f58a0520621cb219cc9fb0b3a07040a08796866b0bb44f442ef9456056e3b8803b02b50bb601d8c2e859708741cb8e6a857b204415e821b0599087e1da8a0c841f00243d18771183224fc5c186571e323f5c6d382ef041e087c16b83388223002408882cb0f6a1b2a15ec811076a07b41668423067e0af420142c790220ed417a81cf09210b1639286ef16660b2436542b38b1e1d7c49542b18bba10dc81287ce8547092c80d428d81ee3a6406e851114a901361c7804c845727ec4cf80030ac227aa0f8ca0513f627f467880f70a22164417c8d3d08c107967ca8002809b0bb41e8849d009a11720d7cc071d310606231897280a315f448a864d0c5e3b74091805104410136373804c82273b7451c40538aca15bc0a681231471004e30d890280131dc400481130fe2004a010c6290c6e189c355401382260084029801307621dc401d8181170e3f1c194832101fe24b471541819ede27ea089c02100a6004c3b8800902263dac0c083b10aca16147dd89af04562e1c53e893a830331e42c386d1076215ec2b78e3d1c5633bc56f838714a5044e3b88c79133e002402980130aca00841d885870226125c0454113801215ec4fd40739c5633ba025c99f07620b1c80c89fa8027012c1fc80128097044c009c013004200243b8834f0da223fc4d188530eea0fac5bc8a39066215e43c182ff1bfe28dc2bd804b1a562294518406581ca03d449a401380121dc403287f100a601cc009877100ca1b440108009137e0a145ee8ae680cb01cc50280138012060401d8e1100a600ec0c0861d004218ec1d88e5718de1c040048065002618040d783550dca26942c38bc30965004e0c0861d004218ec02983b11cae31bc157870100123a9416c83b9002a002c009850f01ee2aa42198ba708c23e546d041af8c7618745908bd30bb1060602980210c761c04004803b03020dbc67c81818dca267c1d8858701472f0c48140738ee2028c0398181014601cc502410f8c72097c33a84b880e7014c01087710c76187411e82af09e23a946cd807303e22fb2051c0090ee2028c0878ae682270d74004803b19f1043e52081af1409028e03980091f76028c06c8f450f4d028e0048fbb05021e9a039c7710042014c5f6863b155e1dd2033c3b71109019631d83b703ca0b7c087887e80a70084004877100e60ac418483bf00a62fb41aa806707660d4c494806480cf0b54366870b042a0e6c2ea9053066a3384251894b128a13bc43e890b050e0a3437f867f0566018c5ee80a280cb0efc3b8800917da0d7c36682c517ba26d2029c009077e1dc436682b100e6008403280cb00ce29740298e11137d019e010863b054501960338009077e1dc436682b100e600840898ae70af61014029806506aa2972089c0210c76044a033c3bf056200843b883b307f6025c0658df914ba18ec03343fb80121dc41df86cd058a3eec1fd840599b626fa1fdc0091f761dc41df86cd00e618e466d884e858b0ac4012802085470ac403986390042002430e8b21076a286472b811118de068c39386a90d720fbc1f685ad04e20be4162411385620084004861d076a044a033c61d054500961d981e101de0c8c614832905f208d401280290292067403385b3194d0efe15880730c720084004800300760efc5ee89fb07f627ac1f5901b1bf236cc125844287f7267c2c487890f350efe00482b10ee200ec0018bdd13f6092407b8cef06521e0c17c8c07131631e21c3c3eb16610b161278570856301cc01080090ee20ac41c38977069e1b441af877513460fac1628a410736175426884f316f228c451c88a50f060cc2162c3eb0da218ec30e812f17ca31e41f185650ade) (ReplayFast.packedGroup 6 0x1eb40cb41958026006c04e87710da205943cc835502b204041d88587093e2f0c25a416582be1dc400d809d01aa04d438380090f46004c37186d10b3606545188a2902b2168c63c893f0ae62e0c51c8791024605940cbc61b00ca11ea0cac587093e16a20afc7710036027400986d114060e843cc83d90ee905663ba8798826b065414283b119de20442f6886881ab0bbc009409d813a004c00d80d51a8a0d7c07ec9a3076200fc53e81a481ab1dc400986d10f32032e1af83551349027640f801393de006c09a8013013327a40018587093e028a009c771026a1b2400481ed0b36006c04c8a050e0e258c4f8801312ee35942f388af13da0e341738d41127e252c4a38a6317062db447481a71bca027439587310e5e009c333806f09c2240c17f824b0f0e1d4c1a185271efa020c16f81eb079600dc06486c7188a01ac39c8159042101be072811b08f5012662e804900dd004e3b881350d9200240f6859b0036026450287a313ea032c37180fd0f3225446b28007201203544fe80870f22009c009413580361dc4364815f13d2075409a89ea82bf267c8188770813308f440885ed1d4a02643f5406f833a15240cb806f02be10b20caca41047a20442f68ea51c0e1faa06ece9b0cfa3ad2065c01b076e241440740638af238ec1e58e4280ab1cac303404d9aea00962af855880371dc40268f6b003601343b880090d76032c02a8fa117da0d5401289a9134a26ac4ad86671126269c324839f07be407c0d28df8804b1dc4004801b009a03747d08055019608543d1803b0bae249c52d80250736018c0d58c18804b013400d803b00121dc406e80550196175c4938a5b09d615943e385ef004a241436f865281bb015406587710012013435d84bb0b12037458b89af0dd6141422340dd8ade1dc4004804d0976243406580550aca006c35d821501ee02bc0129053128a242c81f8435051a15142888ab6815f291c8238a8280ab032c026801b007600243b88111032a3e844da829b0afe018c00487710076006c065811101ba079c1d98195035e0e442b2804d0d7626bc4d38463121a0bdc4d2875f14de0f7c125824d083224ec51780f900aa02bc1948c07092506be02682d50ee20854004801b0f4600ec385879918323d8472f8e6d1ce20d7c4a584c1012a10ac32c865b0e6a256c43e84f911260a1c466887304d9065600487710076006c0658111009a08543d18131032a0e6c0318c191cbe06ae4a2847112163dc20cac0cb004a0372031c7710012013435d82d5042a006c3d1803b0e160e6c0ca8e3d1ec2397c7368e7110da130404a80630cb61cd427c88cf106a219c12240df827a0d4a06ec0090ee200ec00d80cb0222013435d8a81121a38942b48a47135207c454140cb8aca006c026877100121aec6aa8a2b12d228b44d888931452037451b80cb144e199c69b8a6f18220bf451c824b049a046c3c3856f126a246c64640dd809a35544d88a2b0af615fc2b4890d146228e42f38a26809b00ec4f7804d01ba1e5c045c46b0aca15fc04589fa81bb01344f7800900361e8c01d87710e1627a410e81b318060e5c16580df0eea2dc43b5900918f227ec79189fd0b0a0324091847a809b00ec3cb804d133e037400189f5035627bc004801b0f4600ec3b885650b1200042bb89fd0a22202c23c86910b7203f4305889b125a2544699832113d60f2c80f8234835701343b889fb01e73dbc4cf40dd809a006c01d877113d22dc40d9404d81ba013407b89f50006092467783290f060be40d7404d93de037400d803b001204444fa89fb009a0e6c012404d8006258c4f889ef03da002400d87a30ee2306463c893f128a15a45318b83121627f42f389eb041e162c34884630356086c395804d065203cc5e78902809b27ac001896313e227bc00d800900761dc410486d3207e195421e843b009a27b429381f916c229e41f0841884371dc4004801b0f46306449f8b8300763c4c6588606835700944f741118f8e2f7447b800c81bb27bc004801b00761dc4385811101ba16744f4821d1b5a06cc601839701be1dd43b58c791e4622ec0648bad08f607ac013811b0f0e049e17f890281bb1dc401d801b13de044406e89e913f606cc0bc8774822328c446e81b281bb2f744fd405193521dc47b78a80803700243b88051003611ac09389610d761b8c66c80dd097620145f6811103da0d545738a5d0bfa03dc2cd8465069a3c74013895905690376028801b0ee200240938cd908d61b8c35d8961151626a454080cb01ee291c1a682f501ba3564411846512b1049e0d5801b0076037409341ab940a27bc06e81ed00a2002401d87710e160ed440882cd08460f2c10d82cf022237544f641278356201206ec27300371dc4093801b01ba3e8440240dd852a1dc4004801b0d76049c0288111157e243452e801f15e225ec06e8ae6822300241da8811059a0af46d98df9039e0444016866b04690a563b88cbb0ee2002400d86bb024e2434523866700a20bd45458a7b0b3e092414a8a810bda2a9c34180f7179a153c40b897f0cee01b41a68add03f20cec376847e852b002402881270ee2006c35d890d148e09460f8821f92f62a0a0f8c2f51032326c1258f0a8037049c02889ef03e227d4502800313d6087c40882c70036073c3e941f1940a27bc0938051076a20440f8800d141a))))) (q (q (q (ReplayFast.packedGroup 6 0xde455089fa826b002447b801281f703543b8804b0cce03cc16d805f005628dc47f89fa81e7012c00d8013001223dc033402b8bf6006c1db81e101e2067423680f3005631cc2a3877b0e0903ce07885fb0b3a105c1e185c2809703cc4f5801b01aa012c19a40e981f603a449d412d8bf20f3468340f38ee21b444868aa100a903561348012819b006c11e8771019a161c3728bc3176902c60f4886e80bf03bc460405586a6291a01bc79105ea22445178247203500d651c8d370fb5004e009801b006a00dc54083b700aa017c1af835b136a28dc2c38385044a266202fc77110a6015600989fb006f00d400d803700aa02c402f8f7b1f3a0ef406b40b180aa1dc401b86d1135240a46724055806e00d400d83b703ce017c1af835b06aa0d4c05889a300aa0f7c20c887f02ba0dec1478a3a816300dc02f835b006a0d541a987710162148406a8f6a818315a406040b1806e017c1ad801b006a0edc1aa830e80ab004c01b805f06b6006c01a83b706aa0d4c274877106be02c438380090f46079c36882971356268c2e085f30bc6190432282f50f9205f43cb87b3127e25443f7829b0f221eb447689b304be118c19e83cb00aa149a058c3b709d2204440280d71481017e6a28037806e017c051d03912ed017e01b877112ee017c4f4838716e205e446e405f92ee1dd401bc9ef006a079c00d83bd0ee21b2405880ef113a3f1c66889f50b3e053408e8bf913f900d60098035014600dc028cd55146d00de3b880a30da2004c01a8a9713060144004801b001a0ec44088ae7202a1e8c079835f06aa26d452981ed14060bd453583930b4624fc4a5894514c62cec5c1882d1216379410581350f0e024c041808105be10641e58d3302ae04b40af8ab5097a07ac2808adf019200dc30b805f03a605fa0afc2b109da0964671412d82ae002400d82df08320f2c3d58d33012637941c987a30ee204b41b0861505e608646814157872617742e5812c826b00243b887310eaa095477e412d8012379400d809305be10641e587ab1e0a1afc0ab887704d60d9a079c77110a6028e00989fb006b028c2ed80090f461f1c3b880f30da2014400d8135076200d400987070f321f243cb80cb127e15943f7829b05ea13a43d6812d07ce0f7c206815f124a361425684d309aa287a096c9b303de04b20afc3df081e0a5a09ac03501e604d41af835b134504d63b8885301e700d4058c0f30ee1028e01a8325100900d602880090ee2006c0f680b10762161c01d80a3026a1e8c2ed8bf90e0e1e643cb87c906aa15942bf893f129625147158b83105a30f4485829d084a082c0af816502c6261c52a8a030f0e29b4041808105be07ac28083930832032401b83cb0e12017c3d5803482cb00243b88f0104aa1d520b1c5e70036161c1d8858b14fa24e20afc0090ee2293455b812310321eb40a8c96f1ca104d605180b100a2006c01d858707621dc4668813502be167c2c383b103da204416686e502a2108c12b8bc3055e10c443f89391f2a06f41aa86ad0475057e4bb835514ba007c6578af082a30ec4408892310d2108c14c8a22826b2afc3728266814700240588051003600ec3b880a30f46176c5fc87070f2e1f242bf89f512c627f409a865702c6179c4f541358036161c1d8858b14fa240a051c01b140a161c1d886e5014502c6028877101621b443cc877506b61e5c66c80d58ad228c4060c5e7147102c602881ed016200ec3cc89e9003600243b8839900d21e5c16782df0eea15942b48fd705d227f2058c77113d21b2400d80511f2207b45028811078101460098771150227bc10f87710162195c0098a81001201444bb89ef1ef6006c7ce80891516176c17a86d10b2a20640918c9b1e1608dc12381db19b2054453d8c87013a188c4c9829110c6116c68f40b180262a04028897713de3dec7ce82510ee1027617b8b3119360fcc48c405180260142024c5a901fe170a009c77100261b44691809d0ee21c1c00487a300261b44024801b016217043cc87c906aa3dec7ce9029128a03dc48580af069a40241048a9b14f60b4c81f40b18ee2004c3688049003602c43cc8f7b1f3a03dc2a78b5f08a20d32058c0130092314204ec0130092408c00987710da2348c0248a8b003637c42f68013064e03dc6284049803602742cd80b1076e07b42f780f100920302058c0130ee21b4400d809d0b36065406a81350e0e05940af8159145201bc1c985a317da24fc4a28b3b1706242c0cb85df0bd6366c0588a1303d6015c49a82ff03562a443c340b1803602742cd81950ee2004c09a816501aa0024368870702be056451483930b4624fc59d8b83128a242c0cb85df0bd6366c2e08de5129620b45318bed12d207b409880c900ca0bfc0d58a911a061e1c0d3809305be016428081d31a1e02c20d5c2ff003600243b8820904aa09d444f824a832f027403787710e0e002400d859b032a07b40098817126a0bfc0d58a910f0e199c1258501032d06ae17f80090f461dc45f687070da207b412a8259113e338c333824b09d6065e2928e430c9506561d880f71786102c194416586b6085a09ac01b00261dc404e88ff0269035600480130ee21b4404e801b01aa04d43d1870702ca17043e48797127e06540cb803f81ee00fa0cbcb830012006c04e81350f461b8c2cd8771146215cc51c87910246) (ReplayFast.packedGroup 6 0xd9e410800886c30dac00443579ece00221a4c45f00110cf625280088677218400442b7856e002219cc61300110cd63b08008827304e4004407d80fa002208bc117001109f613e8008822b04540044331874e0022193caad001109be1378008864b236c004422f845e002218bc81300110c3e4d08008861b28cc00442f78e3e0022116c22d0011006600c800885e72a14004411982320022177c3f70011089e113800885db14ec004400f801e0022174c7d900110b4e3b980088597169400442c78aae0022161c8e700110ac62088008855f210400442ad8eae0022152c48500110a7644a8008852b14b4004428f944a0022146c37d001100c60188008850f235400442858882002202dc05b00110a0e381800884e7216c004426d8ab60022135c4d9001109a6161800884cf171c0044261854a002205ac0b50011097e5f1800884b3123c00442578dd200220fbc1f7001109563c9800884a31d0400442498cc20022122c6dd001108f63c78008847712bc00442358d620022118c317001108a63a18008844b14d4004421f94ce002210ec9910011086e64a80088433388c004421794a20022011c023001108567f6800884233e5c004420f97de0022105cf8f001107fe68a800883f330fc00441df98be00220eac44f0011074e2ff8008810b021400441d1947e00220decb4b001106ce7778008835f374400441ab9b8600220d3cb0d0011067e38c8008833b1c5c004419b8d2600220cbc68500110656343800882ff08c4004417d845200220bcc44d00110596390800882c71c74004415f8d1600220aec6890011056e346800882af1a3c00441558d2a002209bc697001104d6331800881fb2c3c00440fb888a002206ac449001103361af8e84811b000c6d9800900062e1c7cb401394560024520801b1362004c06683eb011a166c34d804702d220cc227823e819b002400389e90cce07dc3d1808d0b3607b40378027126a0bfc1258a6f068628a41e586d705aa0ab4386893f1ba62e0c3958d610c35023600380659472138c4f44013800e28e44f486d70026019404640a3922a21fa009c00913d2001c36b8a390cce07dc5bc859b03da004c037802708ca24d411382ff049609bc047c2750d96149a023c69b0c6e1ee201ac513079d006e00d8035137e011c5454075801207dc34a8857089d011e0048a4100aa2afc5028a5d03ee147c07d82d5008e18e40478074808f00245028055157e1b6c1aa80f70a3e028c2cd84870e9211ec4d08209008e04241cf826103fe29d2051ca0500aa2afc047c6db06aa324201ac0350089015600480f7011d00d60048039003607dc28f80350c721fd402a8075890e1c6c2cd82310452268415a83190f09015600480f700ea09f402a839b0baa028c4f58a4d0dae0a82051c0cd001203dc28f8bc313420ca47cb85651c01015600480f700aa0ecc5e18329027a3e5a03ac0090762396a01ac0090072006c28f80a3006a09f407b80d5090e166c264874908f608c411489a10b52017415a83b3073e000c18c85c100ea020c2a28ca7096a1a2c3448aa508ca074439584a281ab00e400d80d5006903ce2c8848281ab002413e80d513d6239452640d5831202a4066c13d000502a600480f70a3e2f0c4d08861065216441188932806b00244d28035054a26bc3b1899e806b26940c489b7133e1e2401a8dc5135d028e00483b10fea03dc72d4065801218e429686dd0b3a1c6454a82270c6e019429d40398072289a04cc189147201cc4728a3080e700240fb852d0cc20b12030c6370a16177c28985be80bf0cb450286d7103500d601a80088097258455f404582aa27ba01fc0091d0a1e6c152832c806b1984252878e8037002400d8131019600ac01a82a5065a365a01dc70d0736314a01ac13101962b12015c13d144d006e004801b07f20a944fa86d500c1006e42c89ea8027002442d852d054a2a52004c0d50ee2012c015803514a627ec47f80d50026006c0048a3711ae24444fb40358056012c17680d51502006c51b83b10b0e00d43728998806b0354079402b8056012c03980a3065604c406a80130ee203dc17a822b1ab202a2015c0730096004c3b8802b006a00ec47f8f8313f900ee06a87710a96164476e808711fe11ac0e04035809601cc01580130ee223fc003803b16f227f2015c01b007e004c004802b00be001406687af008a0a0c00487710a221e442c881231dba157422d860b19e62e046ed402b803600fc3b88013001200ac2ea8045006a28e42b7830c806b011400d8099007e004c00487710056152c28887910b22048c76e80350aba021c689860b1d5224fc7b98b831eca0cc2022c0130ee2006c04c86d1007e1e5c25d856f0089001e2c8847d0246001c4b78dfe813307544f4407380e6056c00940738ee2066c025801b12ee02641aa87750762161c03940998096006c04c40fb850a2902025c04b01f6004c45d813681f7004c3b887a70b1223fc4cf404b80261dc406a804b136a1fc44fd40f3826a235a025c3490036012c07e897706be07547a2405f803629041d88f5b1b65012e025856b12ed012e06a801b12ee032c14083b1009626d41ab8a5280972e1c7e38a7d06420ca40d280ff06ae38aa015c02b0026077c4f7802b8056067c009402b802603ec02580f300560b6c3c881e28057035402f802b146e)) (q (ReplayFast.packedGroup 6 0x23c0e880d88377187c33a81bb1e5d023e04788d10025023e0098d5d03fa004c100830900be050402383eb0d3620cc047820d0439090626d82a4843b0cb41ae81d2841b09142cc855309b629dc11d84cb005a122c0f3865284033aec00941fd80263574009835d0282017c1f58ebb008e1a6c41981fd02ca35146ef41fd811e004a0b5c6fd02ca067c6a08ddf006a27b20a0c05f0282199c16d816b16e23aec115895e82d7017c0a0866705b607dc100820d02c606740b58d9507aa28aa0b5c1fd04560ce40b5420d80b607ec20a8a2a8403017c0a0866705b607462c481d11be607f60ce816303ee27a41ea8dde83a3017c14a81d1145607ee02d828d06f5074619c8200837f19443f141b983ee043402d81b903a20bfc125822704ea22dc68641b983ee0bdc179810d0cce0ad449a83010539050600988d100260d740fb808f0f361e642bb832d0d660b14131408f86ba0a544af40618cce07dc0aa842d04de092c047405f837e18e40fb805f00b605042f68bb319aa02840b1819d03f60c24018838f077628d428580610d56250c0dc820c83f7016c5d98cd50c7207dc061826b0061030e02d8bb3014233540d5850b00c21aac4a183730372030c5158167077505060a08639109d05060a08d9f028218e405e80b703f61e7a05ec1f70492091405e82b1067a0ad44b9829d05f6087205ec245052a03540d5851318e60a7401681fd10ca02f210fc63b0031043617b82f3043e0c9a02fc1bf002604344df805f021a26fc31c81f704920914502897308c62bc42bb8d28837f006c0df824104d615ac115895f0e9509ae02d885c848308ac3a5832d066d08ae2f6829504e6166412f8221833a38d20dfc01b056e08840df82610d22213a0dfc1bf055605fc0be805b031208ac120896113f9090602d81f70d220bac4b08210845707dc47a8ab705f609c2110c01b056e06fc11041d3816e1e7a0dfc1f70492097c0df822b02fa074c0c4820b01d609aa0e9c24103a508ae0df822b04c10ade0a08245016e0c4415b89a4862309140a082ab048a02dc15bc7890f3d088605b814104410aae4f589611499098618e89a4845708ac75d8a268457062475d8a3884430a043cf40318062291a10fc2f700b637c415b87e9085a14fc4be420193d2268c0b5c961146104363e38013003605ac100821f1ad2362c0ae8209021a220459c81f70492244c6aa900f0f3505ae10f82010026006c0b5824904e6057a10fc0131ad2004c12280b7185d083606181668403004c6c581410f35057e11782270c7207dc4b9842f043e056c0ea86350cea080408741418aca2c5c58a8511153e045a08ec1550a8a27cc0cf904c8037004c6ae801b01a3004c184807386a220fa01bc80d0109006e0098d650026006c6b4402582821e6a00dc01b00260b940128261041208ac104859b044e08bc15a873b0732139c2e08b5f085a1502012c01305ca006c01b8209045608242b381e101e206241728227045e0edc03882b5044203441c6802516d229b41068932804b08bc11382b501e216443488073004a1514217815f023900de0098245006d08860788d4f0705052e1b183da823b03942c88691023a360c1c1814b0c5a020419240d189ce170411080fd0f35006e0098d8b107e006c0098d8b05560824068422b8f4614f2068c22b0622269406884a684570c444d2870d094e1e6c11580c90aee045c52a43118f460b9429e42ab8026362c130c24506121e6436a837484570e5c1848c530f36252c59b8b6f06ea2db41728585062217bc06489e6831f1f0c156416b816e217a00dc0131b16006c0aec799016f1b5c0c7403f9846066a01bc30912ce0dd200dcd8b052a09240398165033e006c40380228037143c30182728027006c009803705ea02dc01f80f7016a33bc1a6822d02fa0ad41bd861f0e360f1c0a240b785ea0cac28f80b7007e04c407b80b51ab208ac1a684650dae05f415a837b072205746918544807f26a4046835f007d02de14a824504920cf4158822d056a0dec2a886f10e5100de00d801305ea199c01b80b707d6406c1a2824b02d602d408d893c82d70bd416380b70cce0fac80d824b02d62afc0468961137d02de0468261157e25844df80f7016a02da130c81503ee09f414a824904c226fc16288a115e102de1a6817d127a214403740378036004c15482f5058e199c01b83eb20360d14125816b016e03dc05a811b0cee12cc254897907921c6a05bc66707d6406c125808d05521b5c1508393034a02dc155834c87270d7c48e42a18dae0bd4163839b0baa384415089ae82d70a5415882b506f6154431a8728806f006c00982a905ea00dc07b80b519de1e1c1a6839f010205f415a837b074e1b840b5839309690e9e05a85bd09660e4e08d8a728723199c0fb846908ce093437a86ca806f1e8c17a82c705520e6c046866703ee0e4413086d7072626bc38682d50076397c738893f12961cac5c188710f2e159459b84770a220e9c1d781a502fa092c10384e5006e31ec041827e875f0d340ae8138874f023433381f70c3612e40d2823711920d321c9ce1501190e461cd81f70baa3324066894711d214bc36c84a316f226bc39589b704921c92004c45300110e1e6cc800886fb1434004437b8f7a00221bcc8a900110dc639e800886df121c004436b86e20022144c2890011) (q (ReplayFast.packedGroup 6 0x4c00d86670042028c02d803108ca00d405b829d015201543f184090686092c15a8d23078901d651c8a2d12d228c42e288e31906238447488fb12a6072202ac05b03f900d602d8035037d00c602f81f70b22037413840218cce016c02f85130bca343414e8301006e12ca00dc0210036004c02f803100fa015423280c30df2017c061863901a2075407b805b0a8e099428a822502c601d2068c05f01ee016c0fb85130bca393414e833106ae12ca061c1f7033a215a05ec56f156d02a602d87e9035e058c7ec406d83ee02a201bc0f506ad00c601086390026016c02f81f70b2214440ef803101ee0bac19886a08063017c00980bd03ee008431c8031006e164428881df00b609c400d800900da05c406185f7146a067433a86fb10ae081421780e501e5030e75a81af03a902f62fd871480db0c0c1828936806314442c885e50c4e063c38a8b5f0062250a010c01b0012004c02f80210bda166c10a807d01ee16a4264833b00da0a2204cc03500da1a0203ec01b207500c62ae812102cd008600d801300b61944010803500621f9201ac163033a3652010c0311d49006e009805f003618ec010859b03da062c14440218026006c31d863900be008401a805501ee0ed467882f908ca0ca403e8140806b017c009801b0c72008401a863b00b607dc3ba80a3016e119404c8163033a28d428985e51312065c054c4690cd2050204cc6390026016c0fb87e31d66026442b85f71fb1028e004801300be03542ce8249048a097c13388b509b500d631d805b0a3e0a141d28ea105e20c1c7528e5703562da46ef80278ade34a2010c013003618ec31c805b00be07dc2a5859104e2009c01a809902c6067451a85e50c4e00845af871512860fbc0b340998c720024009805b03ee1f8c75987e50bee28d433a883304f61bea01bc1f70492060412240358036004c01a81f700b6144402f85910c7618e41d2818f1f560bc41838e57047a377c04d8678806b017c009854b004e006c31c80bd1462161436a87750f3d006e009801b045609ac05b81588037004c02f8035003600dc030c7751a8900de07b83b519e20bec01383290312082a01ac05f0b2200dc00980b700be152c0ac8027876a02a200dc8eb13d50026009801b0372357400982f7052a006c333805b00be07dc00382cb082a17942fb800902aa0de45b483130cf1006e009801b03ee043481d401b8026006c17b829502d5006e0fb810d043e0bdc02d8415144e02644f4401380c2030c00d805f07d6004c2cd80470d3607b4419842103aa08fc013816901ee04e2013c05f01a2028a009c0c300be001c0098027140a2054578835b1319009e00d80c3025200d400983eb0c720e5c184805f000e355438689ed13fa1314173856f12961e6c6478b6d11ba16741228553203e19cc48182c3004e1e0c418403587d6017c003863903ee0bf401a861f038a304408d811f026606da094c0c30036004c1f580d1016e04a41f5815d01a3017c2ce8295048a089c1178299053e0ad420c82c3027e2572061c0131aba006c06881bb0026030c02f81ed0d36166c6b2812f14ba281440a8a7519423b8444388751052096c11b810f8c0a0924087412f9aca0e5c0ae8295048a1bf4104900b104e251409785c10fa104be02f81ed0d36166c16987cb0c9a1dec3e28625025e02420ddc01306120344061801b1aba07dc02f86390b36063c30f869b03da0f9441986ab025e07543128241012217ac27f40d180c2034406181bb00260e5c6b2815d00be03542ce8295048a20ec37e82090fa22d2480541bb8186006c1f28013072e35940ae861f0c72017c0fb80d50b3a0a541248245107608244b9823108c60b0c17687830375067e0b2819f1c31063e28985f1031e077c25940c38026006c061816a8317142c2ef864c82d702dc0c5415f8d36187c1f283a1083d05060fb84691cc6119a061c63900be07dc2ce8249048a057c4b98227045e144c21780e50585006e00d80619aba004a021c0f7045a0d3200dc0131086006c009805f000e199c3d18043072e01841ad89fd01861bf4629893f170605042cd806f03da009c481861b0d6609243cb857311b905065c1805f000e0d6c4fe87a30612199c0fb88bb1cd2183c5bc872b0d661cfc233878d08ca141c2ce824503be08ca061c05f000e01841ad89fd052a23742b9808f816e1e5a030c3970f460c2402f866703ee01842cd806f03da009c04786fd18a61e6449f86b31706186c050c233085a066a030c05f000e355460a89fc80871e8c00d801300be001c33381f700c21bf40b2819f01420d6c0b589fd1bbe24fc2898b830086166c03785df03be240c2a081970c35010e3d188f711762de4734860f00ce1d3402140a18036017c00380130142166c03781ed004e1e6405b8115039902863cc8c151241018600d805f000e004c0fb829505e6119405b808f06b627f45bc806f12060bfc1138060811f0a540ae405f80be050404780d9018635740e88d5d0c760fac419821f00b6335405087b904560eec0b18ddf021619e20e8c05f0282023c06c80c316e207440b181d3016e33e20e9c141011e18ec02f83eb1066087c061830901aa09142a984db1d4a31cc1dd802d091507462c4829503a5030e02f8141011e074402d866703ee2ecc06180a105ea0f540fec163033a3f620e8c05f0282) (ReplayFast.packedGroup 6 0x1041a74035806a024c00d4035804e002402f8007018609b4068803510860e540ba80db0bb6218c4a28c3d17be35aa01ac59f04da07b4124800700d22b9c502803515e101a60038175024201a44b28ef481a3001c51b826d01b9030e013805f0012027c0038849000e1e8c1cc85d502ea15ec06d8c2b031a0d6c28388a51ca500de0678abe804f009c01b8093800e0246626817480cf2f740ba40378036009e02f81e10012001c0688041004e2bc45738a41140a00d62b480c2804f092403683eb03c2001c08280270d361464033883305c204343e54027820a078402080270af634a412481e10082041401385cf0af601b41f5846b0cce07dc4fe8509021600d4386893f128a251c4a48c83187a23a4480821319fe0c6c0648435021e015c0a48109023e0644048845b012600da087c1f7021e0bfc1198334821f199c1a183450496046c481410b806607841db846d0215009e00389fb004e2b7a082c1e10082001c06fca3701bb03744f440418b2e0102068c84b00be078400480df020a167c31980d11aaa043a090c1f700d20b7c24c815b0532066a087c26d0f46092433389fd0ad2042c1cb870d18a624fc4a28c83170630f430d839d12060c043c3410b8cce01a416e82df0f0e0494093410581be1e8c02f8009000e03442bd85cf11ee019c1cb8d2910c6394c49f81230b2e2e0c12b40df80be00240038a3713d2027c13680dd847228e204fc9e9000e027c51b40c3902a33a2036c66703ee19b41b6405f808a017c44689b080bf001c0bb40459e8a2dc44d1403d8d3618dc28585d311dd002601e800900be01b40224099976618e402d85e10a1619344b886b880eb016c72682ae80db133c40880a9076a0a3c6ef813d1b7d017e81d803d00120374003877500ea01b41998bb30152017c1e580b70eea006410f863900b6030c06f870f11022ce43578cdf19ca1e7411b89af0ad2043c04c8ab681bf087c00c8bb3015218e402d87c7000e27ec55a8d29021615cc4028adf05161fec33a8a3481871dd400381f3146d02a602d8163054d02661458a3480db2ecc02d83a51cae01b203ac03d001203743ba8bb30c72092412f806d00be1f141f681ef0a0201d41278a790406094402a85e107e901d602f8bb30c72016c0fb810f097228d432e883880db2ecc02d83a507ca3cec14781dd0bc2090c36b8dde80bf2ecc31c805b0d5620cc2858a348033204402d85f507761f9a009c811003100465e181b31fca0262004c00700be00f4009801101522a047cf806d177e2a0c004815c80db00f402f8013002202a47cf8007150201b405b807519a6293203ac0b702dd01b602f8007007a004c00880a9150218e40fb824900ea0bbc31b806d1a963e7400181b28153001c34d8809001a008436b8e3d0ce21b5c71e8009020901de18480de8023017c01e80130f1634fc3c580070d36003403b8011015200240614011800e1a6c006878b0762030c00382b100ea00440818a5680ef001c34d800d0f16030c003869b001a1e2c03b8009015101de12483b303ce1a6c31c81f700ea0be417780770c6e142c2f1819911dd01d61348165049207dc116819b042e0ac431c8141085a143c31b8e4c8027001c03a8a5313d613dc5268013020b1b5c5fc8a5480eb017c03a8105027a0082082c13d117e267a079c8f512c224ea067c81519a1017e01e800703ee033c01c81210eea04a45738a5d140a017c1ca81051a5222042b2857f0ad22ce455f8af10492168202fc129102a281452e800715ce03cc595888116721e742b48ceb15e2017c55f40f38c7235441c5869b14ea03cc33682f0825335a41cc80d11656220459c82e5169a07dc6a2879b0a4230bc4fe856513ea1acc2d041218072033c3ba883f000e1e8c0ba82231ad103ce48d815e819f05cc01c80dd0eea001c01e8121019e05d46aa80f2819f001c0fb8249019e2b9c40a8b19137e04a408686750e4a2002094c69b0bd21f2c3e28832819f35540038175049207dc4f8896313d61e6c0678569111e244c4fe4121807a10e2086c5e30be6071c019898481e7337c4fa40dd8eea05743ba80390026001c6d7817481a3001c0ba40c38fde1e6a054c29b0f35028e0fb8593118501f62d7860080db0924231851700d9002612481f7047a1c94004817d0cea13340cd403d807a001c03e8a53013e27aa04dc3b1058e29fc715407d80fa1e2c1aa802081330ca40bf893c80fb30ac03ac00713a9017e12481f7047a1c9411a82270cea08dc68d810904ba067c00a80fb026d00f63ba8c2b000e1dd42914037807a119c24a82d10eb900d63868276806305fc197401380260022010c00303662f0c481821107e1006e51880070a4228da009c1f704920b12004c69103ee0924231897304a1001e004801300b6017c00d80210062001c1448811013100c600980210cce0bd402a81fa800f006c018903b00260084004805b00be001c31d87bb0c5606d40408764806300c45158d5d0063028c00d80b700be001c018878305fe0c0401a81df0aca01d43ce8d29006d01d62008a38806b240c47a809b126900c6051805f0036001c232801300b6199c01880b70bf61e1c4ba829d03d20f1428385390362042401a879906b600de46e831313f900d602980748063028c00d805f016e00c43c182ff060200dc49a842d12060d6c4c4403180be)))) (q (q (ReplayFast.packedGroup 6 0x6cc822406387a600be01782a90f16025c1d98807041d00be002802f137e2814022806280bf188431a8784805f0354022802f13621e6c2b2858900be2c5a017c045005e1e6a031c6c519f1017e75a8287134e04b408b8185074609e201bc7790f0204d47ec40359a560012017c589162e03a408b40278502006e5de800480130bec0738322800f21fc0b6811f038500160048667000e07dc013805b000a0ce417a837b003600bc03480b500c60eac02f8bb30152115401a806b17660bd402d837b00c6199c112831f032a209401b87e30d4618f435c406b867207c402d837b000e0d347d78f0b0a3a25bc0a1809880bf0bd4031866700be089418f8825023609341a28d8107fd017e17a866703ee0d3402f8f0a80d3009c002800906720342031c3211786089200dc009000a009c02d837b05ea0ce4333800703ee0ac4017801b0b3e09b401b80e30a3a089433b80991f02017e125874e806f0d34053811b0449006e0038a810cce006a01ac15b033601d4112402f800a009c00482f50672001c01780a30dae3e12017c3390cce0b6c8148ac8803701a416d4005a076002402f8007004e00140178091003600be0038249006e00d403181ed0b3e204403580590a0207ac24d802f020d01ae33381f711221084170824d057e12e2031c037006a092402d8667000e07dc04f839500c60fac31d806d0f762f940208847010218ac2d680a50b6a03f417182ff014205e40cd820900d613d469489fc80d734a44fd40638492018c00381f702ea15ec2e880db18560d6c4f687af00d6220446987390a62082421a819a80d7092433381f7115a01ac4fe812312b9018e02d8667000e07dc17e8d3707be0e941bf4005804e002402f80070032001405b802997ba05da002c01903c2075c1dd806300b6199c00381f70492001401a81770af601f4615835b13da0b9c3d7838900d622044698029019203b418a80a10412343430d81bd0a0e1dba014c2490776018c0fb808305fe240c0bc8057033600a4213408383c20eec3338007053a1e1c041808105721474062875080d7092433381f7170622b430d89fd00d6240a03ec09f003101ae02b8afc80c7016c333800703ee0bf469b83df06fd001612483bb03ee0bdc002825504a20d8424c8227180e01ac02c80e1084d00de12f82490cce001c0fb82f700260b2c12a836100fa2e8c14e40358cce0c042a9829d04a2146c15740278012009c01a8063006e2a2c0478007006e2a0405a809301a602fc05b80c681a7001c54080b5045a02dc7d780c78f2e15fc2b488f509562ada049c007006e2a042ed82f50146023c05a866703ee092404980bf09461cac39f842f08cd02fe17a811b178623141e340a380062f0c10883208127092405a82f503ee08b41348faf0642066c14987370859023e01b8a8b006e001c4f78a81011e07c411c8a82811f00dc4f780070dae044201bc0b505ea199c010808f006e024c1f58b3120360d14125811b0dae1d6a01bc08f006e00441cf82f50f0e07a404080830656026c05a866703ee09241a5893d02fa092c39f82070dee09fa049c08f004202d404984f7014602dc3cb8569156e048c0a888188147023c01087a30656026c1cd85db0f9a13dc49f8b8301260bd43c38081016a04c433381f70af61e5c0d486b3156e186c0918d37018e23d2047c2f50612199c00388d7050611bc04740938656026c1cd87a305ea1e1c0f48081016a04c4333801f049201641a5808f0bb61f3449f89491706240430d8b7b115624cc2b281a10b3d023e05a83090cce001c46b8283129e10241514063800e023c0048027006a034403182f50cce001c16383eb20360d14126824b0126028c023869b1236003450b88330dae0a5c6c28a7704521fbc3cb40a385ea199c1f583452036092c04980a30541024e001809302fe36ca051c0071f76199c1f5901b04960bd41a282b11c02024e0018903017237e2031c0070126018c003808f95ce26fc6f68a0480c7001c06980630fde023a031c2f5058e0e6c003806301a6176c4318945187a24fc5c187a303ee092405186d70e1a0b5463287970e561c9414d40a384921e8c333861b0562000c4cf89031bf2391c05f80a313f9034e4aa89b480c70bd4163839b0f46199c00381f71f761e5c664879b0d6624fc4a28949170630f4480861b01860d240d4806301a60d7c29940d3933e27d40698a1108e63d8a031c2b101ba0d7c49d8063136d03760038e530422018e2318062818726d406689fa806b001c0138009006a03bc6fc83b31502030c06e881901f20ecc5418d5f14f503e633382490b3e07ac0368cb9014d03760138009006a03bc6fc83b3028903464f786d720520dc43cf40c38012009c17a8035016a03bc6fc834d07660ea40be8145126e2414412811b049a1d9c0a683ff0b3e3b5a01ac0270012001c01a8093950226a4034d0290e6500d617a800707660c8c19081b301ce03e4108893b1bda253a013d03b00be0024013803500d2210c0348007012605a4033817518561acc3ca80b706b601b45f2870d008227e44fe85090615024e1cc800702ea036c04980b717ba1a6c0f6851905be0b0443f40938066222c124806d17ca0104049869b0a32167c1fe40938af61e6c1ad89fd0d9e27b2034c9e900d228c436d80070b7501a60038a3713d209240368be50dae) (ReplayFast.packedGroup 6 0x1435e800300d20024033800680171db46954007800a001c004c00108d6147c2ce800900ca35540028f830381001e7c58a3680070014000805b000e1d2c00c88110152003c001800d076a133c590828f055e002c08188c11b7e28546ef4003800a0004003874b001e1af403d8002801f000440880a900b609cc2cc85ed04421052003c005001e001c209800500020ed431d828f00b6395c0d18c6f1d4a0b647ca8dde800f01ac0078001076a001c460808d036603340d240078f16001c7428260800f03542888085022e163c2dc800701d607e40be84b4801f0014000800f002203640154011808a3a12007c06b0002009c00480050d7a2c5c022879e8013035402d8511010a045c3c8858f0bca17dc02680370a1e1e140fc802d176d001e2fb85e50fae0b62000c0050022001c000800904fa2b9c3ea85e7030e2bc2004c0011095001e0028001137e0e0450240018002001c00780050022202413e8023028e002434d800d073607b41b2859f0d7a1e5c3cc856914da1ea401083551cbe295427582f507d61884023851918120d0c19f82bb1b0a03ec7e7400f8002001c0028009003600841aa80330135001e000800f000e008c00e801a8047004434d81ed0b3e00240bd86290c9a10fc01e8d84800f0044004827300d207b41f5806f02d214644578006801f0004008800f00361dd42f3801d82ee001435e801506b60d3a00ac9fd0ad200d2007c0050d7a1cc43d180110b3e002406a800f028e006c00e8a13092603d4275801507361c34733401d800a006c3ba832b0d7a1cc43d1801103da002402b8059112200541cd870d09ae00ec7388963127e0b3c16b82d1170610646ed8da7032606b40a540158a3e1dd4037859f06fa04541ad8902801f001400885e700d900060008051001e001400480110d3600342ed8bbd1a5600742b2829b0b0605ec03c87c50d4e1cac251899e801f014400080050012006c0078015003a0e6c26b899e803b08b451d878a802b01ec002400f936a0d7c4fd4003830628da000c005002209cc2cc8003028e007401186b30002003c2f5801501fe03ac29c83870f2e1e6444d878b00be1eca00ac0d502720092007c69b0b3209cc06a82d31a3208ec024877f0f061dec28a822501fe0864007802909f60052014c4930962194a007c0050de61bb410385370d520fb41294001800a000400181470022166400e80230d660354004803f0b821cc4007870d005100fe00280110002166400e8009009200cc08a4001800a000c0a380110b32007401186b3133e0234000878b0f390076031801c80670e6c26b401d800a004400181470b3226c4011903d133d000e00280110b3203540048511010a045c2e0801d00a216e4075838700061cc436082e9001e00a63d282d51cdd003e116800f147604f40804003800a000c35e80258f161e6200ec5990a220dac139869b02c205ec31480790a1e1f14458401180220074012827d0eda00d2012c011004a00143628b791aaa28e2012c01113fa15bc01a401f8d7a0012008c005003a00940148011003e079452e4029800a290403980610f22048c5028be503d221bc36283e71fde0c046ff804f15cd0096002801d00120094014801f00421b140198bdd107900ce002802907ba0082014c597006601843c8812303d221bc3c08f7302f2015c0a7802d03361acc0144033800a1dd41ee8c2b13f500962cb827d0a22077c01280610f22048c7b980b0804b001408b80e50b2e14440ef831701aa1dd401283dd0c5214444f48903050e27b430f82ac804b00143ba80e501920f743ba89e912060094113803e803b00140f1800506d200140048053006601c400e89b50cbe267a00ec7910a963eec00e83eb0af237cc001c003042236ca00ec0051f760bd4163839b0656175443180cd0186252c4a48003105a24046d98df90366072c50882110172120404a801d13d901c606a8511010a045c2c785b901d60e1c3f985b1079215d42698259043101ae2098004806700143c58e850065014e4d88b71000a3aec019c3dd133d00be2bc8fc507d20fac2a6862c80570a045de402598d6252c5b681f500490026004802b0766035c03b80208057212c0178009006635540028053006600ac0608d2a80a705dc2cf80f10bde08ea019c0050b3e079c35e80530e1a01a42f389e913fa0e5c038869b008e255c28c806b13da0b3c0bb87a90066338c2758c0880e3001435e81e70f461cc46298e67127e13ac5c18ddb0f2e182c2b4864b0bde27ea036c7751779014e002805313d227ec05989eb0bce061c4fe4009805e0144002806d076601c46d98df9001206cc0bf904500f624ea038c07100eb032c6a2407180e20ecc6d98009042101c6002806d0d7a267c3c58ce513f501b62cc85ef012e08ea035c6210b3217bc0d3864d0ca61e0c3bd862509f614043fe8fd880c735544d84051800a01145de402f800a00bc02883090766035c0108f9506a50146002802f1f160142030c79102462bf42cb805916061372029c1e1076e018a028c00503c201ac362806100a203c46aa80530f2d0186030806b83c201a44fd80d50b3a03c474c8ed30c6605340a98783056a047c02c8c87048e22441a140698eea006a031c0d50b3a03c418b82c313e63b4c03883830f0614547ec830d023900be0028f8b005e018c1d9894d1bf2)) (q (ReplayFast.packedGroup 5 0x3438d801b1f3e0dbc17a80b50c4205f44cd8676801b00140008009001a005c00780f71f2a1d1426b401780120004002800f00863e5452340138012167411d4011800a0004004800f001a1af407b80350f3215942b78355015d003e00680012045003600089ee801702a402d801500aa00dc0ab400980023222003c0011515000e53d8001800a001c000800900461b0c005801900120004011800b000620440678ae6800300240018805000e004c000800d00b60ed440880a9099e0d643f281b3051e377c0bf82af01e500360048a050002012c004c0050006001c00982f50002002405a81ed001600341f586210a320d0c4cd82bb00fe0e1c2aa81fe801b0014009800700120bd4163801d0736135c010400b8006001c00980f706de166c037813902fa301a004c0030012000400780348013001400587a3000e004c17a82c70002021c01a803b0aca2cdc004893f002204ea005c013000e0004154800a800733d4009800d07d6001c0018b31000202f401a400d800a000c0068023002e001401280130002021c001800d0046001c3048edd003100960028003001a008c0128017922e005a012c005000e004c17a8b310f22048c20483471b65008e0098007016a000455f83b5178606cc47a400d800a244400380130006000430480870f2e0f8c2b7857b156e3b74006401d8026001c1d980d6803333440064017800e2bc41da8031178606cc4994015800a12dc1d64013802a004c34d80070032007400b800d000204f433840178d3607b400380010a3e1c6c07b836f0b361d24264817d02fe0c3c47c805d01560ad418c8421002e1514332821a802b001c00c8015003a04f43ea83b500622f0c0d98938803b00640108006802b00140038019002a0c247ca809b00660d4a00cc075002b0014003800113ea022c695401399ea00140008a4d1f2a00044fa400f800a021c59b81610011001e00780071aaa00140008087146200e42908d2b146e15cc089400f800a001c02283dc800f00140038001017627d2003c00f13fa001435e8001010e27d4003852113f5002e00286bd001500465c18ddc801f00044cf832d0069002e3cb8009865a1fbc4da40079dba0562001c001162a00d2000c0050002000c00380131022167c0f680a900120ed42678031059a2f0c0e7828f084606cc21882bd0d3204ac05687c480130014003800f000601a42f386bd01be05d45508014800f00140018001000e09f41da8f8b0505001e00280030002016c03480070c76087c1f585370f760044004800b024612f416483408013000406a859d0a9a0024315401183b20aca004c05b0a2200bc1b38dfe800f) (q (ReplayFast.packedGroup 4 0x1c3108005070e00bc0be800300b62ecc3c280a9002a002c7ec8025003219bc0248008800f004c00780010076000c003802900860e1c0be81b306ee1ebc00b8023002200640064011807a007c007800105ea00dc01f83cb046e011401a862308b600c2003c013001e000402380170045000e009801f0002001c00780110096010c01981b30f2e000c026802b00a2008a008c00f0002011c011802b0f2d0006000801a800f003c116801b0232014c01c801f0002007417a803b009e00bc003826f00421e5c3d48631002200ac013893f0092008c0018b83006e00241e5802c80130104004400180023e7a029c3850011014604e8008809f00040448008809b00041e3404b81de0022024c1db0011011e40c8008808b1fdc004404380120004785401197ba004201fcc9b001100f62cf8008807702d400440058012266c00240399f5e002201bcb31001100d6763800480673344008403185220022006c00d03fd00be0008936805b369c002402b8ad20042014c0e30011009e2bf8010804b003428e402380022a0a010c5db002100760008a60803301fc0024017800a061c0084013800a3e2c008c00d00022a02006c009000a00442cd800f01ee132400684c30bda004c29485431d36307c03f822500aa055a006c001000a002400780111516) (ReplayFast.packedGroup 0 0x1e000401d82f50026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483619 : (runProg 6 (evenMask 217) (s2483619,get4 s2483619 0) p2483619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h59 h60 h64 h84 h92 h122 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483619 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3259,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R Z3993 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1604,Z2377⟩,⟨⟨(R u71 Z320 71),Z3563,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1074 u69 69),(R Z4070 u32 32),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z1850,Z2573⟩,⟨⟨Z487,Z3762,Z487,Z487⟩,⟨(R u121 Z1277 121),Z4157,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2055,Z2758⟩,⟨⟨Z679,Z3920,Z679,Z679⟩,Z1497,Z2238,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,Z4012,Z884,Z884⟩,(R Z1657 u92 92),Z2414⟩,⟨⟨(R u71 Z362 71),Z3591,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1121,Z4090,Z1121,Z1121⟩,(R u37 Z1879 37),(R Z2619 u59 59)⟩,⟨⟨Z526,Z3823,Z526,Z526⟩,(R (R Z1336 u92 92) u122 122),Z2121,Z2798⟩,⟨⟨(R u7 Z713 7),Z3941,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1528,(R Z2270 u124 124),Z3105⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,Z4032,Z938,Z938⟩,Z1735,Z2464⟩,⟨⟨(R u65 Z424 65),Z3652,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z4113,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u37 Z1909 37),(R u56 Z2654 56)⟩,⟨⟨Z574,Z3874,Z574,Z574⟩,(R Z1388 u92 92),(R Z2164 u122 122),(R Z2853 u120 120)⟩,⟨⟨(R u71 Z751 71),Z3959,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1545,Z2329,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z261,Z3488,Z261,Z261⟩,⟨Z996,(R Z4050 u32 32),Z996,Z996⟩,Z1788,(R u121 Z2516 121)⟩,⟨⟨Z467,Z3719,Z467,Z467⟩,⟨(R (R Z1231 u84 84) u120 120),Z4133,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u37 (R u7 Z1974 7) 37),(R (R (R Z2698 u84 84) u120 120) u124 124)⟩,⟨⟨Z632,Z3898,Z632,Z632⟩,(R Z1415 u32 32),Z2221,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z796,Z3975,Z796,Z796⟩,Z1581,Z2358,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3263,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z3999,Z864,Z864⟩,Z1636,Z2381⟩,⟨⟨(R u71 Z328 71),Z3569,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1100,(R Z4074 u32 32),Z1100,Z1100⟩,Z1857,Z2583⟩,⟨⟨Z493,Z3776,Z493,Z493⟩,Z1288,(R u57 Z2067 57),(R u56 Z2765 56)⟩,⟨⟨Z694,Z3924,Z694,Z694⟩,Z1505,(R u60 Z2242 60),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,Z4018,Z899,Z899⟩,(R u37 (R u1 Z1677 1) 37),Z2427⟩,⟨⟨(R u71 Z366 71),Z3610,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1127,Z4094,Z1127,Z1127⟩,(R u101 Z1890 101),Z2642⟩,⟨⟨Z538,Z3828,Z538,Z538⟩,(R (R Z1340 u92 92) u122 122),(R Z2138 u58 58),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z722 7),(R Z3945 u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1532,(R u37 Z2278 37),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z155,Z3422,Z155,Z155⟩,⟨Z956,Z4036,Z956,Z956⟩,Z1752,Z2477⟩,⟨⟨Z440,Z3668,Z440,Z440⟩,⟨(R u71 Z1174 71),Z4117,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u101 Z1933 101),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨(R Z593 u92 92),Z3878,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1392 u92 92),(R Z2169 u122 122),(R u56 Z2860 56)⟩,⟨⟨Z762,Z3963,Z762,Z762⟩,Z1551,Z2336,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z285,Z3505,Z285,Z285⟩,⟨Z1032,Z4055,Z1032,Z1032⟩,Z1817,(R u121 Z2529 121)⟩,⟨⟨Z473,Z3733,Z473,Z473⟩,⟨(R u57 Z1244 57),Z4139,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u101 (R u71 Z2000 71) 101),(R u37 Z2719 37)⟩,⟨⟨(R Z647 u69 69),Z3903,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1469,(R u60 Z2226 60),(R u57 Z2926 57)⟩,⟨⟨Z801,(R Z3981 u84 84),Z801,Z801⟩,Z1585,Z2365,(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3306,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z4004,Z873,Z873⟩,Z1646,Z2389⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3575,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1105,Z4082,Z1105,Z1105⟩,Z1865,Z2590⟩,⟨⟨Z509,Z3783,Z509,Z509⟩,(R Z1311 u58 58),(R u121 Z2093 121),Z2771⟩,⟨⟨Z698,Z3928,Z698,Z698⟩,Z1509,Z2253,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3351,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z910,Z4022,Z910,Z910⟩,(R u101 (R u65 Z1703 65) 101),Z2435⟩,⟨⟨Z386,Z3633,Z386,Z386⟩,⟨(R u7 Z1141 7),Z4103,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u101 Z1896 101),Z2646⟩,⟨⟨Z546,Z3833,Z546,Z546⟩,Z1346,(R Z2143 u58 58),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z736 71),Z3949,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1537,(R u101 Z2310 101),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z164,Z3433,Z164,Z164⟩,⟨(R Z966 u84 84),Z4040,(R Z966 u84 84),(R Z966 u84 84)⟩,Z1757,Z2486⟩,⟨⟨Z452,Z3696,Z452,Z452⟩,⟨(R u56 Z1186 56),Z4121,(R u56 Z1186 56),(R u56 Z1186 56)⟩,(R u101 Z1938 101),(R u60 Z2662 60)⟩,⟨⟨(R Z597 u92 92),Z3882,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u60 Z1398 60),(R Z2194 u59 59),(R u56 Z2869 56)⟩,⟨⟨(R Z779 u32 32),Z3967,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1566,Z2342,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z293,Z3515,Z293,Z293⟩,⟨Z1051,Z4059,Z1051,Z1051⟩,Z1829,Z2545⟩,⟨⟨Z479,Z3753,Z479,Z479⟩,⟨(R u57 Z1253 57),Z4145,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u56 Z2027 56),(R u101 Z2734 101)⟩,⟨⟨Z652,Z3908,Z652,Z652⟩,Z1473,Z2230,(R u121 Z2935 121)⟩,⟨⟨Z806,(R Z3985 u84 84),Z806,Z806⟩,Z1590,Z2369,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨Z880,Z4008,Z880,Z880⟩,(R Z1653 u92 92),Z2404⟩,⟨⟨(R u7 Z341 7),Z3585,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1115,Z4086,Z1115,Z1115⟩,Z1869,Z2594⟩,⟨⟨Z519,Z3789,Z519,Z519⟩,Z1319,(R u121 Z2106 121),Z2786⟩,⟨⟨Z702,Z3936,Z702,Z702⟩,Z1519,Z2260,(R (R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,Z4026,Z919,Z919⟩,Z1726,(R Z2460 u64 64)⟩,⟨⟨(R u65 Z415 65),Z3644,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),Z4107,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u101 (R Z1904 u69 69) 101),Z2650⟩,⟨⟨Z569,Z3861,Z569,Z569⟩,(R Z1365 u59 59),Z2150,Z2832⟩,⟨⟨(R u71 Z745 71),Z3953,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1541,(R u101 Z2317 101),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z185,Z3456,Z185,Z185⟩,⟨Z981,Z4044,Z981,Z981⟩,Z1763,(R u57 Z2493 57)⟩,⟨⟨Z458,Z3712,Z458,Z458⟩,⟨(R u56 Z1201 56),Z4129,(R u56 Z1201 56),(R u56 Z1201 56)⟩,Z1957,(R u56 Z2666 56)⟩,⟨⟨Z605,Z3886,Z605,Z605⟩,Z1408,Z2217,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z790,Z3971,Z790,Z790⟩,Z1572,Z2347,Z3193⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3530,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1067,(R Z4066 u32 32),Z1067,Z1067⟩,Z1839,(R Z2562 u58 58)⟩,⟨⟨Z483,Z3757,Z483,Z483⟩,⟨(R u121 Z1270 121),Z4151,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2033,(R u101 Z2746 101)⟩,⟨⟨Z670,Z3914,Z670,Z670⟩,Z1489,Z2234,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z840 65),(R Z3989 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1595,Z2373,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3260,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z851 65),(R Z3994 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1605,Z2378⟩,⟨⟨(R u71 Z321 71),Z3564,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1075 u69 69),(R Z4071 u32 32),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1851,Z2577⟩,⟨⟨Z488,Z3763,Z488,Z488⟩,⟨(R u121 Z1279 121),Z4160,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2060 u120 120),Z2760⟩,⟨⟨Z682,Z3921,Z682,Z682⟩,Z1498,(R u60 Z2239 60),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3327,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z887,Z4015,Z887,Z887⟩,(R Z1658 u92 92),Z2415⟩,⟨⟨(R u71 Z363 71),Z3593,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1123,Z4091,Z1123,Z1123⟩,(R u37 Z1880 37),Z2627⟩,⟨⟨Z529,Z3824,Z529,Z529⟩,(R (R Z1337 u92 92) u122 122),Z2124,Z2799⟩,⟨⟨(R u7 Z714 7),Z3942,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1529,(R Z2272 u124 124),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,Z4033,Z940,Z940⟩,Z1749,Z2465⟩,⟨⟨(R u65 Z430 65),Z3656,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),Z4114,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u37 Z1910 37),(R u60 Z2655 60)⟩,⟨⟨Z576,Z3875,Z576,Z576⟩,(R Z1389 u92 92),(R Z2166 u122 122),(R Z2855 u120 120)⟩,⟨⟨Z754,(R Z3960 u84 84),Z754,Z754⟩,Z1546,Z2330,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z264,Z3489,Z264,Z264⟩,⟨Z1023,Z4052,Z1023,Z1023⟩,Z1799,(R u121 Z2519 121)⟩,⟨⟨Z469,Z3721,Z469,Z469⟩,⟨Z1235,Z4134,Z1235,Z1235⟩,(R u101 (R u71 Z1988 71) 101),(R (R (R Z2699 u84 84) u120 120) u124 124)⟩,⟨⟨Z635,(R Z3899 u84 84),Z635,Z635⟩,Z1447,Z2222,(R u57 Z2923 57)⟩,⟨⟨Z797,Z3978,Z797,Z797⟩,Z1582,Z2359,(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3293,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z4000,Z868,Z868⟩,Z1640,Z2382⟩,⟨⟨(R u71 Z330 71),Z3570,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1101,(R Z4077 u32 32),Z1101,Z1101⟩,Z1858,Z2586⟩,⟨⟨Z496,Z3778,Z496,Z496⟩,Z1299,(R u57 Z2070 57),(R u56 Z2766 56)⟩,⟨⟨Z695,Z3925,Z695,Z695⟩,Z1506,(R u60 Z2243 60),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,(R Z4019 u32 32),Z907,Z907⟩,(R u37 (R u1 Z1678 1) 37),Z2430⟩,⟨⟨(R u71 Z367 71),Z3613,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1128,Z4099,Z1128,Z1128⟩,(R u101 Z1891 101),Z2643⟩,⟨⟨Z540,Z3829,Z540,Z540⟩,Z1341,(R Z2140 u58 58),Z2806⟩,⟨⟨(R u7 Z723 7),Z3946,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1533,Z2299,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z158,Z3425,Z158,Z158⟩,⟨Z958,Z4037,Z958,Z958⟩,Z1753,Z2483⟩,⟨⟨Z443,Z3670,Z443,Z443⟩,⟨(R u71 Z1175 71),Z4118,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u101 Z1934 101),(R u56 Z2659 56)⟩,⟨⟨Z594,Z3879,Z594,Z594⟩,Z1393,Z2170,(R u56 Z2863 56)⟩,⟨⟨Z771,Z3964,Z771,Z771⟩,Z1553,Z2339,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z287,Z3508,Z287,Z287⟩,⟨(R Z1046 u5 5),Z4056,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1818,(R u121 Z2532 121)⟩,⟨⟨Z476,Z3738,Z476,Z476⟩,⟨(R u57 Z1245 57),Z4140,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2011,Z2722⟩,⟨⟨(R Z649 u69 69),Z3904,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1470,Z2227,(R u57 Z2927 57)⟩,⟨⟨Z802,(R Z3982 u84 84),Z802,Z802⟩,Z1586,Z2366,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3311 u120 120) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z4005,Z875,Z875⟩,Z1647,Z2392⟩,⟨⟨Z334,Z3577,Z334,Z334⟩,⟨Z1111,Z4083,Z1111,Z1111⟩,Z1866,(R Z2591 u122 122)⟩,⟨⟨Z512,Z3784,Z512,Z512⟩,(R Z1312 u58 58),(R u121 Z2096 121),Z2772⟩,⟨⟨Z699,Z3929,Z699,Z699⟩,Z1510,Z2254,(R Z3050 u124 124)⟩⟩,⟨⟨⟨Z87,Z3352,Z87,Z87⟩,⟨(R Z911 u84 84),Z4023,(R Z911 u84 84),(R Z911 u84 84)⟩,(R u101 (R u65 Z1704 65) 101),Z2440⟩,⟨⟨(R u1 Z389 1),Z3635,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z4104,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 Z1898 101),Z2647⟩,⟨⟨Z547,Z3835,Z547,Z547⟩,Z1347,Z2144,(R u56 Z2813 56)⟩,⟨⟨(R u71 Z739 71),Z3950,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1538,(R u101 Z2311 101),(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z178,Z3434,Z178,Z178⟩,⟨(R Z968 u84 84),Z4041,(R Z968 u84 84),(R Z968 u84 84)⟩,Z1758,Z2487⟩,⟨⟨Z453,Z3707,Z453,Z453⟩,⟨(R u56 Z1189 56),Z4122,(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R u101 Z1939 101),Z2663⟩,⟨⟨(R Z598 u92 92),Z3883,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1402,(R Z2195 u59 59),(R u56 Z2871 56)⟩,⟨⟨(R Z783 u32 32),Z3968,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1568,Z2344,Z3186⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3519,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1054,Z4060,Z1054,Z1054⟩,Z1830,Z2553⟩,⟨⟨Z480,Z3754,Z480,Z480⟩,⟨(R u57 Z1254 57),Z4146,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u56 Z2028 56),(R u101 Z2736 101)⟩,⟨⟨Z653,(R Z3910 u32 32),Z653,Z653⟩,Z1474,(R u60 Z2231 60),(R u121 Z2936 121)⟩,⟨⟨Z811,(R Z3986 u84 84),Z811,Z811⟩,Z1591,Z2370,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3319,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z881,Z4009,Z881,Z881⟩,(R Z1654 u92 92),Z2408⟩,⟨⟨(R u7 Z343 7),Z3586,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1117,Z4087,Z1117,Z1117⟩,Z1870,(R Z2615 u59 59)⟩,⟨⟨Z522,Z3791,Z522,Z522⟩,Z1320,(R u121 Z2109 121),Z2788⟩,⟨⟨Z703,Z3938,Z703,Z703⟩,Z1520,Z2262,(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z922,Z4027,Z922,Z922⟩,Z1729,(R Z2461 u64 64)⟩,⟨⟨(R u65 Z418 65),Z3645,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z4108,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z1905,Z2651⟩,⟨⟨Z571,Z3866,Z571,Z571⟩,(R Z1367 u59 59),Z2154,Z2843⟩,⟨⟨(R u71 Z746 71),Z3954,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1542,(R u101 Z2320 101),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3458,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z992,Z4045,Z992,Z992⟩,Z1765,(R u57 Z2497 57)⟩,⟨⟨Z459,Z3713,Z459,Z459⟩,⟨(R Z1203 u32 32),Z4130,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u37 (R u7 Z1962 7) 37),(R u60 Z2667 60)⟩,⟨⟨Z609,Z3895,Z609,Z609⟩,(R u60 Z1409 60),Z2218,(R u56 Z2882 56)⟩,⟨⟨Z791,Z3972,Z791,Z791⟩,(R Z1574 u32 32),Z2348,Z3194⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3531,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1070 u69 69),(R Z4067 u32 32),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1843,(R Z2563 u58 58)⟩,⟨⟨Z484,Z3758,Z484,Z484⟩,⟨(R u121 Z1271 121),Z4152,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2048,Z2748⟩,⟨⟨Z675,Z3916,Z675,Z675⟩,Z1494,(R u60 Z2235 60),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z843 65),(R Z3990 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1597,Z2374,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3261,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z3997 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1634,Z2379⟩,⟨⟨(R u71 Z322 71),Z3566,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,(R Z4072 u32 32),Z1076,Z1076⟩,Z1853,Z2579⟩,⟨⟨Z490,Z3774,Z490,Z490⟩,⟨(R u121 Z1280 121),Z4161,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2061 u120 120),Z2762⟩,⟨⟨Z685,Z3922,Z685,Z685⟩,Z1499,(R u60 Z2240 60),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3328,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z895,Z4016,Z895,Z895⟩,(R u37 (R u1 Z1666 1) 37),Z2418⟩,⟨⟨(R u71 Z364 71),Z3596,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1124,Z4092,Z1124,Z1124⟩,(R u37 (R Z1888 u5 5) 37),Z2639⟩,⟨⟨Z531,Z3826,Z531,Z531⟩,(R (R Z1338 u92 92) u122 122),Z2128,(R Z2800 u120 120)⟩,⟨⟨(R u7 Z716 7),Z3943,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1530,(R Z2274 u124 124),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3405,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z4034,Z943,Z943⟩,Z1750,Z2473⟩,⟨⟨(R u65 Z431 65),Z3663,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),Z4115,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u37 Z1912 37),(R u60 Z2656 60)⟩,⟨⟨Z579,Z3876,Z579,Z579⟩,(R Z1390 u92 92),(R Z2167 u122 122),(R Z2856 u120 120)⟩,⟨⟨Z758,Z3961,Z758,Z758⟩,Z1547,Z2333,Z3155⟩⟩,⟨⟨⟨Z267,Z3500,Z267,Z267⟩,⟨Z1025,Z4053,Z1025,Z1025⟩,Z1813,(R u121 Z2523 121)⟩,⟨⟨Z470,Z3722,Z470,Z470⟩,⟨(R u57 Z1239 57),Z4135,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u101 (R u71 Z1997 71) 101),Z2700⟩,⟨⟨Z637,(R Z3900 u84 84),Z637,Z637⟩,Z1461,Z2223,(R u57 Z2924 57)⟩,⟨⟨Z798,Z3979,Z798,Z798⟩,Z1583,Z2361,(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,Z4001,Z869,Z869⟩,Z1641,Z2385⟩,⟨⟨(R u71 Z331 71),Z3572,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1102,(R Z4078 u32 32),Z1102,Z1102⟩,Z1860,(R Z2588 u122 122)⟩,⟨⟨Z499,Z3780,Z499,Z499⟩,Z1302,(R u57 Z2074 57),(R u56 Z2768 56)⟩,⟨⟨Z696,Z3926,Z696,Z696⟩,Z1507,Z2250,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,Z4020,Z908,Z908⟩,(R u101 (R u65 Z1692 65) 101),Z2432⟩,⟨⟨(R u71 Z368 71),Z3620,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,Z4100,Z1129,Z1129⟩,(R u101 Z1892 101),Z2644⟩,⟨⟨Z541,Z3830,Z541,Z541⟩,Z1342,(R Z2141 u58 58),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z725 7),Z3947,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1534,(R u101 Z2304 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z161,Z3427,Z161,Z161⟩,⟨Z961,Z4038,Z961,Z961⟩,Z1754,Z2484⟩,⟨⟨Z447,Z3690,Z447,Z447⟩,⟨Z1177,Z4119,Z1177,Z1177⟩,(R u101 Z1936 101),(R u56 Z2660 56)⟩,⟨⟨(R Z595 u92 92),Z3880,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1396,(R Z2191 u59 59),(R u56 Z2865 56)⟩,⟨⟨Z773,(R Z3965 u32 32),Z773,Z773⟩,Z1564,Z2340,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z288,Z3509,Z288,Z288⟩,⟨(R Z1049 u5 5),Z4057,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1819,Z2541⟩,⟨⟨Z477,Z3739,Z477,Z477⟩,⟨(R u57 Z1248 57),Z4141,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u56 Z2023 56),(R u101 Z2729 101)⟩,⟨⟨(R Z650 u69 69),Z3905,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1471,Z2228,(R u57 Z2928 57)⟩,⟨⟨Z803,(R Z3983 u84 84),Z803,Z803⟩,Z1588,Z2367,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3312 u120 120) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,Z4006,Z877,Z877⟩,Z1648,Z2398⟩,⟨⟨(R u7 Z338 7),Z3579,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1113,Z4084,Z1113,Z1113⟩,Z1867,(R Z2592 u122 122)⟩,⟨⟨Z514,Z3786,Z514,Z514⟩,(R Z1313 u58 58),(R u121 Z2100 121),Z2773⟩,⟨⟨Z700,Z3930,Z700,Z700⟩,Z1517,Z2256,(R u60 Z3072 60)⟩⟩,⟨⟨⟨Z88,Z3353,Z88,Z88⟩,⟨(R Z913 u84 84),Z4024,(R Z913 u84 84),(R Z913 u84 84)⟩,Z1712,(R Z2456 u64 64)⟩,⟨⟨(R u1 Z398 1),Z3639,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z4105,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u101 Z1899 101),(R u56 Z2648 56)⟩,⟨⟨Z554,Z3837,Z554,Z554⟩,(R Z1363 u59 59),Z2145,(R u56 Z2815 56)⟩,⟨⟨(R u71 Z740 71),Z3951,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1539,(R u101 Z2313 101),(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z180,Z3436,Z180,Z180⟩,⟨Z972,Z4042,Z972,Z972⟩,Z1760,Z2488⟩,⟨⟨Z456,Z3708,Z456,Z456⟩,⟨(R u56 Z1195 56),Z4123,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u101 Z1940 101),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨Z599,Z3884,Z599,Z599⟩,(R u60 Z1403 60),(R Z2196 u59 59),(R u56 Z2875 56)⟩,⟨⟨Z785,Z3969,Z785,Z785⟩,Z1569,Z2345,Z3188⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3524,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1056,Z4063,Z1056,Z1056⟩,Z1833,Z2557⟩,⟨⟨Z481,Z3755,Z481,Z481⟩,⟨(R u121 Z1265 121),Z4147,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2029,(R u101 Z2740 101)⟩,⟨⟨Z654,Z3912,Z654,Z654⟩,Z1475,Z2232,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z817 1),(R Z3987 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1592,Z2371,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3321,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,Z4010,Z882,Z882⟩,(R Z1655 u92 92),Z2409⟩,⟨⟨(R u7 Z344 7),Z3587,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1119,Z4088,Z1119,Z1119⟩,(R u37 Z1873 37),(R Z2616 u59 59)⟩,⟨⟨Z523,Z3801,Z523,Z523⟩,Z1322,Z2112,Z2796⟩,⟨⟨Z704,Z3939,Z704,Z704⟩,(R Z1521 u32 32),Z2264,(R (R u60 (R (R Z3076 u58 58) u59 59) 60) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,Z4028,Z926,Z926⟩,Z1732,Z2462⟩,⟨⟨(R u65 Z421 65),Z3647,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z4109,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u37 Z1906 37),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨Z572,Z3868,Z572,Z572⟩,Z1384,Z2158,Z2847⟩,⟨⟨(R u71 Z748 71),Z3955,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1543,(R u101 Z2322 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3469,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z993,Z4048,Z993,Z993⟩,Z1773,(R u57 Z2503 57)⟩,⟨⟨Z460,Z3716,Z460,Z460⟩,⟨Z1210,Z4131,Z1210,Z1210⟩,(R u37 (R u7 Z1971 7) 37),Z2676⟩,⟨⟨Z628,Z3896,Z628,Z628⟩,(R u60 Z1410 60),Z2219,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z794,Z3973,Z794,Z794⟩,(R Z1577 u32 32),Z2349,Z3199⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3534,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1072 u69 69),(R Z4068 u32 32),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1844,(R Z2565 u58 58)⟩,⟨⟨Z485,Z3759,Z485,Z485⟩,⟨(R u121 Z1274 121),Z4153,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2050,Z2753⟩,⟨⟨Z677,Z3918,Z677,Z677⟩,Z1495,Z2236,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z845 65),(R Z3991 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1598,Z2375,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3262,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z3998 u84 84),Z859,Z859⟩,Z1635,Z2380⟩,⟨⟨(R u71 Z327 71),Z3568,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1098,(R Z4073 u32 32),Z1098,Z1098⟩,Z1854,Z2580⟩,⟨⟨Z491,Z3775,Z491,Z491⟩,⟨Z1282,Z4167,Z1282,Z1282⟩,Z2064,(R u56 Z2764 56)⟩,⟨⟨Z687,Z3923,Z687,Z687⟩,Z1500,Z2241,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3333,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,Z4017,Z897,Z897⟩,(R u37 (R u1 Z1672 1) 37),Z2420⟩,⟨⟨(R u71 Z365 71),Z3604,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1126,Z4093,Z1126,Z1126⟩,(R u101 Z1889 101),Z2641⟩,⟨⟨Z535,Z3827,Z535,Z535⟩,(R Z1339 u122 122),Z2130,(R Z2802 u120 120)⟩,⟨⟨(R u7 Z720 7),Z3944,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1531,(R Z2275 u124 124),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z141,Z3412,Z141,Z141⟩,⟨Z954,(R Z4035 u32 32),Z954,Z954⟩,Z1751,Z2475⟩,⟨⟨Z436,Z3665,Z436,Z436⟩,⟨(R u71 Z1172 71),Z4116,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u101 Z1932 101),Z2657⟩,⟨⟨Z581,Z3877,Z581,Z581⟩,(R Z1391 u92 92),(R Z2168 u122 122),(R Z2857 u120 120)⟩,⟨⟨Z759,Z3962,Z759,Z759⟩,Z1550,Z2335,Z3158⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3501,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1028,Z4054,Z1028,Z1028⟩,Z1814,(R u121 Z2525 121)⟩,⟨⟨Z472,Z3724,Z472,Z472⟩,⟨(R u57 Z1242 57),Z4138,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u101 (R u71 Z1999 71) 101),(R u37 Z2716 37)⟩,⟨⟨(R Z646 u69 69),Z3902,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1468,Z2224,(R u57 Z2925 57)⟩,⟨⟨Z800,(R Z3980 u84 84),Z800,Z800⟩,Z1584,Z2362,(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3300,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,(R Z4002 u32 32),Z871,Z871⟩,Z1642,Z2388⟩,⟨⟨(R u71 Z332 71),Z3574,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,Z4080,Z1103,Z1103⟩,Z1861,(R Z2589 u122 122)⟩,⟨⟨Z503,Z3782,Z503,Z503⟩,(R Z1310 u58 58),(R u57 Z2076 57),(R u56 Z2769 56)⟩,⟨⟨Z697,Z3927,Z697,Z697⟩,Z1508,Z2251,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3341,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,Z4021,Z909,Z909⟩,(R u101 (R u65 Z1698 65) 101),Z2434⟩,⟨⟨(R u71 Z370 71),Z3632,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z4102,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u101 Z1895 101),Z2645⟩,⟨⟨Z545,Z3832,Z545,Z545⟩,Z1344,(R Z2142 u58 58),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z733 71),Z3948,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1536,(R u101 Z2307 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z163,Z3432,Z163,Z163⟩,⟨(R Z964 u84 84),Z4039,(R Z964 u84 84),(R Z964 u84 84)⟩,Z1755,Z2485⟩,⟨⟨Z450,Z3691,Z450,Z450⟩,⟨Z1182,Z4120,Z1182,Z1182⟩,(R u101 Z1937 101),(R u60 Z2661 60)⟩,⟨⟨(R Z596 u92 92),Z3881,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1397,(R Z2193 u59 59),(R u56 Z2866 56)⟩,⟨⟨Z776,Z3966,Z776,Z776⟩,Z1565,Z2341,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z290,Z3512,Z290,Z290⟩,⟨Z1050,Z4058,Z1050,Z1050⟩,Z1821,Z2544⟩,⟨⟨Z478,Z3752,Z478,Z478⟩,⟨(R u57 Z1251 57),Z4142,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u56 Z2025 56),(R u101 Z2732 101)⟩,⟨⟨(R Z651 u69 69),Z3906,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1472,(R u60 Z2229 60),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z804,(R (R Z3984 u32 32) u84 84),Z804,Z804⟩,Z1589,Z2368,Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3315 u120 120) u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z879,Z4007,Z879,Z879⟩,Z1652,Z2401⟩,⟨⟨(R u7 Z340 7),Z3581,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z4085,Z1114,Z1114⟩,Z1868,(R Z2593 u122 122)⟩,⟨⟨Z515,Z3787,Z515,Z515⟩,(R Z1314 u58 58),(R u121 Z2102 121),Z2784⟩,⟨⟨Z701,Z3935,Z701,Z701⟩,Z1518,Z2258,(R (R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4025,Z917,Z917⟩,Z1724,(R Z2458 u64 64)⟩,⟨⟨Z410,Z3642,Z410,Z410⟩,⟨(R u7 Z1149 7),Z4106,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u101 Z1901 101),(R u60 Z2649 60)⟩,⟨⟨Z568,Z3854,Z568,Z568⟩,(R Z1364 u59 59),Z2148,Z2824⟩,⟨⟨(R u71 Z742 71),Z3952,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1540,(R u101 Z2316 101),(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z182,Z3437,Z182,Z182⟩,⟨Z975,Z4043,Z975,Z975⟩,Z1761,(R u57 Z2490 57)⟩,⟨⟨Z457,Z3710,Z457,Z457⟩,⟨(R u56 Z1198 56),Z4128,(R u56 Z1198 56),(R u56 Z1198 56)⟩,(R u101 Z1941 101),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨Z602,Z3885,Z602,Z602⟩,(R u60 Z1404 60),Z2214,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z787,Z3970,Z787,Z787⟩,Z1571,Z2346,Z3192⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3525,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1058,Z4064,Z1058,Z1058⟩,Z1836,Z2560⟩,⟨⟨Z482,Z3756,Z482,Z482⟩,⟨(R u121 Z1268 121),Z4148,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u56 Z2031 56),(R u101 Z2742 101)⟩,⟨⟨Z656,Z3913,Z656,Z656⟩,Z1487,(R u60 Z2233 60),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z821 1),(R Z3988 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,Z1594,Z2372,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z4011,Z883,Z883⟩,Z1656,Z2411⟩,⟨⟨(R u71 Z361 71),Z3589,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1120,Z4089,Z1120,Z1120⟩,(R u37 Z1875 37),(R Z2618 u59 59)⟩,⟨⟨Z525,Z3820,Z525,Z525⟩,Z1331,Z2117,Z2797⟩,⟨⟨(R u7 Z710 7),(R Z3940 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1527,Z2267,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3386,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z4029,Z935,Z935⟩,Z1734,Z2463⟩,⟨⟨(R u65 Z422 65),Z3651,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z4112,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u37 Z1907 37),(R u56 Z2653 56)⟩,⟨⟨Z573,Z3873,Z573,Z573⟩,Z1385,Z2161,Z2850⟩,⟨⟨(R u71 Z749 71),Z3958,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1544,Z2325,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z247,Z3472,Z247,Z247⟩,⟨Z994,Z4049,Z994,Z994⟩,Z1787,Z2511⟩,⟨⟨Z462,Z3718,Z462,Z462⟩,⟨Z1222,Z4132,Z1222,Z1222⟩,(R u37 (R u7 Z1973 7) 37),(R (R (R Z2695 u84 84) u120 120) u124 124)⟩,⟨⟨Z631,Z3897,Z631,Z631⟩,(R u60 Z1414 60),Z2220,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z795,Z3974,Z795,Z795⟩,Z1580,Z2356,Z3200⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3545,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1073 u69 69),(R Z4069 u32 32),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1847,(R Z2567 u58 58)⟩,⟨⟨Z486,Z3760,Z486,Z486⟩,⟨(R u121 Z1276 121),Z4156,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2052,(R u56 Z2754 56)⟩,⟨⟨Z678,Z3919,Z678,Z678⟩,Z1496,(R u60 Z2237 60),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z847 65),(R Z3992 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1603,Z2376,Z3258⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483619 ok2483619)
