import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2477551 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1477220814650114056) (lf 16980599019) (lf 9518817198302440767492)) (node (lf 117108525703317) (lf 9003002018649834406036) (lf 3375461) (lf 117108525703317)) (node (lf 100617059360931) (lf 123710025212121) (lf 1409076) (lf 100617059360931)) (node (lf 335897) (lf 130307900350637) (lf 138551887888456) (lf 335897))) (node (node (lf 11074117765) (lf 1053962173398220994) (lf 1139548160517701820) (lf 11074117765)) (node (lf 119307280490633) (lf 123709622509769) (lf 11275395112) (lf 119307280490633)) (node (lf 1400875) (lf 15772442787) (lf 1695796) (lf 1400875)) (node (lf 864795044787617948) (lf 132507192090799) (lf 139653010145376) (lf 864795044787617948))) (node (node (lf 92919001391241) (lf 1827023) (lf 1040449) (lf 92919001391241)) (node (lf 121508719730829) (lf 16846119067) (lf 16912539772) (lf 121508719730829)) (node (lf 16040452263) (lf 1612345298024710182) (lf 125356540198966) (lf 16040452263)) (node (lf 140200551833775) (lf 132507124957392) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1187857) (lf 14430150867) (lf 3359035) (lf 1187857)) (node (lf 95119098552483) (lf 9298167940976811344028) (lf 10469408796) (lf 95119098552483)) (node (lf 135802505322647) (lf 128108474212521) (lf 123158187999296) (lf 135802505322647)) (node (lf 125908377215173) (lf 1859763) (lf 125908377215173) (lf 125908377215173)))) (node (node (node (lf 1597573) (lf 128107668971721) (lf 17114816731) (lf 1597573)) (node (lf 100615582834835) (lf 1761367) (lf 3359079) (lf 100615582834835)) (node (lf 8486322024707295297670) (lf 1013431976714764496) (lf 1597612) (lf 8486322024707295297670)) (node (lf 35738222026805) (lf 132507057823917) (lf 16107823216) (lf 35738222026805))) (node (node (lf 13221798021) (lf 14832771277) (lf 140204578824383) (lf 13221798021)) (node (lf 118757524684936) (lf 123709622493337) (lf 12483354682) (lf 118757524684936)) (node (lf 837765199746654370) (lf 1603336999258325028) (lf 15301640244) (lf 837765199746654370)) (node (lf 106115691405495) (lf 140203773452463) (lf 131956831289446) (lf 106115691405495))) (node (node (lf 95117487743109) (lf 123709085556937) (lf 925793) (lf 95117487743109)) (node (lf 14966841503) (lf 123709890978005) (lf 11543969816) (lf 14966841503)) (node (lf 12550856883) (lf 9076870068535266394278) (lf 139650191573046) (lf 12550856883)) (node (lf 12953567420) (lf 2056437) (lf 12953567420) (lf 12953567420))) (node (node (lf 114358941221000) (lf 14430134419) (lf 3490121) (lf 114358941221000)) (node (lf 125905692598437) (lf 123710025195735) (lf 139648446742556) (lf 125905692598437)) (node (lf 1107986125593821334) (lf 7449976939) (lf 138551351017536) (lf 1107986125593821334)) (node (lf 125907840311429) (lf 16980549845) (lf 125907840311429) (lf 125907840311429)))) (node (node (node (lf 1597587) (lf 1695949) (lf 8389615725) (lf 1597587)) (node (lf 100615985488019) (lf 9076798002144061571270) (lf 3482023) (lf 100615985488019)) (node (lf 128104447402149) (lf 123709823844560) (lf 15436447846) (lf 128104447402149)) (node (lf 35738221977629) (lf 139104127590605) (lf 131955623329876) (lf 35738221977629))) (node (node (lf 1237127) (lf 15906480325) (lf 1148555360443678910) (lf 1237127)) (node (lf 120409073885339) (lf 977398781112287384) (lf 13422878792) (lf 120409073885339)) (node (lf 130304812884133) (lf 9003074085041039229092) (lf 17046683700) (lf 130304812884133)) (node (lf 140200686117047) (lf 9372022478413690945710) (lf 139654083887216) (lf 140200686117047))) (node (node (lf 918828892453707908) (lf 123709085524113) (lf 3227907) (lf 918828892453707908)) (node (lf 15235063971) (lf 139103053766813) (lf 13087473688) (lf 15235063971)) (node (lf 3557187621) (lf 9076870067985174806694) (lf 138550948364346) (lf 3557187621)) (node (lf 1614019) (lf 2056439) (lf 1614019) (lf 1614019))) (node (node (lf 12013723795) (lf 1531270608053633044) (lf 3424597) (lf 12013723795)) (node (lf 1368103) (lf 140202833862815) (lf 105564391079976) (lf 1368103)) (node (lf 532535) (lf 15906726059) (lf 14362894422) (lf 532535)) (node (lf 8412670172895966150788) (lf 17114783959) (lf 8412670172895966150788) (lf 8412670172895966150788)))) (node (node (node (lf 10000343173) (lf 1794255) (lf 139104664395965) (lf 10000343173)) (node (lf 1253401) (lf 9076798002144061472918) (lf 3416479) (lf 1253401)) (node (lf 1044928033423917192) (lf 15772459235) (lf 12482723892) (lf 1044928033423917192)) (node (lf 106115557073053) (lf 8855504637150434525356) (lf 138552827412566) (lf 106115557073053))) (node (node (lf 79790579942186610048679940) (lf 15906480269) (lf 1040509) (lf 79790579942186610048679940)) (node (lf 1286173) (lf 14967070931) (lf 15033491552) (lf 1286173)) (node (lf 1062952877763625100) (lf 9003074085041038983332) (lf 109963377180726) (lf 1062952877763625100)) (node (lf 105015911309471) (lf 132507192074449) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 1302663) (lf 8265082710607389065360) (lf 3293449) (lf 1302663)) (node (lf 8338730055520019054755) (lf 123709890863261) (lf 131951596797976) (lf 8338730055520019054755)) (node (lf 105015642841239) (lf 132506789404841) (lf 109964048269376) (lf 105015642841239)) (node (lf 55531042054213) (lf 2056419) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 46732801187861) (lf 134705007239381) (lf 3408215) (lf 46732801187861)) (node (lf 127004935774371) (lf 8265145767599913156766) (lf 125355600674856) (lf 127004935774371)) (node (lf 434217) (lf 132507057873125) (lf 16107724912) (lf 434217)) (node (lf 8486430125394151096454) (lf 2056315) (lf 8486430125394151096454) (lf 8486430125394151096454))))) (node (node (node (node (lf 1106053) (lf 1477224663142137864) (lf 16980599003) (lf 1106053)) (node (lf 117108257235077) (lf 9002984002601856041108) (lf 3391845) (lf 117108257235077)) (node (lf 127005875298467) (lf 123710025212113) (lf 12215222326) (lf 127005875298467)) (node (lf 1531963) (lf 139104127639725) (lf 139651399532616) (lf 1531963))) (node (node (lf 13221601413) (lf 7315529805) (lf 9335178535360133824700) (lf 13221601413)) (node (lf 84122707067016) (lf 123709622509721) (lf 1409159) (lf 84122707067016)) (node (lf 96218878664867) (lf 1876069) (lf 14227767348) (lf 96218878664867)) (node (lf 1135012671898730652) (lf 140203907735783) (lf 131956697071716) (lf 1135012671898730652))) (node (node (lf 110512261177481) (lf 1958095) (lf 1024113) (lf 110512261177481)) (node (lf 990895282651824268) (lf 9224371956933029675162) (lf 17046757502) (lf 990895282651824268)) (node (lf 16040583343) (lf 131407277777063) (lf 126456051843126) (lf 16040583343)) (node (lf 140200551833759) (lf 132506990739664) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 5435957257) (lf 14698586323) (lf 3350935) (lf 5435957257)) (node (lf 125905424130211) (lf 9298154428528259072156) (lf 100066027552796) (lf 125905424130211)) (node (lf 855784546461073558) (lf 132506789159081) (lf 125357211287616) (lf 855784546461073558)) (node (lf 117111478853765) (lf 1728691) (lf 117111478853765) (lf 117111478853765)))) (node (node (node (lf 1204359) (lf 8560262142083443769540) (lf 17114816699) (lf 1204359)) (node (lf 100615985504407) (lf 1540282755446358086) (lf 3408231) (lf 100615985504407)) (node (lf 1384489) (lf 123709958095064) (lf 1695916) (lf 1384489)) (node (lf 35738222026781) (lf 139104396091597) (lf 16913129596) (lf 35738222026781))) (node (node (lf 73735) (lf 15906513101) (lf 140204310388927) (lf 73735)) (node (lf 118757524668552) (lf 119311307448473) (lf 12885426183) (lf 118757524668552)) (node (lf 1053944579064430763) (lf 130307497681061) (lf 15435874356) (lf 1053944579064430763)) (node (lf 140200686117051) (lf 8855513644349823500462) (lf 138553901154406) (lf 140200686117051))) (node (node (lf 95118293082253) (lf 132506252353741) (lf 925761) (lf 95118293082253)) (node (lf 999903581552459926) (lf 139103322218715) (lf 10200973336) (lf 999903581552459926)) (node (lf 12282388643) (lf 8781695141208057757862) (lf 105565599039546) (lf 12282388643)) (node (lf 12953567420) (lf 2007267) (lf 12953567420) (lf 12953567420))) (node (node (lf 1204243) (lf 1744981) (lf 3342673) (lf 1204243)) (node (lf 125905424130181) (lf 140202833862875) (lf 11544100904) (lf 125905424130181)) (node (lf 1107989974220062870) (lf 7449960547) (lf 139650862661696) (lf 1107989974220062870)) (node (lf 125908377182341) (lf 16443547861) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 1597603) (lf 1679555) (lf 8389615709) (lf 1597603)) (node (lf 118209782145171) (lf 8191327264458147414166) (lf 3359091) (lf 118209782145171)) (node (lf 128104447385737) (lf 1859683) (lf 16107536496) (lf 128104447385737)) (node (lf 68723570810909) (lf 139104127590573) (lf 138552693194836) (lf 68723570810909))) (node (node (lf 1368199) (lf 13758931085) (lf 1148555360443547838) (lf 1368199)) (node (lf 837756402579759250) (lf 14967087323) (lf 1695879) (lf 837756402579759250)) (node (lf 130304812884109) (lf 8707908163813707907236) (lf 102266795671606) (lf 130304812884109)) (node (lf 140200686117039) (lf 1974385) (lf 139654889193596) (lf 140200686117039))) (node (node (lf 1187975) (lf 132505178546321) (lf 3252619) (lf 1187975)) (node (lf 11476983971) (lf 123709890928845) (lf 109961363914776) (lf 11476983971)) (node (lf 3557187605) (lf 132506789404901) (lf 139650460008506) (lf 3557187605)) (node (lf 1630403) (lf 2023651) (lf 1630403) (lf 1630403))) (node (node (lf 12013756563) (lf 1531274456545656852) (lf 3473749) (lf 12013756563)) (node (lf 88858040197222780681601030) (lf 140202699612375) (lf 13087604776) (lf 88858040197222780681601030)) (node (lf 450601) (lf 9224444023324234498218) (lf 15033983072) (lf 450601)) (node (lf 1630279) (lf 17114783927) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11074084997) (lf 1794243) (lf 1139548161054703836) (lf 11074084997)) (node (lf 84122774184073) (lf 9076798001593970114710) (lf 3441021) (lf 84122774184073)) (node (lf 1044928033423917192) (lf 15369789603) (lf 12885426228) (lf 1044928033423917192)) (node (lf 139101174472877) (lf 1957999) (lf 139652339056726) (lf 139101174472877))) (node (node (lf 92918464454789) (lf 663631) (lf 8523849841) (lf 92918464454789)) (node (lf 103914386186389) (lf 16846151899) (lf 15301927012) (lf 103914386186389)) (node (lf 7449468967) (lf 1892455) (lf 13893025846) (lf 7449468967)) (node (lf 140200551866551) (lf 1085498367919587536) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 1433735) (lf 8855378520966094717072) (lf 3326217) (lf 1433735)) (node (lf 1351717) (lf 139103322218653) (lf 138548666662936) (lf 1351717)) (node (lf 100617327796375) (lf 128108608430249) (lf 13893107776) (lf 100617327796375)) (node (lf 55530236715013) (lf 2056403) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 86321931657363) (lf 121510330671253) (lf 3473751) (lf 86321931657363)) (node (lf 100617059377319) (lf 9371954918371161129118) (lf 131952670539816) (lf 100617059377319)) (node (lf 434201) (lf 139104396091627) (lf 16913031292) (lf 434201)) (node (lf 8486466157489704943750) (lf 8389615675) (lf 8486466157489704943750) (lf 8486466157489704943750))))) (node (node (node (node (lf 1204357) (lf 128107132035269) (lf 16980598971) (lf 1204357)) (node (lf 954848892909928580) (lf 9003002017000365523092) (lf 3457381) (lf 954848892909928580)) (node (lf 127005875364007) (lf 123710025179345) (lf 12483657786) (lf 127005875364007)) (node (lf 94902964506261946789871642) (lf 139104396091621) (lf 14228774996) (lf 94902964506261946789871642))) (node (node (lf 11074183301) (lf 7315628109) (lf 1139544861982818492) (lf 11074183301)) (node (lf 118757524684948) (lf 119311441666201) (lf 1105972) (lf 118757524684948)) (node (lf 129204227498147) (lf 59930162520101) (lf 14362001460) (lf 129204227498147)) (node (lf 1135011022429847708) (lf 140203907735727) (lf 138553766936676) (lf 1135011022429847708))) (node (node (lf 110512261243017) (lf 1712209) (lf 1024097) (lf 110512261243017)) (node (lf 12819095707) (lf 1810525) (lf 85772107743256) (lf 12819095707)) (node (lf 1466419) (lf 128108608413863) (lf 131953610063926) (lf 1466419)) (node (lf 7084410014100092207262) (lf 1666398938913718322) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 14026940557) (lf 14295916691) (lf 3375433) (lf 14026940557)) (node (lf 125905692565667) (lf 9298167940976408625308) (lf 102265050841116) (lf 125905692565667)) (node (lf 1107989974220161190) (lf 1080992019110461640) (lf 126456722931776) (lf 1107989974220161190)) (node (lf 125907571875973) (lf 9224480056518695862450) (lf 125907571875973) (lf 125907571875973)))) (node (node (node (lf 1335431) (lf 7969930299079227113608) (lf 16846250171) (lf 1335431)) (node (lf 118208171548823) (lf 1540282755446358038) (lf 3457383) (lf 118208171548823)) (node (lf 22542605918217) (lf 123709958095056) (lf 14228488276) (lf 22542605918217)) (node (lf 33539064504349) (lf 139104396091565) (lf 17047347326) (lf 33539064504349))) (node (node (lf 319495) (lf 14027432077) (lf 140203773386943) (lf 319495)) (node (lf 32437539397651) (lf 123709622395033) (lf 12886007872) (lf 32437539397651)) (node (lf 1053944579064422562) (lf 130307766132901) (lf 16107044916) (lf 1053944579064422562)) (node (lf 106115691372719) (lf 9372026984762365821102) (lf 139653412798566) (lf 106115691372719))) (node (node (lf 112711552868493) (lf 132505178579089) (lf 794689) (lf 112711552868493)) (node (lf 11208532131) (lf 123709890977949) (lf 100065759117336) (lf 11208532131)) (node (lf 12282388627) (lf 9076843046387410583718) (lf 13087752250) (lf 12282388627)) (node (lf 1581246) (lf 2007251) (lf 1581246) (lf 1581246))) (node (node (lf 10134659219) (lf 1531274456545771588) (lf 3375445) (lf 10134659219)) (node (lf 125905692565637) (lf 140202833862871) (lf 11274715176) (lf 125905692565637)) (node (lf 9076653868811560468630) (lf 16040960235) (lf 13423370312) (lf 9076653868811560468630)) (node (lf 7822338331541218279556) (lf 138554908639444) (lf 7822338331541218279556) (lf 7822338331541218279556)))) (node (node (node (lf 873787397950718084) (lf 1794253) (lf 8389501021) (lf 873787397950718084)) (node (lf 118209782210711) (lf 9076798002144061571222) (lf 3449251) (lf 118209782210711)) (node (lf 92919873962120) (lf 6913040483) (lf 17047060606) (lf 92919873962120)) (node (lf 106115557187757) (lf 130307497500845) (lf 139652204838996) (lf 106115557187757))) (node (node (lf 1630343) (lf 15906611405) (lf 1148555359906676926) (lf 1630343)) (node (lf 981871590655615122) (lf 14832853203) (lf 14228185172) (lf 981871590655615122)) (node (lf 846771849111306380) (lf 9003056068993060733092) (lf 105565330604086) (lf 846771849111306380)) (node (lf 140200686117023) (lf 132507192107241) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 1302673) (lf 132506252353681) (lf 3514795) (lf 1302673)) (node (lf 12013854883) (lf 139103322218709) (lf 116558433779736) (lf 12013854883)) (node (lf 11363464594523139899412) (lf 128108608659657) (lf 12885450816) (lf 11363464594523139899412)) (node (lf 1728707) (lf 2023635) (lf 1728707) (lf 1728707))) (node (node (lf 7748434236364146507923) (lf 121510330785989) (lf 3490133) (lf 7748434236364146507923)) (node (lf 96218610196643) (lf 122610245099679) (lf 13892911144) (lf 96218610196643)) (node (lf 450585) (lf 1941613) (lf 15302418532) (lf 450585)) (node (lf 56630687899719) (lf 16577781943) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 13221568645) (lf 1925315) (lf 1139548161054703804) (lf 13221568645)) (node (lf 119307280507029) (lf 123709622509781) (lf 3383707) (lf 119307280507029)) (node (lf 127554691580040) (lf 15772475619) (lf 1597492) (lf 127554691580040)) (node (lf 139101174472861) (lf 132507192090855) (lf 126458870415456) (lf 139101174472861))) (node (node (lf 92919001325701) (lf 1712335) (lf 1040497) (lf 92919001325701)) (node (lf 103914386137229) (lf 14967070875) (lf 15436144742) (lf 103914386137229)) (node (lf 11745452199) (lf 1612349146651181126) (lf 116560447045686) (lf 11745452199)) (node (lf 140200551866543) (lf 132507124990184) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 1433759) (lf 8855446076609906966672) (lf 3309863) (lf 1433759)) (node (lf 55528894275619) (lf 139103053717709) (lf 139648178307096) (lf 55528894275619)) (node (lf 105015642742935) (lf 132506789388489) (lf 116561118134336) (lf 105015642742935)) (node (lf 117111747322053) (lf 2056371) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 117108257235091) (lf 9003002018649834406084) (lf 3318163) (lf 117108257235091)) (node (lf 127005338443943) (lf 9371950412022486253726) (lf 138549740404776) (lf 127005338443943)) (node (lf 532521) (lf 132507057873069) (lf 17047249022) (lf 532521)) (node (lf 1646665) (lf 8523833403) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 1335429) (lf 114912455598217) (lf 17114816747) (lf 1335429)) (node (lf 1237015) (lf 9003002018649834291348) (lf 3506533) (lf 1237015)) (node (lf 6715398561535624495238) (lf 123709890961617) (lf 12886310976) (lf 6715398561535624495238)) (node (lf 9224227823600260169882) (lf 132507057823949) (lf 15302516836) (lf 9224227823600260169882))) (node (node (lf 13221666949) (lf 14027432133) (lf 2089087) (lf 13221666949)) (node (lf 972861642219094152) (lf 123709622493385) (lf 12214919222) (lf 972861642219094152)) (node (lf 129204361715875) (lf 1603340847750594628) (lf 15033172020) (lf 129204361715875)) (node (lf 1564735) (lf 140203773485287) (lf 139653278580836) (lf 1564735))) (node (node (lf 7379382255801213173892) (lf 101553901350691461298487312) (lf 1024065) (lf 7379382255801213173892)) (node (lf 14966579355) (lf 53332555767837) (lf 92369177608216) (lf 14966579355)) (node (lf 3959857203) (lf 9076870068535266394310) (lf 138550679928886) (lf 3959857203)) (node (lf 9371810785588751483038) (lf 2023669) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 14026940553) (lf 14698602707) (lf 3457353) (lf 14026940553)) (node (lf 95119098552453) (lf 1826911) (lf 105563585773596) (lf 95119098552453)) (node (lf 1107989974220161174) (lf 1049465172316979368) (lf 131954281152576) (lf 1107989974220161174)) (node (lf 125908377247941) (lf 16980549861) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 1335443) (lf 8560262138234951729288) (lf 2072701) (lf 1335443)) (node (lf 118209782161559) (lf 1540278906820018198) (lf 3244397) (lf 118209782161559)) (node (lf 92919941079177) (lf 123709958062288) (lf 15033794656) (lf 92919941079177)) (node (lf 68723570860085) (lf 132507057627309) (lf 126458065109076) (lf 68723570860085))) (node (node (lf 1122439) (lf 14832738501) (lf 1148555360443678942) (lf 1122439)) (node (lf 87421711769747) (lf 1008925627905638600) (lf 1597575) (lf 87421711769747)) (node (lf 103915460010125) (lf 9003074085041039229124) (lf 16912449588) (lf 103915460010125)) (node (lf 106115691372703) (lf 9372026984762097385646) (lf 138554572243056) (lf 106115691372703))) (node (node (lf 918820095555379332) (lf 132506252353737) (lf 3195139) (lf 918820095555379332)) (node (lf 12013838499) (lf 139103053766869) (lf 105563317338136) (lf 12013838499)) (node (lf 837769598262853778) (lf 9076870068535266164902) (lf 13893058618) (lf 837769598262853778)) (node (lf 1581244) (lf 2007219) (lf 1581244) (lf 1581244))) (node (node (lf 14161191059) (lf 1531274456545771540) (lf 3391829) (lf 14161191059)) (node (lf 1026915284114751620) (lf 123710025162911) (lf 100066832859176) (lf 1026915284114751620)) (node (lf 450613) (lf 16846266603) (lf 14228676692) (lf 450613)) (node (lf 8412634141899923931268) (lf 17114783975) (lf 8412634141899923931268) (lf 8412634141899923931268)))) (node (node (node (lf 2483200005) (lf 1925325) (lf 14020088513050138345532) (lf 2483200005)) (node (lf 7896026205551422750854) (lf 9076770979996205891734) (lf 3219847) (lf 7896026205551422750854)) (node (lf 127554691580068) (lf 15504023779) (lf 12214255668) (lf 127554691580068)) (node (lf 139100906021037) (lf 139104127393965) (lf 131955757547606) (lf 139100906021037))) (node (node (lf 1122313) (lf 14832738445) (lf 1148553160883421374) (lf 1122313)) (node (lf 981886983952629915) (lf 16846135515) (lf 14362402902) (lf 981886983952629915)) (node (lf 1062944631225090188) (lf 9003074083391570215076) (lf 13087719478) (lf 1062944631225090188)) (node (lf 105015911309487) (lf 132507192107217) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 1433745) (lf 8855446076609906966728) (lf 3211529) (lf 1433745)) (node (lf 15235080355) (lf 139103322218701) (lf 125354526933016) (lf 15235080355)) (node (lf 105015642841255) (lf 128108608659625) (lf 13087801408) (lf 105015642841255)) (node (lf 1859779) (lf 2023603) (lf 1859779) (lf 1859779))) (node (node (lf 1220629) (lf 121510599237829) (lf 3359063) (lf 1220629)) (node (lf 100616656707747) (lf 140202699612319) (lf 116559507521576) (lf 100616656707747)) (node (lf 532533) (lf 13429788193594314408012) (lf 15436636262) (lf 532533)) (node (lf 7896134315035445444742) (lf 16577650871) (lf 7896134315035445444742) (lf 7896134315035445444742)))) (node (node (node (lf 10000375941) (lf 1925339) (lf 1139548161054572732) (lf 10000375941)) (node (lf 119307280507017) (lf 119311441764505) (lf 10201653272) (lf 119307280507017)) (node (lf 127554691563656) (lf 15504007331) (lf 13422362676) (lf 127554691563656)) (node (lf 139100905906333) (lf 140203907735787) (lf 138553498501216) (lf 139100905906333))) (node (node (lf 110512261111941) (lf 1695943) (lf 1040481) (lf 110512261111941)) (node (lf 121508719730837) (lf 14698569883) (lf 16107233392) (lf 121508719730837)) (node (lf 12819226795) (lf 1612349146651181094) (lf 123157516910646) (lf 12819226795)) (node (lf 140200551866527) (lf 132507124990160) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 927837191354318982) (lf 5839167571) (lf 3506485) (lf 927837191354318982)) (node (lf 55528894275589) (lf 139103053652125) (lf 92369446043676) (lf 55528894275589)) (node (lf 135802505322663) (lf 132506789388457) (lf 117660629778496) (lf 135802505322663)) (node (lf 125907840344261) (lf 1859795) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 86321931657349) (lf 8117540287063797563540) (lf 3514795) (lf 86321931657349)) (node (lf 127005875314855) (lf 1843297) (lf 139649252048936) (lf 127005875314855)) (node (lf 532505) (lf 139104127639781) (lf 131954818023496) (lf 532505)) (node (lf 1477224663142154308) (lf 17114833147) (lf 1477224663142154308) (lf 1477224663142154308))))))
set_option maxRecDepth 524288 in
private def p2477551 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x25e0188096881704f42e843ab84860eaa083c033020d0426019810885f7090417d41ef83a207ba1d6c24307590ebe12183ae85fb090417e42f984820be20fdc1d303f507de0e981f68763090c1d841f983a607e21fdc25100bd0f1618a833e864b06c40e642e185da0c2a000c44f00010b3601d81148423127423041358126059a092c49d0789035e09280d88097035c02581350a0d068e0208437015608dc00f8050826b07340d884390a29012e06b82cd009604d40d181cc835b0adc159843282db00c401984c307e605b20d1c1b10872137209ac1cd04d6103c04282110362195409a84390c8102160058031000600bc04280a2826b06c4207826b0422170c170813502ab110c21c85b0826b01040d681b104aa16ec0e78437076204cc1df404b832605ec26780d7059a0fec0aa84ad0aae103c13582110b86012c30081490296175c0d180e7007a045407d815b025a028c00f81348097035c207826b059a0b840aa866f064a012c2a543fb87e619ba192c149095a155c33783f30816059c0b2808901ee00540248437060610ca0aac17b099e05540c9c17909e1055620782cd095a09ac10880d702aa193c33741558a9e152c02b8055038e012e338840f04d60b3417080d707e601041fd84e700f2064c16282550b7611dc025856506020ab415182b70ab2157c217825f03ea0e6c137841708da11d41ba849d08fe0f0c244845f06be0cf40aa83250ac5153e06b81bb0cdd0b3633682cc898f05ec0bc84c68953023c14942d98a9e12a2166c67101ae199c2ad8557059a19a416c85bc8ce7011405546698cd219c622185668cd3156c2ab82cd095a19a4337c4390ad516f62ad8557087215ac1f985bd073e10c2334c6690c9d199e333866d8332073a333c4450ac10d0e1c4833881af035c33041cb84aa0efa06bc66704d6103c22184390c96072c108816f094e15142a48653099a073c0e686030366095421b8041009604bc0998115056a0adc08f8539077e0d0c08483ed0856035606b80d507c9072e0e5866b82de14ea0e5c16f0a6e129c2a28549059a19740e582550c0519a612a865c8ccf11140b7853e85c70e2407483388533090411e830e818f00c401780c685270a4c1ea82988423084410c82e28ccb0e3c1df404b80d208dc02582e2899b05bc0bd84cc8cc7039c08f41f183a207c2330c16f0a05197e05c82e28cbb0e7c1be83be866703a418b83328cb7097c137460182ce059404586008cb300940424657851e021c051420b845e08a41054655835e06b402f465382de05e4277465186060efa327c1c10386017a23bc4ad0ab6155c1f980ab015201dc043808f0116157c12f826f08da127423b828d05ce0c3c12a824b00be16f40e084328c33023c0544437808201a221ac43707a210d22e1c2170b850ce619c83cb06650b961ae832e85c30b9410a82e0807f00fc30c44a98952017a326c31706320ec20c7c043023905560a3818f02a9192e0b785348c93011408e464782f2146a2d3c087051d0a1e1af85a684ff09fc1e682868c8b097c0ec8271090a0c9a2e7c0f102d110960ec85ce882f105c212826e8c87089c1e1464182f213fa31fc0ff02c918f611983368c770d4c1984639812605a22e7c315064d124e18a825f04e2173c236849d09250a5e04782968c6f01e416386368bc707642f1463783b209ca31ac08f02cd18ce1ab83308c5f0ffc31785308c63066c28a44dd82f61372317c3ff02ee15ac316c5150c57066c0e7462986c60f0a313c1770ad5189607b81648c47079c19b4621827a034c096411b8c2e03ac08d8331066a08c400e81ec8c3f023c0b4461d86ae045a142c2cf0509186e24e84768c3303ac08d428584c60a1230bc3eb01d607ac19a4615811a0a5224dc39d063a0d1a24ac08b00bd11c6041828286d707ec1ad81f681670314059436986d20dac19340638402018c0ff442589361254238442188420f24212460b81ee182a309c1e1065d18461ec84228c1f0fcc0b341bf80fa028a0dec1bd037e017a306c563070a159a2ebc14b0bad182e07081148c1306ec0b3460784920c42302c19d083d180e0d981b500bd033608e80cd023d180607d805e8bff03a408f45fd81c6046a2fdc393066117e61c283308bef0e341e145f5846208bc20d45f381fe046a2f8c3ff083517be1f581e1066917b607b814b02d117ae18a83288bd306c41f984308bcf00540e881d3041d1216242849108e5126607d8499035a05ae1eb816a893306b40b144838932120a2f2c11f023a033407745df87d60f7c18d85df0505178e12f82708bc30aac03e80a68adf15bc00a45df80fa00522eec26500e915362a684a90029031e15680a8816b031c05a45db84c20a5a2ecc31706ae0d222ebc14d00290b3616c82cd044117562ac81770a3d174e03e8265050117060d885c0878b124c1e245d181a604222e0c1b500be01042e045cf84be0f1222ac45508e916fe12a830c88a716fc22945cd893a122229cc35f023e019c1e14453886614e428f44518002114c22845cb8922121229cc17702de15640d885388b9306c40dd81a088df126423745c780aa015c0e245c585aa106a2e1c21f05c5170608e811f019a04222dfc3f30a7205bc28f45bd880e102411041cb8332072a2ddc3590b7303fc08e421d843a00522dbc1e104f916d60b881770a2d) (ReplayFast.packedGroup 6 0xc5c30b83e50c1f03fc31e860e8cd703ec02f463d829a18f232ac2d30c9f0a9c30346358012004400984768c0b0b6c302460983d6079c11080110026074223ac0110026002423a433983ce0e5419c4149829218220f1c1e304fd108e0cf84228c0700c401981628c030e0c28a45e185ba13ca10cc3df04ea0cda0a7c219029d041610c810480130864004401184320042009c2190025174610c86548b1b086432741bd843206f22c4c2190c05156e10c8600895f0864257405f8432017a2a9c3170712154a285c3570a15148613e82810bea1742285c16b022d0dc6033811c84830aec1f24219843210f4225858d0ab609042f0428b87ee052431a410783ea0a2a069c0d3020d090e0448168847b0fdc31a42198432162411e8243077d090612082430d2908662c4850b04320ca41b885210cd6090412184470872156c2c68695836210d2349c04b0ab91a460b785448d0f15d4278463b8a5e18e60bc84fc8c4714bc2efc16f0a8d13be277817302f2145a277c4ed02de13ba2c2c5750cda13b22bbc57509e205c4277457582fa191a2a1c16f0a8513d607283950c45134620e8235083d10361e0822b07790de61bc833086e30e3c1be8584830f10341b88186890f18bc1fdc3e9059e106a14cc0410145046e14c83fa807f00fc08d416b86ae05aa22fc3e709e9056e1eb815a852f0fdc14b4455862e18ea227c3e70bbd0b961c382e4868b0fdc31c409387ee024a0c0c1810d0d0ca61c18576851f0dfc2ba42718a161342079c033068900d601a80f283f700d40fd41f9806a07e2053c31504be07d40ec8341089e09c201bc1f504be0c540ec83290902121c30d845f08aa0a3c1008271010e00dc03b80a68d1f0f1c1e984ba8d1b0494240468b80aa010404b80a883b7076c06f83288d1303fc1fa860e859b039c166403f86c200fa307c3570c1d1a1e0bd84ec82b70f8c0ad829a83ef00d40fb41b7829203ec0db81648d0b05ec0ba8516812709a4049829a8d07009c0f64681803a045233fc283050208bc0f7467d806200cc0b4401b822e006c08e403b8076198a312c14b0c4919ee075811e8cf3052c0a684888cef0db41d84675808a047a021c043023d19c61758409086519be0a5810302d119b60bb84f08033029400c80a8868b0d140fc463d8296074a31cc14d0c7105ae18b80eb01c6074c1a6416382d6058a11cc2390c79053e0098011001208840a7856e8bc319ac29045db813a05a22a8c0890bc114ce04783f7053e176a282c5050a661542282c1770a0a152a082c3f5020919a61cf85e88a0b18ac2824667811602a22e2c3e90b89114606e84508c2701e42f145cf87ce0cba0e4c1b10391154e1f586128a671464223854b0872154c192816f0a65113e22784728b6f0b9c2db41f1845e07c223dc47b065d05160a285ce8ccb07fc19e85cd08c919360418283003a029a320c2cf050111c60f1847088f700a40f6410d862a11e423d848306d6113c1948201021a0d02137c25f04de0a2c237c46f08f11216193848504d916de2db842e8c230394076821c8c1f0c5c1a645ff87c60a022fcc62f0af5177e1af85f88baf0aac14145d1804e07ba1fdc30b06220bc41fd449585920bac18541058caa05940b381050929170e0a5814d03a1093612686648b830fac0f083350b7b0f2c1ef82828b6f0e6c19e458b8362183a2c3c31b066d16162c580130012004424b44b38b0a12ca2bec4c7099515ee1f38385083515e6200840309e514762ba851c8a6f14dc2bbc38d072e15ca2bac385072215ce2c480130012004400a451d8b46161c1c5801300121472258c4b10a0d15c60cd85008adf07540eb83e488470e4c1f3842289eb184419b446389ea0024009801108c50b960ef82e48967002425944f38ab613ca29dc39106fe14262908508891b14ec0098009002212322b6c3150681155e0cd854f871a108229bc50b0a260e2c268c00909a1147600884688a13004c008800908fd13ce009801100121222258c41f080610841cb83830ab613cc00984b089e7107c210840108060e5c00444d18022004c23044b3802612ca25dc335066208c40f644b987d60c641f244b787d616da25ac03b00d10d3e1f5833686970d2c1e9834e8967004423e44b180221222257c1b30b81005625f8014893b12e424e44978982125a248c49f09211236253848c891312b4244447f894a11fa23ec4b50add11de25b847c88eb12f423b4469897611d2233c4c308d1118e250846688c3128c231423f89621182079c23f01e50886259822083a700d40e9440b8066102a0fdc23f03f507de11f81f683f308fc0fc4221895e0882009c0130441002600482208023004411040158af2005224ec5730029125e2bd80148923134400a448d8a6e0052244c557002911fe28e801488fb15c400a44778aee005223ac575002911a62be801488cf13cc00a44638a120052230c56d0029086e10d801483a7074c00a41d583aa0052109c213002907460e8801483af075c00a445b88c6116a22cc47d08b1000624b800088bf11fc234444f892212321b5c49108cd046e004811a8667075c2ef424786ae0cca079c1d306d500e61af85fe805b00b4079402b805600e211dc23b048d105e121864c850b0fa414241ed83a207b2023c02f008d096e11e825a84b308f412c425d847a097212bc23d04ad)) (q (ReplayFast.packedGroup 6 0x17a40d8839f02da19c41e78145044100c604b827f094e00cc0188441095a072c24f8169010a0f3c30240b3887a0034001800b08ce129c22580b30959025e253800d0006002c04b849d089a10fc25680bb88ce02ce0d88602812f09fc1f4805303060034001800b05aa0e3c24484410896119c3178097097e17c420f85f9028a0dec0f78221050a0bac33882630dce02ec059438f84fe0b541f484a7006600c40b483dd083e066c251427f894e130413f84ad006600c40b181b10872130a16cc6b50911072e0bd84a480a7129c02c805300b60b6400680030016072c0d4848904ff0034001800b0d69072e30184a682371afc2b28511023618ac2d5411b8a221afc2b2827f0b3a14ac25e8439088616b42d4811b0096163c16482d308ea0e7c1be865103961a5a08dc6bf0aca10e42d684bd023616240e6411b8d7e159428884430b5210e42d6827f0b3a12f412a85bf0cba0bac23a838f023607321ebc04505c109de13b827b01550e6607486a085c30a9430c42a7833a073a13fc52b04fe150a129c25300ae0d8c1e086770a3909fe35f8565064a10fc2d6427d807a19ea10fc0f70a6d083e1c2835f077a0f9c0448499064a07341d884170ba2085c14c851d00fa11ea0eec3f10861031e1f5827d0b0e0dfc13180c6837b0c5c319418786b2006c31f411b8b1211440e540b58b820d84107861701c6074a04bc62f016a061c15382d507d20a041ea827f03ba0f8c2b785c506da10c408d85b50d0a06f428d8097099506f60b78535012e133208dc67d0382046a0c3c62f0b8a0a9c1f480b505aa0a041f1827f0c5e0774300856e816b0b5431783e9043e02d40c38631083d061e317821f016a1b2a063c3910ddd02d616a83e9054e171420f8495073202042e980c7034202d430386ee816b0c441858251016a061c25181bc830f0db421883d7030d031e16a82a707d2171432a86ef06da025e15382d505c20c2c17883e90ba617a404b831104a2031c0548589040e1ba4218439985aa0fa415383990c9e12dc377464f85aa193a25bc5c5092a0db42f4868509910e6615385c5092a0e64235449585aa0fa437283830ddd11ae2358506873305fc264421f85aa0a9c13184b707d2087c10a86ed0c5e171420f83990336125436546ed85aa0a9c31783e90b8a05141bd86ed0ddf08840098009002207440ea827c8ddb0a9c31782d5049e17141c6830905d614522b7c3e90c820a041ea856e872b0e541c084f2827f10c409f837288d70e0c23546eb81d2141a374c3d5078e0b5413e46db86be1b6a373c40905851b861c383c28db30e0436c4135829a04d236bc36301d207841a146298c121b5a1a5c0ff069514de071811688a310b42df40df81be1142194c3290a6e0dec28942bb85760bf22d1c6e10a5d14761298628828b0e2c0a2428f851e14741bd85a28dcb0b5c1cb85f08adf0884008856e88df178c2378106816b0af405a462587e61892011c233004511ee23d83308daf0e1c197437986320de209ec13d03de08c409b45c183c20d842f786d70b81078e04181e28d3f07ac041827e88ab0c5c1a98455065e1a7c371c02903a119fe022803d0cfd15be00480130add1b861f385288bf70d5c2fd469587d61a5234cc3f50d311b3e1fa86ce8d3b0fcc34e44f587d613d2290c3e90a411a561fa86948c1f098430746cf86ae1a6200dc3d7003502460a6809088e30aac238403f87ae00fa10cc3cd0431154e1a9855289eb0c6c27a437f87ce0dfa0a4c3f302911a7e1fa869e827b08cc36740d3827a034a2fdc3170bf51b7e018809500bd187e1fb861e8b4f0e541c085088adb0e34351412584be178c23680af83ea186c2d3812480870d8c02180fb022d024604880af00e9010e1b1804300bd051616b841a824b173418a856d028a049235cc07b0d71041e12f81068c7f0fd431f46dd82fe136a011c02303d91b6e1c483c288d70e5c279445b88b611aa36cc31906611b5e041833286ff0c641bf464187d2098c32046d38daa14d2357c6af0da61b560b7851a8da705c4357c6af0a2d17f603e85fc8da311b4136454f833e153a367c02303dd1b360ec85ea8d97189c29845fd810612222f9c0ff07ea0d5c0b585f28bcf0104055420f808a07841b0820e83cb01141b085fd041e07942f380890151178616785e08d93023c05246c787c618f414b418b8316062427046bb8d761582362c03d00fe028a361c1770a4519ae301866b02c51b060bb84e08d7f05dc295410d83b20432351c4050d451af60bb8524858f0b1c03c865a8d7705dc29346b980fe11fa0bec17702fa13b235bc2fb05351ad60bb847e8cdf0fd4337409f81fe0fd41ac834d07c205a404f85ba8d6701ec03f84968d6301ec03f84768d3f0c7c34f46af82ee14d2356c17b0c9b05dc26742018402018c015460f811e0a7c299864d03a500fe1e783e101fe00fc307466d82f219b2355c1770abd1a9e00480130d4d0d3e07f816281db07ac076834e8d530d641de45fb87ce03a42fd46a780221242352c0090022004c23446a3832e1072350c393066d1a7e081834c8d3b19f42c6855a8bfb03dc2fe469b8972182234cc0ff003605a201fc357007d1a5e2c48434806b0d4401a834886970d641d1834a831b0634272c191031213920c6c54b031a139a1bfc37f066d006e1f080ff069a006c31e469586ae) (q (ReplayFast.packedGroup 6 0x3fc25e80310082044c00d8104806301541d481b1006a0384018821c806b03fc02a861f075206c411081690112128402b8031006a039c10ec513087a14520acc43d02aa16ca01ac21d03ae0eb401a4055894201541f1814d02960564047834f014606c4012863d0436094a0acc14b029a0f842508057006203fc1108035039a06c40ac83ad0146009410e4331889210fc2d84167874e0cc40b38355007e0ea40fb804102861b7a28ec05b0661075613281d48a1f0944188450385fa0c32261c21504960c3406482fc89670aa416a85d2894f0ab433944a382e613b2202c24b03d90eee12784c2873b0d842f74091811201ec14c809100bd0dde03f807b08cd0d9e1f482d508350cc61aa808907390aee197822707750ae616582d7096509c616b841a8473022c2bd423384aa061a117c2550941088e1b1850a82cf08840b3421385960b5c16041df857a0bea095c22306ed03ce18b84a6811703cc095808b03be1bac27841df81e615d2095c4410c5d03ce09582b90c5e03cc21f850e81e703cc201840102f21422095c0f3033605e4280410184960c42079c12b01e604040cd84ea820304ac07981df0336040428041df85720f641af86430b9d04063178101087a1a42080c62f011603ac071821305720f441ee83d903be05ec08084d90b9e128c0208233044e01a20f4c3a701fe0d140fb41df887a18ba0b3c0ff06cd04ae15c808b0c5e100c20083d907ce00440098463092a0cbc1af843d0ae50406088816901120402079c2b90a1e10fc317408b880610041ec83e70a3a022c29d8509066e08bc2b884208117100c20083d907ce022c0088013001207441388336811708e4079851d07ce0f641c88337044e08bc0bd81df03d20cc4317808b098e113c080c43d09b103ce0b782390a05022e1ff8403080210141e883db07ba022c02b8055025604040b480f304a60aec21f830c82030f741ec808903a2149c06c408b87a20f74228816502ce022c044805f02020742251c3d107ba128a293c15d039908e61ec83e7072208e428e819b0271147628e868702fa1476317844107b2113c317843d0acd0b0622084f28573100c200839104e30e4c13842418572090215fc2bf05820f920bac1750a69144612881868a1f0b5c210450b849e0f0a261c2ad06210c3e10a862885ff0d8c32442e386be0b8a0f1c2ab03c50abe17f82ae84b30bfc12c425d85fe097212bc2ff04ad0bee17f82fa85f30bfc17c4187861e061a186c30d030d0c2e185818686130c240c343118622061a174c2e9030d0b2e165818685930b240c3429d853a061a151c2a3030d0a861508186855b0ab40c34305860a061a183c307030d095612a818684a309440c3424f849e061a181c303030d0bbe177818685e30bc40c342eb85d6061a176c2ed030d092e125818685a70b4c0c342d785ae061a124c249030d0b6e16d818686030c040c342a98552061a16ac2d5030d046e1f580e902350cce0f082ab066513060ca81ce897f097c32b44bd822a126e02084a0830f126c25e84bf064a1aea018c187006112fe29f816f0a4d12f621c85a0896f019403381370c420462257c621026d090e0a6824286af096c022835686970d2c018804503ed12b604283e4894f02ec217449b8936149a252c0410151128e22883f4816b0aac05a431d863a08840a583e48937126c0bb85608937167c24d81ce830f061c0208450894311440e6449f8116058a24ec08b00bd126e0cd850e837b05ec2964003800606f224ac0030dc502d600180b48757000c1d540438006010a0f2c00303c911d600185c288ab000c3084105800604120e8c00303a1075e00181d68437000c10d421d800608720eac00303a9084e001821288a3000c2e8441780061632205c0030b110fd6001855a8667000c19942d980060b6202fc00300bd0fbe0b7852c876305ec26c433b811e0062129c3f7052e023c15186b682db0a1411080ff02d9083e19d8252837b0cec107411b837a046a0c3c18702350d2e1a5811a875f126c08d43ab88aa046a1d4c63f02350e9e344811a874717ec08d409f813e046a1cec5f302350e3e337811a86cf176408d403f807e046a00dc01b02350d96354811a869f0d3c08d435b8d2a046a1acc69902350d5e2dc811a86ab1b3c08d4035806a046a1a9c55302350d46285811a82d705ac08d4105820a046a123c24702350d3630e811a81fb03f408d40f981f2046a081c10302350d261d4811a868f0e9c08d431f873a046a18ec31f023503fe07f811a862f0fbc08d42d9867612ba142c359023509fe1ab811a84b70d6c08d422d86760d9a110c3f5023507ee1aa811a83f30cec20541ef86760eaa084c33b0211072e1a8811a838f0d2408d416d869a046a0a2c347023502ee1d1811a81670cec1d74097863a046a042c3170235016e19d81fa80b30cec1d8405386760d92019c33b03f100c62dd811a805f0d4c08d4003800605bc252400d86be0f0a005c22d04b5000e253805b00a6060c00583f300b2000c0e3860280071294253800b00660fcc261843d097e00bc006800302f210e425084c10c56047408a835f01dd002e0068003001600c424e8085089a1222042c00d0006002c25380bb001a002c0018031087e1272018c4a700620f7433e4031801a002c00184a704fe02cc25f803105b20034001800b08ce) (ReplayFast.packedGroup 6 0x18dc23684730422172c21285eb06ea054421f85070ad604e409b8197022a105c090854b01e20184000818480f7000c00d83f7011e17b40358489007a02a2000c0ad000101d601e82e080d7006c1eb80030036146c029807d0aba01ec273834501fe03ec07883f7026a09a403585550956023c04c810b0ab200cc14b829b05460284064805f00c211142b480010057000c2b1808b07ce11242b3860d087e00e420e85c90ad500060ec8637062a11b423985cd06d6172c19f85eb064e076c224836901ba037c000848f08ae04ac015820280a70fdc04785ed000601d4244814d068a04d436480fb01fe0a94019805281230d6414284490acd01d6047803d0145014e36482a3011e09a404880750126031415e81df029202da00ac05307ee023c001851b002a152c1458149036e06e42b5805f00820a1a00ac05307ee023c2f680030306063400a86c50911014e1fb808f0bda014c0c4818b002a1b1423f405387ee023c2f680530a32139400a86c50a99014e047814900a6064402ac4410a61014e1fb808f051606e40db805f008205240518053088213a2029c3f7011e17b42208376806f138435c82988063085c118804d095d008635e855e8037149400186aa802b053430f826901f60242003c03d0cc5000e24d80550036000c089800707ae023c1fb861f068a00cc05180a902c617b41f1829b004a0a8c0d8821b05f5001e02a80070152022400a8021006200940f14031800e02aa010c003023a00841b182050029008602a801b0062005400380a9011202ac071826b01b6196422282a70b4a160401b8598802b001c0018113023a015400d801501c600840298325037e073417e82b308a20954188402180aa001c05580a9011200c41358659015607340e78451017e143a00ac055000e02ac01280a90112006c02d803101b6125423b801508d200dc0ae823e802b015401280890345001e001811d003601540038015029a022412184990146058c2c583d3078e0f4403d81a9004202cc05e82ad00a603a4196812906e6043c0d281ce817b00840038015011205342c583308043001c00a814d0112162c0018163006209ac17f82af0179001e0018113006209ac02a8007019e038407180d100420bfc19282af039a08bc05e81cf08a2058421b823700a20a9c06083ed061a090417e402180aa038c001811d0036014c10282ac802b000c08e803104d6006c02a8015094203ac0108209055e020612a8052802b000c08e805501020c9424b84670c5610f4077835f0029020621c82528007149c001406f81ce1402010c0210969000e0e78055014607340af8157035206c42288025022203dc018826b01021794001837708720672001c0550036196403781a501160f9c00183e506620cac18c810f88360b5c165801081030154315812f086e0204222822f02a902062d9843f087a08bc2d7403180620334087808108fa053404480a90b1607342ca843d0b2210fc15180bc810300c40408054821f033402a810f0103009404080a2822706bc24f410f82260aa408781e3887e094a089c0a90103149c08e403180620d8c040811303c60816192833083c7006c1eb805b0556057610682510941044e2a882ab06c6015424a820502260cc40d88624822709dc188408180620d8c2c884490036015401883d706c6020410780890225020602d8029004a039c28682ab03c605642f3820d04520972018c0550222006c040803102ba03ac0108053064a165421f81cd08a208bc21b415d80aa044e23e80e10a1900c60a68089068a058c2c58595087e02f40184081821e0574040811304a70c9423341a381d21182089c05501c20c9428a408182ba109c087801b006614cc21f82a902b2199c04081a304360bf408981bf839a08cc22841a380aa006c07080e300a60734228825503460c420aec055004a056402a832501ce10fc28a4159855202aa087c089037d02f62288055021e028c01281cf045e10dc09780bd069d043e02a810f008211440b1405584a6056402a815d087a165a0aec25302ba126c143c0a9087e0a8a129c05502ba126c054832504a5056602a815d093602a4192815904a7166c15184450c5a16ca0acc43f064a073c25e80f702ba126c05480a300aa073422882a3045e1ac421b801f046e10e4028819b0b3101560ae849b014601dc25e80f1064a006c02a820f023e056412983550b0616c4053828686ab117c0ac815d00aa083c1aa83a90afd0d5622f82530936073c00d8325097a05740518055041e0734228828900ee03c41178437003e0d5411b80a700a2066c21c858086ab0d5422fc159039e12f40ae849b014601540e6845101ee1b1405e807b086e08bc00a43a9803612f4078815d0936073c051825300ee029c0ac83550872144c0cd85ae86ab126c192815d014601540e6811f08a20a24117835f087210dc2d2801f0c560d3e0288237846e130a12bc52d06be14a2129c49b064a057405480550552165421c85930c5614320acc325076610f43168158841f011415680a880ab006c1928055039a1144107833082bb149c25e405585120c9425e81cd01ee11440ae804105320154054419d833a1aca115c5e7043b12740524113887a005202ac2af01060152082c027003e12d412b822b0452117a02ac07d087e119a01ac2b305f100c621e85908037)))) (q (q (ReplayFast.packedGroup 6 0x3ae09f80eb05520ae418640eb827e03bc07581b683a7105c09f81bf061a0b2c0e4c2d702e305c424641bf827e06f618681b985960b5c279413f87fe0e7c1bd813f085e0f1c2f881b9060e0efa048c0910ab106e61cf813f086a06e4119840a83730e7c1ff813f085e0fcc35741b78d86157209fc37b073e0efc178837b07fe0c0c12a85f100be0f2c1e3813e835f0b2c16b8634835b14b40bb852d0b5e012c2c841a98a361a4c2b44125824a05bc220851a824b110429a40a581120292059c31501260fcc09285e307f202cc23641a786260c540b641a589620b5c165857908d61072036c04100da1a2a0abc1570141024e298816f012502d61f581e1016a01f413285d680930e9c13f80ff010a08841ad86170091005600a8289055a011428e81e4812714c431381a509fe024c2a441a582f214c203fc07f0143069405084e0834b1b0427340a182f2028426f414984961b82075c427090e03ac0cf409182fe134a031c1d9062a07d407280b3029208942328063012207fa066c0cd023904b60968136834703d427d419f8026067a0d0c35f06f1009e13d802703e1067e008800902fe1242072c25f062a076405986d081a303442b1402981ca00a2064c0c90051001e0038028833b169c0144031806200a203fc07f005103b60768028833712dc014411b823600a20ccc60b0051035e06b8028832f1b6c01441958db200a20c8c2e30051063e36b8028831b153c014418b867200a20c4c2cd0051061627a8028807300e401441838bee00a2099c133005105ce1c08028826f04dc014404d809a00a209cc1390051058e1be8028826304c401440e181c200a2097c12f00510586123802882bf050c0f74127837a136206bc32101ad03d629683b107de151400180d98ace05dc29640ab864203d409380d8800314d400084f081531904235406d815201b4055415d87d60f7c238833282b7012c1dd855882b30b242794157833200a201fc4cb017a1ab200fc01f007d05561c1802882930c540a4415186be11ea0a4c42501661202030c4cb099a132c0a484db0c9a0fcc0d8806102a21a9c0d6815482a305440aac557005105461ff8151083207220a8c09d09a105262238325099d04f61c382ba82770934014413586f60e2c160412b8d5a132a094c3970051048e2b680288243067c0144113874600a2024c26104ca07540fb816b009104460cb8028821f0e240144105878e0f242198105099605fc34281b10a3504161e480f3020a0f1c219842f0032146c0d8851702e613b416c835f07720fb407482a9030d041605e80f18a3600660bf8019099503be1c68028803305c40be80190a2d03ae1f482dd0be103a6222852e81cf05c428d40e586c203a433a40e386a600a206fc0e50051036e00980090022074a068c17f09ad033e074802880cf0f04206825906e2015c03380cd819a0422064c263072a0862060c4c1005102fe1a18028817b18ac01440b783d203fc1a840b383ea186c2e685b7020d02b60ca8028814f1a8c01440a386ba142a050c17b02de131400184e2813b066c01440938a62000c26e40918476116c100408186ce100420182c10c5d00b6016820108b2117203fc08b05b6108a03dc24f080901de22a802880eb0e4c014406f899a1a14265406b8a7a05bc291406986c60ef2028c3cf0bfd00a628080290cc100ee045803a805300a4280401f81fe096c00f40298052014201fc22101fe00fc0b24061880e19a2029c0f1078a03fa016c33d068204ec01640518a0e05dc280404986360e72014c17902f600a4275403b87ce12b2015c2cf0806098c290402980061322012c0290d01007e0c7845080370bac165830c8033113401580190a02006c01284a480370064280844d008200ac00d84410a620fcc00085230a520a24156851f004a028c225852d0696095400f8068804b01043058089004a11fc07f803b00920144034401f800201dc04e801f014e17b423f80f104850066220853107e6113434e841707ba05340a5843308fe0bc401e805f01f60062028c2510101006e0298051010601f400d405380a2020c03e847f0296010434e805480a31134154805100820874028803d008a1134154802b01f61404029847f04ca090c1e3867e80a703ec0a580e10246036409e85bc80a311340ac403787c60f541fa402b889600dc002832304ae00aa01bc441089a14c402980f708fe0534044869d008200dc05c844b0a5a095401c806100a201a2030c3230a5a095c37040538a620fcc191824308fe14dc22582568057087c13e847e8037006c23f402581120104166860b08fd006e3058500803301bc08a40018002005600a801b011e0a8c00c86c70c3e03ec07f84a500be083c06480330951006600d82a30675005600d808f047a000415180190d8d0006226801b07ee023c2f680030a36014c035848900fe0094013808309ce157403a855900f60a8c00a80330002111411e828b02c615a41f083cf07ba056c078802b0ac60dfc1cc844f066e068408283910cd60bd4279402b8c6e0c5423685cd067e0e6c21f81dd0ad5005600180908003000c00d805307ee023c2f6806b091201fc03d82a3007a11142b4802b0006006c03d82a300a600541fb808f0bda01ac24480830aba146c03a84450ad2069c2ac807f09ce009400f803d0aaa12ac04c810b03b2) (ReplayFast.packedGroup 6 0x9433c415381f6075a09bc621026d02be0db840f00c6161428d81a9017202d435680dd0512097c221856702b60eec0ec81f7034e054c1ba8411082a09b423680af03df02ec1b2415383b2097c3228485064e054c209868c83d700fc26d41e5820203ac0e14163850a058a012c0250505018e03180190ac5078e20183fa80c7018c294413382660c420f0c107061907761868017077d058e05d83c1081a09540b141d782e2059205ac0b50d59072e1318508836309d40f584750d35058e08080bb01a203dc0b1419f810206ba066c145019a07da0b1c0bb0355056613d86828287000c3114133802e061c1df82b30362041a066c08101ca024a025c14300b20334021c04101a1005e00b806f0096002411a81630086073431184390263073c0688255026610da068c17702ea017a05cc0190c95024621c86228087072c00c8158802f012c09881e3021e012c0ee80090172078400b8131046a0dd406881e5033e0adc16481b703ae0e6c1da811701f6014c02c848b01ba120c0d7842502da010c04841e58012005c1b7836d03af10e40eb41dd8172078411a82b303b9078e14280ff022d078605c800903b610e40efc4db02f614ba0edc13f039904c60ed8131039d076e05c823503b60b240eec163033f067c27941db8012072a05cc04b0012000c0e5804b000608d416480190171075e06e8092839700640d4404b846a00240be81cb09fa13b402584f70592058c23141cb8b0a05e40e584ee83a710e429741cb801214bc0e68439027d07060c0857c81ef04041ec80f301d6036c0a2409b810617f433c80f7013605a406e843d087e07040e4c567001215a20e0c5fd01ee020c33c809b02d210e406e409b81360662064c26500ee03220dac1b50381070e04b81830126072c04081f682bf024c0af81ae838300ac27941bf878e0f3c1fa81bd82e2017a090c163077d02e60b184f2809f02e402740a1824202820ddc2db014106d616f80a0816302c40504059884e01620d9c427075906c621382fc812710bc04941af8866024a0d5c43101250636178809283070d1c049417f85ee024a0bbc1b5012505d60d9809282e30704049416d8386024a0aec2f3012505461a48092828f06ac049413f8362024a09ac3a5012504461cf8092817702ec049410d8856024a083c42d01250416214809282030c5c04940f38812024a075c407012503961f8809281bb0fcc04940b5803202d2069c35f043d030e156851080cb0fa4259400b80ca002a05ac51b0aea05bc00040a78836029c16b814e814b002429640a382ba02d204fc07d014902661758092812b0fac10b830e803305dc00c408d83f204da010c02109a90206176809280c7018c0b78541000605e427c406382f6135a02ac26305520b24140403381860282016c0d306e500ae16880a0804305ec29140178dba15a2004c0bd002e00240928092802f002404984410012024c00b82cb047200b4031802100aa146c2ae855f01de025421080330142044415881f70ab201e428281d907fa051c2498179013e13c2010c0170596063400b802105ce015400482cb014200ac07780328057024c11c840303ee00ac03184410a3615742af855900f211bc077841b02f20f2c04040218042005a040c16d09e1015600b82e904ce0fdc02a803f011e0a8c14a40558012026435680550a3500b600b821501de020200bc009012602f409a80bd0012024c220802d0582092c00b808d09e20a140c1408d817a002404984410c8d00b60048093017a005c220831f06ca1a1a00bc009017a00b400b817700a9005e1c28009012608e410982d50a36028c00b8192805b02341bd80bd005a00ce1118032811b00b41278009012602f4160838b07860d8c019c00901261104343402d817a002404980330582084c1c5802d011a039412583bf00b2017406e40e5853a040206ec0090a0500b605e8009012600cc160838b04960f0c116810b0882018c016855880670024049821706f60204031808d088200cc2ac822d021600b628d80090126076418a8095014201e40728421058a09cc23684730b9a0dac2e586cd03b61ab406e809902de00b40fa800081cb01e40ec811102de152c1fe817b028e00fc2498000812b0b6c0c6408d88821572019c0090126018c01984410ab2060c1bd83bd04aa09140ec831508020dec1cd83a10cca017c0fa855f05de03941838293011a02540ba803e81cb106c1e383cd0522146c15186ac80c711042b1406185460f341e382ef0c29005e1bd821706320f9c0a84013879e0f7420d4009817a005c00482d70201002609f806109e6004400980090d69018600b82eb00430b2c185401781de005c030817f00371ab428d401780360c1400b80bb077d005e00d82ed00420ffc00d83010be215ec20780170ac605dc2d1401787fe0d9c0db801b055a026418085f105ce0ecc2ea83c708de07d40838479021a120c03180170d99006e09f83ff0036092c12a830701ca03ac21783b7074a17c402f83cd018a0414161817709e503ae1e380ea81cb0ffc2198435078e0edc2f8401b87fe039421981bf07e604fc186801b039103ae07785f081cb04fc0de81d307fe03cc09f83b301d609ac0bf803f055a0a8c229830d00360b1416b81af0026002400881d702e2171c1f980e50d4a0a3c1f3847b06be05f20b8c1bb02e1)) (q (ReplayFast.packedGroup 6 0x7e01d82a10102039428880d1008a00dc1ed80eb0522036c124801f035a0c22019c43b007600cc093403b888a00ec014c0290a5d00ee22281de805300a431c4033812601c2015c4ef014601aa00fc3d907920282005c02b0016007c0198584805702f4005801f006600ac2c2403386ae046a015c00b03b6007c0058003087218ea00fc01b003e00aa016c3cf029a01dc044402b801608840e0810701fe04140548116803f002c00f81c080170124005802d021e0404045805d00ea00ac20d82cb014d00be045805d025209c2016c00b017a0492005c4ef0122002c03780430171008e041803a801713bc005852f009200bc0168032801713bc082800b0882146c0248085019e00bc037811f01e2001c02080fd017e02c402f806103ee051401181b3042e025c01f402381060304011402f805201ba015c085030603ac04b802a805b00bc036402b805a00aa038c24f01060f0a036c06d0792021405d810901ed01b6080808501760332024c6af09de10fc021806e8047002c08280cf021a00fc08b8023042e04da01fc02900160414086800703d900ee04f80230271002e005806d007600fc024810f02f901b6005810f0aee00fe05e800b80da002c057803e80db002c03681da8057079407d802a8017002c03680b90ca6040401f8011010a041404c80cf012a047c08b826301e6010407e80f907ca034402f821b00e601c40bf80ca80db01b401f80e3015f002c057811b0cd902be005803f014619b2036c0e3001600fc00184390c7101260458049032500fe037806d007e05ec01dc08b002200ec057814b0206037c06b81cb063900ee042807501da08840ea847f029a00ea036c00b00de01b40bd800a80db04ac03684c680fb01f407a40e38872177c00540958022025407180b2800306c400040c98192000203fc07f0001046e0b38000801b0034000411583420002024c0490001028e0518000822705240004015802a0002067c0cf0001007e00f8000805300a4000407780ee000203ac0750001043e0898000821b058400040ed81da0002085c18b0001037e06f800081a7034c000403b80760002045c08b0001042609e8000820f07a4000410584fe0002042c085000103ee0fd800081e30d34000402f805e0002063c0c70001039e0cb800081c7065400040d583220002062c18f0001030e34f8000817f12ec00040b786fe0002059c609000102c63478000815f061400040a982d60002052c239000102861728000813f02fc000409d8972000204cc617000100e601c8000812f05cc0004095866a0002049c35d0001023e0f3800081130cdc000408786320002041c10f000101f61af800080bb0f9c00040358a720002008c3eb0001002e078800b010600041f5805d0a5e00d40008221010a0fac017809501c6043c19781f701da0eac23a83af00fa02242ee82bf0021020e265818100db0004110801f016d002e34284cb0a2e039c28b800b0946010e000827f019e047c02181cc8017145c251800107d6033c08d819d069a03e4005843f00a9017614f808f013e0e3c307400180ba0002031c0bd0c450006036800103d6020c0bd80928003000421c8063010e01a60bc8068812702942974063810e000421c8069012605bc0314093800602f427e40878002110404184390391020e21e80008037006400d406d88720002034c0bd0a5d018e05e854680bb10fc000404581ca03cc0ae81ae806b110c296400b80fa020c23f400180021114005402b8202025c0c181c680030004015852f004e14bc0bc814309f900ae05e8000804f05ec26d402582ae073a000c01900ba1614005806300da146c35680f50a3603bc317810b0daa14d400080dd051200ac01281b707d2009a012c1ef058e01e423680b30b9a1564022836300d2009408e402b81ba03bc31780a1084206d4015803480db1124005405d8032002c029c4450ad10136050841d083e00ac1944035822206ac049816d05f1009e20d85e1022206ac049816d0069002e013800b013a073c00540278016076c0138622806f03940cf4027804e07340054027806e002c068802702ee05d409f8147010e058c12a81dd030e0c34082810d0222005c111805300da073c026805c80a70b2413c82d3029d01360208053086e0fb4026812f029e045415a80d50211021e019802680db0a8c03740378016009c0838099027e1a1401b405d80660ac412a8132806f002c01b803280a70aa4036403781a209541df813b024204c43534033888603d2013c00b03b613ba005c019001500961cd8052802703740a9400b8b0a00942b4862f0a3602e4356800b036e0d9c04d82a90151002e01285690a3602e406e86ad016a18bc2c280630026156400581af018605b40de400b804a15a428d86ad00c6161405c80b500261564156800b00f218bc0c6809908d6009c20d850f037d009e1738045055a0b14181826f094e07cc013820c8027146c005807901ba18bc0fe8613016611b407f861b0486070c0dc8013012606bc0a8816d00be01040c481990911004e12f80dd05ce0264146846b010e004c0b4400b801218bc05081bb034a10841e783c7079a11ac0aa80990586057c04981af06160c3405880c502a20ab400581c5006603fc2ed40258a361ab428d80af0b0a0aa405c80dd013608ac02b805d01f605c40df8165006e) (q (ReplayFast.packedGroup 4 0x31c008805500a202cc055822b0da5004e00d800309e2004c00bc09b0d5d004e00185690886000c00d84f100020aa4357822b0ad201f400386790872004a000c0030aea112400180d90032000c22284f10ad2007400180830116005c05281e301ba17840008087019200b404e400d80160ecc03e808301aa039c1de822700b2003402b8119040e096200dc0030035007600583b300fa004404180e701aa033c062808f022a0ef412c805700b1005e00186d2801b00dc00540038006076c031801d0006110c277807d01ea07340688255001a0f0400b81e08007000c21c80688007007400f843d017a068c010800b010601f407380250006033c003811304aa045c027808c803f10f400f4021887213f200fc01f003a10e40d18009004d007e00e843d034600240e9401d889202f421f81db01d21a4421f801d09de002c00f807d039a019c088804a803b0084135801d0381008607483b100420704041801f00fa033c07380350216096200ec01f01ea01f406780d5004600e408b801d015a011c01881ec8047007c06780f500fa008a00fc0bd0056007c014402b83be007e01984390056110c005801f007500ae13581db005500ee02d803f00760ab401283bb049e024c10581870566197a01fc52d02f2068a01bc14100b100ce01981db00dd) (ReplayFast.packedGroup 3 0xc80030d0e002c001800100360044003808b00ba146c03a80cf000a01fc03c80b50d5e00242ac81f5005e106c16281b90cb602dc23681ed02b2186c01e84be8013005400d400588920012003c003000a110c2b440058006004c02e80d90032146c003800f000a048c0c9808b00ba0134077800900fa035406780e7022a17d41de819b001a04d4027812c8027006400186870006001c00280d90026000406a807b01cd004e0018052800f006400180d900261a1c00d807d01aa034c00381d08027000c35740118002000c0db40018032000c2ba801b000613c400980170036000c00082a905aa0194061848901c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477551 : (runProg 5 (evenMask 217) (s2477551,get4 s2477551 0) p2477551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h58 h60 h64 h80 h88 h90 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u28 Z3059 28) 60) 64)
  have u52 := (R u64 (R u60 (R u28 Z3070 28) 60) 64)
  have u44 := (R u64 (R u60 (R u28 Z3071 28) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477551 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1842 u44 44) u52 52),(R u121 Z3136 121),(R (R u1 Z18 1) u5 5)⟩,⟨Z479,Z2166,Z3775,Z479⟩,⟨Z954,Z2462,(R (R Z3999 u22 22) u90 90),Z954⟩,⟨(R u60 (R u28 Z1414 28) 60),Z2786,Z4112,(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨(R u65 Z67 65),(R u101 (R Z1904 u69 69) 101),(R Z3208 u128 128),(R u65 Z67 65)⟩,⟨Z587,Z2254,Z3900,Z587⟩,⟨Z1023,(R u121 Z2532 121),(R Z4024 u90 90),Z1023⟩,⟨(R Z1547 u90 90),Z2836,Z4152,(R Z1547 u90 90)⟩⟩,⟨⟨Z184,(R u101 (R u71 Z1999 71) 101),(R u64 (R u60 Z3271 60) 64),Z184⟩,⟨Z698,(R u101 Z2322 101),Z3936,Z698⟩,⟨(R u71 Z1174 71),(R (R Z2618 u52 52) u59 59),Z4044,(R u71 Z1174 71)⟩,⟨Z1597,(R (R Z2910 u88 88) u128 128),Z1597,Z1597⟩⟩,⟨⟨Z334,(R u121 Z2093 121),Z3589,Z334⟩,⟨Z891,Z2378,(R Z3962 u90 90),Z891⟩,⟨Z1386,Z2689,Z4072,Z1386⟩,⟨Z1752,(R u121 Z2943 121),Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1861,(R u121 Z3143 121),(R u65 Z23 65)⟩,⟨Z522,Z2170,Z3784,Z522⟩,⟨Z969,(R Z2482 u128 128),(R Z4004 u22 22),Z969⟩,⟨Z1501,Z2792,Z4125,Z1501⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1933 101),Z3252,(R u65 Z71 65)⟩,⟨(R (R Z597 u80 80) u92 92),Z2262,Z3908,(R (R Z597 u80 80) u92 92)⟩,⟨(R Z1070 u69 69),(R (R Z2565 u52 52) u58 58),(R Z4028 u90 90),(R Z1070 u69 69)⟩,⟨Z1580,Z2850,Z4158,Z1580⟩⟩,⟨⟨Z285,Z2048,(R u64 (R u60 Z3281 60) 64),Z285⟩,⟨(R u71 Z751 71),Z2356,(R Z3941 u22 22),(R u71 Z751 71)⟩,⟨(R u121 Z1274 121),Z2642,Z4049,(R u121 Z1274 121)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R u121 Z2931 121),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R u121 Z2106 121),Z3658,(R (R Z386 u80 80) u88 88)⟩,⟨Z903,Z2409,Z3979,Z903⟩,⟨(R Z1391 u92 92),(R u37 Z2703 37),Z4077,(R Z1391 u92 92)⟩,⟨Z1757,(R u121 Z2978 121),Z1757,Z1757⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1889 101),(R u64 Z3160 64),(R u65 Z32 65)⟩,⟨Z531,Z2217,Z3830,Z531⟩,⟨Z1000,(R (R Z2487 u80 80) u128 128),(R Z4012 u22 22),Z1000⟩,⟨Z1512,Z2796,Z4136,Z1512⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 Z1937 101),(R Z3259 u128 128),(R u71 (R u65 Z125 65) 71)⟩,⟨Z635,(R Z2273 u124 124),Z3916,Z635⟩,⟨Z1120,Z2589,(R Z4033 u90 90),Z1120⟩,⟨Z1586,Z2858,Z4164,Z1586⟩⟩,⟨⟨(R Z298 u69 69),Z2055,Z3321,(R Z298 u69 69)⟩,⟨(R u65 Z847 65),Z2365,Z3947,(R u65 Z847 65)⟩,⟨(R u28 Z1290 28),Z2646,Z4063,(R u28 Z1290 28)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z2935 121),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z2141 u44 44) u58 58),Z3710,(R u65 Z427 65)⟩,⟨Z917,Z2418,Z3984,Z917⟩,⟨(R u60 (R u28 Z1401 28) 60),(R u101 Z2736 101),Z4088,(R u60 (R u28 Z1401 28) 60)⟩,⟨Z1763,(R u121 Z3037 121),Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1895 101),Z3203,(R u65 Z63 65)⟩,⟨Z546,Z2221,Z3875,Z546⟩,⟨(R Z1019 u88 88),(R u121 Z2519 121),(R Z4018 u90 90),(R Z1019 u88 88)⟩,⟨Z1540,Z2802,Z4145,Z1540⟩⟩,⟨⟨Z162,(R u101 Z1941 101),(R u64 (R u60 Z3265 60) 64),Z162⟩,⟨Z652,(R u101 Z2313 101),Z3926,Z652⟩,⟨(R Z1128 u88 88),Z2593,Z4038,(R Z1128 u88 88)⟩,⟨Z1591,Z2891,Z1591,Z1591⟩⟩,⟨⟨(R u71 Z327 71),Z2059,Z3357,(R u71 Z327 71)⟩,⟨Z859,Z2370,Z3956,Z859⟩,⟨Z1379,Z2680,Z4067,Z1379⟩,⟨Z1726,(R u121 Z2939 121),Z1726,Z1726⟩⟩,⟨⟨Z459,Z2155,Z3718,Z459⟩,⟨Z947,Z2430,Z3993,Z947⟩,⟨(R u60 (R u28 Z1409 28) 60),Z2780,Z4096,(R u60 (R u28 Z1409 28) 60)⟩,⟨Z1814,Z3105,Z1814,Z1814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1844 u44 44) u52 52),(R u121 Z3137 121),(R u65 Z19 65)⟩,⟨Z481,Z2167,Z3776,Z481⟩,⟨Z958,Z2463,(R Z4000 u22 22),Z958⟩,⟨Z1447,Z2788,Z4113,Z1447⟩⟩,⟨⟨(R u65 Z68 65),(R u37 Z1908 37),Z3209,(R u65 Z68 65)⟩,⟨(R (R Z593 u80 80) u92 92),Z2256,(R Z3902 u22 22),(R (R Z593 u80 80) u92 92)⟩,⟨Z1050,Z2541,(R Z4025 u90 90),Z1050⟩,⟨(R Z1549 u90 90),Z2837,Z4154,(R Z1549 u90 90)⟩⟩,⟨⟨Z186,(R u101 (R u71 Z2000 71) 101),(R u64 (R u60 Z3275 60) 64),Z186⟩,⟨(R Z704 u80 80),Z2325,Z3938,(R Z704 u80 80)⟩,⟨(R u71 Z1175 71),Z2627,Z4045,(R u71 Z1175 71)⟩,⟨Z1598,(R (R Z2911 u88 88) u128 128),Z1598,Z1598⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z2096 121),Z3613,(R u7 Z341 7)⟩,⟨Z894,Z2380,Z3963,Z894⟩,⟨(R Z1388 u92 92),Z2692,Z4073,(R Z1388 u92 92)⟩,⟨Z1753,(R u121 Z2944 121),Z1753,Z1753⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1865,(R u121 Z3144 121),(R u65 Z25 65)⟩,⟨Z525,(R (R Z2191 u44 44) u59 59),Z3786,Z525⟩,⟨Z970,(R (R Z2484 u80 80) u128 128),(R Z4007 u22 22),Z970⟩,⟨Z1503,Z2793,Z4129,Z1503⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u101 Z1934 101),Z3255,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z598 u80 80) u92 92),Z2264,Z3909,(R (R Z598 u80 80) u92 92)⟩,⟨(R Z1073 u69 69),Z2574,(R Z4029 u90 90),(R Z1073 u69 69)⟩,⟨Z1583,Z2855,Z4160,Z1583⟩⟩,⟨⟨Z287,Z2051,(R u64 (R u60 Z3282 60) 64),Z287⟩,⟨(R Z754 u80 80),Z2358,(R Z3942 u90 90),(R Z754 u80 80)⟩,⟨(R u121 Z1276 121),Z2643,Z4050,(R u121 Z1276 121)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R u121 Z2932 121),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩⟩,⟨⟨Z387,Z2117,Z3696,Z387⟩,⟨Z906,Z2411,(R Z3980 u22 22),Z906⟩,⟨(R Z1392 u92 92),(R u37 Z2712 37),Z4078,(R Z1392 u92 92)⟩,⟨Z1758,(R u121 Z2980 121),Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 Z1890 101),(R u64 Z3161 64),(R u65 Z33 65)⟩,⟨Z535,Z2218,Z3833,Z535⟩,⟨Z1012,Z2488,(R Z4013 u22 22),Z1012⟩,⟨Z1519,Z2797,Z4138,Z1519⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 Z1938 101),(R Z3260 u128 128),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z646 u69 69),(R u101 Z2304 101),Z3920,(R Z646 u69 69)⟩,⟨Z1122,Z2590,Z4034,Z1122⟩,⟨Z1588,Z2859,Z4167,Z1588⟩⟩,⟨⟨(R u71 Z319 71),Z2056,Z3322,(R u71 Z319 71)⟩,⟨(R u65 Z849 65),Z2366,Z3948,(R u65 Z849 65)⟩,⟨(R u28 Z1291 28),Z2674,Z4064,(R u28 Z1291 28)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z2936 121),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z2143 u44 44) u58 58),Z3712,(R u65 Z430 65)⟩,⟨Z938,Z2420,Z3986,Z938⟩,⟨(R u60 (R u28 Z1403 28) 60),Z2748,Z4090,(R u60 (R u28 Z1403 28) 60)⟩,⟨Z1765,(R u121 Z3038 121),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1898 101),(R Z3205 u128 128),(R u65 Z64 65)⟩,⟨Z574,Z2222,Z3876,Z574⟩,⟨(R Z1020 u92 92),(R u121 Z2523 121),(R Z4019 u90 90),(R Z1020 u92 92)⟩,⟨Z1541,Z2806,Z4146,Z1541⟩⟩,⟨⟨Z179,(R u37 (R u7 Z1962 7) 37),(R u64 Z3266 64),Z179⟩,⟨Z684,(R u101 Z2316 101),Z3928,Z684⟩,⟨(R u7 Z1148 7),Z2594,Z4040,(R u7 Z1148 7)⟩,⟨Z1592,(R Z2906 u128 128),Z1592,Z1592⟩⟩,⟨⟨(R u71 Z328 71),Z2060,Z3359,(R u71 Z328 71)⟩,⟨Z864,Z2371,Z3958,Z864⟩,⟨Z1381,Z2683,Z4069,Z1381⟩,⟨Z1728,(R u121 Z2940 121),Z1728,Z1728⟩⟩,⟨⟨Z467,Z2161,Z3721,Z467⟩,⟨Z948,Z2432,Z3995,Z948⟩,⟨(R u60 (R u28 Z1410 28) 60),Z2781,Z4100,(R u60 (R u28 Z1410 28) 60)⟩,⟨Z1817,(R u57 Z3112 57),Z1817,Z1817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1856,(R u121 Z3138 121),(R u65 Z21 65)⟩,⟨(R Z491 u90 90),Z2168,Z3780,(R Z491 u90 90)⟩,⟨Z961,Z2466,(R Z4001 u22 22),Z961⟩,⟨Z1468,Z2790,Z4115,Z1468⟩⟩,⟨⟨(R u65 Z69 65),(R u37 Z1913 37),(R Z3210 u128 128),(R u65 Z69 65)⟩,⟨(R (R Z595 u80 80) u92 92),Z2258,(R Z3904 u90 90),(R (R Z595 u80 80) u92 92)⟩,⟨Z1056,Z2548,(R Z4026 u90 90),Z1056⟩,⟨(R Z1551 u90 90),Z2841,Z4156,(R Z1551 u90 90)⟩⟩,⟨⟨Z187,Z2011,(R u64 (R u60 Z3276 60) 64),Z187⟩,⟨(R u71 Z745 71),Z2329,Z3939,(R u71 Z745 71)⟩,⟨Z1235,Z2630,Z4046,Z1235⟩,⟨Z1600,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1600,Z1600⟩⟩,⟨⟨(R u71 Z364 71),(R u121 Z2100 121),Z3652,(R u71 Z364 71)⟩,⟨Z897,Z2381,Z3964,Z897⟩,⟨(R Z1389 u92 92),(R Z2694 u124 124),Z4074,(R Z1389 u92 92)⟩,⟨Z1754,(R u121 Z2945 121),Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1866,(R u121 Z3149 121),(R u65 Z26 65)⟩,⟨Z526,(R (R Z2193 u44 44) u59 59),Z3789,Z526⟩,⟨Z973,(R (R Z2485 u80 80) u128 128),(R Z4008 u22 22),Z973⟩,⟨Z1506,Z2794,Z4131,Z1506⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 Z1935 101),Z3257,(R u7 (R u1 Z100 1) 7)⟩,⟨Z605,Z2267,Z3910,Z605⟩,⟨(R Z1075 u69 69),Z2580,(R Z4030 u90 90),(R Z1075 u69 69)⟩,⟨Z1584,Z2856,Z4161,Z1584⟩⟩,⟨⟨Z289,Z2053,(R u64 (R u60 Z3283 60) 64),Z289⟩,⟨(R u65 Z840 65),Z2359,Z3943,(R u65 Z840 65)⟩,⟨(R u121 Z1277 121),Z2644,Z4052,(R u121 Z1277 121)⟩,⟨(R (R (R (R Z1657 u80 80) u88 88) u92 92) u128 128),(R u121 Z2933 121),(R (R (R (R Z1657 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1657 u80 80) u88 88) u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z2138 u44 44) u58 58),Z3707,(R u65 Z415 65)⟩,⟨Z909,Z2414,(R Z3981 u90 90),Z909⟩,⟨Z1393,(R u101 Z2729 101),Z4080,Z1393⟩,⟨Z1760,(R (R Z2998 u90 90) u124 124),Z1760,Z1760⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1891 101),(R u64 Z3172 64),(R (R u65 Z34 65) u69 69)⟩,⟨Z538,Z2219,Z3861,Z538⟩,⟨(R (R Z1017 u88 88) u92 92),(R u57 Z2490 57),(R Z4016 u22 22),(R (R Z1017 u88 88) u92 92)⟩,⟨Z1528,Z2798,Z4139,Z1528⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 Z1939 101),(R Z3261 u128 128),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z647 u69 69),(R u101 Z2307 101),Z3922,(R Z647 u69 69)⟩,⟨(R Z1123 u88 88),Z2591,Z4035,(R Z1123 u88 88)⟩,⟨Z1589,Z2886,Z1589,Z1589⟩⟩,⟨⟨(R u71 Z320 71),Z2057,Z3337,(R u71 Z320 71)⟩,⟨(R u65 Z851 65),Z2367,Z3951,(R u65 Z851 65)⟩,⟨(R Z1313 u58 58),Z2676,Z4065,(R Z1313 u58 58)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z2937 121),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z436,Z2148,Z3713,Z436⟩,⟨Z944,Z2421,Z3989,Z944⟩,⟨(R u60 (R u28 Z1404 28) 60),Z2753,Z4092,(R u60 (R u28 Z1404 28) 60)⟩,⟨Z1773,(R u121 Z3040 121),Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1899 101),(R Z3206 u128 128),(R u65 Z65 65)⟩,⟨Z576,Z2250,Z3881,Z576⟩,⟨(R (R Z1021 u88 88) u92 92),(R u121 Z2525 121),(R Z4021 u90 90),(R (R Z1021 u88 88) u92 92)⟩,⟨Z1542,Z2833,Z4148,Z1542⟩⟩,⟨⟨Z181,(R u101 (R u71 Z1988 71) 101),(R u64 (R u60 Z3269 60) 64),Z181⟩,⟨Z695,(R u101 Z2317 101),Z3930,Z695⟩,⟨(R u71 Z1167 71),(R (R Z2615 u52 52) u59 59),Z4041,(R u71 Z1167 71)⟩,⟨Z1594,(R (R Z2907 u88 88) u128 128),Z1594,Z1594⟩⟩,⟨⟨(R u71 Z330 71),Z2061,Z3505,(R u71 Z330 71)⟩,⟨Z873,Z2372,Z3959,Z873⟩,⟨Z1384,Z2685,Z4070,Z1384⟩,⟨Z1749,(R u121 Z2941 121),Z1749,Z1749⟩⟩,⟨⟨Z470,Z2164,Z3756,Z470⟩,⟨Z950,Z2434,Z3997,Z950⟩,⟨(R u60 (R u28 Z1412 28) 60),Z2783,Z4102,(R u60 (R u28 Z1412 28) 60)⟩,⟨Z1818,(R u57 Z3118 57),Z1818,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1857,(R u121 Z3142 121),(R u65 Z22 65)⟩,⟨Z493,Z2169,Z3782,Z493⟩,⟨Z964,Z2472,(R Z4002 u22 22),Z964⟩,⟨Z1499,Z2791,Z4121,Z1499⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1932 101),Z3211,(R u65 Z70 65)⟩,⟨(R Z596 u92 92),Z2260,Z3906,(R Z596 u92 92)⟩,⟨Z1062,(R (R Z2562 u52 52) u58 58),(R Z4027 u90 90),Z1062⟩,⟨Z1553,Z2843,Z4157,Z1553⟩⟩,⟨⟨Z189,Z2035,(R u64 (R u60 Z3277 60) 64),Z189⟩,⟨(R u71 Z746 71),Z2342,Z3940,(R u71 Z746 71)⟩,⟨(R u57 Z1242 57),Z2641,Z4048,(R u57 Z1242 57)⟩,⟨Z1603,(R u121 Z2930 121),Z1603,Z1603⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z2102 121),Z3656,(R u71 Z367 71)⟩,⟨Z902,Z2382,Z3965,Z902⟩,⟨(R Z1390 u92 92),(R Z2697 u124 124),Z4075,(R Z1390 u92 92)⟩,⟨Z1755,(R u121 Z2977 121),Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1868,Z3158,(R u65 Z31 65)⟩,⟨Z529,(R (R Z2194 u44 44) u59 59),Z3813,Z529⟩,⟨Z999,(R (R Z2486 u80 80) u128 128),(R Z4010 u22 22),Z999⟩,⟨Z1507,Z2795,Z4135,Z1507⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 Z1936 101),(R Z3258 u128 128),(R u71 (R u65 Z115 65) 71)⟩,⟨Z626,(R Z2270 u124 124),Z3914,Z626⟩,⟨Z1119,Z2588,(R Z4032 u90 90),Z1119⟩,⟨Z1585,Z2857,Z4163,Z1585⟩⟩,⟨⟨(R Z295 u69 69),Z2054,Z3319,(R Z295 u69 69)⟩,⟨(R u65 Z845 65),Z2361,Z3945,(R u65 Z845 65)⟩,⟨(R Z1282 u90 90),Z2645,Z4055,(R Z1282 u90 90)⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u92 92) u128 128),(R u121 Z2934 121),(R (R (R (R Z1658 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z2140 u44 44) u58 58),Z3708,(R u65 Z422 65)⟩,⟨(R Z915 u90 90),Z2415,Z3982,(R Z915 u90 90)⟩,⟨(R u60 (R u28 Z1398 28) 60),(R u101 Z2734 101),Z4086,(R u60 (R u28 Z1398 28) 60)⟩,⟨Z1761,(R u121 Z3036 121),Z1761,Z1761⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1892 101),(R Z3183 u58 58),(R u1 Z43 1)⟩,⟨Z545,Z2220,Z3868,Z545⟩,⟨(R (R Z1018 u88 88) u92 92),(R u121 Z2516 121),(R Z4017 u90 90),(R (R Z1018 u88 88) u92 92)⟩,⟨Z1535,Z2799,Z4143,Z1535⟩⟩,⟨⟨Z141,(R u101 Z1940 101),(R Z3262 u128 128),Z141⟩,⟨(R Z649 u69 69),(R u101 Z2310 101),Z3924,(R Z649 u69 69)⟩,⟨(R Z1125 u88 88),Z2592,Z4037,(R Z1125 u88 88)⟩,⟨Z1590,Z2888,Z1590,Z1590⟩⟩,⟨⟨(R u71 Z321 71),Z2058,Z3352,(R u71 Z321 71)⟩,⟨(R u65 Z853 65),Z2369,Z3954,(R u65 Z853 65)⟩,⟨Z1378,Z2677,Z4066,Z1378⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z2938 121),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z440,Z2154,Z3716,Z440⟩,⟨Z945,Z2424,Z3990,Z945⟩,⟨(R u60 (R u28 Z1407 28) 60),(R Z2777 u22 22),Z4094,(R u60 (R u28 Z1407 28) 60)⟩,⟨Z1813,(R u121 Z3041 121),Z1813,Z1813⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u101 Z1901 101),(R Z3207 u128 128),(R u65 Z66 65)⟩,⟨Z581,Z2253,Z3896,Z581⟩,⟨(R (R Z1022 u88 88) u92 92),(R u121 Z2529 121),(R Z4022 u90 90),(R (R Z1022 u88 88) u92 92)⟩,⟨Z1546,Z2834,Z4151,Z1546⟩⟩,⟨⟨Z183,(R u101 (R u71 Z1997 71) 101),(R u64 (R u60 Z3270 60) 64),Z183⟩,⟨Z697,(R u101 Z2320 101),Z3932,Z697⟩,⟨(R u71 Z1169 71),(R (R Z2616 u52 52) u59 59),Z4043,(R u71 Z1169 71)⟩,⟨Z1595,(R (R Z2909 u88 88) u128 128),Z1595,Z1595⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z2067 57),Z3569,(R u71 (R Z333 u69 69) 71)⟩,⟨Z884,Z2375,Z3960,Z884⟩,⟨Z1385,Z2686,Z4071,Z1385⟩,⟨Z1750,(R u121 Z2942 121),Z1750,Z1750⟩⟩,⟨⟨Z477,Z2165,Z3763,Z477⟩,⟨Z952,Z2435,Z3998,Z952⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2784,Z4110,(R u60 (R u28 Z1413 28) 60)⟩,⟨(R (R Z1839 u44 44) u52 52),(R u121 Z3132 121),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2477551 ok2477551)
