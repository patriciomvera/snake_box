import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2249378 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 1925325) (lf 974951) (lf 131954281152576)) (node (lf 2214846487) (lf 5839167561) (lf 141304224555201) (lf 138554572243056)) (node (lf 7449600047) (lf 1153045214564942032) (lf 3277149) (lf 7449600047)) (node (lf 69823350956079) (lf 68726792429645) (lf 100066027552796) (lf 69823350956079))) (node (node (lf 647199) (lf 1695823) (lf 8523849851) (lf 117661166649416)) (node (lf 35736342732817) (lf 1810525) (lf 3211535) (lf 35736342732817)) (node (lf 62126769446957) (lf 1603340847951945796) (lf 3244399) (lf 62126769446957)) (node (lf 7084410014100092207262) (lf 140203907735787) (lf 12482723884) (lf 7084410014100092207262))) (node (node (lf 14027202705) (lf 123709085524113) (lf 2072701) (lf 15436734566)) (node (lf 1368103) (lf 139103322218653) (lf 3309863) (lf 1368103)) (node (lf 93696104730989123407855654) (lf 9076870067985174806694) (lf 3424633) (lf 93696104730989123407855654)) (node (lf 55531042054213) (lf 13577312605488510992464) (lf 12214362166) (lf 55531042054213))) (node (node (lf 1310870) (lf 5704933445) (lf 14093884494345342271550) (lf 126458199326806)) (node (lf 58826892337187) (lf 123710025162911) (lf 3522875) (lf 58826892337187)) (node (lf 16845889723) (lf 7449960547) (lf 3473791) (lf 16845889723)) (node (lf 128106595147973) (lf 974947) (lf 116560715481146) (lf 128106595147973)))) (node (node (node (lf 581639) (lf 128657491869900) (lf 8523800663) (lf 1695811)) (node (lf 6375596059) (lf 794709) (lf 1157563658807279808) (lf 6375596059)) (node (lf 11745452199) (lf 1153045214564843680) (lf 3342687) (lf 11745452199)) (node (lf 69823216705567) (lf 139104396091627) (lf 109961632350236) (lf 69823216705567))) (node (node (lf 1433745) (lf 909391) (lf 8523833451) (lf 131954818023496)) (node (lf 12953329823) (lf 68725987057693) (lf 3326223) (lf 12953329823)) (node (lf 12953460911) (lf 108203214782563847118798886) (lf 3342703) (lf 12953460911)) (node (lf 11806208975238511067168) (lf 140203907735727) (lf 647212) (lf 11806208975238511067168))) (node (node (lf 46731190509573) (lf 8855378520966094717072) (lf 208915598770268) (lf 16913129596)) (node (lf 15503581351) (lf 9298167940976811278492) (lf 3522861) (lf 15503581351)) (node (lf 93696104730988573316399126) (lf 57731273498697) (lf 3187075) (lf 93696104730988573316399126)) (node (lf 13691846853) (lf 132507192107217) (lf 116560447045686) (lf 13691846853))) (node (node (lf 32437673631771) (lf 14765695186) (lf 9445881521099734106302) (lf 15033204832)) (node (lf 15704899755) (lf 9371954918371161129118) (lf 3440961) (lf 15704899755)) (node (lf 2072763) (lf 16846266603) (lf 12214255623) (lf 2072763)) (node (lf 936859236700815496) (lf 1007667) (lf 126456320278586) (lf 936859236700815496)))) (node (node (node (lf 1646729) (lf 14027432133) (lf 17114783959) (lf 819267)) (node (lf 12819112095) (lf 6376104027) (lf 3285391) (lf 12819112095)) (node (lf 16040452263) (lf 6778806307) (lf 3391845) (lf 16040452263)) (node (lf 140200686117039) (lf 138554573168844) (lf 117658213859356) (lf 140200686117039))) (node (node (lf 113261375897744) (lf 1958095) (lf 16980599019) (lf 14228774996)) (node (lf 15100813469) (lf 123709890978005) (lf 3277083) (lf 15100813469)) (node (lf 16174817457) (lf 135805726941383) (lf 3457393) (lf 16174817457)) (node (lf 1441187618644951072) (lf 8855513644349823500462) (lf 15033172012) (lf 1441187618644951072))) (node (node (lf 1499287) (lf 14430150867) (lf 17249050845) (lf 123159530176596)) (node (lf 1368201) (lf 69825498701911) (lf 3309873) (lf 1368201)) (node (lf 135252682399894) (lf 7047258185) (lf 3416479) (lf 135252682399894)) (node (lf 98530627489893313900199942) (lf 132507057660081) (lf 126456051843126) (lf 98530627489893313900199942))) (node (node (lf 12550643867) (lf 6376054807) (lf 9408965512754617893054) (lf 139653010145376)) (node (lf 1351139265060642828) (lf 6510338081) (lf 3227975) (lf 1351139265060642828)) (node (lf 138551351525532) (lf 9224444023324234498218) (lf 14362001415) (lf 138551351525532)) (node (lf 647245) (lf 2023651) (lf 109964048269376) (lf 647245)))) (node (node (node (lf 10470162573) (lf 15906480325) (lf 16577650871) (lf 17046683715)) (node (lf 14966841503) (lf 16846135515) (lf 3416479) (lf 14966841503)) (node (lf 35737416622125) (lf 13134568226422340206660) (lf 3424615) (lf 35737416622125)) (node (lf 140200551866543) (lf 69826572574767) (lf 131951865233436) (lf 140200551866543))) (node (node (lf 10805715081) (lf 132505178579145) (lf 17114816731) (lf 15034081376)) (node (lf 123708011454609) (lf 123709890928845) (lf 3277089) (lf 123708011454609)) (node (lf 3691405347) (lf 9076870068535266394278) (lf 3424627) (lf 3691405347)) (node (lf 17248559265) (lf 62129856946281) (lf 16912449580) (lf 17248559265))) (node (node (lf 14429905047) (lf 1761491) (lf 14093884496544902529118) (lf 138552693194836)) (node (lf 1908913) (lf 123710025195735) (lf 3522871) (lf 1908913)) (node (lf 11585104751532957909034) (lf 15638257865) (lf 3359103) (lf 11585104751532957909034)) (node (lf 126458200178887) (lf 9445818464107209818288) (lf 105565599039546) (lf 126458200178887))) (node (node (lf 10478164980977407000588) (lf 1108007568553951382) (lf 141304358904001) (lf 17046683748)) (node (lf 7449485359) (lf 123710025212113) (lf 3293515) (lf 7449485359)) (node (lf 69823350956091) (lf 68727060930661) (lf 16107044871) (lf 69823350956091)) (node (lf 876635) (lf 1859795) (lf 117660629778496) (lf 876635))))) (node (node (node (node (lf 4630618117) (lf 1794255) (lf 974935) (lf 138551351017536)) (node (lf 4228128799) (lf 712789) (lf 141303419248833) (lf 139654083887216)) (node (lf 11879702699) (lf 1013431976714698912) (lf 3277151) (lf 11879702699)) (node (lf 69823350956063) (lf 68726792429613) (lf 102265050841116) (lf 69823350956063))) (node (node (lf 647215) (lf 663631) (lf 8389615723) (lf 123158724870216)) (node (lf 53330676293661) (lf 68725987057755) (lf 3244303) (lf 53330676293661)) (node (lf 62125695672337) (lf 1892455) (lf 3260783) (lf 62125695672337)) (node (lf 9371810785588751483038) (lf 132507192090799) (lf 12885426220) (lf 9371810785588751483038))) (node (node (lf 7674638256168252833928) (lf 132505178546321) (lf 1711436586065690716) (lf 16107044943)) (node (lf 56628540137507) (lf 139103053717709) (lf 3326247) (lf 56628540137507)) (node (lf 93696104730989123407855638) (lf 1908841) (lf 3449251) (lf 93696104730989123407855638)) (node (lf 55531042086981) (lf 13577312605488510992432) (lf 109963377180726) (lf 55531042086981))) (node (node (lf 1228936) (lf 6241820741) (lf 140204310388927) (lf 131955757547606)) (node (lf 58827831877675) (lf 140202833862815) (lf 3350935) (lf 58827831877675)) (node (lf 1126004372998013082) (lf 7449960491) (lf 3539327) (lf 1126004372998013082)) (node (lf 110514274869385) (lf 974931) (lf 117660227125306) (lf 110514274869385)))) (node (node (node (lf 1187977) (lf 6241787981) (lf 8523800631) (lf 14227767363)) (node (lf 6375596055) (lf 696393) (lf 3195139) (lf 6375596055)) (node (lf 12819226795) (lf 1153045214430625952) (lf 3490145) (lf 12819226795)) (node (lf 140200686117051) (lf 139104396091597) (lf 10469629980) (lf 140200686117051))) (node (node (lf 1433759) (lf 1712335) (lf 8523833435) (lf 138551887888456)) (node (lf 15100813471) (lf 68725718556701) (lf 3162391) (lf 15100813471)) (node (lf 16174686383) (lf 108203214755541699262988326) (lf 3375473) (lf 16174686383)) (node (lf 1441187619047669808) (lf 140203773485287) (lf 1695788) (lf 1441187619047669808))) (node (node (lf 1237015) (lf 1728595) (lf 17249050875) (lf 17046683727)) (node (lf 15503646887) (lf 9298154428528259072156) (lf 3178801) (lf 15503646887)) (node (lf 105015642742935) (lf 7584161895) (lf 3219847) (lf 105015642742935)) (node (lf 14228717765) (lf 132507191877809) (lf 117659958689846) (lf 14228717765))) (node (node (lf 50031738724379) (lf 14295908548) (lf 9445881521099733975230) (lf 126458870415456)) (node (lf 15704998059) (lf 9371950412022486253726) (lf 3506497) (lf 15704998059)) (node (lf 1581213) (lf 15906726059) (lf 13422362631) (lf 1581213)) (node (lf 1044945627757707400) (lf 811059) (lf 131953878499386) (lf 1044945627757707400)))) (node (node (node (lf 24740957921293) (lf 14832771277) (lf 17114783927) (lf 15435874371)) (node (lf 14966595743) (lf 6241869851) (lf 3318163) (lf 14966595743)) (node (lf 16040583343) (lf 15772475619) (lf 3424613) (lf 16040583343)) (node (lf 140200686117023) (lf 1957999) (lf 123155772080156) (lf 140200686117023))) (node (node (lf 1187857) (lf 1712209) (lf 16980599003) (lf 14362001487)) (node (lf 12953329809) (lf 139103322218715) (lf 3326235) (lf 12953329809)) (node (lf 16174686353) (lf 131407143297191) (lf 3482023) (lf 16174686353)) (node (lf 12953575601) (lf 9372026984762365821102) (lf 819244) (lf 12953575601))) (node (node (lf 1761431) (lf 14698586323) (lf 16980484317) (lf 14227898452)) (node (lf 1908903) (lf 69825498701855) (lf 3359031) (lf 1908903)) (node (lf 135252212498582) (lf 7584161865) (lf 3441021) (lf 135252212498582)) (node (lf 127008023060679) (lf 9445818464107210014928) (lf 131953610063926) (lf 127008023060679))) (node (node (lf 981886983952629915) (lf 122609976533143) (lf 141304359002353) (lf 15435874404)) (node (lf 1433647) (lf 6510321697) (lf 3342663) (lf 1433647)) (node (lf 1564735) (lf 1941613) (lf 15033171975) (lf 1564735)) (node (lf 745551) (lf 2023635) (lf 12885549120) (lf 745551)))) (node (node (node (lf 13691486349) (lf 15906611405) (lf 974953) (lf 13422420040)) (node (lf 1318945) (lf 14967070931) (lf 3547567) (lf 1318945)) (node (lf 62125695688749) (lf 1603340847951945826) (lf 3457383) (lf 62125695688749)) (node (lf 140200551866527) (lf 69826438291503) (lf 138548935098396) (lf 140200551866527))) (node (node (lf 14026940553) (lf 132506252353741) (lf 17114816699) (lf 819279)) (node (lf 8265006124671624773776) (lf 139103322218709) (lf 3293473) (lf 8265006124671624773776)) (node (lf 3959840803) (lf 8781695141208057757862) (lf 3252619) (lf 3959840803)) (node (lf 1153027620231053472) (lf 62129856946225) (lf 17046683692) (lf 1153027620231053472))) (node (node (lf 14429905047) (lf 1794259) (lf 14093884496544902529086) (lf 139652204838996)) (node (lf 1908873) (lf 140202833862875) (lf 3359035) (lf 1908873)) (node (lf 11585104751532957909018) (lf 16175145161) (lf 3383707) (lf 11585104751532957909018)) (node (lf 1646665) (lf 9445818464106941382832) (lf 109963645616186) (lf 1646665))) (node (node (lf 10805813403) (lf 1108003719927611542) (lf 141304358772929) (lf 131956831289446)) (node (lf 3154468903) (lf 123710025212065) (lf 3342667) (lf 3154468903)) (node (lf 35738356211759) (lf 62129722662957) (lf 16912449543) (lf 35738356211759)) (node (lf 12175328519692063703106) (lf 137455464104146) (lf 123158187999296) (lf 12175328519692063703106))))) (node (node (node (node (lf 188423) (lf 1925327) (lf 974903) (lf 139650862661696)) (node (lf 6375612447) (lf 794711) (lf 1157564759124345056) (lf 139654889193596)) (node (lf 12819243183) (lf 1153045214564941984) (lf 3293535) (lf 12819243183)) (node (lf 69823216705591) (lf 59930162339885) (lf 105563585773596) (lf 69823216705591))) (node (node (lf 9961593105864873607174) (lf 647239) (lf 8389615707) (lf 13422592072)) (node (lf 53330676293649) (lf 68725718605853) (lf 3260687) (lf 53330676293649)) (node (lf 62126769446929) (lf 61029942616103) (lf 3285391) (lf 62126769446929)) (node (lf 1581121) (lf 140203907735783) (lf 548908) (lf 1581121))) (node (node (lf 1269911) (lf 132506252353681) (lf 208915598884972) (lf 16107823216)) (node (lf 10847144907794593103878) (lf 121510330736797) (lf 3195179) (lf 10847144907794593103878)) (node (lf 93696104703966975552176150) (lf 62129454243941) (lf 3473785) (lf 93696104703966975552176150)) (node (lf 55531042021381) (lf 13577312605488242360368) (lf 12214460470) (lf 55531042021381))) (node (node (lf 10738647176) (lf 12544200348022960848916) (lf 140203773386943) (lf 138552827412566)) (node (lf 10994736874783114616866) (lf 140202699612375) (lf 3375425) (lf 10994736874783114616866)) (node (lf 1581243) (lf 16040960235) (lf 10469212167) (lf 1581243)) (node (lf 114912455614601) (lf 974899) (lf 123157785346106) (lf 114912455614601)))) (node (node (node (lf 13490069641) (lf 6241755205) (lf 7986798647) (lf 14362001475)) (node (lf 10805829787) (lf 794697) (lf 3227907) (lf 10805829787)) (node (lf 16040452267) (lf 1859683) (lf 3514795) (lf 16040452267)) (node (lf 106115691372719) (lf 138554573168874) (lf 13892812828) (lf 106115691372719))) (node (node (lf 1695903) (lf 1695943) (lf 8523833403) (lf 139651399532616)) (node (lf 123708011454623) (lf 68725718491165) (lf 3227927) (lf 123708011454623)) (node (lf 132504104607919) (lf 131407143526599) (lf 3408241) (lf 132504104607919)) (node (lf 1441187619047669792) (lf 140203773485231) (lf 14227767340) (lf 1441187619047669792))) (node (node (lf 1252047977422446598) (lf 5839167571) (lf 16980599021) (lf 17047347326)) (node (lf 126456052433063) (lf 1826911) (lf 3244337) (lf 126456052433063)) (node (lf 104465886920854) (lf 7047274569) (lf 3375485) (lf 104465886920854)) (node (lf 14228750533) (lf 141303419347177) (lf 123157516910646) (lf 14228750533))) (node (node (lf 1270064574955225115) (lf 14765695172) (lf 9445881521099197104318) (lf 131956428636256)) (node (lf 59926672416811) (lf 1843297) (lf 3522881) (lf 59926672416811)) (node (lf 2072769) (lf 16040943843) (lf 1695751) (lf 2072769)) (node (lf 1044949476249747592) (lf 13651140118577370775602) (lf 139650460008506) (lf 1044949476249747592)))) (node (node (node (lf 24740957888517) (lf 15906513101) (lf 16577781975) (lf 16107044931)) (node (lf 12819095703) (lf 14967087323) (lf 3326211) (lf 12819095703)) (node (lf 8781505959783715651750) (lf 15705358563) (lf 3457381) (lf 8781505959783715651750)) (node (lf 105015911309487) (lf 62129856929895) (lf 10469802012) (lf 105015911309487))) (node (node (lf 3288604689) (lf 62128917192781) (lf 16980598971) (lf 14362992726)) (node (lf 15100813457) (lf 139103053766869) (lf 3522845) (lf 15100813457)) (node (lf 132504104607889) (lf 135805189808295) (lf 3359091) (lf 132504104607889)) (node (lf 12953575585) (lf 9372022478413690945710) (lf 15435874348) (lf 12953575585))) (node (node (lf 12282224791) (lf 1745107) (lf 1153060609606910172) (lf 126458065109076)) (node (lf 11879637129) (lf 69825364451415) (lf 3408183) (lf 11879637129)) (node (lf 4362543159) (lf 132506789404873) (lf 3473789) (lf 4362543159)) (node (lf 117661570236615) (lf 9445818464107210014896) (lf 138550679928886) (lf 117661570236615))) (node (node (lf 1286173) (lf 1108007568553951430) (lf 141304359002337) (lf 16107044964)) (node (lf 3288719403) (lf 53332555735073) (lf 3195211) (lf 3288719403)) (node (lf 35738356244535) (lf 68727060930667) (lf 819207) (lf 35738356244535)) (node (lf 876623) (lf 2056419) (lf 13893107776) (lf 876623)))) (node (node (node (lf 647185) (lf 14832738445) (lf 860217) (lf 13893173320)) (node (lf 35736342749213) (lf 16846151899) (lf 3383707) (lf 35736342749213)) (node (lf 62126769446959) (lf 1603338648727339076) (lf 3309933) (lf 62126769446959)) (node (lf 140200551833775) (lf 110620845065368920025317422) (lf 139648446742556) (lf 140200551833775))) (node (node (lf 11879587985) (lf 123709085556881) (lf 16846250171) (lf 1695844)) (node (lf 2886000675) (lf 123709890928797) (lf 3211559) (lf 2886000675)) (node (lf 34638441930791) (lf 9076843046387410583718) (lf 3375481) (lf 34638441930791)) (node (lf 581699) (lf 62129856913457) (lf 102266795671606) (lf 581699))) (node (node (lf 10738647176) (lf 1744981) (lf 14093884496544902398014) (lf 123159664394326)) (node (lf 127555161342088) (lf 123710025195679) (lf 3391803) (lf 127555161342088)) (node (lf 12819325099) (lf 7449976939) (lf 3408255) (lf 12819325099)) (node (lf 4899528773) (lf 9445818463007429755056) (lf 12482895930) (lf 4899528773))) (node (node (lf 14832378013) (lf 1108007568553853078) (lf 141304224686305) (lf 138553901154406)) (node (lf 7449468971) (lf 123709890896033) (lf 3424597) (lf 7449468971)) (node (lf 35738356211743) (lf 68727060930637) (lf 17046683655) (lf 35738356211743)) (node (lf 1695949) (lf 2023543) (lf 12885721152) (lf 1695949))))) (node (node (node (node (lf 319495) (lf 1925339) (lf 8523800679) (lf 13422362691)) (node (lf 2080595991) (lf 712777) (lf 1157564759124345024) (lf 2080595991)) (node (lf 16040468655) (lf 9445746397716005126304) (lf 3318163) (lf 16040468655)) (node (lf 69823216705583) (lf 110016382146554406048989228) (lf 10469531676) (lf 69823216705583))) (node (node (lf 1302673) (lf 778319) (lf 8389615675) (lf 126457259802696)) (node (lf 10625756950164884652048) (lf 68725987057741) (lf 3293455) (lf 10625756950164884652048)) (node (lf 11216124826914795126800) (lf 108203214782563847118798918) (lf 3309935) (lf 11216124826914795126800)) (node (lf 35738356228145) (lf 132507192058031) (lf 13422362668) (lf 35738356228145))) (node (node (lf 14094123158) (lf 8265082710607389065360) (lf 208915598884956) (lf 16912449615)) (node (lf 12282355879) (lf 139103053717661) (lf 3457325) (lf 12282355879)) (node (lf 93696104730989123407757334) (lf 7047274597) (lf 3539321) (lf 93696104730989123407757334)) (node (lf 117111747322053) (lf 13577312604388730732592) (lf 13893025846) (lf 117111747322053))) (node (node (lf 1310856) (lf 120960574963908) (lf 9445881521099734106334) (lf 139652339056726)) (node (lf 12483674283) (lf 8265145767599913156766) (lf 3408193) (lf 12483674283)) (node (lf 1532061) (lf 15906726115) (lf 360455) (lf 1532061)) (node (lf 1044949476249747652) (lf 1007715) (lf 12483067962) (lf 1044949476249747652)))) (node (node (node (lf 13490069641) (lf 7315628109) (lf 17114783975) (lf 15033172035)) (node (lf 10805829783) (lf 1549291054145634376) (lf 3252619) (lf 10805829783)) (node (lf 12819226791) (lf 6913040483) (lf 3375461) (lf 12819226791)) (node (lf 106115691372703) (lf 138554371817676) (lf 116558702215196) (lf 106115691372703))) (node (node (lf 1695919) (lf 1827023) (lf 17114833147) (lf 14227767375)) (node (lf 10805813393) (lf 105180088500219139439820828) (lf 3293463) (lf 10805813393)) (node (lf 12953460881) (lf 131407143526567) (lf 3441009) (lf 12953460881)) (node (lf 1441187619047604256) (lf 140203773452463) (lf 14362001452) (lf 1441187619047604256))) (node (node (lf 1302679) (lf 6107603027) (lf 17249050861) (lf 117661971955796)) (node (lf 1450151) (lf 69825498701915) (lf 3260721) (lf 1450151)) (node (lf 135252682399910) (lf 7584161893) (lf 3391869) (lf 135252682399910)) (node (lf 1630279) (lf 132507057856721) (lf 12214632502) (lf 1630279))) (node (node (lf 1270064576834289691) (lf 1761367) (lf 9445881518900173848766) (lf 138553498501216)) (node (lf 1351139265060642858) (lf 6510338141) (lf 3547567) (lf 1351139265060642858)) (node (lf 2072733) (lf 16040943787) (lf 14227767303) (lf 2072733)) (node (lf 1044949476249731208) (lf 2056439) (lf 12885450816) (lf 1044949476249731208)))) (node (node (node (lf 42334217805837) (lf 14832738501) (lf 16577781943) (lf 16912449603)) (node (lf 14966579351) (lf 14832853203) (lf 3350935) (lf 14966579351)) (node (lf 1450033) (lf 59930430972003) (lf 3359079) (lf 1450033)) (node (lf 140200551866551) (lf 69826572574823) (lf 126454307012636) (lf 140200551866551))) (node (node (lf 5436088337) (lf 123709085556937) (lf 17114816747) (lf 15033172047)) (node (lf 15101075617) (lf 121510733455517) (lf 3178785) (lf 15101075617)) (node (lf 3959873587) (lf 9076870068535266394310) (lf 3391859) (lf 3959873587)) (node (lf 12953460897) (lf 1974385) (lf 16107044908) (lf 12953460897))) (node (node (lf 14429708439) (lf 14698602707) (lf 2089087) (lf 131955623329876)) (node (lf 1450121) (lf 105784551419033653416149022) (lf 3424567) (lf 1450121)) (node (lf 1531963) (lf 16175145191) (lf 3539325) (lf 1531963)) (node (lf 126457663258823) (lf 8892402629997261095088) (lf 139650191573046) (lf 126457663258823))) (node (node (lf 51129505521691) (lf 999917328870719638) (lf 141304358904033) (lf 16912449636)) (node (lf 3288719399) (lf 12986944728738600452128) (lf 3260747) (lf 3288719399)) (node (lf 35738356244511) (lf 68726792478765) (lf 15435874311) (lf 35738356244511)) (node (lf 745539) (lf 2056403) (lf 116561118134336) (lf 745539)))) (node (node (node (lf 385055) (lf 8707854109071898083468) (lf 206716105719864) (lf 116561655005256)) (node (lf 53330676293663) (lf 9224371956933029675162) (lf 3162383) (lf 53330676293663)) (node (lf 35737416605713) (lf 1603340847750594628) (lf 3211631) (lf 35737416605713)) (node (lf 140200551833759) (lf 132507192090855) (lf 12214255660) (lf 140200551833759))) (node (node (lf 14027071633) (lf 132506252353737) (lf 16846119099) (lf 15435874383)) (node (lf 3422904355) (lf 139103322218701) (lf 3227943) (lf 3422904355)) (node (lf 93694038668630720082395158) (lf 9076870068535266164902) (lf 3408249) (lf 93694038668630720082395158)) (node (lf 1613893) (lf 62129722695729) (lf 105565330604086) (lf 1613893))) (node (node (lf 10738647176) (lf 6241820755) (lf 14093884496544365527102) (lf 14362116182)) (node (lf 32438613270563) (lf 140202833862871) (lf 3440955) (lf 32438613270563)) (node (lf 12819325083) (lf 7315742763) (lf 3441023) (lf 12819325083)) (node (lf 114912455614661) (lf 1007735) (lf 13893058618) (lf 114912455614661))) (node (node (lf 2214846491) (lf 9076798001593970114710) (lf 141304224686273) (lf 139653412798566)) (node (lf 7449468967) (lf 141302345474209) (lf 3227993) (lf 7449468967)) (node (lf 69823350956087) (lf 68727060930605) (lf 10469343260) (lf 69823350956087)) (node (lf 1794253) (lf 1040503) (lf 126456722931776) (lf 1794253))))))
set_option maxRecDepth 524288 in
private def p2249378 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x440f546b3888a1b541e346a586321456379851489430de4222444b885e193421880730cb61acc21ac3f704d108de250802480e710bc3268711051618b421a843308620a2414186710cce1a940b7844b046e02ac03983f700a6011a39dc4050bad1406200867e89ef01640a844918a0207ec24884f6831702ac0c5473780b2054a386c427030a102c38684448d97105c20c86550ab30a0c330454f86360f9c22244d3816604bc0dd449d812600f4018405f8e76017c2c483510b29017e39d873f00bd12661d0838907a5017e2c983430e8e017c2c881d3066a166411f801103d9106e12c827480bf017c2cc8335869e165202fc2830b1e1d1c20d85930686163412a805f06260cd202fc593047e1634141858f002207b412a805f066b1b2c1344271813606b202fc58d073e017c19c80c1019603242c0833507b611dc24187370b3a16140bf827107ae11f424e83730b361534222427189a615641388146866b04cc01880ab00cd017e1cf858d081e105c19a82690b3a160415082bb0b36108402f83730886153c24c84e701ba045c09885850e9705fc0d5405f87a60f5c17f81330256017c0278030881b103426d4749825600c239fc73b051a1624144858f050a1cfc2c847478b2e0d1c2ca473f84a216541a3859700a61be239dc73f0e76164a37ec42f0df91cfe39f841e826b0d6c1ee412d826a04b40184745848600c23a1c05304f11d061c582088e7f1cf42ce83fd0802100c20285970b22160416f805904f209f412881d30b1e0a2c2c4473d87fe107a39dc41f07fa1004201840505120a342cb85910b02163c2c4825100b2074c13d4739861e0c6a39bc47d08ee166c210859c8e6b1084222473383a61be41fc833c88c30d741b0831888bf11841ef845e8e6310b40ac472f87ca0fa422e472d875204ac1ed41118222041c06e44fd8a8613f2395c40b030a050a0d4c15503511ca61f484468e4f043c06e4725872e0f02391c4f503f51c860cc819b00611c7e23a871d85be1044235471b858e1c6612882688e2f0b4422e4715832e0542389c0c7032a053211bc23706151c46218843304111c3e16080b10dc51c3622e870b8d5e1532295c191032600c228bc52b0a2d1c2606380308e0f04ac06e470586e60f5a381c413033e0542380c219042e115237fc42f08a91bf61d28468835305d40d446fb8876058a37cc1d3082a09ea37bc4210706111237ac4ed0361131e07884c708891bce2998554863b0c3c1a3831c8d33031c34c46f1820a1bbe04880308d3306340a644b5845608b40f6449b893612d2263c5550a66131a288c6990a2104a609480308ddb14b4257c5510a21124e24984ae842307b40f5821103991bae187831d0a22126429f86e88d9f104413c44ed89da1b3c20f44c58a961312374c347083d1b9e11f81ec8dcb0d2c20f46e3847e0c2a289c5430a2509c6138845c8dc304c41ed4325864a116a255c549095514ae2ad852a8dbf061422e46dd804a07ec250854b09e91b6e10382c88d8706b436181428db30af4134450d857609a2285c6bf036113ae275850d0a151b5e128827a8dab1af429646d38d5e14aa34bc6970ab114662a185188d9b104c358c05102a1136624d84d88d5f156c2ac46a98a86157a350c5430a81135e2af854309ad1a5e2ad84e48a6b094413a446387da111c29a840d8ab61532056c697074a1abc056424b84aa09a210ec2ab088d062e05a8030815b1a843158697074a189c30e81d707420ea435885c3081a1b340aa85f102621aa4231818b0bb6109c09b8625061e169c1c180ac8037087400d40ad888a02b42a68275093a092c368c53507d91b36350862b0d2e0e9435886cc8d531aa40dd46cd8c4e170c206841f0a7e126428886270b4e189418786cc89530a842244497804a125c25446a9815202cc01840ad8c4218743548691050600c430f80ad06120c1411d82b104111b3e24d85468d631a5c1d2861d03ae0ea420986b108d51b361c1831a8d970ac415c82088d9306b435fc4e70d7b15442a746b18c3a067c018841300161aec0a5806504fa02d434846a18d2e0e9431383a10d621afc1fe84130b861af41b986a10c491af630e86bd08a91a860b685f1061e055435046bf8d2e0e9430e83a10d7e11541c58209062a096e12d83fa8d8f0ca428786c58ab6145a361c4e50d83156c26946bf8742187435ec6a50c461acc144861e8d7701440a946b9835a123e2a0854309d11236000848f09191ade29985148d6b126c27646b3856a0b0c10446b18d2e0e94357c6270d5b0d1c31246a585660afc104469788ce104434b8690804f009c01481a08d2f119c352862b082218841f9861d0d2e0e241c5820905660a0c30f81c904cd1a5e352862b08da187422a82b3057e082434b810b02ba039a355c38f040e0b2a352c46708da104430e86a50be2064c0c880310d531a4412280b906111a9623385a7081e189c20985c307fa1a9431246a7884e1112352c15507061a8e18783470d43107c34fc53f0932144418d44958002125c24a469d888a107c34dc54f0d33154429f44cb804a049c24f854909951a5e1d0837107e2119a34ac3470196189a349c35701960372348c691050a0a3431046918cba1a3e14386228d1b193c14286508d17172c14285cc8d131a24339834b0ce91a261a783470cf51a1e2e7834f0ba5) (q (ReplayFast.packedGroup 6 0x1cd2402c40703020e6c22d451f868a147a3acc1850eb1147e1bc851e900705bc2c04801843207323ffc5f9024216ba3fec5f7024216b23e7c3790f9e1fee1bc87f9861e0d1418d47f7827a1c8a3bec4070ef91fc620387f08feb08c411784668fe71af437b47f1872e15343628328829304dc0c2814886530c3c1a283288fdf07f4115822d039a079a3f6c421080e0e5c39a851f0a9a069c29d473f88421cfa3f5c58d041104be116822f04621044097827e8fd3014403147cb8de61bda1d7c40f075d0a9615287ca875f0ebc0c884688fcf015403247e580ce023c03147e3819603740338063011e1d223f0c4bf09451f7e20882748fbb032c20b814e8dfb11cc20786fc8d530e7c18986a88fb70e7c18983388f6b120c11f83da8e8b1d8c3eb87448ef30a543bc87b508cd1f263e484448fb30b7c23b84668faf0e942078467013211a23eac35b07b51f4e1ad82968ee7045c06e437788460ddc22241458ee605123e8c3790e691f3e28a873489af116c26b81468f9b1574257831885470a8c3e5c425088d02960d581b1013e05ec05286dc8f930f9c18c437586ea1f2229bc11d0a6e1b743e4c42308891df61a2877c8f8f145422447c58e6a05fc36447c382aa107a3e0c72307ce0c9a215c0cb02a510a6214842a8f7f094413342cf872e1c8c22f8429059d10ae21586dc8f7b0c4c1fd47bb856a09a23dcc3dd07a6041c1da43c58a2e0f123dbc37b0785145e28b83268f6b06441d847b381260baa3d8c25107f51ebe134821703911c0638081c88f5b012c16684e2813f05f404f81ac821304841bf81af0d7e1112074c10901d11d2609987488f570b7c20d477f847e07ba21ac30506160b8c3bf433b8676085c21a47a987d2116a3d3c41900b21b5a000c13900011e9620882df0a69142e28584488dab05ac2c146d388b21b4c1e046b7875a11a228fc7350daa0f0a259c6b70aaa11120bbc4450daa0f02036c15902b60d7c03684b309f501fe0bb807f03591316262851f05ad148e0e882d70a46140a3d1c427043901fe03f815a89eb03e427a47a1874210dc233451d8aca161c36e4387830a116a0fdc38703f61472248c6750cd211dc33c42af89220aba3cfc16b0afd1e76043815a806f00dc1e3479b8c7618442ba86dc8f33123c0d54395872a0c9a3cbc64904111e5631882088f2717b41c586008e8319d431e87408f23028c0d6478f88ea11cc336478d82de15fa3c1c63708fa190a045c42d01161e0a3c5c083010a11723c4c229044e11621ccc42d030e0e6422d4787838a00023c2c1790e2d1a5e34b81ac8f07062422e47818302060c2514767885a05e420446ed8dda0f0a3acc42d08111c5e21687228813102438b4723880e0e5c22d42d3861e0caa167c2cf05a61b7237dc5ab0e8216da2f6c5f50411154602586948a9717b4397454387f209d229dc6af08b50eae2058140866f103c1d583368a73091423b830a8a6f04741ba86dc8a67108429e85470a7e1abc35a86bd0eaa06b40d58447010a0a440e88035092e1422283c5070c7114c630e828d0c71149633882850ccd141e142863489c709dc13c841503790cfe0cb86fa86770fdc13541d986760fc419f41d7845a07620eac22d03a906f611681d6801308940de80088987138c26144b389c612ca0fdc50703f5009628380248977141c25d45058a0e1412291c5250a4513fe29d84fe897f14ec25f44ad8a7612b2278c53b09e113be2a587228003152c00044c989de13221f6c54307d9129e2a884a689bb154426e451b8a6614c227cc5330a350fb629c83ec894f14dc1f641fb89f207ea012c4a70049128e2518024852f1d7414b44f5845213d2399c4150e651ba620086e88eaf0d6c3ab4739881e1d6224cc47309311cae1a387388d2b04dc395439d86a21a52062c00701890b5e114839c83a3089c16b400980120742026c0050099122e0cb848a893b08bc24e424984560922123c22b048d0ec611883b08d1b1d9c34642e9845e0ba21d9c23107650bae11782ea85cf08bc17343b584620ed23bfc24100611df61cb830f06511dee16f83048d5310540e9833683d7074c0f544a5894a0092245c413087611c208ac0c90229000624580008ab713742a8855c8a831504354845a89c313bc27044db8ab6136a378c03d0de10f2e1e5846c8da3156c36844f583f60e7427a854b0a3d133e11f830289731abc29e4043899e149425c401b8036010a3bcc299052a11aa3bbc05904ed1dd600880668ee7030406e477188f20e941ea449f893e00922a4c28b0512188a24fc49f0a9212da3b7c3ab08d11db602b82e104ed09f6117822b061109de13b83f304f91dae21084468ed310540e9827c894b1494252473b87fe1cea3b3c289050619723b2c403080a172a2f6c5e50bda0b442f1476386aa0e941ed476180ea0b2a384c151029e0154384450180a2017214bc3db07ba086c1b28208833f0a5c14a8274831f0ffc280418d831e0634018412f87ee119a094c12f025106760ce819f00611d7e120830888df016403240438016010a236c46f07de11b23aec23104560f6a3adc38306fe19d23acc0c9075e0ce23abc133001e03723aac42108b91d4e07b81408ea3032c3a7c01101b91d361f7838b08a91d1e213873f8552111a27dc4fb03f51bbe0a98151021e1bba388c0d102991bce28a831a83d7) (ReplayFast.packedGroup 6 0xfb426f45f5835a06ac01a8119093d177e1a6862706a219ca1a6c34d0d59128e0b485e0867b027405084a2820f0cf40ec8313020d171e06584170d7516ae3ce806c8b1b10c43de407180e2011a2b6c2430ec5015602a87028a5710dc3b7450d816602a4018450788720b9423344f580a6018a245c17b023a06aa240c2050d2501061e9804107a9055e0ce8156815f00340574471801a00c2057c0af00cd113e1738470880f101c20585d088471d5c018435d86ba13d21fac6bd0ed50fbe217847508cd0d061ab83a503b10b0e1618202858b035c33a83510c51035e1a9834f0c4900de12e803701ad0ade1218296845f0e9439b422d874a0d541e9422b8c020e243c941538ca20b042c7402d805a054a094c02d025108860168744841300b43bc4205805a1d22101c02d04110636016818c835300b4378419d805a06720c5c02d0e4105de016852a82af00b4384414b805a1bba096c02d025904be016818a806300b401840db8e02099a06cc37902ed035e32c859b058a0adc3cb4037858e0ad416187ea805b00b401b8649025e0ffc202864d0b8e11d40a5402d81b618c411080d7040a036c318802d01ae18f406c82030bea08c42e382830a0d036606d8631005a00dc3248481083e17d414181550c6a03642e340db805a00dc32480d701b6055c24085f50352187431e82310b8e07f600887e8835300dc32480db050e143431a40db81ae00b411681a90c6a1e9c2e3863d0462036c2fa41a9850a18e20abc0370c9208ac11783ee805b151c35a80d701b617d401685c703fa177c2d5802f82420832016c0370c9200b40b485de805b035c2fa80370c9216ac09085470d6a14f43578157005a06a4326842f0fde11d431c80a302de1632016c5df0bea035c017802d08ae1e140d187dd0c8108360aa8175035507f601b81690c9106a601b8649035206bc0fe85c6840b0d3c31e41fd82e605e4227864c81b700dc0b68648806f036c32680370bea08b4102847b03fa122a06dc20d01b60ca6033827d8022065612a87ae81b7065406d8066841b00dc2fa80d7076e115c220820d016e1212106c0370bea083414482030c7108861448638841b18c431e81fd0c6a09441ff842101ae08b4117834f07ea15342a986c50d5e1a8439e8275082a106432085c7072e1fdc19441fd84de00dc13e85f4806f07f42e3863d01ae0de4304856d04420d3c202815504621a742a3853f0a8a0fa41f38423084a1ad425786bd0a360c641a08449041a05ec0be85370dba00dc0d844b3877e06aa1c8c4db0d6a1af40ad81ab00fe111c14985368683035c1bc81fd0b8e18242b6822102aa0d3c118853d0a8e14fc36086b5095e1af40a181ab035a1f242248081024a047410686dc84630d3c3e141fd8c7a035c0fe8379088a154c28983410c82105c118434181ae07f42594231845a08c4065839106820d0c186831a8a0f036431a42ad86fa0ab422444b586fe1112227c22f046210bc2098470840b141c20886ec81b308b4117877681af036435f8195046208ac06b864507a611dc32684830bea1d041eb8117096a18741438635089e08142e3864102aa1d2c1a684ec8d7f036435f46ed8c7208b41178507051214d4318453180a609da27bc41909ed036606b8645045608c437686490a6211f406c47998f32107a3aec1750f2114c62988644889f08b4117844e8a87150c1a046ed8dda191431c835706b618f4320861d0eba19342d583830dee154c28983488ebb035c322822b046211dc06cc0d907b11d061ff812f08ee1932376c64505da14c61ad853087eb1bdc2d543ab826e0eaa102c22d045e105429a414b845a08bc102412f845a08bc11883fd07fe100420284030c9a19042e3863508da1fbc09783f502960d02245c63508221eaa1f7c2bb060109f61018506840b1ddc2834203816e09f20fec203040a08bc0fe8231084e10841f7848b0c99113e20c8534819b0c8c06640d78c8a035c1e6844f0c9211f435fc531096b004425a444f840a07f4220838e889b047c36e40d78c8a035c06980cf0eb9035e10281fd01ae0e3a1f2c4ef0232047c11b40d78c8a080c102874102d205b41f2864106e6113c22686bf0b8e1fbc32686ed0c3a0d6c3ae80d709691fbe20987f48ddb00bc01684570346053c20c82870c691afe1a385f50f860fae29f84af0e550f961ab8390832b18c414587ef0c39054e0a9819500610f860d586bf0ded051e37687f8827f051c1f2813e87670fac1f08140820f041c1d9440988421022409c37906411d0e1ef8444875706141d546db84021b6a376c3970dd908561ed821507a90e0612c8742854f0e041538448893f127c05347e3801601722c5c4390b151436128850c8fb310ec21b843907dd0e46116823103b10e361c68201072114de09285368ef30d5c3f1458b840e1de221ac27d086914762c5851c8f8710143e141498816052239bc4110fb11aa620c873689f70d54354433786260cda279c5ab04110fbe2ef820882170fbc1f8810b02260dc21cac24f092a13cc27d800907290d2618783490635204628c855f0e2d06560638195029d1fce3f9855c85a70d24169480f84b20fea0a9c153012a053a406c37307a9202e21d819708d1145e28b83c0901309543e3c26b04d206fc15087c706311ebe3d7826a867f011419f44b386f212cc3fd480786fe))) (q (q (ReplayFast.packedGroup 6 0x45c36480d10e7a14f435781210b421e142e385b4810b06b40d5803501090ad6126839481a7046415a40c781a6031a0abc41302ad07ae1ac81ea872b0f8c1ca40c78196031a0a3c345028d1a8e20086a28ddf02d43af461d801e187220cc0b30fc5016e20c805a8a0f104428346ed88261c52295c40f0a551b261a186890ea20b1235fc16900e114ce0bf817900e214cc345c1690b791a1e0688687083d14ce0bc807102d200e414185e289e302840d8407180e21a0429986470af603441f286c90baa0a0c14586650c56004435f859b001219f41ac81d303da1db41208031022203240ec40098696107c29e85470d161ad400481ad091613c419e46c980720532299c17302fe175427b814c89df108429e86af08b6151c35a80d107ca0bb414181ab01f214ca038c3e500e21084277821d0b321afc0088541851618a2277c4ef00e215343578755059a0a0c271866289df01c40bf85d300721b42259c09b04660c221dcc723061e1f32038c42101a201c42778541088a0ee425945418a9a155c35786b508b60ef40d544ef8842107c2a0841f0a8e1ad4364869c80e305cc0bc817f0dde0a0c277834b0dda16f42c080710b951bc600886be89df034420f853f0d7a034427746ef82fe05cc21080d1043a154c350841f06960d3c2e786ed85060974365814f89ee053c06586608773139427486af0d42116c1dc841e8dcf084c16546d18506198a277c80708421a741bc85b2862b0d9c18a44bd89de12f40624085810a127a364c3bb03550ed60ac80cf817a0312063c0c7019e0f6c1ee83890769149615f8454835f004410440d183061494068412f813604bc0d780c90ee51afe05880668d631bdc2cf45258516149412e82110a3f0a0c28f421180220d640e9821081a3060c00980d10d5b05542e8463983ae0382068c0d10d5a0f9422b825d051618e429281cd09ad1ab60aa85d2839b00441ad823f08fa1dfc40081cd04021ee231cc28b0a4a0f9406881550022174c2e7835b061e0d1c3bf859f037e1bdc1c186a481a3034426b8155072e0edc2e7868702d216f438b85610a3612342cf452582aa170a28fc1550b95135e0aa85d481a31084391855d0d7a034440385b2898f002c033448d82421eda226c1fd0c4d060e145803903050c461b9872a849f05a42f141a782d2176a0c1c1fd03030a0c310411f8142047a0a6c2830cc9047e08f81ae81df075c33180e186b61b9a068c34506f21fb200bc3970a3d004e0bf8013002e02fe26b814a802f0f940b98051029a03440638524802711340d3817f084218e40a585690b8a17042e786f70706155c26384c901de004c0b38580802710840c181810556005400b80130f02123418880e1017e1b7412784628c7311340bc817307ca069435884170c72059c2f385e90c7b1bdc28ac3830a2a1caa31cc44102e201440a6871301a21496097805c89af05a42ea444d82fe167c0b984f7050616ba1f2c457034a02ba13cc0f701f2135a02dc25900b609e2192c3930e090bc6385844285df074c2e542b586ee1132052c2ab0c71027e04f83e5014902be05782b505de18f429242ef815e19c4144865a856b02bc33882890cb60a1415a8666815f011c17785fb05e219bc057863d0b9a0554348801100ce19a404d85b107061f12079c55d0d7a1dac1508268815f0bbc17885fb008e1734337865102fe055414185490d1a00440578593055618e404d8066815f0554210817f0ae618dc057806700c603cc04d804b0a6606b43e184e50d5a1b04357866b064a04fa178c04705de17340b485e5026e17ec178817f02aa09f403380630136012c361468b872e1b1435787c085e30bbc32885fb008e17340b485e50a920bc400882110d1a17340bf81690bca04dc2a481550b6219a421681d30cd60c3c1a387c30a7a151c29f84db0da21ad4257873104c206ac076831885e30d0c1ac835b0f8619ac336853d0d5e1e12177c2ef05e21afc31e868a8d7f0bbc17882b50d170a142fc454b84a61eea178c2ef008e152c31e868b0d7e05fc0aa82f10ed60a8412546bf850a199231ec25104d609a4194821700fa0b2414a84e28a97011c31e815505de05a415a80470c7a05fc35f801100c6019c025809b035a139436086af02861a542a546bf85de1a4415ac25104d20ad419484e301260ba235cc1550d72017a31ec68b0c7a1a5e00884f48c7b0a342e1460983921efa177c0470c120a242e485f70cb20554210817f05e2111c17782f30d2e1d52057c0af0fca00c2178c54d0aae1abc35a82f10ea9182635f82890bee05fc0aa828d0d1a187c0b781690b1e178421687910c121394357845d059a18f432986e90ca9117e114822708bd1afe02382890b91138e12c805300c6004427146ad82fe13943578755059a18f42a4464d8f5a1172324c0a3055218e22a1c6f903a6150a322c3890f29190607b80f90f52050231ec6af0d82074c3b485438096105409f814301820fa4397845b059a0e4c2a142c3856a0b0a31cc6c90ed500160028007027d18d61f3869e80e3014c038414b82fe05e42de408d83820c72038c25900e101ee13e87e8808f1fa4005814b07e601440238061011a01ec05d414b8fd2002c028814b00c118c610280dc8c3b0d6c12181ec8073106402c806300c200e40a546098a7a151c35786b508ba0bc617881ac89bf) (ReplayFast.packedGroup 6 0x6ac09781170119031e1ff80d10c3615ac0d3806f80120ffc216813700dd029e23e83ff068e107c2a386b5035606b408f81170232026c04e820907fe0d1c20f853d0d5e117c36080050a7e12bc1918607037a041c22e8181059a09dc2a881a6814306ac0d681170136023637182b3052d0126009800907fe0344024867b05160d7400482110da101261ff8347083e151c29f86b5095e06b4046809b0eea0d72000c02500260ffc06880ff00e200041ff807101a20bb402480a70a8e1ad405040a7883e0d1c1a881f681430ffc06881ad0af6191c29e86c10d5e022c2fa85b880930ffc06882ed0092107c02f83510162028427284e70d5e1af43aa86f70ed60b3415084cf0b4d02861ff80d100920a0c20f8347084200240d581ad006a028402185630aba136435e876b0e6a097c18b84a70272031c00f8279014e013425584b6818f00d409384cd09a212fc25d80c5014e020409f4043806a116c3c580f9008502860d581ad006a0ffc37b81190a9a1b04357800508be0492024c42107fe14f42a386c10d5e1ad4002845f0eaa116c0a581aa800301241a38351046e0bb40d581ad014202740fb83ff0842031c000854d01f214ea11bc4e70d7a031c0fbc67d0c560a0c00883e30cc900061ff80c70506153436086af000a117c3aa84a50002140c0fb81d080930ffc20f853f0d7a031c02485b8829f117c00283ff035606b4050809d0c82132a024c3ff083e14fc35e80c70c2e14f4357845f0d82001425785470d6a047c0d581ad02320274024810787ce10a40e183850631012635783ff08ba0b34271814c804b004c03c83ff01a2002407f85d3004a012440181068093107c1a38048820f175429f86bd0d61009600485d307fe115c08385d502d216f4216802508b615742af84af0d42107c0a7804986a20a0c2e883e50b85009608385d50012174c23e8393004a0d0c1a885c3047e00441e988010efd009608385d502d216f4216859f0012174c2e085690b8a0bb41ff8457083e14f42a3853f0d5e1ad4257811f035606b407c809d094a009411b85030a4e053c16b804908c204ec3c3414f864602340e685c2820f00240a785d2818f108410e4001884200241ff821d09de153420f83470006000203cc45701fe01e406380090cea171c077c1cd05161892063c07907fe0344004801301fe115c06380ef0a8e1ad423e83ff01a206ac0d6811701360a2c08382098dc608fc15987d2820f00e40c040ef8072002436840c7883e0d1c14186cb020e11f41a180ef047e004412680c70c61041e1a18689058a198c36480cb03a6041a0a5c0f9010903be1a8839d0d521882021c1270086029a03cc3ff00e201e4077401382f2004c25180130412052a1f2c5cb00220f8e0e980e0829705a40a54209802605e40b9820885df11f4387420982d20a0c2154013802603fa0a7c28b05de170a07fc3ff07c9004e0bf817307fe03fc00986530b9e0824038401387c6108400980ff02fe05cc1ff814f0b92113434e83830b5911361a387dd0ca9053e0ed817f07fe01c40a782ef8b3e10841ff83830d3a0d1c2e8801105060bbc070414f82e601e43ee844c81ff05fc0bc814f0ca6179c1ff80710b9e01e407f867287c705fc0b986590baa01e4231414f802605fc0a785c3051617220a7c3e3029e16b21f1c17f07fe0fe40a785c307c617520a7c17300f213dc141814e88c71f7433e414f82e6198420b814e885713dc2f143f987fe196430f83e388420e0c1a8869c802705fc0b983ff0026194c2e4865909ee1f7432786550f9e195c10482870c3d0ef613383b9838e080a1dac3f904d10e5e1cb848c87570d141dc435d8c3e002431442918e6a1dac107829106b900ee01d824887331abc360842d0c9a1a521cac17f0c910d8612a86d884cb0e0c3e5424d81561f9a104c01109ee1f7431c41f9861e1f1a0d7c0110f5d03fe20b80cb0412002c01640ef85060a2c2268039035e188203cc32307fe0f940048283051600e4310801101dd01be00184e5023e06b40d5809d0232125c01285090a521304024856309b213841da404988b6117416b81f906c60d840e88731049a137a001c1370d82136c35783ab0e62116c07f8363076a0b5c2618528800310841f282ed01a2002405282ab043a0274050854d0aae154c35786b5093613f422d845d0e9603e42528025046e140c258852705ae07e41b081d1049a118c000806f009209940018078823b105c215400987fe0edc06880710012047438084e8823b156c004839507ca0bb41db853301a20e6408e41258116127a08ec1ab035a16a42d085670b3e049408e8137085a127c1f186be873304840d5408b81021e2c1f4814280130edc29980d10ab61a1c1de84e50d82136c357800508be0a0c14580090a861a541cc83b50116124a2a1c5e30bb617a412c8542877b1a1c2ad83b70a6603440d581ad091604842d0809d0d0e0edc29980d1085a1c0c29e8283083e0d2c1de845b0ac613642708695076a124e260849300991c0e36084db0d5e001422f833d097e1e141dac137085a0ed41d54687872a0edc29980d10d0e151c35a81ab0242167a343c395076e1a1a35fc45f0b42159c35f47018d4205bc02f46bf885a021422e455b876e1afa1f1c55b00fd0e561ca84e90d42034439e8283069e00e432f4395876e1afc29980d10356)) (q (ReplayFast.packedGroup 6 0x5633582850007198400a867f082205b4001816b003619ac23d82df016e1dec03483090b1606f410987a5059501a616f847b082202dc377877b061205dc2c582130422080a00dc16b02da006c1768661002a19fc20882890caa0944134826b0db60ee414a8380802b19842da816d0cfa000c33d81650bd209ec2e8816b0b2e101c00a824d0aa6144c144865504a209ac0df86730d12204a00dc28d0c4d005631f86130aee06141bf8427026e1cd438682790a9a155c034806b09b61abc26481d100de03f42818509092a129400a812301e1000e0b285e902da19f4213827b0ba204dc2da816b0b2e0edc001866b016e101400d8661036619fc0c281e10a9a1e8c223865505421c620f0c42709b61abc398808901fa056c3aa845b01c601ac29141b385be0a4200dc1b30cfe05ac001866b090602dc14882e3025a06ec0bb8245003614e20d9c0030cd616d40b6867d02ca17a413d85d10ce6061420284270dee1534357813108b60a1c1c9862706b61ed2001c16d0cfa05ac2cb82ed076e16d40b285e904f617443a385530a260a2414682850caa189c330825104d209ac36d81bf042e0ee41c7867305320a54001867f08f2104429a846b03c2077c0d983dc80070e0c001841d06410a462418309048a05dc1e581ba8007101421381850006153437b427f882211a213dc0390cc20a0c03d8654843b014400886990a1a017207dc0510dd903de03d800881a7055c067c00b0fd1031e12e8283051600243308627018e19fa03bc63f0c2615dc21380cf00ee01fc14485570cd6087413d8596819f109c03f854680ef109c0ba813702aa01fc2ab8447088a083c04084d50d821374272815b02b206b4149835f05e601dc1574081884e0554202841f00fe155c2228447041e05d409b81410102139426d815b02b20a4c07d80bd06be12f2040c175026e055420281410286109c2228447041e08340d680f7077e00d404082f30996127c15280d280ff05d409b8155080a1ad426c84e1041a06b40a0815900fe03dc01a87e1019d09ee1b086550de20a2c313427982b6103422240e5898a03920c7c18f015d043620f85450a3614fc35e837f06ea1a7422483c7084a0bd408642778d36112212fc25104d60784127425980220164031424f84b2014c13d424d8552069a11bc7f30811027624582ad045e05f404e422f86ea0a9415686dd0a6e13c2108c43708d6084417c8434842310dc35b420b883e144418c4209885a0e1a0fbc1670b0907362548268834f0dfc2244189887a0fea0c3c42107fe14f42a3853f0d5e1ad435e875508b606ac39a83bb0521060615d824a820f024c08340898312056c044845c813b0a940d581ad013a14da0afc34f1025053e1a386ea82970d3c20f40fd830e056407e845a828f07fc09fc207071d04ee1bd8146827317340aa85fa826b18d434e40f5884e107c29e8547072214fa076c427083e1a7429e854709b61ad40ac807f035603d407684ca825f02d428680ae824f1004372412584a21eba08fc0cb0681046609b86c2821b082c15741098df60e242db410785360baa07fc243026903be10283d881bf0d6c24c40d18e3e0b7c20883ef02261e8411780d101be02440d080c7012a06f413f82570405037e068841105be1e8438f82030566095c0af829e81a30e2c292409181220682063c477047e0b7c18440a782d2160a052c29b07f502861b7810d07610236319860d0ae21b72042c36f01d101e63c484210c8d01be09d80df0e61010e218843304050096141801f85161882009c4210aae158c39a832508b5002600080090b1e05bc00085ad0002196400486530ade18bc00980ff05da0ffc37b854d0aae1abc35a87550086021400f85f48013000400980ff0b5a194c00480430092195c1ff845702d2178421680250b9201bc30f835b014213940018323039901be09b842d00920ffc1a8841f0a7a151c29f84db00061ad42578731035603b41a4404987fe0d3c0908798801301d42d686590842194c1ff86f70a9a155c35786b50eaa116c16683930012010c1fc83e1035a08fc1ad8011022e026c3bf83d7099e0864355404382aa1724012c0390c9e0a1c0fe861e801319641ff86f70a9a1abc3aa82cd0aaa146c1c1842108ae06942438657069e042409084b3078d000607f80010012165414586f10c49002600085b3000203fc00983ff01a201e42e780250cee002433a863b0aea0bb422b81690bce01bc19180ee804b029404d800585060a2c32f86250022014c0324001811a0004012801307fe034407f82ed0092029c002841f00be0d4417785a6800b0ffc06880090a7a151c36086af0d6a001422f81ab035a00d4021808b07d21d4c24f40a7801216da024c08d0002009400983ff01a203fc176804908fa029c20f805f06860d1c1a8828301620b041778627060a0c2c31082d905c2091411d8415006203243ed8202814f14f436086af000a117c1ff853d0a8e1b0435786b5035a022c2fa408d804a004c1ff80d1001203fc024808d014e107c1a1834706a20a0c2d3823f002207b42da81d30b5d029e29e85470d821abc35a814e811b0124000802500260ffc06880ff05da0a2c053808d018d028611f847d014102361ad823f002207b41768457039a074c04684e50d821abc002845f00de03e6141824e811b0d6c11f801108fa) (ReplayFast.packedGroup 6 0xa141c3863281b7079417e823f0792036c1f98466865f05541974399861e0d1c18c4391850e186a1c3c283063e18ba1c2c23f07b90dd615d808c8667186c145862e865f01ec2e2432b8656186c0fa81f303e2008c010801d05160a1c317828d011a09440f2826886570cac1f9825f0c660a0c3178269050a0792195c32b0c5e152c12a826b06660ee2196c7190a960ba40f2432b83ea07cc0f8802300420074141827d01190c7e0f2824a86230acc101430b8576119a184c0b705f50c1e205839881fb10b407e4089885a0222045c0830115047e1ad811e8413102c104401588160052097c029025d01c61ff807082a707940a942ed85da121205dc2ed01750b2617682c8860b0bb424442e985da0ba2173c2ed05cd0116184804486070c0c0224301860e011217fc30500890bf6180804485f70c2c02240b5816a011205cc0b9008902ae055804485b30b6402242b38566011217cc2ff00890ac61588044816f02dc02242e385fa011211ec23d00890916122804484830904022423f847e0112170c2fb00890b7e17c804485bb0b8402242db85c6011215fc2dd00890af616d804485770b7c022423b8476011215cc2b90089098e15f8044845b11dc0224221857a0112058c0b1008907a6241804483cb0aec02241cf88fa01120e6c4750089063623d804482c70e241c5820282970fdc218843305850516113822904461084369413986f20c3c28b411f82621d3a075c22504520c9a074c7fd0cad02ce11c822c813b047c04e40af81fe0c44197404788f20882022c5b1008e19a41c180af01d60112057c0450aa6144c0f2806300ce1f9428681290e5603240f280dd03c2014c34840858166131a022c1cf015e03a42e68405008e18dc30785730bf604e40a285570aa61ad435087c302960d0c1a3835104f2020431185e5002210ec03180670fca026c10281ad01ba05cc13e8045010a058a0a2c047080a073422283e9031a14fc3e1814b0686079403187e5009608140a2418d808e109c2f281670b260aac0c68650839f135435e8047031a194422484d50d7a12bc023844504c60f9c18f41cd8892011a0c6c6bd008e09540e640eb808e111421381650bc902be07485cd080a02bc075816b0b2503ae0c6865d0d1e19c407580470b6218f433440eb80220634023807501d2173420280af08820784346825504d2019c36d81b50a1a06dc0b280eb022204520c6c18d04be09f4311828b032a19420c6c0470ce210842d8818d088e154c289866907061caa0c6c04705420aac38c865081d30174074867107fe02ba074c4130d7603a402385b10182032c0ab8669070611142a685530d8a144c1a3830f0802002c1958319039e06fc0ee862300f607a4346803f08dd03a602e804707be109c05780fb0bc902160748085040e113a02ec0510d321064286818d0e220172000c001065a00440ea436f81961d5c0c6833086bb10dc13f4217842e084c0f7434984f2063c234427d83a6093a087c18f08cd011e337835d0bf605a42f285b10cd2011c2e6810f005e091e2478230821f0d7402385cd080a02bc337816906de19b408781e500c6019c3f2805301761a44068861c83cb09f400885490ca1043e3c7866d085e0d2410882f5031e0bcc1c5802703420814087872d01ba075c0f28246808f0d74023436f82de19ba1b0c21103ad0d760b6866e85870b0c1de435988620384148837084e709cc032435784b2031c3d343558826202a1a4c3b70f1e10bc1a0c2790673063c10883228297052c336432388d2119c1ea80410132062c082819d0341047e198800b0319028619180a08003047c00043378b8e000218ac3230629047608e80008667163400043318fba0002197c56d00010cb62408000864b14ac000422d845a00020f5c1eb00010c861d7800084430884000431789f60002189c7db00010bd637e800085e71f5c00042ef8ee20002165c3370001045608a800085831ce400042af8ec60002156c73300010aa637c800081930324000429f866600020e9c1d300010a661d3800085230e7c000427b865a0002065c0cb000109e6207800084bf1054000421186ae00020f0c3590001077e20b800083b30d5400041d783b200020dec339000106ce1918688831f0e94000418186620002078c32f00010386189800081a30c8c0eb40c7864606f204ec693000101a61bc869c8007109c25a40018002000c0b4867c8007000c04e867b00d20344335400380d219ac04e867b000617fc32a80090cfe11dc000843b0506031c33080b503161c72068c19504fa038427a81d6813b000c2ff827b0ba21014356863f0c2615dc1db809d00ee1a2420f409d8002059c2cb40778a7e1af42a386b5013901ce0b9814280d3000c2ff827b0ba2101435680010b6a059c2cb82a90ce60e0c22485530d42107c14285df0d2e198200dc4730dfd000600185ff04f617442f480770cfa01a433580f10caa19cc000867f00e611d400d867b01a2156200dc0030bfe09ec2e882310a8e1ad400d40f1800617fc13d85d100ee060433e4069800617fc13d85d10bd201dc33e8155080a05d409b82ed031e0a1414682890cc2189c32a84110e3609442a5859704d61e441dc84e509d219cc12f86c10d4208c40a1867b009612640ef86d6803700bc2da4015885a1b7a001c003002a02dc14387750c4d)))) (q (q (ReplayFast.packedGroup 6 0xda41b581f3022a0c3c1a382650cb607b40fac2850c9d045618b81150642193c0b982370cb507ce1b48373006205942f08427088a15342a986af0a261cac18b82f306de193c32d87590b9107c61c186a283db141c0bb835d0f29079e11f81ec83c708ec12280310f2a0e8c1c483d483af104430f828d016e0aec13a82ff008a05ac12b86e6838f091402240ed826e101420f81750a8e1ad410681ad006a03b20d8c35b0709060620882bb08d5051616d8465027308141ed410f84a2097c0e9827503b20892086c1df07f5040613c810e8107097c128832a80ff06c4041837f0a7e151435e851b0e860f0c08681010271003e007807e80ef003c03b4081801e0202086c00f021903b600780ec8273003c11740f5801e03d2079c00f0995027e007809e81b3003c19e4079801e127a039c00f056901b600782ce80b7003c2d54057801e01b201dc00f03f5008e11e82fa804308ec17d401d851617c2007c00f0c5e0a24007862f003a0a0c319401d81b21004161801d0576192c09c8078803b036400e80c7028900760fa81f303e2008c010801d00b6171402b85f302aa1e6c06c840100760d1c362853d083d015e06c840100e60b0c0fa81f303e2008c010801d0302015c0bb864b01e601e202bc073002202dc03281bb00ae04a20c0c241017201120a2c0d908020b0c09c80790c96104420d413981b210040fa81f303e2008c010801d01e7158427c803b0f35023624e82fc80e707d400e8023004207c40f9800f0c5e0a0c046807301d7104414480a585760e02039c0730be6003c004864a80e707d400e802303e207cc010800f0c5e0a240f4864305860a2c30d80a5031a192c03c80730ac10366007862f0516186c0fa801d004600840f881f30506023406ac25f04f9029620081f5003a008c01081f103e6100c04681d3080a171417b8776801f003c0fa81f303e2008c010801d051a0a1430d86970119024e12f81d3062e067c1dc403b868e03aa007c2c30c8e089c1148223001e00ec0c681e90c96190c21083ff02721b4c1bf85a880770b0c323800f0452088c01d864b045a190c09c809307be036431d4093801e00ec325822d0c8604e42f9832f083e003c01d864b045a190c0fa81f303e2008c010801d0a8a01ce28d879b0586191c114822306f20d3c1e0403b85860ffc03c864704aa03ca007c03b05ee18ec161864700e60d0c09c8351068e190c30d823f001e0a441ed820505b60512007c0d5047e00ec04983db040a04ac15f800f077207ba049c0d5047e00ec0c0829904f6003c0f783b9053a0292007c03b001e078c018829b0126080c15c82fa81ab08fc01d861d03ce07b40e380d505320a4401882bf040503561ed80d503ad089611f82d903a60c5c1dc81e680e700ec17b863b0586191c03982bb028b192c03c855d0d7a1bdc2d440738c660e44039864300760bdc31d823f028a17cc197841f066614f432586c505b603ac10282ae81d70c3c075414580e6190c01d82f7058618ec1148225028a0c3c19385190abe01e432582db025a02dc03381bb001a05da0a2c0730c8600ec0ec823f016e018417d8097056204b414b407380760bdc16186470c7608a41118379028a0f04039864b0a5a14bc15d82db0d7a1a84319841f050e0cbc30d85f3016e019c23885a90642000c19d87d886970944135429b852a0a6c1334333858601e425c873c85ef07d40f981f10046008400e83ff08060dd432542f184a60ac4134403b8c760bc418782c303ea07cc0f8802300420074200834701d614642af80790c9600ec30d8287018e023412887de80770b0c17884010c760d1c18780eb0a32157c03c864b0076069c11f82fd008a0ac410183a108da06a43ea42f18586191c01d81a705ee076411f82fd008a0a841588203052e0c5c14881a90c660f4c236840306e6192c21082f100f10bde01d81a703ea07cc0f880230042007417b83fd07fe100c325808d0f42063c283820285ef186c01d81a703ea07cc0f8802300420074143808d04be182401d81a70586191c15082b104061e84325807907ea15720d3c23b05720bf201dc63b0586191c3218379027200ec31982290446100c1e0852d0a5e1af4350841f065e17cc05b82ff0b520a840d34139869e18ea01dc64303ea07cc0f880230042007401d83fd04be0d2c09c403b8c8607d40f981f10046008400e853505ee00ec20081398f3601ce16186470452089411181388077190c03985f303a602dc17f804500ce0ae401d40738586191c1288227045201cc325842107fe11642af86a1065e1cf437282f704be09d2195c1d304e901ce208853505ee0944367804b0586191c19780590e32171415082b9056210143e182030a7a14fc21b86c10d7a11ac394807285ef0d2c1a981d30c3500fe17f803f05f90b0e0b685f305ee0e1c19586430f060b0c0f2839d0012192c196c41105761e82161c2f702da17cc1c383330576192c00482f7070e0ccc15d82dd0659052e161814b07121152199c3870e320bdc19586430f060bf411f8332873b0bdc1abc26306210cae195840102da17cc0fa81f303e2008c010801d04520894111834b0b5204841e2830f0f350bde17b816d0be50bde1c3832b03ea07cc0f88023004200741138223051218bc38d8357065e147438c85c502d2028c15085dd05ee13ac3ae43878c66) (q (ReplayFast.packedGroup 6 0x16dc0b9817f0b7608b41a480e581a2034a05ec22d0659021e01d81670b4102060c081170315015e0eb803b836a167c10c84e90d4200ec11885b28077015c2b385a5036a167c10c803b0b7205d409b840502aa139436081410d5e136c0d285b7010e16ec2178473031e04040408109057a141c0ec4087826e082407e873106c602f40724081885e11cc1a04057836a167c0aa8219080a13a4350841f068e16ca01dc155080a05d409b84e50d82050c27486a109ce1af426d84270102056c2228447010e00ec149820f00ad03b62138175026e055420280ed0d3a0df407a4219843208a4117c1eb0b4d08a60da859f02ea08960aa81ad835a087604d8774843316b414185af001203ac2dd41fb869e16ca0fbc05300c107b603a879e83d70a1c2d781db0249079e15884f283c707a40d8418984a206220ecc2850b5d075e0b485a0836b060c03d85ac833b08b41a4418983a60aa40ce853481c303840c4419d812e0ba20c3c7f10fa1034e1ad80d282b31e342cd414f825e02ea0a4c4ed035902d605a84c681a700440f340398072034a07bc15700160522069c0d301ed052605a850081ef01742fc80f70ccd01960088064828b0a54173411f816a02ac018403f88220604233803f05fe06740c581130121045e05a8241008904561a181b3055a0b1203cc23f05f500d6142803500f21614045c31f001101e60b68035850a00d40aa8585016e1dd4143858880b702dc19440358b36017c29f86bd0a7a1abc26d86c10842161c142876b0e6a083c01a8111030a04dc34a801505aa016a01ac05f0a8e1ad429e86af0d8210842b28587080a05fc0c3874b0d72116c1cd808b006a01e2088c11102ca07da088c6d50bb103a60b4816d0bb103160b78680816707a405b81ba815f1434033409d853e0f5a03fc38308910156110824a809b013432d82830cce015434b862c80df0d6c11f81ee80b303243834055809a0a2c32d404f8422032c189404d80f609543d785d70e76013430281550cf216ec12a86190afa0044031804f049609ac03382a1037e026c03e812f0b3a02ec0f282b105c60be434280af010a045c341814f04220a5a026c255009a18b4008806300a6019c3338285016d01360ed87ae808f079422a4017883e151c35a807f0355000e00b8653008e17dc074804d0b5a000c02a838300b214fc25786bd0a9d016620f87c3080607642e4404d8006005c07480470bee002432d82790ca611041a183510c3e02cc02681f503d60c5c10c838e809b004411f880103dd011e2d686530006005c0748441042204c404e81650b921784026865b04f2063c1778215071e0d9c1b487a105960c941608177036a011c005827303a901362138137080a0edc0c286f70a9a1b0426d86af01fa01bc0ac801504120224071839305ae0f6c29084ad097e03140a4804d050e0b44114405582aa00242e4865b0003015408e8059000103a632c80e90222112a074c0e90cb6044600481f30bed03a60748659002e000c13c810102da0a1432782e503f60ce2074c659002e000c0b685f70012196c108842f05ea040417982bd028a08140f140cf8566098c3ca40af8706142a00bc0170c3e000c0578243019e03a40ab865a819f172400180170c3e194c074865b019e17dc0aa811103da0812088c01106b6037406686a307522032067c0e90cb6005c30f8003015e033c32985ad0262047c0f98441019a0ea408a40e98ca60d1c18785ad001217dc13281f2815f005c30f8003015e196c00485f706b60044098811f07b6044410e80cc815f02bc00b81ed0c3d02be00b861f0ca60d1c187840100060d6c008820503ae0f6c06e80310726030436380ae819f005c30f8003047e033c2fb80090cb603a405580b50062075e1ad872c81d3000c00b861f047e194c1a3830f0b5a0bec15080e907061bcc22440e9819e17dc004865b0006005c30f823f008a0bec14a865904c6037c3ca40cf8006005c30f823f016e0bec022829501430d6c0988296802f194c1a3830f0b5a076c06382870c9e005c2fb81f30882075c132865a802f0a1c32781db018e002432d8411049d000e32986570006178400b85c90ade182c0b4816702ca19642c785f7010b0554112401780061784329816902ca19642fb80e9002e065c004865a802f195c19880170cb60d5437680a1067d000e001828d050a187c34b864e8007195c32985ad06f60214067816d0cb2000c2a685530d5e144c11785c90ff60cc2117c427069e02dc0dd811702521acc1198045059a0b6c00a865a819f021432b8653069e16b42fb80e9019e08bc0ba85c90662100411b86e4819f05542e480090d9a196a042c6570ca60d3c0b980850bee03a4004865b045e05542e480cf033908de1bd83ea845f06ac27486a10f86107c2e484010806076606586a90c9d02160b986570b5a05b40da8659084e000c2a686af03b2196c1ff845d059a011417f8213010a1dd412441d9810a05da059c18f03b202cc1918439086e1e520d1c299031e068a114c23f0c3d00ee0ba8155080a04dc21384e509ce13a426d86bd0d42056415284470dca1f0c1af820f068e00ea086c31b0e560c340864227851a187a0cfc25f03a6067a112c0770461088e16c82fc83f70e2c3224135880a055409a87c283e705b432c41ed80221f9208ac243047219641ad83d5071e) (ReplayFast.packedGroup 6 0x27e0df83830731024e293850505060742047c12d016501fe058802c80ab05ac0164041844200b201bc0b9038d00b6049858500aa165401b859d001a032c29f86bd0dee166c016807f0a7a1abc200804108ba10b40534041805a00dc2ce8041011e026c2c28595001a032c29f86bd0dee166c1a385450a360e5c2cc81cf01d6054c16682fe80ff16142ca80370b3a0034065853f0d7a1bdc03f859a811f16142ca80370b3a0034065853f0d7a1bdc2cd802d068e10040a4807f82f2029a020c02d051a162401b84010eea00443f2814e806f00342ca80eb0b1e040408e828d0196162429f86bd00fe166c070837306f6027c2cc803708e60e841ad877500220104047411d820200342ca802d061e0d1c07580cb0a7e12bc35e807f0b36054c04f831a82030a8404f80e18b2a00b418783470d3e032a04fc00d0b2a0dec04f85988197165401683470b0a03ac2c787c300f6160204fc00d0b2a0dcc1c1801b0b3501560aa80550b01017e090801680ab03ac03d858e806b0734023402d81d6163c2c285870aca003408e81690b3600b42c08155006a017c2a3853f0d6a1af41bb80e105461654153809e805b03ac2c7811d02d2166c080800d0b32077c02a8331019616740b0802d04aa0fec3ab8595061a16241a88264823b1614075858f02021664108858302e211040ac858103be0cc4065811d009e02540d18037076a06f20bdc25105510566075858f0882084401a815502ea04dc202805f0a7a1b040a080c1062600dc1254101801a0564220833501d616142c3856502e204840808581080a055400b41598b2a16142cd815902d204842c18157066e16020abc24704190406075858f02d2166c006837f00aa0cc42ce8161100e154c2ca8513069e040209ac0b703ed00d613c825f0b3a00d42c840eb81261614141859104ba0024075859c81eb07a407a40fb8226047a066c267039207fc11d81a70f660bea062c0390b95029606680dc80e70714039407188220c2a02ac1970661002e038862900aa035400582850cc501c60ed828b032a195a005c00b001a02943408055018a1804038868304f2038432b80fb0cea1d6c2e98135058a09f436840e184aa09ac0ca826901c20ac41dc4071814a1a040388657001a095403d81af00ce1d6c2e9809b02aa1f12062c16500150156052800b00aa059430081550ba60314341807100f6195a062c0fb001502960b4800a80ab002c02a81690d01016e124804480ab00340f886748017016c02a85eb001616640b68681001a1d1c2a985130cea1d6c146872b0c52004e3ba81e10a1a06dc009405b814a016c02a40a5818a015405b86570eea150202ac6010016166405280a30bd6055c03d85d3080a05540ba814900aa0a1416280d50cc5055e05280c58512195a052c0c50cae180400486830506198c20880a4818b002c18f817080ab06cc0a4400b82f602c4033800b0eea0b1406280550c2a15e40b581670c0217ac00480ed0d06055c2e9417b8512195c12a8269035e01f40334117808a0bfc1098248821f20443be410d847e073c0f2807905fa152c05582ea815f079412880ae821304841a786f4820b0af4101410184aa0432064c23f019100fe15d803e81eb08fc18440f3847e08b417e40c9823e011205ec137030a1cc2057c23f0446052a050c10508d101ce18781c1038601ca049c0930b1e0a2414580b70eea1622049c05b050a09540d784f50b21010e0218046810f0e0c35340858d161752040c4510495015e14685f0807708fc050401381921d3a006c0130b4600342d68289016e0a2c3ba85a6801b08bc00985a3006600342db82850b5e094400985a30f3e05b40b285b90b421d1c2a985130e3209ac0df8093063a16ca006c0130b460034019c0b70ee900360da859f001a16ec00985a302ca16840c2816d0b7210840f6857f050a1cfc2d7854d0e321abc391819f0065003600985a3001a06e43ba400d8026168c01d81770322004c2d1800d015d00ee01d8439086e0cec279403b80ae1044128827f007611ac1b682e5077209aa02bc25503b2020419281fb00ae16e42d9837903f1020617884f307720ae41364057802605b42d1403b88221ec2019c25f0311004e043803b0026159c0da859f0b66015c2dc85a50afe02140aa81a5080a07ac2d3808101460e542dd80bd02921bd40be817b01e600cc0088775011f018c04780ba817b10441a3827c810300ec0f585a70026159c0da859f0b66015c2dc85a50afe02142db8155080a08fc0878347083e151c35a80810b7605fc0804081845a0aec05e81a703ce0bf201dc0130ace06d42cf85b300ae16e42d2857f010a16dc01d85a10b5a0a2c14480090b4e16ec21d822d05760202009c5af00260a0c2d640138b5e00ec2d0801307ee10f421f84f3050a0ae40f583bd0b4d004e2d78567036a167c2d980570b7216942bf80850b6e055420281eb0b4e03d427284e709d21ad435786bd0d42107c1428343068e08fc008806f0212004c15082b10ed611241dc85bb06e60e8411683d28027159c0da859f0b66015c2dc85a5010a16dc11f8405022e16ec3aa8013059a04ac08f8302822f08fc116872d023e01e2084c1b50b3e05cc0bf819d0b7503d607a857e820306d4112859e81eb16bc0f585a7036a167c0aa8285035a159c0da859f0b66015c2dc85a5010a))) (q (q (ReplayFast.packedGroup 6 0x7a409881bb012a0182011c023007600641b98097008a19dc1ad823f07fe00440f781bf00b20d1c187820a8047006410d80a100761e5c1b28677008a025c1b9815f02060064315835107fe180c20f853d0a7e1b0425780230182011c2ea8041009d011e0bf804680830ffc1a8841f0a7e12bc29e86c5061e0b4c0ee831880470ffc00c862b06a2107c29f84af00460c3c18c81bf050e0d2c332402384220d840118312807701040ca803a808300ec0208097008a0dcc15084210886154c350873d0a9a1abc09c8059068e17f4402857503b6097406980d104de096414785cf09fe03643e2405980221dd402c811e8077025c02283730542108422185530d421cf4050821b02c207a401d821b008a028404b83730542108422185530d421cf4081816180360a2c14181610012007c2f685f9068e0c5a050c045012e0dcc15080190562002405081e90036180c210844305160a0c2a985f10bf21a840cf873d068e007a050c2b10006058c14a823f019200ac050815282c70ac4022828b0206058600485f0808b02840b08044813309dc20f4045813208fc02183db047e010c0a98111023a06a4022416186b60262055c28b0c55026604c81610436056430f80430506188409f8365079202aa0b0c09900860a1c145864f003602dc01f804507920914080811c82bf18ac1458658827f00fc06f804c8133006410d838f06ca0da4021813f0c560264063815f050e19920afc03f01be14d209fc36506d2025c1b984a90aa61a8409f8401069a107a09fc0430131040e10d8103003204fa09cc0a1025502ae07f811f008a0a541014097812e028600c821b06ca0e3a04bc097043600641c74097843604e41038019012e028403f40978436081c09c8097079a0f3c0818045032a006c055803f0049057626b8602820700640ae41018206040401840978272081c10d8019012e057602a80a1832a1d8204bc139012e010c0ca80aa812f057409c809705be0654271801b015a055405040ab803a006a04bc0ab07b60814022809700c104e61ad81390ee904ae1ad823f03d21b82055c0ab025504e605582f902570b8c09c40998422039c026812b05be026409c415d80f601740c1801a82b30394070820282af0a6414f842282670104134408382f6020c04b854b0265054e10287d480eb01d40b840bb80ea02ea03ec075059100b603e802c829f0b1c016414b88ae0bb2099c45705d10136233804c825f11ac026412b88d2013208ec46d0099044616d804c821b0634026410b875a0132083c199009904160cd804c8207064c02641018322013207fc3a9009903de1d0804c81e7065c02640ef88f20132075c4730099039e13c804c81cb10e402640e1886e013206fc4110099036e209804c819f10ec0264079834a01e2066c42108b502c609881e2815f07cc00d40598422016204fc13301fd013e0ef804e803700042fb40158b7e17dc00d800d015e00542f8401b85561dac145854d0aa617c43578513050617e414483ff0842027c300801b01aa10843fb8186813f0044069800d00de027c0e94015805a044400a828501621dd200ac6f70a9a1abc00a82cd09c617e2038c0710c0502be14585f6815b0a0c2fc40a18b960a1c2e140798cc6172c3ff85e302ae197a038c019001501a60e6804c802f059c0164001802e002c329800d0012013400085c902aa01c41a386e900d214fa038c017001600240268279000608b40fa827d044d000600b8001001501a603480790cb101a635e84af0706153a000c009009a00e4000826f050a0a1c0688068802f00343298009009a06941db834f000601c4182801702aa03dc2e440178cb20484305856f002e100c20280390b9101c6038808d82de00b2038c08d001a194c004804d02aa101408480a300e10236004804d00e21724142803880f311cc0014071839a000a034c0d30c3d011e1d9831a808708b4026403f8576013201bc2830ca500d60c2830680430ac415c820280370d3c034401982da073c00c82b3003600841298719021a0332010c019039e006c02680090006008416c84e28043073c010828b0be2034c0688211047e034c00883db053e0372010c1cf00320acc219802108aa0f4418082bf04090086095811e8033058c00c81cf006a080c11d802104220f72010c03504060d5c0e7812b047602340104035803208440e7801905220d641ea810302d2039a011c25f03a9006600d81cf003208fc01181e500f2052c17e80af020d008e00c801b009a05b41db8009045603940e781b10256081416e80c8803305b401a82030716073c00c8003008e0fdc1ab87190036073c0664019839e05b400d804d006a080c1c5823b06ae0ffc12e816f0396087c00c812f004500d600d804d039e08041c4804300060076004801c803f00242fe401b82da00d400f82630035007e01b801f040500de01a82b3003500d61c5801f006a041418880f2806b0e2c00f8105003e10bc0e780db015a0a1c14580cf007e193a00fc3a1039e01c4236801f006e05da00fc42f039e01c41d08389006a11b423383f106e20574001801f0216104c0488045047e0a04056407187120e84070401f839e10bc038801f047e037c1ab80f3047e10bc15e80a10405038600d8389039e0b6c065c2df01dd02860e7838b04c60f64010874d01421272053c1bf02bd) (ReplayFast.packedGroup 6 0x4431582850cca185c2bd800f01a900460b68005006a00c42f8400f801600141db801f00020dec351813b0ff2046c091850f0a261b14357852f0efa1c9409e823500d9001e000800b000a061408780070002002c1a2830f026e0014216840b06f61c5c08783ab0aba158406184a709f201ca005c00b0002005c0028011001e07a409880550dee1534357816507fe02dc02e80b302e603341c9812b00320ca40014019800a0ffc00080170dee15343578755019a154c28984db08420e0c007828b0bb6170c09b80bd02b6022407e80e300d6024c16b830f068e00ac1f64011803200440078058802300041a3830f00220066017800504ba0072008c001002e0e0c0078005002201bc37b81bf0d49005e005800f000a00d403880b7002e0ca40114017800a003c01a8071003200ec07a80aa801f002c0078289002e009400080050e7e154c289828d0706009c014825500261eba014c001000a145439f40278002187c3958012804b006c22080290329008e001847f0cb1005e14480af002e05b412a82850cca06bc27a4017800a00d414480af001e180c040802d00ad003e02a8289004a006c00280010dee0a342a686af002e008c2f8800f0bb61d9c01c402384aa008a012c055000a00d40468602800b00340128027000a0a240098195044d009e002828d000a009c14481950c3d009e0008005004a0154013800b006e0dec00887f90a260a142a9824d09ea199201bc16d0049009e012801100ba04c4077835b006e009c05280a901fe0f5418a802501de03fc08e813106b608541ea800502da051c1c782e701c2037c4074037826203bc1ad802703750096002802500ae00140128030805b004400587750a961f94115802c8063004414284f50bf10096012802f05120012012c031076e009400680050002004401b8305007e039c0f0828900361dd406a87e50496085c0a280bb00fa00f4072825b01ba03c4026403f869e0dec051830f08020a24084801b1012010201bc031000a00441db8289003601ec031816900a60a1403c4031800a0094018800b004200a6008835b0eea01ec3f2824b042e081405d807d01ba00a4121861d028e029404e4031801603ac1ad80110512006c3ba82550a9609a43f28205056e02ea017c195003500b604f80ba804f1c9c0524025800a008412a819500471dd4016826880430a2400d401f80020d3c0054005800a007c08680b709a606ec098812902221dd408b401f800a040405c84c6800b001418f800504aa09a409981af0042019c03a811f05f200fa002c005089601a4011826f0072007a011c00500020034011801b004a0a0c06240258032002c11885470d6a00bc07c401f82d200c400f40058036017c002400f8b8615ac30385db010e03b42138557068e003a002c14d004600040c180270016010c0028024804f009c03f87750049009e15587650a3e0d3c1bc8098804700dc01380230eea0be4125402380460c7c3ba824b00ea047c010803f85c2041c085811c804f065401b401f803201a422580df007e007c09f812f04c6044c048802700b500de00d828300be17e2002c23f01a60344002815702a500c606f803f027e04bc089809103420254032402b84c20c62011c07f0ee900160158004803f01a4225803f027e0bfc07d812e800b04440644001800217f400280b7003e197c1948036803f1a5c31281250516194a002c285051a197c34b8624800300140d2804500ea008c0d2801f0002033c14482830cbe037c01f80470cea124409f812f0226041408f81c70061011e01185750c22001400080450cee011c2e782830cbe055403b828b024e03543124047834a008c00f80510091011602281690bcd01160118001000a003402285cf02aa10140ba81370106139427486c10d4205040a182830f860a24060804b0cbe006408a4045808a008e12582a1008e079433b804f00461dac2ab86b500f609542e781af02fe09c4033404f82aa013a011c0470046017e06f803f0701008e02381e50cee0a8412e800d0c2215d432f8403004604841bf805f01ae08742854023808e0ae40ac82b1040607940118675092203dc03080e701a2034c0ca4061809a0444065404f80f6173a024c0db01e60542002c00504aa04cc023c2850cbe1a5c0ca400580020a2403f8004808b060c000402380460e3201ac009008a00d40aa8255008e004403d826900c6079402982850b9500d6022808d00c2013c02280850012003401a801903ca002c0248625050e1c6432f4035801a020c2728009051a0a142ed862100f6094401a85c2810b05a402240838f2206ac00c8121001501860bc817f009e0114042817902e605a42ed82870855013e004807b008a013c0308347010605fc05f408387fe08740a4406181160ffc00485cf02fe0a1432f8061014600440b480630bce012c08c4061829e1c62027c08b0012013c14280830cbd013e1ff81a50eea004412a8269013600b43f2800d08a2114c05d8109013e002a022c00900820114023c19500110116022800907fe08740a4817f00f61752022c677069e0d1c1a8800b0c56016414280d50cc901060d2807b02b900ee01180b1008200ec05b81e9026206ec01180b1008a0b7c122803102260f5410880c70a610116047812d03d2008c1ec8113016a00c2020c0190cca0a1c315403b816e)) (q (ReplayFast.packedGroup 3 0xa1c327800500160edc003800302690006004800f000e002c1db801f00020dec12a87af03f2004a007c009000a002c1db8007000602dc3ba861f016e1dd414181f70c41000e22082890296000a004c005000e10840058001001e001400380010036002414180390029003e12a84a10aa6144c053826a800f001c0ed800f0516065432c400f82da001c0ed828b005d001e008862b000e003c019401182da001e00280350be2001c002803503fa16fa003c005006a180c0078007063e006a003c005006a180c07485f10bde001c06a80ac801f001401a800f0022180c02e85d4802305b40078005006a16fc03d8020801f) (ReplayFast.packedGroup 0 0x1a000c00081db0329000e00480010516)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2249378 : (runProg 6 (evenMask 217) (s2249378,get4 s2249378 0) p2249378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h44 h58 h60 h64 h73 h76 h84 h90 h92 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u74 := (R u90 (R u76 (R u73 Z469 73) 76) 90)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have u94 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u92 92) u122 122)
  have u82 := (R (R (R u90 (R (R Z1338 u74 74) u89 89) 90) u92 92) u122 122)
  have u30 := (R u94 Z1500 94)
  have u18 := (R u82 Z864 82)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have good : Claims4 f s2249378 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R u101 Z1892 101),(R u60 (R u57 Z3001 57) 60),Z4075⟩,⟨(R u7 Z710 7),(R u44 Z2225 44),Z3306,Z4163⟩,⟨(R u7 Z1149 7),(R Z2482 u108 108),Z3746,(R u7 Z1149 7)⟩,⟨Z1562,Z2770,Z3963,Z1562⟩⟩,⟨⟨(R u7 Z315 7),Z1958,(R u57 Z3106 57),Z4106⟩,⟨Z772,Z2329,Z3384,Z772⟩,⟨Z1197,(R (R Z2567 u18 18) u58 58),Z3821,Z1197⟩,⟨Z1600,Z2834,(R Z4001 u86 86),Z1600⟩⟩,⟨⟨(R u71 Z370 71),Z2055,Z3158,Z4123⟩,⟨Z917,Z2371,Z3505,Z917⟩,⟨Z1363,Z2646,Z3860,Z1363⟩,⟨Z1726,(R Z2880 u64 64),Z4036,Z1726⟩⟩,⟨⟨(R (R (R u76 (R Z595 u74 74) 76) u92 92) u108 108),(R u44 Z2119 44),(R Z3236 u64 64),Z4142⟩,⟨Z1030,Z2415,Z3596,Z1030⟩,⟨(R u94 Z1477 94),(R u37 Z2712 37),Z3884,(R u94 Z1477 94)⟩,⟨Z1847,(R u57 Z2920 57),Z4056,Z1847⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3011 57),Z4082⟩,⟨(R u7 Z720 7),(R u60 (R u44 Z2235 44) 60),(R Z3316 u124 124),(R u7 Z720 7)⟩,⟨(R u71 Z1167 71),(R Z2486 u108 108),Z3757,(R u71 Z1167 71)⟩,⟨Z1569,Z2781,Z3968,Z1569⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57),Z4110⟩,⟨(R u76 Z790 76),Z2345,Z3390,(R u76 Z790 76)⟩,⟨(R u84 Z1213 84),Z2616,Z3825,(R u84 Z1213 84)⟩,⟨(R Z1627 u30 30),Z2841,(R Z4006 u86 86),(R Z1627 u30 30)⟩⟩,⟨⟨Z458,Z2060,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4129⟩,⟨(R u84 Z950 84),Z2379,Z3534,(R u84 Z950 84)⟩,⟨Z1367,Z2650,Z3866,Z1367⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z2888,Z4041,(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z602,(R (R (R Z2166 u74 74) u108 108) u122 122),Z3259,(R Z4147 u114 114)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2432,Z3616,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R u101 Z2734 101),Z3905,(R u94 (R u90 Z1533 90) 94)⟩,⟨(R Z1866 u108 108),(R u57 Z2925 57),Z4060,(R Z1866 u108 108)⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R u101 Z1932 101),(R u121 Z3037 121),(R Z4091 u114 114)⟩,⟨(R u71 Z739 71),(R u37 Z2278 37),Z3324,(R u71 Z739 71)⟩,⟨(R u71 Z1174 71),(R u57 Z2497 57),Z3776,(R u71 Z1174 71)⟩,⟨Z1588,(R (R Z2805 u86 86) u114 114),Z3972,Z1588⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z3136 121),Z4115⟩,⟨(R u76 Z797 76),Z2356,Z3446,(R u76 Z797 76)⟩,⟨(R u84 Z1226 84),Z2637,Z3829,(R u84 Z1226 84)⟩,⟨(R (R Z1632 u30 30) u64 64),Z2855,(R Z4010 u86 86),(R (R Z1632 u30 30) u64 64)⟩⟩,⟨⟨(R u76 (R u73 Z522 73) 76),(R u121 Z2093 121),(R u94 Z3200 94),Z4133⟩,⟨(R u84 (R u82 Z999 82) 84),Z2388,Z3550,(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1390 u89 89) u92 92),(R u60 Z2661 60),Z3875,(R (R Z1390 u89 89) u92 92)⟩,⟨Z1787,Z2901,Z4045,Z1787⟩⟩,⟨⟨(R u73 Z631 73),(R u44 Z2177 44),Z3263,Z4152⟩,⟨(R (R Z1102 u18 18) u30 30),(R u44 Z2442 44),Z3645,(R (R Z1102 u18 18) u30 30)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z2748,Z3923,(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u37 Z1873 37),(R u121 Z2936 121),Z4067,(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),(R u101 Z1937 101),(R u121 Z3041 121),Z4101⟩,⟨(R u71 Z751 71),(R u101 Z2310 101),Z3331,(R u71 Z751 71)⟩,⟨Z1184,(R Z2562 u58 58),Z3787,Z1184⟩,⟨Z1594,Z2815,Z3976,Z1594⟩⟩,⟨⟨(R u71 Z365 71),Z2049,(R u121 Z3143 121),Z4119⟩,⟨Z804,Z2366,Z3472,Z804⟩,⟨(R u57 Z1250 57),Z2642,Z3837,(R u57 Z1250 57)⟩,⟨(R u94 Z1648 94),Z2860,(R Z4015 u86 86),(R u94 Z1648 94)⟩⟩,⟨⟨(R u76 Z529 76),(R u121 (R u73 Z2106 73) 121),(R Z3232 u64 64),Z4138⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2409,Z3579,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R Z1469 u30 30),(R u84 Z2683 84),Z3880,(R Z1469 u30 30)⟩,⟨(R (R Z1817 u67 67) u97 97),Z2909,Z4050,(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨(R Z677 u30 30),(R Z2219 u108 108),Z3299,(R Z4157 u114 114)⟩,⟨(R u7 Z1139 7),Z2463,Z3668,(R u7 Z1139 7)⟩,⟨Z1557,Z2764,Z3931,Z1557⟩,⟨(R u37 Z1885 37),(R u121 Z2942 121),Z4071,(R u37 Z1885 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u101 Z1895 101),(R u60 (R u57 Z3002 57) 60),Z4077⟩,⟨(R u7 Z713 7),(R u60 (R u44 Z2226 44) 60),Z3310,Z4164⟩,⟨(R u71 Z1158 71),(R Z2483 u108 108),Z3754,(R u71 Z1158 71)⟩,⟨Z1563,Z2771,Z3964,Z1563⟩⟩,⟨⟨(R u7 Z316 7),(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57),Z4107⟩,⟨Z774,Z2332,Z3385,Z774⟩,⟨Z1198,Z2594,Z3822,Z1198⟩,⟨Z1603,Z2836,(R Z4002 u86 86),Z1603⟩⟩,⟨⟨Z386,Z2056,(R (R Z3179 u58 58) u64 64),Z4124⟩,⟨Z932,Z2372,Z3506,Z932⟩,⟨Z1364,Z2647,Z3861,Z1364⟩,⟨Z1729,(R Z2881 u64 64),Z4038,Z1729⟩⟩,⟨⟨(R (R (R u76 (R Z596 u74 74) 76) u92 92) u108 108),(R u44 Z2128 44),Z3255,Z4143⟩,⟨Z1032,Z2418,Z3613,Z1032⟩,⟨(R Z1499 u89 89),(R u37 Z2716 37),Z3886,(R Z1499 u89 89)⟩,⟨Z1848,(R u57 Z2921 57),Z4057,Z1848⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R u37 Z1907 37),(R u57 Z3012 57),Z4085⟩,⟨(R u7 Z723 7),(R u60 (R u44 Z2237 44) 60),Z3319,(R u7 Z723 7)⟩,⟨(R u71 Z1169 71),(R Z2487 u108 108),Z3762,(R u71 Z1169 71)⟩,⟨Z1583,Z2793,Z3969,Z1583⟩⟩,⟨⟨(R u71 Z330 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57),Z4112⟩,⟨(R u76 Z791 76),Z2348,Z3422,(R u76 Z791 76)⟩,⟨(R u84 Z1215 84),Z2618,Z3826,(R u84 Z1215 84)⟩,⟨(R (R Z1628 u30 30) u64 64),Z2843,(R Z4007 u86 86),(R (R Z1628 u30 30) u64 64)⟩⟩,⟨⟨Z493,Z2064,(R u94 Z3188 94),Z4130⟩,⟨(R u84 Z952 84),Z2380,Z3545,(R u84 Z952 84)⟩,⟨Z1384,(R u60 Z2652 60),Z3868,Z1384⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z2895,Z4042,(R (R (R Z1762 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z609,(R (R (R Z2167 u74 74) u108 108) u122 122),Z3260,Z4148⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z2434,Z3618,(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R u101 Z2736 101),Z3915,(R u94 (R u90 Z1538 90) 94)⟩,⟨(R Z1868 u108 108),(R u57 Z2927 57),Z4061,(R Z1868 u108 108)⟩⟩⟩,⟨⟨⟨Z261,(R u101 Z1933 101),(R u121 Z3038 121),Z4093⟩,⟨(R u71 Z740 71),(R u37 Z2285 37),Z3326,(R u71 Z740 71)⟩,⟨(R u71 Z1175 71),(R u121 Z2525 121),Z3778,(R u71 Z1175 71)⟩,⟨Z1589,Z2806,Z3973,Z1589⟩⟩,⟨⟨Z334,Z2011,(R u121 Z3137 121),Z4116⟩,⟨(R u76 Z801 76),Z2358,Z3449,(R u76 Z801 76)⟩,⟨(R u84 Z1227 84),Z2639,Z3830,(R u84 Z1227 84)⟩,⟨(R u94 Z1634 94),Z2856,(R (R Z4011 u86 86) u114 114),(R u94 Z1634 94)⟩⟩,⟨⟨(R u76 (R u73 Z523 73) 76),(R u121 Z2096 121),(R u94 Z3204 94),(R Z4134 u114 114)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2392,Z3572,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1391 u89 89) u92 92),(R u60 Z2664 60),Z3876,(R (R Z1391 u89 89) u92 92)⟩,⟨Z1799,Z2906,Z4046,Z1799⟩⟩,⟨⟨(R Z649 u69 69),Z2214,Z3292,(R Z4153 u114 114)⟩,⟨Z1129,(R u44 Z2448 44),Z3651,Z1129⟩,⟨Z1553,Z2753,Z3925,Z1553⟩,⟨(R u37 Z1879 37),(R u121 Z2937 121),Z4068,(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R u101 Z1939 101),(R u60 (R u44 Z3060 44) 60),Z4103⟩,⟨Z758,(R u101 Z2313 101),Z3339,Z758⟩,⟨Z1186,(R (R Z2563 u18 18) u58 58),Z3789,Z1186⟩,⟨Z1595,Z2824,Z3978,Z1595⟩⟩,⟨⟨(R u71 Z367 71),Z2051,(R u121 Z3144 121),(R Z4120 u114 114)⟩,⟨Z808,Z2367,Z3473,Z808⟩,⟨(R u57 Z1253 57),Z2643,Z3854,(R u57 Z1253 57)⟩,⟨(R Z1657 u92 92),Z2863,(R Z4016 u86 86),(R Z1657 u92 92)⟩⟩,⟨⟨(R u73 Z535 73),(R u121 (R u73 Z2109 73) 121),(R Z3233 u64 64),Z4139⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2411,Z3589,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R Z1470 u30 30),(R u84 Z2692 84),Z3881,(R Z1470 u30 30)⟩,⟨Z1818,Z2910,Z4053,Z1818⟩⟩,⟨⟨(R u94 Z681 94),(R Z2220 u108 108),Z3300,Z4158⟩,⟨(R u7 Z1141 7),Z2465,Z3670,(R u7 Z1141 7)⟩,⟨Z1558,Z2766,Z3935,Z1558⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4072,(R u37 (R Z1888 u5 5) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 Z1896 101),(R u60 (R u57 Z3003 57) 60),Z4078⟩,⟨(R u7 Z714 7),(R u60 (R u44 Z2229 44) 60),(R Z3311 u124 124),Z4167⟩,⟨(R u71 Z1163 71),(R Z2484 u108 108),Z3755,(R u71 Z1163 71)⟩,⟨Z1566,Z2772,Z3965,Z1566⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z3111 57),(R Z4108 u114 114)⟩,⟨Z778,Z2339,Z3386,Z778⟩,⟨Z1202,Z2601,Z3823,Z1202⟩,⟨Z1606,Z2837,(R Z4003 u86 86),Z1606⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z2057,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4125⟩,⟨(R Z940 u20 20),Z2373,Z3519,(R Z940 u20 20)⟩,⟨Z1365,Z2648,Z3862,Z1365⟩,⟨Z1732,(R Z2884 u64 64),Z4039,Z1732⟩⟩,⟨⟨(R (R (R u76 Z597 76) u92 92) u108 108),(R Z2142 u58 58),Z3257,Z4145⟩,⟨(R Z1046 u5 5),Z2420,Z3614,(R Z1046 u5 5)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R u101 Z2729 101),Z3897,(R u94 (R u90 Z1527 90) 94)⟩,⟨Z1851,(R u57 Z2922 57),Z4058,Z1851⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R u37 Z1910 37),(R u57 Z3014 57),Z4087⟩,⟨(R u71 Z733 71),(R u60 (R u44 Z2240 44) 60),Z3321,(R u71 Z733 71)⟩,⟨(R u71 Z1171 71),Z2488,Z3763,(R u71 Z1171 71)⟩,⟨Z1584,(R (R Z2801 u86 86) u114 114),Z3970,Z1584⟩⟩,⟨⟨(R u71 Z331 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57),Z4113⟩,⟨Z794,Z2349,Z3425,Z794⟩,⟨Z1217,Z2632,Z3827,Z1217⟩,⟨(R (R Z1629 u30 30) u64 64),Z2847,(R Z4008 u86 86),(R (R Z1629 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z515 u9 9) u12 12),(R u57 Z2067 57),(R u94 Z3193 94),Z4131⟩,⟨(R (R Z969 u67 67) u81 81),Z2382,Z3547,(R (R Z969 u67 67) u81 81)⟩,⟨(R (R Z1388 u89 89) u92 92),(R u60 Z2655 60),Z3873,(R (R Z1388 u89 89) u92 92)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z2896,Z4043,(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R (R Z621 u5 5) u9 9),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3261,Z4149⟩,⟨Z1080,Z2435,Z3619,Z1080⟩,⟨(R u94 (R u90 Z1539 90) 94),(R u101 Z2738 101),Z3918,(R u94 (R u90 Z1539 90) 94)⟩,⟨(R Z1869 u108 108),(R (R u57 Z2929 57) u58 58),Z4064,(R Z1869 u108 108)⟩⟩⟩,⟨⟨⟨Z264,(R u101 Z1934 101),(R u121 Z3039 121),Z4095⟩,⟨(R u71 Z748 71),(R u101 Z2304 101),Z3327,(R u71 Z748 71)⟩,⟨Z1177,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3780,Z1177⟩,⟨Z1590,Z2807,(R Z3974 u114 114),Z1590⟩⟩,⟨⟨(R u7 Z342 7),Z2025,(R u121 Z3138 121),Z4117⟩,⟨(R u76 Z802 76),Z2361,Z3458,(R u76 Z802 76)⟩,⟨Z1228,Z2640,Z3833,Z1228⟩,⟨(R u94 Z1635 94),Z2858,(R Z4012 u86 86),(R u94 Z1635 94)⟩⟩,⟨⟨(R u76 Z525 76),(R u121 (R u73 Z2100 73) 121),(R Z3205 u122 122),Z4135⟩,⟨(R u84 Z1002 84),Z2394,Z3574,(R u84 Z1002 84)⟩,⟨(R u60 Z1401 60),Z2679,Z3877,(R u60 Z1401 60)⟩,⟨(R (R Z1813 u67 67) u97 97),Z2907,Z4048,(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨Z652,(R Z2217 u108 108),Z3293,(R Z4154 u114 114)⟩,⟨(R u7 Z1132 7),Z2450,Z3663,(R u7 Z1132 7)⟩,⟨Z1554,Z2755,(R Z3927 u114 114),Z1554⟩,⟨(R u37 Z1880 37),(R u121 Z2939 121),Z4069,(R u37 Z1880 37)⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R u101 Z1940 101),(R u60 (R u44 Z3072 44) 60),Z4104⟩,⟨Z761,(R u101 Z2316 101),Z3341,Z761⟩,⟨Z1191,(R (R Z2565 u18 18) u58 58),Z3816,Z1191⟩,⟨Z1597,Z2829,Z3979,Z1597⟩⟩,⟨⟨(R u71 Z368 71),Z2052,(R u121 Z3149 121),(R Z4121 u114 114)⟩,⟨(R u1 Z823 1),Z2368,Z3500,(R u1 Z823 1)⟩,⟨Z1346,Z2644,Z3858,Z1346⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2866,Z4034,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R (R u76 (R Z593 u74 74) 76) u92 92),Z2117,(R Z3234 u64 64),Z4140⟩,⟨(R (R u84 Z1021 84) u92 92),Z2412,Z3591,(R (R u84 Z1021 84) u92 92)⟩,⟨(R u94 Z1475 94),(R u37 Z2703 37),Z3882,(R u94 Z1475 94)⟩,⟨(R u44 Z1820 44),Z2911,Z4054,(R u44 Z1820 44)⟩⟩,⟨⟨(R u94 Z694 94),(R Z2221 u108 108),Z3304,Z4160⟩,⟨(R u7 Z1145 7),Z2476,Z3710,(R u7 Z1145 7)⟩,⟨Z1559,Z2767,Z3937,Z1559⟩,⟨(R u101 Z1889 101),Z2999,(R Z4073 u114 114),(R u101 Z1889 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 Z1901 101),(R u57 Z3010 57),Z4079⟩,⟨(R u7 Z716 7),(R u60 (R u44 Z2231 44) 60),(R Z3312 u124 124),(R u7 Z716 7)⟩,⟨(R u71 Z1165 71),Z2485,Z3756,(R u71 Z1165 71)⟩,⟨Z1568,Z2776,Z3966,Z1568⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z3112 57),Z4109⟩,⟨(R Z780 u12 12),Z2343,Z3388,(R Z780 u12 12)⟩,⟨(R Z1205 u20 20),Z2615,Z3824,(R Z1205 u20 20)⟩,⟨Z1611,Z2839,(R Z4005 u86 86),Z1611⟩⟩,⟨⟨(R (R (R u73 Z436 73) u74 74) u89 89),Z2059,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4128⟩,⟨(R u84 Z948 84),Z2374,Z3531,(R u84 Z948 84)⟩,⟨Z1366,(R u60 Z2649 60),Z3864,Z1366⟩,⟨Z1749,(R Z2885 u64 64),Z4040,Z1749⟩⟩,⟨⟨(R (R (R u76 (R Z598 u74 74) 76) u92 92) u108 108),(R (R Z2164 u108 108) u122 122),Z3258,Z4146⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z2430,Z3615,(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R u101 Z2732 101),(R Z3901 u86 86),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R Z1865 u108 108),(R u57 Z2923 57),(R Z4059 u114 114),(R Z1865 u108 108)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R u37 Z1913 37),(R u121 Z3036 121),Z4089⟩,⟨(R u71 Z736 71),(R u44 (R Z2245 u12 12) 44),Z3322,(R u71 Z736 71)⟩,⟨(R u71 Z1172 71),(R u57 Z2490 57),Z3775,(R u71 Z1172 71)⟩,⟨Z1585,(R (R Z2804 u86 86) u114 114),Z3971,Z1585⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z3132 121),Z4114⟩,⟨(R u76 Z795 76),Z2351,Z3428,(R u76 Z795 76)⟩,⟨(R u84 Z1225 84),Z2633,Z3828,(R u84 Z1225 84)⟩,⟨(R (R Z1630 u30 30) u64 64),Z2850,(R Z4009 u86 86),(R (R Z1630 u30 30) u64 64)⟩⟩,⟨⟨(R u76 (R u73 Z520 73) 76),(R u57 Z2070 57),(R u94 Z3199 94),Z4132⟩,⟨(R u84 (R u82 Z997 82) 84),Z2385,Z3548,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1389 u89 89) u92 92),(R u60 Z2658 60),Z3874,(R (R Z1389 u89 89) u92 92)⟩,⟨Z1765,Z2897,(R Z4044 u114 114),Z1765⟩⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z2170,Z3262,Z4151⟩,⟨(R (R Z1098 u18 18) u30 30),(R u44 Z2436 44),Z3620,(R (R Z1098 u18 18) u30 30)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R u101 Z2742 101),Z3921,(R u94 (R u90 Z1545 90) 94)⟩,⟨(R Z1870 u108 108),(R u121 Z2935 121),Z4065,(R Z1870 u108 108)⟩⟩⟩,⟨⟨⟨Z267,(R u101 Z1936 101),(R u121 Z3040 121),Z4099⟩,⟨(R u71 Z749 71),(R u101 Z2307 101),Z3328,(R u71 Z749 71)⟩,⟨Z1182,Z2542,Z3784,Z1182⟩,⟨Z1592,Z2811,Z3975,Z1592⟩⟩,⟨⟨(R u7 Z343 7),Z2048,(R u121 Z3142 121),Z4118⟩,⟨(R u76 Z803 76),Z2362,Z3469,(R u76 Z803 76)⟩,⟨(R u57 Z1248 57),Z2641,Z3835,(R u57 Z1248 57)⟩,⟨(R u94 Z1646 94),Z2859,(R Z4013 u86 86),(R u94 Z1646 94)⟩⟩,⟨⟨(R u76 Z526 76),(R u121 Z2102 121),Z3211,Z4136⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2404,Z3575,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1447,(R u84 Z2680 84),Z3879,Z1447⟩,⟨(R (R Z1814 u67 67) u97 97),Z2908,Z4049,(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨Z656,(R Z2218 u108 108),Z3298,(R Z4156 u114 114)⟩,⟨(R u7 Z1135 7),(R Z2459 u64 64),Z3666,(R u7 Z1135 7)⟩,⟨Z1556,Z2762,Z3929,Z1556⟩,⟨(R u37 Z1882 37),(R u121 Z2940 121),Z4070,(R u37 Z1882 37)⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z1957,(R (R u60 (R Z3074 u58 58) 60) u64 64),Z4105⟩,⟨Z768,Z2325,Z3382,Z768⟩,⟨Z1196,(R (R Z2566 u18 18) u58 58),Z3820,Z1196⟩,⟨Z1598,Z2833,(R Z4000 u86 86),Z1598⟩⟩,⟨⟨(R u71 Z369 71),Z2054,(R u121 Z3150 121),Z4122⟩,⟨(R u1 Z828 1),Z2369,Z3501,(R u1 Z828 1)⟩,⟨Z1362,Z2645,Z3859,Z1362⟩,⟨Z1712,Z2872,Z4035,Z1712⟩⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u108 108),(R u44 Z2118 44),(R Z3235 u64 64),(R Z4141 u114 114)⟩,⟨Z1028,Z2414,Z3593,Z1028⟩,⟨(R u94 Z1476 94),(R u37 Z2710 37),Z3883,(R u94 Z1476 94)⟩,⟨Z1845,(R u57 Z2919 57),Z4055,Z1845⟩⟩,⟨⟨(R u7 Z707 7),Z2222,Z3305,Z4161⟩,⟨(R u7 Z1148 7),Z2477,Z3727,(R u7 Z1148 7)⟩,⟨Z1560,Z2768,(R Z3961 u86 86),Z1560⟩,⟨(R u101 Z1891 101),(R u60 (R u57 Z3000 57) 60),Z4074,(R u101 Z1891 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2249378 ok2249378)
