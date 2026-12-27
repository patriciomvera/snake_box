import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040452267) (lf 123710025195735) (lf 3219847)) (node (lf 14027202705) (lf 136902151184553) (lf 68727060930667) (lf 15302311990)) (node (lf 981871590655615122) (lf 7822338331541218279556) (lf 17249018041) (lf 981871590655615122)) (node (lf 125905692598437) (lf 5704933395) (lf 3375413) (lf 125905692598437))) (node (node (lf 13221601413) (lf 132504104607919) (lf 9445746397715736690848) (lf 14362402902)) (node (lf 99516071190675) (lf 8389091381) (lf 62129856897071) (lf 13423370312)) (node (lf 86441664369572614550798358) (lf 119310502125705) (lf 1720442135784439870) (lf 86441664369572614550798358)) (node (lf 127005875314855) (lf 122060287959190) (lf 3227975) (lf 127005875314855))) (node (node (lf 79791760605864921497911300) (lf 1482805) (lf 127558852591782) (lf 94568469331996)) (node (lf 118208171548823) (lf 106115691372719) (lf 141303419363565) (lf 2031823)) (node (lf 123705863954589) (lf 14027432133) (lf 3227907) (lf 123705863954589)) (node (lf 92919941079177) (lf 136904298930391) (lf 3424599) (lf 92919941079177))) (node (node (lf 112711552966797) (lf 104465886920854) (lf 136904835915945) (lf 126455112319016)) (node (lf 84628054252200188107194376) (lf 9445602264933327044768) (lf 2072825) (lf 15436906598)) (node (lf 11476983971) (lf 1958095) (lf 3408153) (lf 11476983971)) (node (lf 130303739125901) (lf 104576584825608357357961242) (lf 3457383) (lf 130303739125901)))) (node (node (node (lf 1597573) (lf 8781505959783715651750) (lf 1843297) (lf 3441021)) (node (lf 10403094675) (lf 1531963) (lf 130307900350637) (lf 105565599039546)) (node (lf 121506840682651) (lf 98530627489893313900199942) (lf 141303956185273) (lf 121506840682651)) (node (lf 8412526037914533249156) (lf 12544182333624451366932) (lf 3522869) (lf 8412526037914533249156))) (node (node (lf 188423) (lf 106114751766673) (lf 1062977070777794724) (lf 2031623)) (node (lf 99516071190661) (lf 4362510365) (lf 1080995317913796814) (lf 1867971)) (node (lf 14966579355) (lf 8560262138234951729288) (lf 141304224751841) (lf 14966579355)) (node (lf 6715398561535624495238) (lf 1777753) (lf 3457353) (lf 6715398561535624495238))) (node (node (lf 110511187370117) (lf 1499191) (lf 62129454243913) (lf 109961632350236)) (node (lf 118209782210711) (lf 864796144299262110) (lf 9445818464106941382832) (lf 131955623329876)) (node (lf 88521223381137) (lf 15906480325) (lf 3449251) (lf 88521223381137)) (node (lf 8560118009301034123428) (lf 136903762043033) (lf 3359067) (lf 8560118009301034123428))) (node (node (lf 1302673) (lf 31339772715033) (lf 136904835899593) (lf 98967589650476)) (node (lf 119307280507017) (lf 680003) (lf 2072805) (lf 16644882534)) (node (lf 29139809902627) (lf 62128917192721) (lf 3522841) (lf 29139809902627)) (node (lf 8707655931444491223180) (lf 1810525) (lf 3375473) (lf 8707655931444491223180)))) (node (node (node (lf 1597603) (lf 62126769446953) (lf 12986944728738332016672) (lf 3359103)) (node (lf 46730922074131) (lf 12752216218) (lf 132507057627309) (lf 116561118134336)) (node (lf 990879889489084556) (lf 7896134315035445444742) (lf 1007723) (lf 990879889489084556)) (node (lf 56627600613411) (lf 103367511432038939215151126) (lf 3473719) (lf 56627600613411))) (node (node (lf 1237127) (lf 132504104607913) (lf 108203214782563847118798886) (lf 105563317338136)) (node (lf 1237015) (lf 1564735) (lf 1974385) (lf 16913031292)) (node (lf 1318945) (lf 1679555) (lf 141303956250849) (lf 1318945)) (node (lf 1384489) (lf 53332287348809) (lf 3375445) (lf 1384489))) (node (node (lf 110512261177481) (lf 93696104703966975552176150) (lf 132506789404901) (lf 131951865233436)) (node (lf 1253401) (lf 141300197744817) (lf 974899) (lf 126458199326806)) (node (lf 123705863938193) (lf 8707854109071898083468) (lf 3178761) (lf 123705863938193)) (node (lf 8560118009301034107016) (lf 136904298930377) (lf 3440993) (lf 8560118009301034107016))) (node (node (lf 1187857) (lf 106115288719529) (lf 132506789159081) (lf 138550008840236)) (node (lf 7969822186296669536392) (lf 1613893) (lf 974951) (lf 16913465468)) (node (lf 10773096719422698307588) (lf 123709085524113) (lf 3211553) (lf 10773096719422698307588)) (node (lf 3288719399) (lf 123709890977949) (lf 3482023) (lf 3288719399)))) (node (node (node (lf 10000343173) (lf 106114751783085) (lf 141302345474265) (lf 3473791)) (node (lf 46730922074117) (lf 4362559541) (lf 9298240007368015970476) (lf 126456722931776)) (node (lf 4228128799) (lf 44535120453701) (lf 1711436586065690716) (lf 4228128799)) (node (lf 100616656707747) (lf 122610110881943) (lf 3350935) (lf 100616656707747))) (node (node (lf 22541666164741) (lf 3691421747) (lf 131407143297191) (lf 126454038577176)) (node (lf 47832447049751) (lf 96111964126363120197550110) (lf 62129722499121) (lf 138551887888456)) (node (lf 87045020344130017658339344) (lf 1925315) (lf 1157563659344281824) (lf 87045020344130017658339344)) (node (lf 89464347826474012186542088) (lf 53332287332377) (lf 3490133) (lf 89464347826474012186542088))) (node (node (lf 7379454313395251101828) (lf 104465954168998) (lf 136905372803303) (lf 102265856147496)) (node (lf 84628054144109948558278664) (lf 869299194036617376) (lf 811091) (lf 15302656096)) (node (lf 123708011454617) (lf 909391) (lf 3260687) (lf 123708011454617)) (node (lf 129205167022243) (lf 9150593986187843240136) (lf 3342691) (lf 129205167022243))) (node (node (lf 11879456905) (lf 136901614297257) (lf 16040960235) (lf 117659824472116)) (node (lf 102815008792731) (lf 125907840344261) (lf 7986798647) (lf 102815008792731)) (node (lf 99517413499043) (lf 8855378520966094717072) (lf 3424553) (lf 99517413499043)) (node (lf 12819243183) (lf 1826911) (lf 3424627) (lf 12819243183))))) (node (node (node (node (lf 1106053) (lf 12819226791) (lf 123710025162911) (lf 3375485)) (node (lf 7674638256168252833928) (lf 136902151184537) (lf 68727060930637) (lf 126456051843126)) (node (lf 981886983952621714) (lf 8412670172895966150788) (lf 16712016089) (lf 981886983952621714)) (node (lf 125906229469349) (lf 1744981) (lf 3391797) (lf 125906229469349))) (node (node (lf 11074183301) (lf 106114751766697) (lf 9445746396616225063072) (lf 1867783)) (node (lf 117108257235091) (lf 8389091373) (lf 7584210991) (lf 14227767363)) (node (lf 12819112095) (lf 128106595147913) (lf 1720442135247568958) (lf 12819112095)) (node (lf 127005338427555) (lf 118761685827734) (lf 3342663) (lf 127005338427555))) (node (node (lf 92918464454789) (lf 3825639445) (lf 1071984270166769830) (lf 98966515908636)) (node (lf 118209782161559) (lf 106115691372703) (lf 141303419363505) (lf 16913129596)) (node (lf 106113677910169) (lf 14832771277) (lf 3252619) (lf 106113677910169)) (node (lf 128104447402149) (lf 123709622509721) (lf 3473751) (lf 128104447402149))) (node (node (lf 918820095555379332) (lf 1515577) (lf 128108608430249) (lf 131952670539816)) (node (lf 84122774184073) (lf 1153027619828400288) (lf 2040037) (lf 16107995248)) (node (lf 93469629776035) (lf 62128917192781) (lf 3424537) (lf 93469629776035)) (node (lf 130303739076749) (lf 14967087323) (lf 3506535) (lf 130303739076749)))) (node (node (node (lf 1335431) (lf 1450033) (lf 53332690018385) (lf 3473789)) (node (lf 10403111059) (lf 105015911211163) (lf 132507057823949) (lf 15302344762)) (node (lf 121506572181645) (lf 98531217785703672605851654) (lf 141303956054201) (lf 121506572181645)) (node (lf 8412526040113556504708) (lf 12544200348022960848916) (lf 3359031) (lf 8412526040113556504708))) (node (node (lf 319495) (lf 132504104607917) (lf 1892455) (lf 2031751)) (node (lf 117108257235077) (lf 8389140533) (lf 1080995317913600174) (lf 16107724912)) (node (lf 12819095703) (lf 8560262142083443769480) (lf 141304224751809) (lf 12819095703)) (node (lf 8486285992611741450374) (lf 53332287348821) (lf 3490121) (lf 8486285992611741450374))) (node (node (lf 110512261111941) (lf 34638307581975) (lf 62129454243881) (lf 117658213859356)) (node (lf 6715326495144419672198) (lf 864796144030826654) (lf 9445818463007429755056) (lf 16644735060)) (node (lf 106113677893785) (lf 13758931085) (lf 3482023) (lf 106113677893785)) (node (lf 8560081976655523119240) (lf 123709622493337) (lf 3318163) (lf 8560081976655523119240))) (node (node (lf 1433745) (lf 35737953542169) (lf 128108474212521) (lf 105564659515436)) (node (lf 101715094446217) (lf 811075) (lf 2072757) (lf 138553901154406)) (node (lf 29140078370853) (lf 132506252353741) (lf 3277083) (lf 29140078370853)) (node (lf 1062946280693907596) (lf 53332555817045) (lf 3408241) (lf 1062946280693907596)))) (node (node (node (lf 873787397950718084) (lf 62125695639569) (lf 12986944727638820388896) (lf 3383707)) (node (lf 46732801122323) (lf 104466155389082) (lf 139104127590605) (lf 117660629778496)) (node (lf 990879889489035404) (lf 8486430125394151096454) (lf 1007707) (lf 990879889489035404)) (node (lf 30239724216359) (lf 103367511405016791359471638) (lf 3506487) (lf 30239724216359))) (node (node (lf 1368199) (lf 132503030800529) (lf 108203214755541699262988326) (lf 10201096216)) (node (lf 30238247673875) (lf 4228341815) (lf 62129856946257) (lf 123158724870216)) (node (lf 53328528793625) (lf 1794253) (lf 141303956250817) (lf 53328528793625)) (node (lf 22542605918217) (lf 53332287348761) (lf 3391829) (lf 22542605918217))) (node (node (lf 110512261243017) (lf 101717107859607) (lf 136904835916005) (lf 16644276252)) (node (lf 31337759301653) (lf 141300197744801) (lf 1007715) (lf 131955757547606)) (node (lf 123708011454621) (lf 663631) (lf 3162383) (lf 123708011454621)) (node (lf 102816082665643) (lf 123709622395033) (lf 3490145) (lf 102816082665643))) (node (node (lf 2214731785) (lf 106115288719513) (lf 136904835670185) (lf 102266661453876)) (node (lf 7969822190145161576584) (lf 46734412161093) (lf 974935) (lf 7969822190145161576584)) (node (lf 95119098552483) (lf 132505178546321) (lf 3178789) (lf 95119098552483)) (node (lf 7449485359) (lf 139103322218709) (lf 3506545) (lf 7449485359)))) (node (node (node (lf 11074084997) (lf 132503030849709) (lf 8302034753247350751392) (lf 3506559)) (node (lf 46732801155093) (lf 8389140539) (lf 1957999) (lf 131954281152576)) (node (lf 2080595991) (lf 40136939708425) (lf 7449862207) (lf 2080595991)) (node (lf 127004935774371) (lf 119311441649815) (lf 3547567) (lf 127004935774371))) (node (node (lf 22541666230281) (lf 3959857203) (lf 130857454854342) (lf 16644243480)) (node (lf 100615582834835) (lf 106115691405495) (lf 13577312605488510992464) (lf 1867855)) (node (lf 87046201075363972919820304) (lf 1925339) (lf 1157563658807279808) (lf 87046201075363972919820304)) (node (lf 89464347826477860678582280) (lf 48933972287513) (lf 3539285) (lf 89464347826477860678582280))) (node (node (lf 95117487743109) (lf 104465954168982) (lf 132506789404873) (lf 105564391079976)) (node (lf 84628054252200188107210772) (lf 1153027620231119024) (lf 811059) (lf 131956428636256)) (node (lf 123708011454609) (lf 1712335) (lf 3293455) (lf 123708011454609)) (node (lf 97318390292645) (lf 8265118743802991411352) (lf 3359079) (lf 97318390292645))) (node (node (lf 14026940553) (lf 136901614297241) (lf 15906726059) (lf 15302295604)) (node (lf 102814874558611) (lf 125908377215173) (lf 7986667575) (lf 102814874558611)) (node (lf 125905692565667) (lf 8855446076609906966672) (lf 3457321) (lf 125905692565667)) (node (lf 16040468655) (lf 6510338139) (lf 3252619) (lf 16040468655))))) (node (node (node (node (lf 1204357) (lf 16040452263) (lf 1008928926708908190) (lf 3391869)) (node (lf 1204243) (lf 136901614182553) (lf 68727060930605) (lf 16644489270)) (node (lf 1286173) (lf 1630279) (lf 16712016057) (lf 1286173)) (node (lf 125905424130181) (lf 12544200349672429731908) (lf 3473717) (lf 125905424130181))) (node (node (lf 13221798021) (lf 97318390276241) (lf 6913024035) (lf 1867911)) (node (lf 86321931657349) (lf 8389091357) (lf 132507192090855) (lf 14362894422)) (node (lf 10671579287) (lf 8560262142083443769540) (lf 1720439936224313406) (lf 10671579287)) (node (lf 127005875298467) (lf 999917878962077846) (lf 3408201) (lf 127005875298467))) (node (node (lf 110510650499205) (lf 3557072917) (lf 130857387475110) (lf 102265050841116)) (node (lf 100615985488019) (lf 105015911309487) (lf 9445818464107210014896) (lf 117661971955796)) (node (lf 123705863954585) (lf 15906513101) (lf 3326211) (lf 123705863954585)) (node (lf 128104984289447) (lf 136903762043081) (lf 3490135) (lf 128104984289447))) (node (node (lf 918828892453707908) (lf 31339772813353) (lf 132506789388489) (lf 16644374568)) (node (lf 88520954929289) (lf 565315) (lf 2040021) (lf 2031844)) (node (lf 1351717) (lf 62128917192777) (lf 3473689) (lf 1351717)) (node (lf 792728653582860428) (lf 14832853147) (lf 3539303) (lf 792728653582860428)))) (node (node (node (lf 1335443) (lf 62125695688745) (lf 12986944728738600517712) (lf 3506557)) (node (lf 84672462880915) (lf 104466155389082) (lf 132507057823917) (lf 16644522042)) (node (lf 720662262378037388) (lf 98531217821735768159698950) (lf 1153058409375531192) (lf 720662262378037388)) (node (lf 1368103) (lf 12544200349672429617172) (lf 3408183) (lf 1368103))) (node (node (lf 581639) (lf 132503030833297) (lf 61029808365639) (lf 16912539772)) (node (lf 7822230218758660702340) (lf 8389042221) (lf 1080995317645164718) (lf 2031683)) (node (lf 14966579351) (lf 8560262142083443753096) (lf 141304224686273) (lf 14966579351)) (node (lf 8486322024707362447494) (lf 48934106603593) (lf 3195211) (lf 8486322024707362447494))) (node (node (lf 92919001391241) (lf 93696104730989123407855654) (lf 57731273269289) (lf 15302098972)) (node (lf 7895918115861830975622) (lf 1581121) (lf 1007735) (lf 138552693194836)) (node (lf 123705863938201) (lf 15906611405) (lf 3514795) (lf 123705863938201)) (node (lf 8560118005452542083208) (lf 119311307448473) (lf 3375457) (lf 8560118005452542083208))) (node (node (lf 1433759) (lf 31339638497305) (lf 136905372803273) (lf 15302230060)) (node (lf 6789122479188201341064) (lf 1614019) (lf 1876181) (lf 16644964464)) (node (lf 24741763391493) (lf 132505178579089) (lf 3522847) (lf 24741763391493)) (node (lf 1062944631225090188) (lf 68725987057749) (lf 3441009) (lf 1062944631225090188)))) (node (node (node (lf 1089541) (lf 91880723694654925561987088) (lf 141302345490653) (lf 3408255)) (node (lf 46731190542357) (lf 12550750362) (lf 139104127590573) (lf 123158187999296)) (node (lf 1302559) (lf 8486466157489704943750) (lf 1007675) (lf 1302559)) (node (lf 56628540153895) (lf 103367511432038939215052822) (lf 3522871) (lf 56628540153895))) (node (node (lf 1630343) (lf 132504104607889) (lf 108203214782563847118569510) (lf 117657945423896)) (node (lf 30238650343447) (lf 4228309039) (lf 62129856946225) (lf 15302459464)) (node (lf 53328528777241) (lf 1925325) (lf 141303956119745) (lf 53328528777241)) (node (lf 89462576903014139050622984) (lf 48934106505241) (lf 3424597) (lf 89462576903014139050622984))) (node (node (lf 6198790635083801870468) (lf 105015642742935) (lf 128108608659657) (lf 138548935098396)) (node (lf 31338296188951) (lf 106115288670369) (lf 1007699) (lf 16644751446)) (node (lf 106113677861009) (lf 647239) (lf 3211535) (lf 106113677861009)) (node (lf 102815948431523) (lf 136904298930329) (lf 3514795) (lf 102815948431523))) (node (node (lf 9731940489) (lf 136902151184567) (lf 9150666052579048063176) (lf 105565196386356)) (node (lf 7969822190145161560200) (lf 46734143692805) (lf 974903) (lf 7969822190145161560200)) (node (lf 99517145063587) (lf 132506252353681) (lf 3309863) (lf 99517145063587)) (node (lf 4228243495) (lf 123709890863261) (lf 3539313) (lf 4228243495)))) (node (node (node (lf 13221568645) (lf 106114751783081) (lf 9445746397716005191840) (lf 3539327)) (node (lf 46732801187861) (lf 3959857197) (lf 7584211051) (lf 16644571200)) (node (lf 6375596059) (lf 99135754527527676485877768) (lf 1720442135784570974) (lf 6375596059)) (node (lf 100617059377319) (lf 122609976533143) (lf 3178821) (lf 100617059377319))) (node (node (lf 40134926016521) (lf 3959873587) (lf 130857454854310) (lf 138548666662936)) (node (lf 118207768879251) (lf 106115691405487) (lf 13577312605488510992432) (lf 1867983)) (node (lf 88521357631641) (lf 1053962173398220994) (lf 3162371) (lf 88521357631641)) (node (lf 89464347826477860678565896) (lf 53332287234073) (lf 3359063) (lf 89464347826477860678565896))) (node (node (lf 95118293082253) (lf 101167352037526) (lf 132506789404841) (lf 117659019165736)) (node (lf 84628054252196339615170568) (lf 1153027620231119008) (lf 679987) (lf 16644833376)) (node (lf 2617548835) (lf 1695943) (lf 3326223) (lf 2617548835)) (node (lf 97318390292621) (lf 9150593986187843240088) (lf 3408231) (lf 97318390292621))) (node (node (lf 11879587985) (lf 136902151184565) (lf 130857723322538) (lf 16644472884)) (node (lf 120409073885339) (lf 125907571875973) (lf 17249018089) (lf 120409073885339)) (node (lf 99517413531813) (lf 5839167571) (lf 3522857) (lf 99517413531813)) (node (lf 11745452199) (lf 6510338135) (lf 3449251) (lf 11745452199))))) (node (node (node (node (lf 1335429) (lf 16040583343) (lf 1004422578034032798) (lf 3416479)) (node (lf 10134659219) (lf 9150418326558640242840) (lf 132507057873069) (lf 138550679928886)) (node (lf 88521223397517) (lf 56630687899719) (lf 141303956185305) (lf 88521223397517)) (node (lf 125905692565637) (lf 12544200349672429731860) (lf 3506485) (lf 125905692565637))) (node (node (lf 73735) (lf 132503030833321) (lf 13060772241828601151522) (lf 16107233392)) (node (lf 99516339658901) (lf 4362510381) (lf 132507192058031) (lf 1867843)) (node (lf 12819095707) (lf 8560226109437932765320) (lf 141304224751857) (lf 12819095707)) (node (lf 127005875364007) (lf 122060220711062) (lf 3424585) (lf 127005875364007))) (node (node (lf 92919001325701) (lf 11363446580124630417428) (lf 1908841) (lf 105563585773596)) (node (lf 118209782145171) (lf 105015911309471) (lf 8892402629997261095088) (lf 15302557780)) (node (lf 123708011454623) (lf 14832738501) (lf 3350935) (lf 123708011454623)) (node (lf 6789194545579406164104) (lf 119311441666201) (lf 3539287) (lf 6789194545579406164104))) (node (node (lf 9961593105864873607174) (lf 31339772813337) (lf 132506789388457) (lf 138549740404776)) (node (lf 119307817394327) (lf 581699) (lf 2039989) (lf 16913301628)) (node (lf 24741763391523) (lf 53331750363153) (lf 3490073) (lf 24741763391523)) (node (lf 1062946280693907620) (lf 14967070875) (lf 3285391) (lf 1062946280693907620)))) (node (node (node (lf 1597587) (lf 62125695672361) (lf 12986944728738600517664) (lf 3539325)) (node (lf 1220629) (lf 12752216234) (lf 139104396091565) (lf 109964048269376)) (node (lf 990879889489084564) (lf 127008023060679) (lf 1024123) (lf 990879889489084564)) (node (lf 30239321546787) (lf 103367511432038939215151174) (lf 3424567) (lf 30239321546787))) (node (node (lf 1122439) (lf 106114751733905) (lf 108203214782563847118798918) (lf 100065759117336)) (node (lf 7822230220957683957892) (lf 8389042205) (lf 1076488969238724782) (lf 2031811)) (node (lf 14966841503) (lf 12175328519692063703106) (lf 141304224555201) (lf 14966841503)) (node (lf 8486322024707295297670) (lf 48934106603545) (lf 3244363) (lf 8486322024707295297670))) (node (node (lf 110511187435657) (lf 93696104730989123407855638) (lf 62129453998121) (lf 126454307012636)) (node (lf 7896026205551422750854) (lf 141300197744825) (lf 974931) (lf 15302574166)) (node (lf 106113677893777) (lf 14832738445) (lf 3547567) (lf 106113677893777)) (node (lf 8560118009301034123400) (lf 136903762026649) (lf 3408225) (lf 8560118009301034123400))) (node (node (lf 927837191354318982) (lf 101717107974297) (lf 136905372803241) (lf 16644407340)) (node (lf 7969822190145161576596) (lf 1630403) (lf 1876149) (lf 138554572243056)) (node (lf 29139809902597) (lf 132506252353737) (lf 3178785) (lf 29139809902597)) (node (lf 1062946280693858444) (lf 53332555767837) (lf 3457393) (lf 1062946280693858444)))) (node (node (node (lf 2483101701) (lf 97318524526761) (lf 141302345490641) (lf 3441023)) (node (lf 29138736029701) (lf 104466155389082) (lf 130307497500845) (lf 15302393920)) (node (lf 2214846487) (lf 1646665) (lf 2072701) (lf 2214846487)) (node (lf 88859811084653856798556166) (lf 122610110881991) (lf 3211583) (lf 88859811084653856798556166))) (node (node (lf 1122313) (lf 8855301943827497287824) (lf 128108608413863) (lf 15302066200)) (node (lf 47832447000599) (lf 4228309023) (lf 62129856716849) (lf 16644636744)) (node (lf 53328528744465) (lf 1794243) (lf 141303419248833) (lf 53328528744465)) (node (lf 89464347826477860678582308) (lf 53332287332425) (lf 3473749) (lf 89464347826477860678582308))) (node (node (lf 7379382255801213173892) (lf 855785096552431766) (lf 128108608659625) (lf 94569274638376)) (node (lf 31338296188949) (lf 141300197630113) (lf 1007667) (lf 138552827412566)) (node (lf 123705863905425) (lf 778319) (lf 3244303) (lf 123705863905425)) (node (lf 129205167038635) (lf 136903761928345) (lf 3539297) (lf 129205167038635))) (node (node (lf 10805715081) (lf 101717107875993) (lf 8855486620552901755048) (lf 116560312827956)) (node (lf 10404224882845128286226) (lf 11953832472922519257092) (lf 7986798679) (lf 10404224882845128286226)) (node (lf 125905424130211) (lf 8855446076609906966728) (lf 3408169) (lf 125905424130211)) (node (lf 11879702695) (lf 9298167940976811344076) (lf 3359091) (lf 11879702695)))) (node (node (node (lf 10000375941) (lf 132503030849705) (lf 9445746397716005126304) (lf 13422878792)) (node (lf 86321931657363) (lf 3959857181) (lf 7584211047) (lf 138551351017536)) (node (lf 4228112407) (lf 128107668906183) (lf 1720442135784570942) (lf 4228112407)) (node (lf 127005338443943) (lf 122060287959238) (lf 3211591) (lf 127005338443943))) (node (node (lf 40134926082057) (lf 3691405331) (lf 1071984270166769830) (lf 92369446043676)) (node (lf 100615985504407) (lf 106115691405471) (lf 13577312605488242360368) (lf 2031695)) (node (lf 106113677910173) (lf 6241755205) (lf 3195139) (lf 106113677910173)) (node (lf 97318121824421) (lf 123709622509769) (lf 3408215) (lf 97318121824421))) (node (node (lf 95118293049477) (lf 855785096552431766) (lf 136904835915977) (lf 15302197288)) (node (lf 84628054252200188107210760) (lf 1153027620231053472) (lf 13651140118577370775602) (lf 138553498501216)) (node (lf 11208532131) (lf 1827023) (lf 3375385) (lf 11208532131)) (node (lf 130303739125925) (lf 9150593986187708924056) (lf 3424615) (lf 130303739125925))) (node (node (lf 14027071633) (lf 106115288604825) (lf 1941613) (lf 138550545711156)) (node (lf 102815008776339) (lf 125908377182341) (lf 17249018073) (lf 102815008776339)) (node (lf 95119098552453) (lf 6107603027) (lf 3178801) (lf 95119098552453)) (node (lf 12819226795) (lf 6510338079) (lf 3187075) (lf 12819226795))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbbe01a82ee862b081c26041fd806607f2189c35d06290c461ae8310861b0d7418942e786aa0b9a185c35506150c261aa830885cf0b9c186430b85ce0c2a184c2e706110046008833c8013002419e400f801e0cf2009c6ab0025178635880128bab1abc00945cb8d4a004a2e4c6a9002516b63508012866f0cdc00942ef85de004a198c33100250bb6176801280cf172c03345a18bf616822cdc6010b59000630080008aa717fc2a941218b3604822bec59b0af9137e2fe84de8b4f17f42d345c58baa17122d5c5d50b5516a62f885ee8adb17c42f0455b8be216a21f0c61307c1137e2fc84de87c317241f041218ada0482033c55b00cd154e2a980668aaf155c03344c188f21304255431987620c622ecc2770e85150e3d287ac805300a42a1420186c20802020c7330e4d009e01380408aa30ebc2a8447188e21e5a2ccc4570f8111761e2873887cf0bbc1f34405847a1d621bcc2710e59065e015819685ef0b9417b430d805a0c32185c02d06150c260168308833f11740cf430185da0c0202cc02f00b10156017805480af00bc02b435b86b60de21bdc35b06f50dde1ad8376819b00c406640cf8062033a065c031019507f60fe86fc835b00cc0d641ab806606aa0d4c033035106be01981ae86bf0d7c20244a986c212a2255c361095512b61b084ac880f0d7c203431585de0c52188c2ef062112be1b084ae86270bbc189412986be04a22b9c0310e151566187843a8aa30df405b83908a7f156403340018a7e000229ec043038d048e075808280fb01f40914171800205c429e85ff0ae515163098550843708b410d806e884f000421385450b3217623edc1d5051d1f66103806e8faf0fe41cf47d58192096a2dcc259033a16e21a7c34d069e07aa3e9c0310066095a3e8c1d7051d1f3e24684288c8b0abc15086448adf15bc0334319881a0c641c747cd80ce04e42b7c5530bfe15ba3e5c48d0f811f260ca849f08690e9618783a48bcf02c407745598bce15623e3c51902ca11fc0f747c584721daa3dcc3e505211eb63d687b886070bb418145db8c26176a2bdc2470af606da3e1c0bd07411f060c084288f7f0df41c3444386c20d74221474384b6096405f87428f7b1ebc12c47bb833a09623dcc4c909960d3423c833c8f6f008c05747b587c60e7a3d9c05301e50d1e1a3834306491ec605280f48f5f0b0c160806e8f5b0bb417783248f5708bc39447a9818603ca3d3c04d01051e961b0835b09911e8e1be83928f430cec1fb479f81620fe41d0479d82e607540f2479b82e6066c0ea81628f3303ec087419f833e129c21e479784661e5602881ce8f27143c29047918d2e138c34e472f88aa10ea2e0c0b301b90cb61eb847300a60cb22a4c5490b810d9e138872e863b0d9c18e478f87da0e1a3c6c4d5070d150e05a80b30a851e2e11c82468f13063412e472b848e13741c3457b8e5615ea3c3c18d03751e160cc87108f0702dc27d824e851b03e41464703845208640374569877a1c0a2b1c5fd0ac5153e2a785688aab1554033454b8a9615ea046c0bd01191e060d082588af317f42bc470386ca104a2d7c0c704b90cbe2d7832e8b671c0c2d9477f81860e8a081c08b02051df6061825a8ef70ac412c4779877600fc070477784ee096a3bac09b0711039607281c68ee7066412c416d82da06f2081c1250205159e2ea85668bef05142fb4771889e0d9418e476f818609723b6c30f08aa11023b5c4f9032a09323b4c45703911d9e0ca844d037116f630985bc8ecb0aec1484763817e01ba10fc21f00dd1d8611a822100dd0f9e18a84630621080623c84ab040e0804147412982520f9c202452586fa0e42291c525099a148a3afc4d109ae14823aec05d0ead1d6e30485b58bfa16d23acc4f50566093a3abc75300de03e416382908ea7074c3a94755893e12ea2d6c5ad065d1d4e162828e8ea3075414a474f858e096a398c2bd0e611d361fe85208e97085c0374749839e057c0e8474787da104a3a2c2bb04b51d0e0ce806e8c7b0aac31e4741854e0aac338473f87ae143239ec49f08611cee0d081cc8e730c3c1d147378a1a138429d473583320972399c2ed05de0ca2398c2bf00dd1cbe0ce872e824707e4091806e8e5f0b0412b472d843a06740e7472b8a961612394c21d00dd1c9e195832906820c0a2a4c5490ba11c961be83888e470c3c22046078c0e16ca390c2830cc90f4e1eb83d30db90f361eb83cd0d951c7e34b81590db11c7632d86630a66199238dc6750cfe14ac33e471987ae0f1c36a47178a3a1c5630885cc8b17162c309855e8e27019c19785550c0216b2388c25904ba04ac06645d38baa174a302c6050c0f181c2e745eb8df617aa387c6110bd1177e2fe85de8b2b153c2ca46118c261842386c5df0bfa185a2edc5db08611c2e092808b0195163e30b85fd0b1d1c260d084408e0f185c382c5fd0b8116262a785888e07181c2b047018a9a161a2fbc15700dd15462fb84de8083019c02085530bfe154237fc0f90521168e27c843109b609422aec05d03dd151e2d180670a8e157237ec161035d16e60a3815b00dd15362a685b88df7181c30246f98c26176a37bc6130b15150e00080670a7e18042aa45418002150c2a046f58c0e16ca379c001065e15042fd85ae8b07181c2c14151851607aa0a0c151028201ba19cc3390025) (q (ReplayFast.packedGroup 6 0x12d430244b98c2a186c37d85d30a3212e420646958d2a14cc36d48378d2214cc36446ab89c21aac135869e906b138c419c67b04d61a5a418c79104d619e2343c03304c61b0c33f82670d0e06640ce881f0b9120be34082670cf520ae415882d89c619ea415c2671053138c34048278066067440f882589c61af240fc7af103e01ba102c4cb09920814411c479095d2086219853306f5207e062825a903b138c31b481b88e6014c0e8438b85d20b941c547e188e61ede02881d0819b0494066471b80b203ca20bc0ef003203ca1b0c4370619011618787390ab20e7c22087e100620d841028403082e0cd4037832b064a0114181464188c2068422184e509ce1c2421e825d04b200d4103812b00de073432080bb0186013418881cf07ae01f43db80f4839b072403c81cc8c8311840d084e709c61c2412c843d040e110c01a825d025601bc190850d09c21c6c40382bb0c8208943cd81c9039e006c02882ef018e0c42320c81b0c86191c15386409037206433d4321806a09741cd83210e2207340e78005001a08940c5471b8512068412c8461087a097409584e709c20b24166881b053e0a9438d481b8c860a8432a4819855e0aa434f48178342118421e4815830a05dc177844086430c8418846078c0e1032339c30709e60ec41fe867309a6136438340e1807e0ef407041ff83fe080c0b143b5876a0942409c78d0a311f8e0c681c68edb09fc117821d0f5e01bc39dc0bf04bd171e13b873a8b8709dc05f80f283e707cc0f884308b23053c2c844a5894a10f22ccc8070d19164609f806e83531db40d4855889bb12340c0859903de0084276834b0601136e29a815305c510ce14085350a190ed60d980dc819704b4065439389f202dc1da830709b60e4c26e84d904a2164421944db89f2171c2e185950ada094426d843280ef0f44298836f064a0cac00e805500ee01e43f184210a870f8c2a147158a421c54207470f8e1e147a408c7dd093e1c3a407c3ed0bd5203623785330a1917ae28785190bd61d521c2c49f070915262a4840c9017118438444a18896128425f449d89461274389480986fa026c3c7470d803a00940e642c9840e0b22306c36507da143c28c86090c1618342da85a90ba612ec3b584130946127406b81330fe90e163ee870d08690c662e983190709181628c8605081915262a4838e900f138c345429b89ce0a6a402c32302aa03ca208c3650821200e052810c90030e8c1cf812d0fff021c06547fd86260f14186472987361102303c6070709144628887288ff702c407947298a261c4a1b4c5130a390d8e1b48362872b0c141ca468986ca113c25f4673885e178c2ef85c50c2e0e3c26a87f88b3b0a04339859d0f5e04fc39482da8ce7053c11782e28b1709442c580dc8b7f0df41c3838f0b271bd42df458f8b8a178a2a8c58f0fb90ce60bd818706710a6e155829b0ce503c607980f1029202ba0dbc68909ce06da119c7830b26154210fc233043d16e62dc82e08b2315b42c8476384e61ebc12c825b034e1d8a2b1c5630ba11fe627983fd0a391fde2f584ba8feb0edc1c6823705e61c4a3f9c27504b51f96220843b035308140d445b38b6603723f1c53106de0f4421145938b8a164a38bc71708191c961d787248adf0ee41f6856f0a311e261d787be8ed70ee41b481370e8d1abe187843b08821f94102833b0955167613a87af05b90ace1dc878e847b08f4159876b0b1e1f8a2b7c6090b6a0e322aec2290ab915561fc8792822f045c06e41b785360a8433a418f8566147a0b6c2d90faa1c0a0b3c2e905ca0e1201cc1670a8200e40b6416782ce063c0db424d849a1abc12741bd837a05740dd41b9837202c43c443eb8162096a1f0c2b7056a15521c4c1b7002e06ea1c0c2e905ca0e2219fc37f07d60fec1f042f78aa615542ce800107020e1c1c4833f05ed04ee2b7813a8a8b0ba417585448fe314542a247ef893e13c428e47ed811202b211bc37f07d60e1a036c06d00d208da387c70f09791fae13a82e305ba0b0c38147e9873609723f3c16b0cd91f961d180c906be0e7a04ac3b9012a0fbc1c347e38a2a1f723f0c43b08821f7e10284aa8e0f1474383838e8e9b13cc3a647dd89e2127c28f47c18eb216ae3d686f08617155c2d0830a8327026c13482470b0a152c01f8767013609a412385870b0a159c2d5854b04d20ee4396803f089e1de40dc87710266064c2a347ad89c61b9a3cbc45f08791d6627087428d630024358474389d21b92399c3fb07fe1c4a396c03b026e0382223c447089e10ec18786b68e4f0e041c3455b8ab61dc22b2c4f50326128c126858f0a3d156e2ad85648e1715cc1d0436386c61c4a37ec03f077a1dc2357c1930d5d1ac6008800f0b5914a629585290d291abe0c780288d571384273867e8d530bd41c646a581ba157c37b84048d4315e42f6454786aa151c173462d824a022c067462780ba0792310c2bb04e60b64381861f817e096a309c22304fe0b62300c7d1001d17fe04482908bfb0a2c16881ea8bf7013c1b980828bf303f43b242c781f20b1c14945f1843208a4146c731051a01ba2f7c239049d178611c824c8bab1234243801107cd172e0f581e5090e123400880090311154627d85508027189c00945c98c5a17822d6c62b0ba9130631085ca87cf18942e4435d8c3e16b219ec35d07cd) (ReplayFast.packedGroup 6 0x1b941fe86d501a212c404a80d903320fe4117804303a211ac315836107be0e7a021c62b00a2010c18680c70b590366360862b01b21dcc0bb87af045e071c03a82a1053a1bc43378249892a07ba06cc5af0d8218ac2d681850f7a08bc29e40958d8218ac0d080d908ae02542d78379087a16b440a84ab0e1a11e42144215857609620f9c17f0a7907c6360862b0342118c12c87af00a208bc0e74135874e0c7c1d04103805619f206cc1a108c61c8a04ac77302ee07343d7408b88ae1102019c26d0cf900ae339867109c620cc13185b9006600ac095825d04b200c427184e109ca022c18b84090962034416086e108c2190422184410b2201bc11783270622190423082c1057616bc1cc84ab066a0cec1fb8103015a043a015c82d0ce6022c2dc825f09c620d427286c704d607c404d84490e22127c278842b06ca0ef418b82490c4a1af435d8095061a135426c802b0dce1674326813507de104c1c687170b9a175c1fc86f90a9e0e9c21780b106360362015c3bd01360e0411b802b0892127c278826b06ca0fb40f9860d0902120c38b81f50b360ffc2cb82a1057107c60158449093e0d941de85b70b6a16a42e88755097e07c431286bd0d76176c0998135026e154c326857f0b3a085424286e68bb71af4312874708261b9c1f786ae84bf022c019882d0b7217ac27183db089209ac1de82630c4a097c36786a70c461aec34b84e509c216bc36386e703e6183415884850ee619b41f38223064d097e1ed844904d60d941de831704c61b3c35e86970bb608bc10e87af00de032412f45db88560c34367869709ca1af424f84f10d8e026c04a84d509b210c42f185df0ba6185c28e851f07f20ac41cf850705c204c43a385db0dd5025635e82b3012a1bae37386af8b3a19322f5c08b0892127c27880330b72098c2d886f90c2210c4269877b0a3d00ce27180328bb70fbc04a841309b2176c2e640338066140e27086e681ab1384375403389c620cc271850f0b720684045831700660c340cc819d06ca0ef413184e50d8e0fb437084f1093e112438b85eb07f21214336850301aa1b3a281c6bd018e0e7c1f3850305de1aaa1bcc379033a0874357801b03911c461ed86ce8db700c438846c3806a0c42357c06b00ae0de2355c7af0faa01ba162c19d058a0962339c26d1059022e045867310591a1e1e286ae8ce709b4338c4e30cbd1676295859c81170344045866989c61ad22dcc82b048719f4133868483e70fb42878365077a13c424f84490fba17ac38b86150c36186424084830dea174c2b685a904861dac25f84d903e61cca294c65f0cf6099434043db8892127c339439b801a1e12063c0c7074d0e660d0843c825709740958258872f202c0d080350fd20c4203fc4e309ce01fc4198636840b143c28e407f84c6022c27384e300fe20bc40e407f88de08c441e85330f4a143403f83c10b720c443d7880b0a520dd4102825c80ff13942378231107a14cc3d2850d07b60e5c1cc839b0a52032440582e104b208140ce807f00dd14a6118883d0f4a0b043d78255039e110403d83b38996208c264439984ba1ff41d3439788de08c441e85330f4a14341cc83970fe6097440587af040a01fc1714031806200cc12e43278392006c0e742ef844a010c176c17f03a1022e40e808b108103561d980d481a7139c416404b80960bf4193408b89ce20740458834819b068412e408b819a214440e84e709c214cc0458677077219c434380d301aa14a4176818110710bb61318473107a07243f08199104e1304177833105da1aaa294c4e10a661a1c33480d38a66098c23984e101a614a40e446ab878a2082343c26308e6012c0e8817f0cd214a633f85290ddd19c627082230cd219fc14e86708cd30a8415186688cef1394426408b900e098c15d80cd0a661394428881d09ce022c27187d50d8e19dc15d8259006619ec35e8853055e193233bc2bb04b206740d0803309c21b0c37786eb00de211411787e08117098c15d808b04b5034e299826309c219fc37786870a521f82066c26309ca214440e84e708e614341d483c501a620ec40382bb0fe6022e3b2808b0199034e355883109e6034c36d867690ab139c41c86e68593068421e825904ba04ac1644851903a139c428884890a70aec12d8259033a211c117806f024a1d92428c47307a210cc41a4593809606140e8437b868a0dea207c3ab07da0ff428786090ba2185c28c840d09661fe206ac4f301a70ff41be80d301ae03542c9878e81a70ecc1f6840f0b9a173c2de86f50a4a034c3c4434986920c0a427c4e30d2d213627186c69097138c326484989c61b62423c59105b11b7e27186e08a5309ac13186ab09ca1b7c239883d0a5614d43618529108e1bac0d081cf00a21ef2423c8450576201c14e86e7030219c2422c49f09e2096412d815f108a17240c286e6908b02c41dc80c701161b5c1fe85250e0a185c3fc85150eca201a293c5270a6614ac37745278d36149c34f48438a6214d434d46d387720ff440485938b261492349c6930a661b4a420c4e7105520fe16c82090b2120862398329064a014441046df8d2214ac36645298a521b7a41ec02f0066073a3fec1a10ff920ee25b84e709c620e6150867a8f5b0a8440346db84d61a4225cc2bb05b512de27087ac8487090c3c744b58a1e0ff425c87f9096e))) (q (q (ReplayFast.packedGroup 6 0x57e10d849103d503ae0f181d500fa0b1c2c98123066a16dc24a82cb0a3a12a4075853d02f207940f684e7041611fc376850f10221ba2075c2bb01d501f609183350b6e002c24a81d503c60b2c03e85f10f3a07ac0f2834f092205940bc84a901d60ac4398814f0226023c340867b0a521b8c3708239048e15b42c040eb83aa078c00585f103ca05e40af812303d60d141a7857f000e003441f8209051a1644041811301d602b203ec123001612540ea81e3059606940d681f700fa058c0b9859303da03e42e641f78f3a197a0d6c1a5092a07540f182cb052603e42c9865e834b06c40b1c1d503c606940bc81e502c607dc0d641a58b6e12540ea81e3059614f2091c00b092a07540f180110fb60a5407c812303d611f410d81f9095a048c0ea829501f2069426e412383c6075424a829501f2164c165865f03c60754005812302f207942f881d5092a078c1bc84da8247078c0ea849500220a5407c8593090e0de4100849503aa078c165851d02461a5a100c31506f211fc24a87db056216dc0ea81e30596144c33a820104221a62289c315092a078c0ea829501f2164c3ed82b10b6e0b2c09182bb0a5219ec34086e10f8a143c2a84315892a0044243831486f31254008848706f20c560f181d506290de624a81e303aa0a5407c85930596197c2db84950022121c23f81e303aa0a5407c85930fb60ac4165806d0a3a0b3410886e080db08040d281230f36001c24a81d503c60b2c006867b02f207940f6837900da144c3ed44db85961a5a0d2c49503aa078c165820103aa06940b181790cf508060ea81230b6e12540f182cb0a61048e0ea81e3092a0b2c09186e482c30994342412383aa078c00584950f3617c40f281790a8e048c0f5816109b60804282843c862b0b2c37141238b6e143c00581d503c617c40f28179092a1e6c2a382cb0dc6176c005857f000e00340ea81e30be207940bc84950b6e145c2ef8113015a1e6c2a381eb02c216941a281230a72175418a84fd0879048e16f82e302461cc22d2c5db001615fc003800d03aa078c2f881e502f212542db85170bbe044c056879b0a8e07ac23f8161059600443ed84790e62169404183770f2e1b922d2c037009e1114182865f0db2178c2d286b50ee20edc36345e38df614641f686c68bbf0d3c1fb45db8016164415e87da8baf026c1f683b90a32183c30485890b6a1caa2eac007001a044c16c828301591746279867889bb07540f181eb001613743ed421584ea08522e6c34d0221172e15887da8a431e7c29045b78b6e078c0ea849505961b9a0fdc1fb095516de0ea81e3092a0b2c2db45b984f61dba2dbc4e10dc9165e04d863a83c7078c3ed459380161e74112874a8aff1f6c0f1849503aa0b2c27286e48423143c40882110d2d0b2e0bd82cb03d915b6308850f0fb9154e287874c8a8312c4259865e859712242a041ff84721e0a0f1c1d500161254030805d00221cc414a81270eae0b2c0ff820703c611f22a3c1eb0922172a2a0c497002114f633d853185561a5a26ec1f909b9147632f86e108961b8a289c1d5001607fc0f284dd8be20b2a259c6e3089e1ad20b0c15f02c2068c313828c89430f241eb86c2863b00f418e449d866a1e8224ac0fd0ea10e1e04d838688f70244393444d842608341c644438a260fec28e84b3081910c615e8292882713241a284c481bf04dc01d80de88231bd437d8812880f1bd439543dd90521a121dfc0fd05210ef60b781690a810ed6139825a874f0154020428587aa0a14081429788f60a5a1cdc27f009a03b21c0c22709b90bde1c082f6808b0efc022438b87161fd21ccc269076900e61348038849b09a412641938472064a1b1c35909390d4e1a98362872713cc383438d86ae1cca1bdc27110a50de624885d486c3115c40a435180160e6a1a0c27106f10cfe10684a0835311540d4433d8772202203bc46d00ed036613480d883e708940f9404b88d6012a18fc46b0b250c4e13c864085370a1440d41b7853606da188c513067d0c36016854685f7210c34a42f18d821ac215cc03506790a7601a831284d700d4186425f83a60a3a0f8c3e3080d077e0eb8294820711bc298850c81b3065406c40cf80d2013406780f281b311341c9404386820d6a019c05b000a009400d81db03be0a44041835102120402015c2630b7200ac0198665020609ac34e862b0d821b94021868d10a6194c27480d7855e1bc204ac4e90de1010e01581030b7200cc33286e50c5609ac34e84090962034413185150086025436a80d708d607c437483130fde185437a80d9053a097c028832909da0f7212fc18502ee16b4131826b04be1a7214ec2f105f60ae436540d988d618ac068829d01b20e6c12f85ac8573026c392425f8c561b043d78259033a207a06cc46b05fa012c1bd842881af1b5431586b706220f6c045c6e90342022a04ac0430a2a00ac08185b900661994372826b0d3a12c40688263012a1ba406c84f1093e1fbc0c6819d0c2a186c30c86f50ba615b412f82b90d6e0ef422484110862035c26c84ed09d21b2c15986f085731b04315846b0d560a7611787b68087040c01580330cca1b94021825f8302031e14e866e808700ac01986650b72098c081826b0d3a1b941fe86d501b20674360862b0d5600ac37284ed005600cc33285b904c61024081826b0d3a) (ReplayFast.packedGroup 6 0x81c03785c701ea12ac03d8023066a0c0c196408984f2000c04480f10792030c27183a3006a04a427287370b72096c1d0819d034204bc135835f00de087c19d8373053612bc19680250692131a094c46108e609aa078c00301120c9c23080f1078a13fc10040f1800609e4193846102521432044c32f08c204d404484a10e1102260d0846104f2202c39b819f006a1b0c095847100dd00de01b869d041200dc3a1406d8b7210dc3bf4037909e03c4270827b02820f54036803701120aac279814d00161b5c06180ef082e027c2e4413589e618d2078c241068209ec0a0835109ca0cbc1e480c30a1a0e8c01a826b0b72096c09a8323040606ac097800d000e03c4037435189c60d4427986ce86a30f2406185b90a1a10dc1d1427b800609ec40e43418a0204a62708128834f13cc10d414180062072094c53b0962000c0368037011213cc018834106a20f24061874f034e05041d0814902520d7c1f1811086a31b5c1558692868318f4318432f89e213cc368432789e218e215cc445057210f2190c6d509ee1ba218ac29f0ca901161f68044824717b434440cb81960e7a005c12300150b2e09187aa8593048c42342c782461db2162c1230b390ace09186aa8553048c2c842a782461faa14cc1230ec5087e091821e82db048c0b6400982460022007c123001d0976091860084a7048c3814211824617c2008c123002107ee091862083e7048c3d741b9824617620dbc1230ec1069e091875c8317048c2fb414182461d5a081c1230e6101be091806e81ab01840f2834f0046044a044c7410d3e0ab4335406d8b3206dc14c869e806f206432a82ab0c8d000e09184f109ea13cc00180370cca1ba436a8685034201b42d780310256022427a80370d0a01b401884f30daa13c437480030cca06842d7812303420a9c15482990cde194c2cc879b0eae07cc2d640898d3a1eac37283610ed101b601b80030cca13d4342827100ab084434e403789ea20a400184f1006e198413c80d5024613c415582af05421a64327859900620dea01bc123006e0344120805504f211840d084e30e1210f4018825902560c843ec40558246138400184f30cba199c15582af05420ab432d863f0cb2195c13a8215057600c40d3859102d900de27a882909e200dc36f404580aa0aca01bc045006e01b413c84610866040c270869b05561bba036c0030ce100de09180450482034427980030112139427084e300da09e4405881708c20684286803104b209740958207016201bc0e680370dde14ec10a807f8542166201bc16504f206841878461102e0344268807f0986073c01b86c70136091c2c3856701ba0ee41dd86b280db000c02284e10cc6199c22c82ab0cb61c7413a850c808b048c12080d109e6000c04484e50962062c02284e109c6197c13c880b102e11840d08313086600c412c825d0592081c1ce806d028207340b2807b08360fa40dc883303f61a4415586cc83f7134404d8019099e0eec1c341b98d1e0aac35c407b80f602040e7418b824612c412080d109e6000c04484e509c2138c0c58279102e11840d08313058a1434018873704b216bc09587ab06820b4c3d781cf064e12ac03a80ad093a044a0c5c0030cbd0226091865d04f2202c23081a109c60d4401a86c30db61e5c12c812b000a081c03781cd00a2062c11281ce80ef1184229865e800701dc37284e5000501de276800389e2000c36f80770d8e138c00140778006138c00181b109e613d406881fb01121b3c34080770db1022609181b9096212cc04d8253000613d434086d90d6a09d429a803f0776138404480310dce1f9c157864d02a61faa0fdc253037212c400184f309ea1024367868104ea0b1435a8503007e09b41f682a103f50b1622f868684a7000c129884e8373000c129884f000613c436f84f50006138441481b904c3138c37141fb858a166405887448373048c001827509e614cc22c84e30a1a00c436781b9034e1aac11a86e7054212e42cc41b98e520972044c26d09a2091c2c385850ace152c0dc80dc80331c0412340038d96025427a868509e61b5427886e904a61a7413682a1055e0ab42cc86530cde0aec2fc87d105e20064105822b03f61bb400186dd04c200fc35b830f0e5e1b92001c12300c2002c0a983f50226044404480f90b5a000c3814261813609b426783b9056616ec2a7857d01ba02c413084470f0d006627a868505960aec3e885f905e2018404d84cf099a134400c86dd056616ec2da85890c121f1c123401982460aec3e885f905e20184005815307ea044c08880890b5a000c0118019058d0b2e09182bb0fa217e4178806100160fa41f686dd02a6044c088808901f216b4001802300321c0c163c1ef068a020c3ab425385561f0210dc4e30d9d01de03b804588be0f0410d80450a1a094c39c404588be1394271804480ef0c3c03b42c5899e026c1dd85b3070d0a36365823f89da1b92108c2110dc9025604a86e48437117c391421189d2082615586f0840309e41cb850c83f30d94224880e83ef015c0e341e382960b620d6c55101d5069626a87ee82f30ef419740558eb6146200ec01d00a9057e0bf801f03dd048e41286c081d709943e2407d847e02cc128406d82560b14037400b80da002c0ea81e3024601f4163815f0b9603aa08fc11f01b5058e363809b0c6d)) (q (ReplayFast.packedGroup 6 0xe40dd803b0aad0c9e0aa8326886b0554129426f84de0d440a8825a886706341ae4431817e0a92217c50f08961214107849f0e1d0bee258831305f50b0616081438286040a182c305085d10ae02680f28837035414842c1882e0b6c1608036882f09cc16e82e3046a054219cc27f05a21cec1654337817e01ba198c5270f1e0bea191c1f5062a050c0fd4101801a0754005810080cf0c8c033425186460942073c32301cd07d619181f483b30c8c0ec4073864601ca0cbc323032d08461918210862b0c8c18a4171864605c210fc323043d00de191803680230c8c00840f1864603c2165c32305950b2619182c8858b0c8c16242b386460aca154c32305510a9e19182a685330c8c19c425386460a620fdc32304a507ce191833683730c8c19841b7864607ea0a8c32303e5042619181b882070c8c0db40d58646040a037c32300dd00ce1918343069a017c07c810904a603540f7815103a600cc03740cb81960e8a147c76705d215da13cc42b051d081e215820681b709e406d432188560c82203c78101b50cbe215832e81e303c406d407b80f6036a03bc07701b50e961d280da87c710ac28e43c78f36036a1c0c38101b50ed62ac80da835306a406d43b3894a036a1d8c7e501b50a6614c80da873b117406d439b8e72036a0d1c1a301b50e6621c80da8337066c06d430f861e036a1cbc4a701b506860d080da872310ac23b438788ae036a1c2c46101b50dee23180da86f3117c06d437388aa036a1b6c45b01b507f621581fc835f10ac0d74363887e036a1b0c43d01b50d7622080da86b310ec06d429d88560a721abc42b095d0d2e215847484d710ac135433588a2036a199c45901b50c8e31584e30c490b1e16f82dd04460a1a128c053018607fc1b38036849f0ff42de86110722154c05882b1076908b60a5827f00a60f1c07a40e7806e039c1b3422180a609fc0e841ff878e1ea20fac2e305ba08a408141d98206097c116407383b2053c154810300e5076616e82e3046a040a0cbc2a903b2074c08381ea82330ac4127401b8036020a06dc3230dc101ce11082da80cf0b8c16e82c30595009e23582c6802f02dc04d8239000616c42dd86f70b7a16242a781ff04a21e8c12380dd01b604640fa8399002e01cc0138067060e15d40cb423b800608ec3f8431585c60b6c0aa8102854b105c38d41b38366191418a41b38cfe0a9432141978366065a0d2c4f30b7a18440d2403d807a084e10981ba831f14540c7409981321aa2147c07900d60dcc1d9420d84260834389425f857a097a108c1d7042207aa0ecc2a903a610c205cc1d9051d00b61c8838f017200b2181c6f90dee127c22581950b4508de23382368557122c2654171839a0cd40e4415d82ba05c2116c6ff00dd047e1b6822d0555046608c811e826b04d433740218696008217cc2f906050cb600585988607122c21442ab8922132a104c0030b02160c3088555055502ae0518208802702ac009411d82560cb208dc6110dee047408d875f049d0aae27a82aa80670ccc019409d87560272093c303024d0bf600182fc806701a4019406d876201b21aac4f1070903c613880f082db1f4c0b64353856a1592180c4f70601067e27986d2805b00b40cf414984e605221a8c15507350d2600185ee8683000c2f0433b862e150219ac21700dd0cb6089805f0b590ca627186ba809301243d84327809a03d2094c1290ca50c8e27186e88117138c045431989ce1b92180c3ad060e1e8c2c78434804300841804313859a080a11bc48d099505e61dc809b046e11ec0bc42e98b06101a172c2e905ca1a8c3ba86328617212436e4207840e192a0cbc15d032d0c0e1ac83570a450bf637b86110a4217ba080c28f02020a52163c2fd08510aae2c685ef01620e82101c2030f21049e1b185110a3d024e04987268203049c0804203855600d410180d285730d4c25f40258082009419442ab89c200d60a68034850b023c2f3427b87561b2a10fc46f043d06960d2839084f3068422b83610b8d087e10f81ce841302ac2d642078c9e19441ed86488407138c15586e6811303e4044420187b61b220d5c4c106ba069e1ed8012827b20b433e4089827a0432017c02f011102761f7809d0f7d067e1aa830a8153028405485ac8317139c0a6c4ef0dc901b61be86150c361bd42e2831880ab027c05284c0806b015433e40318ba2000e018806d0de2000c31d803509ea13cc34286d504e6052403f40f183420b1c0e740cd855e194a036c4e900621b9201bc155028601ba018c0350006062c0368037064e0cbc06683c90186143401883b50efe07cc402826a80db000c27181a7033e069c001803709c614340a6806d01e1067e1e48636831700d40d384e3000600dc29586e70c6e03c40a487ac829b000c31b414981861d1201bc28304ea00da0a0c18502ee16b209ac49709120bc2008c0ef01ea0304026806e801f0024007801107cd04be0a480ed02570294094c09f0b590226027806e806b00d404484f50d0903c627a8680819b13c427a8682811313d4414403789ea18ba01ac003006e00d431d84f109e609dc37486d503421dba03dc277019900d613c808902820f5401a80c300f600c42dc877f033a09ac0c587b280f706842dc403584f20f542718285065e11840d08313101613940a680350d860ae412c812b00a6) (ReplayFast.packedGroup 6 0x1b9403d804306b6124c214407b8faa1b5412d80b1025a0c0420f83f30d95015615686f0808f00d43328055008e1ada02ac27103420dec2038271058605441658794808f199418b86e504e206842038387011605440a081cc806f19940098034804b011c1764013806e004c02a86688027004c03d805304a211cc27284e307ae0a7401240378026027402a86b700a609dc05080bb0cfa0d9c01b80ed013e194c14f81d080ab09dc02a80c302920d9c07287350b3200dc07980ed079202a4095867d053e194a02ac013015602ec02a809d82821b9202ac0ab00aa03a407380bf01760c5c009807b04ee0f5404e80a7030a05dc0d540a784ee02ac05f805501ce03a404e807b07aa0194367409d859614cc10f825505c101961ed86e280ab0c7c02a81550211015605580bf059609dc02a815105b10156009827701ea008c05580bf059602ec18b807b025e01542d681830e91015604e812f002609dc07a8023015602fc16580bb00f6138c02a81c3042a019405382c502ad019605580bf0596004c01180bb062e02bc0be817503720192057c013004602ac05d84e5015d01961bb80650f4d015613b874909ce139402a80ae825f09dc07a880d0026008c05580bb025d027613b80f5015602fc165809d057609540e7815b0026008c05580bb062e01ec0c181a589c6139c2708156830716b40bb834a813b004c13b80f5004602ec04e83d1025f16b40bb86e4815709dc1b3803701ca03cc0098367006e09dc0558257037e0b62055c0ab00260aec2cc86e503060604063c0c70cf902ae1d480e5079e02ac1ea40e5802609dc0e0804d02a2095a055c367006e09dc07680ab0a660b02055c07b0156080436240ab84ee1d142cc873500f60c5c009802300aa081c1f7832f011e02ac18383fd0b7d015602a809f034d02ae00980230982028414f867880cf119c23786e48027004c033821d01c9027613b832105c1004e09781c703320674144801307a20ec4054812b049e1bc2009c12f038e06640ce8289006e099c10d807b04ee0ff400984eb0a5a14ac33e80ab04a604ac376827b0ca60f6c04e86b70b62014c3fd81a4802716ac03d812f038e06640ce8289006e099c10d84f70536004c054812b049f033433e4013811e0b342998013106e0eac1be8331049e16c214dc12f038e067401b8267043601ec25883db0812138c35a805305360c862e182ca8437086c36a426784ee030c2158266851300dc13b8289066e03ba0e3c2770672071c18fc04d02130544084423b88721bb2097c277025e014c11d8339038d08ee09783cd0e3201ec1eb825106420f4c02980e7075209dc0cc823b017602fc2d682cb063e1b9211dc19906fa01ec13b80ed015204ac33e8653013a16c41c7823b03a31d142cc412f84ee0d540a882bb05a201342cc81c703a2066412a8507025e0d4432980a9053e19f21aac35504ee1df43bb80bf01d20b2c0e8850707b20b2c0e88507047d0d5603d827707aa0f0c21c83cb07621adc36a86ed0d961bc4183850f0892127c1aa83bd031a0fac18043bd84ee0ce412b80e9038d0d5603d8277056205441688355009a1f8a129c0ab0d9501ee03d804d04a5055e33d86e701e30a84345407b81e20e1403d86e4828b055c0a2806e8147055c1b8830a8027028c009439586de108a1b1c3bd0879087610e803684970634125839506c50e3e30885bd07fa13641c784d3085a1fe20adc2710462056c21c82da82b710e40ad409782de025c3c542b387a2115207fc41b01fe01ba109c22900b607ba00cc3b907da026c2eb84d700321e3201dc03b042509be15880ea84cf05443dd82b28143028405d826e81b711b4133407b80f602ec06d445b8586031412b432b827e0afc16f432588e60894286415b82a2056c0334279861e1ed200ec36f064a0cac13c801c88b3054c1f8841e88af01440e5445583ea0b6c0ad80d4886301a42184453818609cc0ac80f3009e05443be41038872056c0a3810280eb01d40e3435989360d62065c269047900e60658038802f032c00b420d81960832228c0cb0de505e60658178888f032c3e6438b81960e2a09dc0cb02750936065824c85ef032c17b43e181960f82222c0cb0e251106065859a887f032c29f443d8196155a014c0cb0051105e2cb86ca8117022c0d085af0d850b06160841688770b7417182c303f510be1b8815b0615099e1b784ca820701bc0818397099100b627d802c802f099c00b411b89ea046a072c27f01c90c9e278842e858309cc160403d889e00f2144c27f064d063e27a818e84a309cc128406784e2019a0d9c2890365108623387ca8813102429c43d988120f621efc40907bd0fde20483f686ef10241bb435f88120d7a185c4210615107e20f830a883b1074185442388460c2a0abc1570615056e0ad830a828b05141854147828e0c2a200c40106150fc61f8830a82b3056418543c387860c2a1bac37506150dc61b8830a86df0dbc185440388060c2a20ac41506150dae1b5830a87eb0fd418544398a6e0c2a20cc41906150f2e1e5830a87e70fcc18543d587aa0c2a1e8c53506150f061e0830a82a7054c18543b18a5e0c2a194c30f06b900361bc83c5001908961e8830a81970ca435f400d861e0ec400680ca842f089410b806e81cb00dc0ce80e506cd10de18788008377075c24481ec8073)))) (q (q (ReplayFast.packedGroup 6 0x1204273813d00061c5c1ff83fd07f6113422084bf0b3e15c42f685f305ce169c2e9831d055e04e43a3410989760cfc24181408207143c0d682af055a0ac405581d703c5036e0a580d9855e02aa066c4e305061f0428b84e7105a0ab410881ce80971b8c35a836504d6019424f804b0d9d01d603a82ad03ad022602f808880b30a0402c40bb801602aa05bc1530157212c32940a98356051a03ec159036d01ee18686fd088d01660d582148077127c27a850f0896065413484bd102217a42fa82b509ce1be418185890afa20b403d8097007600a201bc001019900ce15682a10013000431d85990296002c01b812b00b216b402f810d01fa00cc004818703e5016607d81df021a017403080d50f720bc201bc00b02561e6408e401d886a06da00ac36b0555000609684e5016e212c271814300b209f4416884d003a059c1dc809b04c609d403e83dd0a66069400080a90f16161c2a682e50ace1cb42c086f70176000c1408015055a140a00ac0c500160cac0cb80370562035412681e1002a0622054c16502d6078406280d5032e0b7a000c4e308fe140c426801d02ce0ee402c827d105a026c13a807d07ba02ec001826307da138c055850f007e175c0aa84110212188c0b4816f0b1a1584000872d015102ae00e884d07da059c1dc805904fa20b404d827500fa0f7405d800304c6138c28785d702aa1464208816902de180c30786090b1a158431180ab0b6a1cb412682b505ed02ee11c83dc816f016413e882d055e12da03ec4e300b20a0432f401d803a02dc1b7822508da086c09680c505f6040c0928216803b086c09680c505f602dc06d814909ce060c236836f030a061c10c801d053a003c03e84010b3211640d940b789c6086432f812d09ca21340b386b5077600fc273882d00b209d434082390136000c1318143016e02c42b986a501ba201c2af86f702320a4205bc0590a0a02dc1e0821b025a031417d83a3074209ac201840101760e642628413030e003a05dc21b05f60d841d98397001e02ec03740b78432197c0b384e7105a0164096827509ca2134131800301361b3c1d786c30d021ad411c80d9016e00fc2c583330865086e10d87c0842f0c4c4278103042d086e02c82ad105a09f4096421980b20a04096401d85f6050c112801c842f0bec112839482cf050c40e4059896e0c4c427853309c6139c41682af054201620a1c4e302ce13840a181cf90aa16620a1c12d0506050c18a823501a901663268073100d00160028059010d050e16e81430629059e299812c81d303a40e741558a8a16c40b340e18ad2158c070403782aa00da0a3c147006d047e08f8036804b009401b407d80fa00da10ac2b3006d084e1098036837706ec01b4211864600da080c101006d083e10b8036841b10ec01b4207878e00da0ecc1d9006d065e0cb803684030b1c01b41f583ea00da0fdc381006d00ce019803683e7084401b41f184be00da0f7c237006d05c60b8803683db108401b41df83be00da08ec11d006d002e005803682bf057c01b41eb8fb600da0f4c2ef006d079e153803683cb0a6401b416d82da00da0f0c55d006d077612e803683b7184c01b41d783f600da0eac5fd006d074e1a78036836f06dc01b41d18fa200da0e6c753006d017602e803680b7016c01b41c783c200da0e2c1db006d070e0ee80368383086401b41bf83ae00da02fc05f006d06e60ea80368357088c01b41a783da00da0d0c1e9006d06760f5803680c3018401b4199892e00da0c8c1e7006d06360f78036830f121c01b4185892200da0c1c48f006d05fe0bf803682e705cc01b4181830e00da0bec227006d05ee1148036812302442e04177865a00da05ec3d5061610741a1835a813f052c04f83c9017a03ba0bac6e309c61bb20adc1d3006d055e0f2803682ab07ec16f408781e6021c07a414d82a20b6a081c36f06da040a0a4c48d006d051e235818104410506240820d057104be1898696825b0c4c42741258a860c2a090c17b006d047e16a81ea82371a8434441098136024c05985b281db060401b40e98e9206ba073c1b903e60fda03dc42500f50396158874c81931f3c01b40c787da1462062c22b006d02fe10582de8177047c01b407d86de11b4299822b01b6132423c825f06ad00e624f844b032a13e4242820f064e12f415a82b70bd217d437b857d00fa00e205ac3fb06d1007e00f80ac815f090c31d40ab82660adc05a811b07fe0482054c3e10499028e0ac83d308a60b7417182c302a2020405181f10845029e22587c8814304b41af409d8e5a158c3b5408b8772005c19e407b83221cf2025c7d70e2d00de33784e30cd9009e0a68665004e00d4025803680eb0a8416c82bb0b31012e3ac86f10cfa011c3ac86f10cfa067413882af05b20aa43294047857601fa01bc665004e00d4138818b006e054402382bb0b321b94063818100ea0922023c67d0576010e2cc82a10de100de1388258804f00d402186b7008e00dc33287430596009c161827104b5009e3788231044619bc16582c304e203140648125053a01ec0cc81bf0b5a1b940258027068a126414b82a30b3101ee06480c50db5010e02380370cca00d413882cb0586053433e804308b6095c06486da808708c4111866f045e0b2c0c681bf038a1bb422482c304e20c5c3ea86d500aa0f6c24f83b1028e) (q (ReplayFast.packedGroup 6 0xdfc30a82f3024d02461b2850f07da127c3ee81f90e2e185424083ff0dea0e2a03ac6230eb21b9c18c867b0c6e1a0404586cf04720004371802b0a1e1a9c07d8353035a00ec35a83c5086d00ee1dc8090805300dc05583e50516074c1fb400d8372039a005c7590dce0c6433d80f100021b8c3ac86e7001e1b1c34b83190cf6002c31b802b001a023c04f80d503ae01bc16d815b052601ec08f8157003311fc0b28018801b003c3638697001618dc1dc80010dc60c64015867b02c61d64373850f07da000c353862303ce07d434082810472022c32f86cf06a6030416f80bf03ae045401480750d6a00341f1803b032a1204241857b018605a42b085770b9e18541c48443016501d6287823906a6022c1dc83ed000600f41b280e1018e04dc03a851b0b4e048a014c68100021b8c18c863700561d64373850f0cf608e432f83530c46022c36783b907da1a9c0d6800d0d6a00fc0708193026e05bc0b480fb00520372060c68100021b8c18c863700561d64373850f0cf608e432f83530c46022c36783b90d4e0ac406a81ad00e2003407d86b5012300fc060819301220d8a066c08101990166053803700f20392007c6e5001e0f44097400f801e1a2c3ac86e7063220e2007c6e50626139436383190cf61a5c05b81e70d0208e40fa828304c6016432f80010dc61d64373850f06a603e407e82df03d605ec0eb81c101fe02041f3829300be06fc05a80a3014a003a07ec2250eb21b9c28783190cf61a0411c86370cbe000437182b101aa06b4217800d07f208cc36740f9863219ec34b80b703ea0a0c0b186c70c6e079c340826300b2197c35386230d6a03e415880d500e203ec060813b0ef103ee11c80030abe158437b858300ca093207cc0b705be03d602d81d681e711e41da40ef810e033c05a80d5038e0a4a00bc09b002d037e0f88087019e038a00bc0170f1102ce22284510166037a072c05f07cd038e20d808100dd036e106809f011e075c0a640d98c5a02aa02dc0810521006e02d834d0686006c0c640d3830206641094007800e0e9a068c27f01120b8a067c05d0169033605a81c30525028605083a28187026c06140c787da026c20686050b9e120c24080c38dea05e4174403d86ca0edc1f6819503f2127c28783530906120438b838d089a046c01e40c1877600fc08b8778817b01e40ef408386e2020a031c10500c502ae08680aa816b044405540a7821e02aa052c3f50155028e1f880aa813f04fc055405d80ba02aa04cc10b0155017e02f80aa812f0294055408f829e02aa044c14b0155018603080aa810f03f4055408181f202aa03dc107015501e607d80aa80eb01ec09d403984d200e2039c265051d01b61758426802f0ebc00b406b89e2029a032c26d012d014e1dd8098809b05f40f7404b88ca0be2024c1fd0341001600286e480830efc0554037822602aa019c0d1006600da018c4e5047d00261208001055a0abc15080ab0b3201cc00480d1050d00460a283c3002100be107817f02ad002e1418210800b139c000826109c2138c00283d5001606c433b882d079200c4101828307ae0ea400080d10d6a188c35386cf09661b9c42a836506fa01941fe850f07da12d420780db0b320464156806d0a92181c2bc85b50e0a126c0fa81b70e9a0c6c3c785070d0214a412582450369002e33b882d000a0f24018820307aa0f5c27186b50d9e197c1fe84e10dce143c1f680db055a01b407281da800b04b4002800b0f82012c14183d10e7e0de423483250cbe0564273882d00d6028c340400b81a619dc002804b0506138c27086e7009a1b3c06c804b09c60a0c27086e70a1e000c1c18001013e052c02483e7005e020430186090c161be430885b50b5201e402981ff0d02010424f818f0b320ab4005404186f20c3c020405387fe0fe4353862300a6038c32f807508160e9424f83e3016a0422040c0c7054212140bb402f8506027c0a5804907ce138437380ef01ea08b406180c1005e197c340810306f20c3c0d1835c80f3143c3f7820506f20c3c1ac407581e603bc029808f0f1e13641cd83a3093e0f8c182404d8dce000c1be83ab07fa103c15785b50e0a02ac3c7852502960a12025c00104c100160008261025a01343e08005050605641e884e709c614344168385009610c403a404b905a000c14183d102b20004340852900f2012c1fc830b017a02041714079810e02c407982a500f20b8a025c04b0f25021e30e8595080a16641568210809b1f04002850f0cee0c4c000826b093e138c34b871f05060f44286839101120c4c34b800105060f44286839100261c7c35a86cf06fa0eb4183839307f202f40268087019d02261cf840305960b8a035c50f035a012e15882dc800b04b433b87c107da000428780d10506033427384e3105a13f437186b50c461a9c0018365076e012c00285190c0a180c1fc83fd0dee1b3c1d087c30162030c340806b0cbe0cec29481190a360d22035c0c105960ab401283e7033605cc0b8400589c6000437184e7105a036c27e8283090a00140d5802505420abc2cc80ab03b2081c026808707cd001600086e3090a11fc06d828305420abc2cc80ab0016001403581e100ba05ec164818903aa200a002c00b01aa001416c83e703ae0294044411986ca0fb428781190fee146208cc3b706ca0fb428783130906) (ReplayFast.packedGroup 6 0xa341c180350576002c0e8800c806b000c146863b077204f404d86f107da0e0c0578685003a0a1c3328035018e011406980a107ee00dc0b280c301a20ba42d6858d00f203ac1588293038a0b6201bc04b081100d600183b901361bc41f680870176014c034803502ca034417485ad0b1a09bc2ff4035806a021c1c1807503ea026401b8085081100de0c682d10521007605d801c806b023c02280a0803b000c06681ab00f607c402f81af08ad000e03b818b0eb204f437882ad006a1bc409e8003003a000c09e86f1008e04f437882af0de200c409e8003008201fc00dc0b70016074406382f1014a018405a8037003600ba020c0350de204f4020813d006a000c37882a10b320aec0e88031055e002c006c0c705e20114000c2bb039a1d9402d80e300f2075c0068001015901c6156813c8083000c00ec01d00fd008e2cc82a10279006e0c6802300f202b2005c2bb0081000e3ac818b0de204f4046807f013e04f401a8003055a0abc06380b7001602ac05282f1037e0404014801b00e20642055c02f00da00a40dc80c30321002e0018035027a00c415780b7013e0ab4063863b050e07d405083e9014a106420a800b05e206fc3858294814307d403682d901aa01740ea80ce813f04f403f813d006a000c15682af016e028c06f40978dda0194004408d811a1bc409e803500fe1bc409e82af055a031c04b408d8de204f401a800301260abc051808d00fd024e02a813c811b04f4157808f012d0086042802080e302f4064406d82f6035401b405188720dbc0628085099500b6051808e80071d6401a818b027a1bc404f82ad0d0a1bc4028866504ca00c436582af047218a41508599005a1adc01986ed000601c436a400386ca113c1db850f00060fb41be83fd081e12d426f86070c0a15242bc85b505ea120418d8093037a01b2038c0710186034401485ad00f20232038c089006201c403ac02f00d2031c1fb8061034e06340dc801a80e302ec0144069810e0a4403480aa805b1994342826500621b2c15085990a1e0abc11c831700ea1b541be83ab07fa00cc376840f06a61c14016807100bd027e342813d0de20144332826500621b2c15783ed0c760a1c20b82a1055a002c2cc80750d6e0f7c04f86ed0812038409881f4813f00c40588085018a011401082d902ca0ac4104878a80eb02ec0594051831604f43788051015e0abc37882ad015200ec050840880a31bc409e82ad0d0a04f4378850f00621b2c15783ed0542166404b847f018e021428c80870812180c01d863b001601441ef807505f9025e06681ab031a017402f408f810e03bc029c08f013e03540294051817e0142010c0970042063206ec409055e0012033c06702e9036e00d819081b3021c05a40d3808a07d2000c0d30001012e0258000802b005400040d183020002066c0ed000102a605480008193079400040c7826a0002061c121000103060dd8000817f0dcc00040b383520002058c335000102860fd8000809b0134000409d83da000204bc0c900010246232800081170bfc00040858292000203dc46b000101de271800080eb0ac4148406f82ca01ae02e818c801f035415f800e808b027c04781d701aa01bc0ad8045033901a602e80d48023056433281db004e02ec15e80d50052004402e80d906a1017e0f880e2806f03340eb402f806e029c02f8079010e04042d6400f80ba033c007828b005d01961e8823a80b302841cf405380de056c1494051876a03cc3ef8328808b01ec149401b82f6075c0e0808101fe006c055403b83560342015c27f0e4100a604b81288037017c2d64019831a064402e805f03fa07da00bc05d0bf5003e06787ed006d002e31486d5027a1a1400b86ca800f06ac05b82de800b09cc06d400186321d64373867b055e0c6433d80010eb20ab4373400186261b9427287590dce003c3638697063219ec37280010dc6002c002863700560a842cc800705a60b5c047809f00de056c149807b02ae00640ce4007800a18dc363800f0eb21b9c18c867b0052001c13a874502da02c40cf86ce800f00a400380f505b1001e31187590dce1b1c18c867b001e001431b868101161b3c11c805107720004371802b02c6143c1f686a705021424285865f06a6014c02282b7087a006c2d086b5061200ec035830f1002003c3ac830f00ca001c02c4065861e09e41a383f680a70ee404e40518052003c36380050c6e0ee400086e3063200ac33d81630eb21b9c28783ed0d4e188c038806902f60b6413a82810a161a0432f823901160d4c3678045056e10f42d0800d00361ad418487ff073a01ac01dc5e50bba162437a82e900ca05a417b401b8a1e08e41a9808b0772000c01e803f00760c342ad400d80ba00dc055808700f20fdc0e9801b00190116287823906a6022c1dc83ed000602cc07d803b04120194123824d02d2163437a82f680530c6433d800502c618dc00086e30d8e003c3ac86e70d4e188c15882cf05a2035415e82bb00e20174340808b0d9e00a403a865f008a1ad423983c500a203a421b404587da00ac15083b90a1e000c02284a30a3e187430a85950dea0ba41a0847b00a60572022c3ed0a1e0ee405980710122011403b808503d202b2059c13307fe1c52022c3ed087e15ac07b80450902120c1c58445062216c2022c3b90a1e0fb402284110ade))) (q (q (ReplayFast.packedGroup 4 0x33403580d480031bc409e82ad0dda1bc409e80330dda0314042828d000a1adc1db86f107da04f41c182af0542166400e8045003e0aec00581d100020bc200fc0030c76001435b8665007e011409e8383082e0a1c34282d900e601bc06a401d800a05d411880cd02ea019c0104017800608c40028085013a03340c6808b032201740fe8057039500163ac80770de2062c00282af0279001603b8004801b17fc00f40058316003400e86f1027a0ab405b80a9002e19943768027000a00a40a882d100ba013c041402984e60b6430f81d6804f000c28780b70d0a058401381ad0b320ac401b80a501460bc406381dd017206fc064802901b500de055808f018d00760c5801c806b00e40014027847a000a00ec00d0de204f4156813d0062005c20b86ed003a008c00dc07f0576006a011c1b1027a18ec34282870006065411c844b04da02dc28781ad01960ac42cc82d90416075c036857b01020294051816505260bc40e180c0803b1994013801d00fd005e0488050801b062c378813d055a04f4378800d015200c400b86650d0a058401980030de21bb4044823d0a1e10240d6859905620b7c0eb8081052606e40e2802900e9005e0068005081209cc04480c505b2005c0a8400d8316003401186f0801b024c006401f810e036400f80a6801b) (ReplayFast.packedGroup 3 0xb40634003827a000400182af016d000e0018001027a001415780310542166403881ab019a002c167800f0032028c063400b8002002c05280a303a20bc2005c0cd035602ec017800d018e057c0c685ad00c20772003c003018a021421c8067009a001c009827f019a009400a83750392018c0244007887201341ba80670076001c0a88017003900063ac828d0de204f400084b108120ab400580dd0006001435b86ad0c5213c43428239004219940b0803c80430abc01d400b80061bc400286b7051a00040fc847f027a0ab41ed86d5096210241c1826b07be0abc1508599003e002c02c401f81a6011414382010356)) (q (ReplayFast.packedGroup 2 0x163ac86f1055a1d643788005004e00ac008807e800b0014003c75900a9001637680650eb21bc400380088007025409e800300020ab401882af0035000e04a86850c7604f435686290002000c332800b000a0abc01a8022801700c420b4005800604f400080968007000c09e8001055e0a840388599003e) (ReplayFast.packedGroup 1 0x203031601dc09e800100060014003875900fa010a002c001000604f4002875901ad)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h30 h50 h60 h63 h64 h122
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1171 71),Z2409,Z3868⟩,⟨(R u71 Z370 71),Z1438,Z2755,(R Z4044 u50 50)⟩,⟨(R Z647 u69 69),Z1760,(R u122 Z3091 122),(R Z647 u69 69)⟩,⟨Z903,(R u57 Z2074 57),Z3563,Z903⟩⟩,⟨⟨(R u65 Z68 65),Z1217,Z2486,Z3924⟩,⟨Z469,(R u30 Z1507 30),Z2813,Z4080⟩,⟨Z728,Z1853,(R (R u63 Z3234 63) u64 64),Z728⟩,⟨Z952,(R (R Z2219 u105 105) u123 123),Z3645,Z952⟩⟩,⟨⟨Z164,Z1288,(R (R Z2644 u113 113) u123 123),Z3961⟩,⟨Z526,Z1584,Z2887,(R Z4127 u60 60)⟩,⟨Z788,(R u101 Z1932 101),Z3321,Z788⟩,⟨Z999,Z2255,Z3719,Z999⟩⟩,⟨⟨Z293,(R (R Z1393 u89 89) u123 123),Z2682,Z3994⟩,⟨Z572,Z1657,(R u122 (R u121 Z2973 121) 122),(R Z4153 u50 50)⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z2000 71) 101),Z3433,(R u65 Z849 65)⟩,⟨Z1112,Z2299,Z3789,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1177,Z2435,Z3876⟩,⟨(R u65 Z418 65),Z1447,Z2786,Z4050⟩,⟨Z682,Z1787,Z3096,Z682⟩,⟨Z914,(R Z2141 u58 58),Z3570,Z914⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1222,(R Z2590 u113 113),(R Z3933 u60 60)⟩,⟨Z480,(R u30 Z1512 30),(R Z2853 u127 127),(R Z4092 u50 50)⟩,⟨(R u71 Z746 71),Z1868,Z3302,(R u71 Z746 71)⟩,⟨Z964,Z2223,Z3656,Z964⟩⟩,⟨⟨Z182,Z1341,Z2653,Z3968⟩,⟨Z538,(R Z1603 u127 127),Z2910,Z4136⟩,⟨Z795,(R u101 Z1937 101),Z3333,Z795⟩,⟨Z1018,Z2259,Z3733,Z1018⟩⟩,⟨⟨(R u71 Z320 71),Z1402,Z2687,Z3999⟩,⟨Z581,(R u37 (R u1 Z1677 1) 37),(R u122 (R u121 Z2977 121) 122),(R Z4159 u60 60)⟩,⟨Z866,Z2031,Z3439,Z866⟩,⟨Z1125,Z2329,Z3826,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1200,(R Z2460 u64 64),Z3880⟩,⟨Z444,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2795,Z4070⟩,⟨(R Z702 u94 94),Z1813,(R u63 (R u57 Z3116 57) 63),(R Z702 u94 94)⟩,⟨Z921,Z2193,Z3577,Z921⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1226,Z2616,Z3945⟩,⟨Z493,Z1553,Z2859,Z4100⟩,⟨Z758,(R u101 Z1890 101),Z3307,Z758⟩,⟨Z970,Z2228,Z3707,Z970⟩⟩,⟨⟨Z186,Z1365,Z2674,Z3976⟩,⟨Z546,Z1641,(R u57 Z2922 57),Z4142⟩,⟨Z799,Z1957,Z3351,Z799⟩,⟨Z1022,Z2266,Z3760,Z1022⟩⟩,⟨⟨Z334,Z1425,Z2692,Z4015⟩,⟨Z596,Z1712,(R u63 (R u57 Z3010 57) 63),(R Z4165 u60 60)⟩,⟨(R Z887 u50 50),Z2055,Z3470,(R Z887 u50 50)⟩,⟨(R u7 Z1135 7),Z2359,Z3830,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1210,Z2473,Z3884⟩,⟨Z455,(R u30 Z1501 30),Z2803,Z4074⟩,⟨(R u7 Z713 7),Z1819,(R (R Z3179 u58 58) u64 64),(R u7 Z713 7)⟩,⟨Z945,Z2203,Z3613,Z945⟩⟩,⟨⟨Z155,(R u57 Z1239 57),Z2639,Z3955⟩,⟨Z512,Z1574,Z2875,Z4112⟩,⟨Z779,(R u101 Z1899 101),(R Z3311 u127 127),Z779⟩,⟨Z994,Z2236,Z3713,Z994⟩⟩,⟨⟨Z190,(R (R Z1389 u89 89) u123 123),Z2678,Z3983⟩,⟨Z568,(R Z1653 u94 94),(R u57 Z2926 57),(R Z4147 u50 50)⟩,⟨Z803,(R u37 (R u7 Z1974 7) 37),Z3386,Z803⟩,⟨Z1067,Z2270,Z3774,Z1067⟩⟩,⟨⟨(R u71 Z366 71),Z1429,(R u101 Z2729 101),Z4026⟩,⟨Z628,Z1750,(R u57 Z3014 57),Z628⟩,⟨Z895,Z2060,Z3510,Z895⟩,⟨(R u71 Z1163 71),Z2382,Z3837,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1172 71),Z2415,Z3873⟩,⟨Z386,Z1439,Z2767,Z4045⟩,⟨(R Z651 u69 69),Z1763,(R u122 Z3092 122),(R Z651 u69 69)⟩,⟨Z905,Z2117,Z3564,Z905⟩⟩,⟨⟨(R u65 Z69 65),Z1219,Z2487,(R Z3927 u50 50)⟩,⟨Z470,(R u30 Z1509 30),(R u63 Z2815 63),Z4085⟩,⟨(R u71 Z739 71),Z1854,(R (R u63 Z3235 63) u64 64),(R u71 Z739 71)⟩,⟨Z956,(R (R Z2220 u105 105) u123 123),Z3651,Z956⟩⟩,⟨⟨Z179,(R u30 Z1300 30),(R Z2645 u123 123),Z3962⟩,⟨Z529,Z1585,Z2894,Z4129⟩,⟨Z790,(R u101 Z1933 101),Z3322,Z790⟩,⟨Z1000,Z2256,Z3721,Z1000⟩⟩,⟨⟨(R Z295 u69 69),Z1394,Z2683,Z3995⟩,⟨Z574,(R Z1658 u94 94),(R u122 (R u121 Z2974 121) 122),(R Z4154 u50 50)⟩,⟨(R (R Z859 u89 89) u113 113),Z2025,Z3434,(R (R Z859 u89 89) u113 113)⟩,⟨Z1121,(R u101 Z2304 101),Z3791,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,Z2440,Z3877⟩,⟨(R u65 Z424 65),Z1487,Z2791,(R Z4059 u50 50)⟩,⟨Z696,Z1788,Z3097,Z696⟩,⟨Z915,(R Z2142 u58 58),Z3572,Z915⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1223,Z2594,(R Z3934 u60 60)⟩,⟨Z481,(R u30 Z1513 30),(R Z2856 u127 127),Z4096⟩,⟨(R u71 Z748 71),Z1869,Z3303,(R u71 Z748 71)⟩,⟨Z966,Z2224,Z3658,Z966⟩⟩,⟨⟨Z183,Z1358,Z2654,Z3972⟩,⟨Z540,(R Z1604 u127 127),Z2911,(R Z4137 u60 60)⟩,⟨Z796,(R u101 Z1938 101),Z3335,Z796⟩,⟨Z1019,Z2262,Z3756,Z1019⟩⟩,⟨⟨(R u71 Z321 71),Z1406,Z2689,Z4002⟩,⟨Z586,(R u37 (R u1 Z1678 1) 37),(R u122 (R u121 Z2979 121) 122),Z4160⟩,⟨Z875,Z2051,Z3446,Z875⟩,⟨(R Z1126 u94 94),Z2330,Z3827,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1201,(R Z2461 u64 64),Z3881⟩,⟨Z450,(R (R Z1497 u94 94) u125 125),Z2796,Z4071⟩,⟨(R Z704 u94 94),Z1814,(R u63 (R u57 Z3117 57) 63),(R Z704 u94 94)⟩,⟨Z922,Z2194,Z3578,Z922⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1227,Z2618,Z3946⟩,⟨Z496,(R u63 Z1566 63),Z2862,Z4107⟩,⟨Z765,(R u101 Z1891 101),Z3308,Z765⟩,⟨Z973,Z2230,Z3708,Z973⟩⟩,⟨⟨Z187,Z1375,Z2675,(R Z3977 u60 60)⟩,⟨Z549,Z1642,(R u57 Z2923 57),Z4143⟩,⟨Z800,(R u37 (R u7 Z1962 7) 37),Z3382,Z800⟩,⟨Z1051,Z2267,Z3762,Z1051⟩⟩,⟨⟨(R u7 Z339 7),Z1426,Z2693,Z4018⟩,⟨Z597,Z1723,(R u63 (R u57 Z3011 57) 63),Z597⟩,⟨Z891,Z2056,Z3488,Z891⟩,⟨(R u7 Z1139 7),Z2367,Z3831,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1212,Z2483,Z3885⟩,⟨Z456,(R u30 Z1504 30),Z2806,Z4075⟩,⟨(R u7 Z716 7),Z1822,(R u63 Z3231 63),(R u7 Z716 7)⟩,⟨Z947,Z2205,Z3620,Z947⟩⟩,⟨⟨Z158,(R u57 Z1242 57),(R (R Z2641 u113 113) u123 123),(R Z3957 u60 60)⟩,⟨Z522,Z1580,(R Z2880 u64 64),(R Z4120 u50 50)⟩,⟨Z782,(R u101 Z1901 101),(R Z3314 u127 127),Z782⟩,⟨Z995,Z2238,Z3715,Z995⟩⟩,⟨⟨Z285,(R (R Z1390 u89 89) u123 123),Z2679,Z3984⟩,⟨Z569,(R Z1654 u94 94),(R u57 Z2927 57),Z4149⟩,⟨Z804,(R u101 (R u71 Z1988 71) 101),Z3388,Z804⟩,⟨Z1103,Z2271,Z3784,Z1103⟩⟩,⟨⟨(R u71 Z367 71),Z1430,(R u101 Z2736 101),(R Z4028 u50 50)⟩,⟨Z631,Z1752,(R u57 Z3015 57),Z631⟩,⟨Z897,Z2061,Z3512,Z897⟩,⟨(R u71 Z1165 71),(R u63 Z2385 63),Z3854,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1174 71),(R Z2432 u127 127),Z3874⟩,⟨Z387,Z1440,Z2768,(R Z4047 u60 60)⟩,⟨Z652,Z1765,(R u122 Z3093 122),Z652⟩,⟨Z906,(R Z2138 u58 58),Z3568,Z906⟩⟩,⟨⟨(R u65 Z71 65),Z1220,(R u57 Z2503 57),(R Z3928 u50 50)⟩,⟨Z477,(R u30 Z1510 30),Z2833,Z4088⟩,⟨(R u71 Z742 71),Z1865,(R (R u63 Z3236 63) u64 64),(R u71 Z742 71)⟩,⟨Z958,(R Z2221 u123 123),Z3653,Z958⟩⟩,⟨⟨Z180,(R u30 Z1305 30),(R (R Z2646 u113 113) u123 123),Z3964⟩,⟨Z531,Z1590,Z2907,Z4132⟩,⟨Z791,(R u101 Z1934 101),Z3327,Z791⟩,⟨Z1003,Z2257,Z3722,Z1003⟩⟩,⟨⟨(R Z298 u69 69),Z1396,Z2685,(R Z3996 u60 60)⟩,⟨Z577,(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2975 121) 122),(R (R Z4155 u50 50) u60 60)⟩,⟨Z864,Z2028,Z3436,Z864⟩,⟨(R Z1123 u94 94),(R u101 Z2311 101),Z3792,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1189,(R Z2456 u64 64),Z3878⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1494 u89 89) u94 94),Z2792,(R Z4062 u60 60)⟩,⟨(R Z699 u94 94),Z1791,(R Z3103 u123 123),(R Z699 u94 94)⟩,⟨Z917,(R Z2143 u58 58),Z3574,Z917⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1224,Z2606,Z3936⟩,⟨Z490,(R u30 Z1518 30),(R Z2857 u127 127),(R Z4097 u60 60)⟩,⟨(R u71 Z749 71),Z1870,Z3305,(R u71 Z749 71)⟩,⟨Z968,Z2225,Z3663,Z968⟩⟩,⟨⟨Z184,Z1363,Z2657,(R Z3974 u50 50)⟩,⟨Z541,Z1606,(R u57 Z2919 57),Z4138⟩,⟨Z797,(R u101 Z1939 101),Z3337,Z797⟩,⟨Z1020,Z2264,Z3758,Z1020⟩⟩,⟨⟨(R u71 Z330 71),Z1408,Z2690,(R Z4011 u50 50)⟩,⟨Z593,(R u101 (R u65 Z1692 65) 101),(R u122 (R u121 Z2980 121) 122),(R Z4162 u60 60)⟩,⟨Z876,Z2053,Z3467,Z876⟩,⟨(R Z1127 u94 94),Z2341,Z3828,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z1203,Z2464,Z3882⟩,⟨Z453,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2797,Z4072⟩,⟨Z705,Z1817,(R u63 (R u57 Z3118 57) 63),Z705⟩,⟨Z926,Z2195,Z3579,Z926⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1228,Z2619,Z3952⟩,⟨Z499,(R u63 Z1571 63),Z2863,(R Z4108 u50 50)⟩,⟨Z771,(R u101 Z1892 101),Z3309,Z771⟩,⟨Z991,Z2232,Z3710,Z991⟩⟩,⟨⟨Z188,Z1384,Z2676,Z3978⟩,⟨Z552,Z1649,(R u57 Z2924 57),(R Z4144 u60 60)⟩,⟨Z801,(R u37 (R u7 Z1971 7) 37),Z3384,Z801⟩,⟨Z1054,Z2268,Z3763,Z1054⟩⟩,⟨⟨(R u71 Z361 71),Z1427,Z2694,Z4019⟩,⟨Z598,Z1727,(R u63 (R u57 Z3012 57) 63),Z598⟩,⟨Z892,Z2057,Z3505,Z892⟩,⟨(R u7 Z1146 7),Z2370,Z3832,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1213,Z2484,Z3886⟩,⟨Z459,(R u30 Z1505 30),(R u63 Z2808 63),(R Z4076 u60 60)⟩,⟨(R u7 Z720 7),Z1843,(R (R u63 Z3232 63) u64 64),(R u7 Z720 7)⟩,⟨Z948,Z2214,Z3632,Z948⟩⟩,⟨⟨Z160,(R u57 Z1248 57),(R (R Z2642 u113 113) u123 123),Z3958⟩,⟨Z523,Z1581,(R Z2881 u64 64),(R Z4121 u50 50)⟩,⟨Z785,(R u101 (R Z1904 u69 69) 101),Z3317,Z785⟩,⟨Z996,Z2241,Z3716,Z996⟩⟩,⟨⟨Z287,(R (R Z1391 u89 89) u123 123),Z2680,Z3991⟩,⟨Z570,(R Z1655 u94 94),(R u57 Z2928 57),(R Z4150 u60 60)⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1997 71) 101),Z3390,(R u1 Z814 1)⟩,⟨Z1105,Z2272,Z3786,Z1105⟩⟩,⟨⟨(R u71 Z368 71),Z1433,(R (R Z2748 u113 113) u125 125),(R Z4031 u60 60)⟩,⟨Z635,Z1754,(R u122 Z3089 122),Z635⟩,⟨Z901,(R u57 Z2067 57),Z3515,Z901⟩,⟨(R u71 Z1167 71),(R u63 Z2388 63),Z3861,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1175 71),(R Z2434 u127 127),Z3875⟩,⟨(R u65 Z415 65),Z1444,Z2783,Z4048⟩,⟨Z680,Z1773,Z3095,Z680⟩,⟨Z909,(R Z2140 u58 58),Z3569,Z909⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1221,(R Z2511 u50 50),Z3932⟩,⟨Z478,(R u30 Z1511 30),Z2839,(R Z4091 u50 50)⟩,⟨(R u71 Z745 71),Z1867,Z3301,(R u71 Z745 71)⟩,⟨Z961,(R (R Z2222 u105 105) u123 123),Z3654,Z961⟩⟩,⟨⟨Z181,(R Z1312 u58 58),Z2647,Z3965⟩,⟨Z535,Z1591,Z2908,(R Z4134 u50 50)⟩,⟨Z794,(R u101 Z1936 101),Z3328,Z794⟩,⟨Z1017,Z2258,Z3724,Z1017⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1397,Z2686,Z3997⟩,⟨Z579,(R u37 (R u1 Z1672 1) 37),(R u122 (R u121 Z2976 121) 122),(R Z4156 u50 50)⟩,⟨Z865,Z2029,Z3437,Z865⟩,⟨(R Z1124 u94 94),(R u101 Z2317 101),Z3823,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1195,(R Z2458 u64 64),Z3879⟩,⟨Z440,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2794,Z4067⟩,⟨(R Z701 u94 94),Z1799,(R u63 (R u57 Z3106 57) 63),(R Z701 u94 94)⟩,⟨Z919,Z2191,Z3575,Z919⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1225,Z2615,Z3943⟩,⟨Z491,(R u30 Z1519 30),(R Z2858 u127 127),(R Z4098 u60 60)⟩,⟨(R u71 Z751 71),(R u37 (R Z1888 u5 5) 37),Z3306,(R u71 Z751 71)⟩,⟨Z969,Z2227,Z3665,Z969⟩⟩,⟨⟨Z185,Z1364,Z2666,Z3975⟩,⟨Z545,Z1639,(R u57 Z2921 57),(R Z4141 u50 50)⟩,⟨Z798,(R u101 Z1940 101),Z3339,Z798⟩,⟨Z1021,Z2265,Z3759,Z1021⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1423,Z2691,(R Z4014 u60 60)⟩,⟨Z595,(R u101 (R u65 Z1698 65) 101),(R u122 (R u121 Z2981 121) 122),Z4163⟩,⟨Z878,Z2054,Z3469,Z878⟩,⟨(R Z1128 u94 94),Z2342,Z3829,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1209,Z2469,Z3883⟩,⟨Z454,(R (R Z1499 u89 89) u125 125),Z2798,(R Z4073 u50 50)⟩,⟨(R u7 Z710 7),Z1818,Z3158,(R u7 Z710 7)⟩,⟨Z940,Z2201,Z3608,Z940⟩⟩,⟨⟨Z141,Z1233,Z2630,(R Z3954 u50 50)⟩,⟨Z503,(R u63 Z1572 63),Z2869,(R Z4111 u60 60)⟩,⟨Z776,(R u101 Z1898 101),Z3310,Z776⟩,⟨Z992,Z2234,Z3712,Z992⟩⟩,⟨⟨Z189,(R Z1388 u89 89),Z2677,Z3980⟩,⟨Z558,Z1652,(R u57 Z2925 57),Z4145⟩,⟨Z802,(R u37 (R u7 Z1973 7) 37),Z3385,Z802⟩,⟨Z1058,Z2269,Z3764,Z1058⟩⟩,⟨⟨(R u71 Z365 71),Z1428,Z2696,Z4025⟩,⟨(R Z620 u5 5),(R Z1735 u50 50),(R u57 Z3013 57),(R Z620 u5 5)⟩,⟨Z894,Z2058,Z3509,Z894⟩,⟨(R u71 Z1161 71),Z2376,Z3833,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1215,Z2485,Z3916⟩,⟨Z467,(R u30 Z1506 30),(R u63 Z2811 63),Z4077⟩,⟨(R u7 Z722 7),Z1852,(R (R u63 Z3233 63) u64 64),(R u7 Z722 7)⟩,⟨Z950,(R (R Z2217 u105 105) u123 123),Z3644,Z950⟩⟩,⟨⟨Z161,(R u57 Z1251 57),(R Z2643 u113 113),Z3960⟩,⟨Z525,Z1582,(R Z2884 u64 64),(R Z4126 u60 60)⟩,⟨Z787,(R u37 Z1910 37),Z3319,Z787⟩,⟨Z997,Z2254,Z3718,Z997⟩⟩,⟨⟨Z290,(R Z1392 u123 123),Z2681,(R Z3993 u50 50)⟩,⟨Z571,(R Z1656 u94 94),(R (R u57 Z2929 57) u58 58),Z4151⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),Z3432,(R u65 Z840 65)⟩,⟨Z1109,Z2275,Z3787,Z1109⟩⟩,⟨⟨(R u71 Z369 71),Z1437,Z2753,Z4032⟩,⟨Z637,Z1758,(R u122 Z3090 122),Z637⟩,⟨Z902,(R u57 Z2070 57),Z3545,Z902⟩,⟨(R u71 Z1169 71),(R u63 Z2392 63),Z3866,(R u71 Z1169 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
