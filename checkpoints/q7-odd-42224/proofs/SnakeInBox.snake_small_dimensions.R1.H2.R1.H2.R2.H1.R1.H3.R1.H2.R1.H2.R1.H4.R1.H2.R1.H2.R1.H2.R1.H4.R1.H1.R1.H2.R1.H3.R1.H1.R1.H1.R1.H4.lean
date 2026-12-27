import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s1862554 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116558702215196) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 8560226109437932765320) (lf 15906513073)) (node (node (lf 1187975) (lf 136351656640566) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 102762974708232082422267924) (lf 3195139)) (node (node (lf 84022336846697872777953286) (lf 16644694136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8120606745) (lf 15101305051) (lf 3260747)) (node (lf 12819112095) (lf 140200551866543) (lf 57731273498665) (lf 3506559))) (node (node (node (lf 9463472261) (lf 116559507521576) (lf 9463472261) (lf 9463472261)) (lf 22542605918217) (lf 1925315) (lf 8121131109)) (node (node (lf 11879456905) (lf 13087801408) (lf 11879456905) (lf 11879456905)) (lf 106114751766673) (lf 12617996333166656798742) (lf 3211535)) (node (node (lf 84122774184073) (lf 16644833400) (lf 84122774184073) (lf 84122774184073)) (lf 104466222637210) (lf 123710025195679) (lf 3490135)) (node (lf 123705863938201) (lf 106115691421857) (lf 15638241449) (lf 1597575))) (node (node (node (lf 1368199) (lf 15033794604) (lf 1368199) (lf 1368199)) (lf 32438747504683) (lf 15906480269) (lf 1144050660230742198)) (node (node (lf 46731190509587) (lf 14362001475) (lf 46731190509587) (lf 46731190509587)) (lf 3557187621) (lf 119311441764505) (lf 3260711)) (node (lf 32437539397651) (lf 12685107381) (lf 1013431976446263456) (lf 3424615)) (node (lf 11476983971) (lf 46734143692805) (lf 16040943787) (lf 16643981319))) (node (node (node (lf 110511187435657) (lf 125356405981236) (lf 110511187435657) (lf 110511187435657)) (lf 90673421238059478307651620) (lf 15101206729) (lf 70927023825007)) (node (node (lf 99516339658901) (lf 15034024008) (lf 99516339658901) (lf 99516339658901)) (lf 104465886920854) (lf 9150593986187843240136) (lf 3440955)) (node (lf 85837127663780156267462668) (lf 69823350956079) (lf 129757943210180) (lf 3252619)) (node (lf 125905692565667) (lf 1630279) (lf 15906480301) (lf 116558433779736)))) (node (node (node (node (lf 1335429) (lf 136349911810076) (lf 1335429) (lf 1335429)) (lf 96218610196643) (lf 647245) (lf 130857723101360)) (node (node (lf 1302663) (lf 13087752250) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 121510599237781) (lf 3293443)) (node (node (lf 100615985504407) (lf 15034122324) (lf 100615985504407) (lf 100615985504407)) (lf 8120508441) (lf 15101305045) (lf 3244369)) (node (lf 12819095703) (lf 7084410014100092207262) (lf 66527500738633) (lf 10470088732))) (node (node (node (lf 10000375941) (lf 126455112319016) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 5436448781) (lf 7852564533)) (node (node (lf 14027202705) (lf 116561118134336) (lf 14027202705) (lf 14027202705)) (lf 12953460905) (lf 999917878962077846) (lf 3440913)) (node (node (lf 119307280507017) (lf 139653278580836) (lf 119307280507017) (lf 119307280507017)) (lf 35738222026805) (lf 9371950412022486253726) (lf 3277149)) (node (lf 123705863905425) (lf 106115624206496) (lf 16712016073) (lf 1105999))) (node (node (node (lf 40133315338245) (lf 139649520484396) (lf 40133315338245) (lf 40133315338245)) (lf 129204361715875) (lf 778319) (lf 13872528070710125199448)) (node (node (lf 46731190542357) (lf 15301640259) (lf 46731190542357) (lf 46731190542357)) (lf 103915996881045) (lf 119311441666201) (lf 3522857)) (node (lf 120407194820755) (lf 106115557138589) (lf 6778806307) (lf 3441003)) (node (lf 55528894275619) (lf 97926090784102505085681668) (lf 59930162339885) (lf 85772107743256))) (node (node (node (lf 7379382255801213173892) (lf 102266795671606) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103915728511141) (lf 8265082710607389065360) (lf 69827243663455)) (node (node (lf 117110136316053) (lf 139651399532616) (lf 117110136316053) (lf 117110136316053)) (lf 8120623157) (lf 6376104027) (lf 3375425)) (node (lf 121506572230805) (lf 96114251527134608588390430) (lf 1062977070777794724) (lf 3449251)) (node (lf 125905692598437) (lf 8486430125394151096454) (lf 13503584176538449985582) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 12175328519692063703106) (lf 958563)) (node (node (lf 1695919) (lf 116560715481146) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 120960776315028) (lf 3490053)) (node (node (lf 7895918115861830975622) (lf 139652204838996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 94905178124558541550665770) (lf 14832803997) (lf 3424597)) (node (lf 35736342749213) (lf 9371810785588483047582) (lf 15638257893) (lf 12080021511))) (node (node (node (lf 13221666949) (lf 100067101294636) (lf 13221666949) (lf 13221666949)) (lf 97318121808009) (lf 100344827939109294114897932) (lf 2040023)) (node (node (lf 82814444134824463330082835) (lf 126456722931776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691421747) (lf 48934106603545) (lf 3277079)) (node (lf 720660063086346376) (lf 33539064504349) (lf 123710025179297) (lf 3375461)) (node (lf 8264866511433774596240) (lf 680003) (lf 9150634525732254580904) (lf 14362001415))) (node (node (node (lf 40134926082057) (lf 12080144436) (lf 40134926082057) (lf 40134926082057)) (lf 1053944578930204834) (lf 1827023) (lf 8255135803)) (node (node (lf 46731190509573) (lf 16643981379) (lf 46731190509573) (lf 46731190509573)) (lf 103366241058964) (lf 123709622493337) (lf 3473717)) (node (lf 981886983952629915) (lf 12685058221) (lf 107598678076773038304280644) (lf 3309935)) (node (lf 29140078338053) (lf 125908377215173) (lf 15906726061) (lf 100065759117336))) (node (node (node (lf 24740957888517) (lf 109963377180726) (lf 24740957888517) (lf 24740957888517)) (lf 1433647) (lf 6107619411) (lf 14093889002892771967038)) (node (node (lf 6641530511650192507012) (lf 14362992726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691323417) (lf 14832853147) (lf 3375433)) (node (lf 8117414157133615939732) (lf 106115691372719) (lf 13208364209916567142438) (lf 3187075)) (node (lf 99517413499013) (lf 99135754527523827993837576) (lf 17114718439) (lf 94568469331996)))) (node (node (node (node (lf 872488965) (lf 13087604776) (lf 872488965) (lf 872488965)) (lf 8486285992611741450374) (lf 1925325) (lf 811091)) (node (node (lf 5436219409) (lf 126456320278586) (lf 5436219409) (lf 5436219409)) (lf 12953460911) (lf 1761367) (lf 3178761)) (node (node (lf 1677910037) (lf 136353804124246) (lf 1677910037) (lf 1677910037)) (lf 94905178124557991190806554) (lf 69825364418591) (lf 3359063)) (node (lf 106113677910169) (lf 8657575997) (lf 15638257833) (lf 12482723847))) (node (node (node (lf 319495) (lf 109962706092076) (lf 319495) (lf 319495)) (lf 1044928033423917192) (lf 14832738501) (lf 2089143)) (node (node (lf 84672462880915) (lf 13423370312) (lf 84672462880915) (lf 84672462880915)) (lf 3959873587) (lf 48933972287513) (lf 3359011)) (node (lf 972865490711134344) (lf 33538661785629) (lf 123709622460577) (lf 3506533)) (node (lf 2886000675) (lf 1613893) (lf 7449960547) (lf 15301640199))) (node (node (node (lf 92919001325701) (lf 13893009460) (lf 92919001325701) (lf 92919001325701)) (lf 59926672416805) (lf 1513254010252525584) (lf 1802428)) (node (node (lf 117108257235091) (lf 13422420040) (lf 117108257235091) (lf 117108257235091)) (lf 3691307031) (lf 136904298930377) (lf 3211577)) (node (lf 51129237069837) (lf 1564735) (lf 107598678076773038304034852) (lf 3391859)) (node (lf 95119098552483) (lf 125908377182341) (lf 1941709) (lf 13087473688))) (node (node (node (lf 647185) (lf 117659958689846) (lf 647185) (lf 647185)) (lf 12819243183) (lf 46734814781461) (lf 140203706269886)) (node (node (lf 47830433718291) (lf 15302516836) (lf 47830433718291) (lf 47830433718291)) (lf 4362510361) (lf 51133398294557) (lf 3490121)) (node (lf 4228112411) (lf 140200686117023) (lf 1071984270166769830) (lf 3383707)) (node (lf 8412490009117514285188) (lf 119311039013001) (lf 16040960209) (lf 105563585773596))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117658213859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 8560262138234951729288) (lf 15638077617)) (node (node (lf 1302673) (lf 139650191573046) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 102762974726246480931749908) (lf 3227907)) (node (node (lf 87421443301523) (lf 17046683727) (lf 87421443301523) (lf 87421443301523)) (lf 4362412057) (lf 14832853205) (lf 3342667)) (node (lf 14966595743) (lf 140200551866527) (lf 66527500755017) (lf 3539327))) (node (node (node (lf 10000343173) (lf 117659019165736) (lf 10000343173) (lf 10000343173)) (lf 2751782921) (lf 1925339) (lf 8121131093)) (node (node (lf 14026940553) (lf 109964048269376) (lf 14026940553) (lf 14026940553)) (lf 12953460909) (lf 14967038151) (lf 3244303)) (node (node (lf 119307280507029) (lf 17047486590) (lf 119307280507029) (lf 119307280507029)) (lf 103366643761306) (lf 140202833862871) (lf 3539287)) (node (lf 106113677893777) (lf 106115557105825) (lf 136904835899593) (lf 13422362631))) (node (node (node (lf 1630343) (lf 125355869110316) (lf 1630343) (lf 1630343)) (lf 32438613270563) (lf 1695823) (lf 2039929)) (node (node (lf 46732801122323) (lf 14362894422) (lf 46732801122323) (lf 46732801122323)) (lf 3557187605) (lf 123709622509769) (lf 3309863)) (node (lf 50031738724379) (lf 12685107373) (lf 1013430876934635680) (lf 3457383)) (node (lf 93469629776035) (lf 55530236715013) (lf 130857723322538) (lf 16644104312))) (node (node (node (lf 110512261177481) (lf 126455917625396) (lf 110512261177481) (lf 110512261177481)) (lf 90673421238057828838834188) (lf 123709085524113) (lf 70927023824991)) (node (node (lf 117108525703317) (lf 125357748158536) (lf 117108525703317) (lf 117108525703317)) (lf 4362526773) (lf 8265118743802991411352) (lf 3522875)) (node (lf 85837127663781805736230924) (lf 69823216705591) (lf 129757943210148) (lf 3375481)) (node (lf 125906229436579) (lf 56630687899719) (lf 1957999) (lf 117657945423896)))) (node (node (node (node (lf 1597573) (lf 139648446742556) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 876621) (lf 130857454665904)) (node (node (lf 1433735) (lf 109963645616186) (lf 1433735) (lf 1433735)) (lf 35737416605737) (lf 119311307415701) (lf 3326211)) (node (node (lf 118208171548823) (lf 125358553464916) (lf 118208171548823) (lf 118208171548823)) (lf 11511056562061215858712) (lf 15101305037) (lf 3342673)) (node (lf 14966579351) (lf 9371810785588751548590) (lf 66527500738601) (lf 11274616839))) (node (node (node (lf 11074117765) (lf 136350717116456) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 6241755205) (lf 7852433461)) (node (node (lf 7674638256168252833928) (lf 117660629778496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879653521) (lf 1777753) (lf 3522835)) (node (node (lf 88520954912905) (lf 136354877866086) (lf 88520954912905) (lf 88520954912905)) (lf 35738222026797) (lf 123710025212121) (lf 3211615)) (node (lf 123708011454617) (lf 106115489988768) (lf 16712016041) (lf 1695879))) (node (node (node (lf 40133852209157) (lf 100067638165556) (lf 40133852209157) (lf 40133852209157)) (lf 837765199746654370) (lf 909391) (lf 16712007896)) (node (node (lf 46730922074117) (lf 15302418532) (lf 46730922074117) (lf 46730922074117)) (lf 12617949348) (lf 136903762043033) (lf 3440941)) (node (lf 120409073868947) (lf 12953559221) (lf 7181492323) (lf 3162479)) (node (lf 29140078370853) (lf 97926681079912863791333380) (lf 15906726117) (lf 92369177608216))) (node (node (node (lf 7379454313395251101828) (lf 105565330604086) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 103915460010125) (lf 5839167571) (lf 69826438225983)) (node (node (lf 99516339626117) (lf 14227767375) (lf 99516339626117) (lf 99516339626117)) (lf 4362526761) (lf 8255168603) (lf 3522881)) (node (lf 103914654638229) (lf 106115691405495) (lf 1892455) (lf 3473785)) (node (lf 99517145063557) (lf 8486466157489704943750) (lf 16040943847) (lf 136349643374616)))) (node (node (node (node (lf 1597587) (lf 102265856147496) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 1695949) (lf 958547)) (node (node (lf 927837191354318982) (lf 117660227125306) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 118761551593620) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 15034138710) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 94905178124558541550665754) (lf 14832738461) (lf 3473749)) (node (lf 35736342732825) (lf 9371806279240076607646) (lf 128108608659625) (lf 12080701492))) (node (node (node (lf 13221798021) (lf 102266124582956) (lf 13221798021) (lf 13221798021)) (lf 128104984289445) (lf 14027432133) (lf 2039991)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 66526426882121) (lf 3375385)) (node (lf 7969714099905612644488) (lf 33539064438813) (lf 123709890961617) (lf 3391845)) (node (lf 8265006124671624773776) (lf 811075) (lf 1925227) (lf 14362402902))) (node (node (node (lf 79790579942186610048679940) (lf 13087703092) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 1958095) (lf 15906611389)) (node (node (lf 46732801187861) (lf 16644595832) (lf 46732801187861) (lf 46732801187861)) (lf 103366241058964) (lf 136903762026697) (lf 3506485)) (node (lf 1286173) (lf 12685058205) (lf 107598678076773038304280612) (lf 3342703)) (node (lf 55528894341157) (lf 117111478853765) (lf 1941733) (lf 102264782405656))) (node (node (node (lf 42334217805837) (lf 12214460470) (lf 42334217805837) (lf 42334217805837)) (lf 7449468967) (lf 5839151123) (lf 14093884496544365527102)) (node (node (lf 7822122132367603810436) (lf 1835087) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8120623145) (lf 14967070875) (lf 3408201)) (node (lf 8117414157133615939724) (lf 106115691372703) (lf 16040911015) (lf 3219847)) (node (lf 125906229502117) (lf 99135754527527676485877768) (lf 16040911023) (lf 98966515908636)))) (node (node (node (node (lf 4630683653) (lf 109962437656616) (lf 4630683653) (lf 4630683653)) (lf 8486322024707295297670) (lf 1794255) (lf 811059)) (node (node (lf 82209907429036952849055752) (lf 136351925076026) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766697) (lf 12617996333166656897094) (lf 3293449)) (node (node (lf 1677910025) (lf 139652339056726) (lf 1677910025) (lf 1677910025)) (lf 105016045559979) (lf 12913288357382577569822) (lf 3408215)) (node (lf 123705863954585) (lf 8657575985) (lf 128108608430249) (lf 12483354682))) (node (node (node (lf 581639) (lf 13892943916) (lf 581639) (lf 581639)) (lf 1044931881915957384) (lf 15906480325) (lf 1892567)) (node (node (lf 1220629) (lf 1597519) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 66526426865689) (lf 3457315)) (node (lf 972865490711117960) (lf 106115557187765) (lf 1013431976714764496) (lf 3539301)) (node (lf 87650737709102135901454371) (lf 46734412161093) (lf 109412288176133265261609002) (lf 15301927012))) (node (node (node (lf 110511187370117) (lf 116560312827956) (lf 110511187370117) (lf 110511187370117)) (lf 59927477723173) (lf 14027432137) (lf 15839494332)) (node (node (lf 99516339626131) (lf 13893173320) (lf 99516339626131) (lf 99516339626131)) (lf 105015642742935) (lf 123709622395033) (lf 3277113)) (node (lf 51129237020685) (lf 35738356244535) (lf 130307766132933) (lf 3424627)) (node (lf 99517145063587) (lf 7822338331541218279556) (lf 1941677) (lf 109961363914776))) (node (node (node (lf 647199) (lf 15033876534) (lf 647199) (lf 647199)) (lf 16040468655) (lf 102762974726248130400632900) (lf 70927023808577)) (node (node (lf 47830836387863) (lf 15435874383) (lf 47830836387863) (lf 47830836387863)) (lf 8120705077) (lf 51132995575837) (lf 3162443)) (node (lf 6375596055) (lf 105015911309487) (lf 1908841) (lf 3408255)) (node (lf 8412526040113556504708) (lf 128107668906121) (lf 16040960177) (lf 13087506460))))) (node (node (node (node (node (lf 1106053) (lf 15033663516) (lf 1106053) (lf 1106053)) (lf 56628003266595) (lf 8560262142083443769480) (lf 130857723298000)) (node (node (lf 1433745) (lf 105565599039546) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 102762974726248130400518164) (lf 3252619)) (node (node (lf 100615582834835) (lf 17047347326) (lf 100615582834835) (lf 100615582834835)) (lf 8120705065) (lf 14832853149) (lf 3440973)) (node (lf 10671579287) (lf 140200551833775) (lf 66527500754985) (lf 10200743943))) (node (node (node (lf 11074084997) (lf 15033761832) (lf 11074084997) (lf 11074084997)) (lf 89464347790445215167578120) (lf 1053962173398220994) (lf 8121131061)) (node (node (lf 11879587985) (lf 12885549120) (lf 11879587985) (lf 11879587985)) (lf 11879686289) (lf 122609976533143) (lf 3260687)) (node (node (lf 88520954929289) (lf 126459138850916) (lf 88520954929289) (lf 88520954929289)) (lf 104466155389082) (lf 123710025162911) (lf 3359067)) (node (lf 123708011454621) (lf 106115624304816) (lf 136904835899561) (lf 13422878792))) (node (node (node (lf 1122313) (lf 126455380754476) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 663631) (lf 8658034793)) (node (node (lf 15944596496389) (lf 1835075) (lf 15944596496389) (lf 15944596496389)) (lf 3557072917) (lf 136904298930391) (lf 3326247)) (node (lf 120409073885339) (lf 12685107357) (lf 6913040483) (lf 3506535)) (node (lf 1351717) (lf 55531042086981) (lf 1941613) (lf 17046683655))) (node (node (node (lf 110512261243017) (lf 136351522422836) (lf 110512261243017) (lf 110512261243017)) (lf 90673421238059478307602444) (lf 14027399313) (lf 70927023726687)) (node (node (lf 99516071190661) (lf 126457259802696) (lf 99516071190661) (lf 99516071190661)) (lf 3691421737) (lf 9150562459341049888920) (lf 3244351)) (node (lf 103914654638235) (lf 69823216705583) (lf 127558718357668) (lf 3408249)) (node (lf 99517413531813) (lf 127008023060679) (lf 69826438324327) (lf 15033630744)))) (node (node (node (node (lf 1204359) (lf 94569274638376) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 745551) (lf 129757943038128)) (node (node (lf 1433759) (lf 12482895930) (lf 1433759) (lf 1433759)) (lf 35737416605713) (lf 121510330671253) (lf 3416479)) (node (node (lf 118209782161559) (lf 126458065109076) (lf 118209782161559) (lf 118209782161559)) (lf 11511308763640348606488) (lf 15101304989) (lf 3375445)) (node (lf 14966841503) (lf 9371810785588751548574) (lf 57731139051561) (lf 11275395112))) (node (node (node (lf 13221601413) (lf 139649252048936) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 7315497029) (lf 2089209)) (node (node (lf 1204243) (lf 15033958464) (lf 1204243) (lf 1204243)) (lf 12953460881) (lf 48934106603593) (lf 3211543)) (node (node (lf 119307280490633) (lf 139653412798566) (lf 119307280490633) (lf 119307280490633)) (lf 35738222026781) (lf 123710025212113) (lf 3318163)) (node (lf 123708011454609) (lf 565315) (lf 15638012073) (lf 14227767303))) (node (node (node (lf 40134925950981) (lf 102266661453876) (lf 40134925950981) (lf 40134925950981)) (lf 1053937981860438178) (lf 1712335) (lf 8523833403)) (node (node (lf 46732801155093) (lf 15435874371) (lf 46732801155093) (lf 46732801155093)) (lf 12617949332) (lf 123709622493385) (lf 3522861)) (node (lf 837756402579759250) (lf 12953559213) (lf 6913024035) (lf 3244399)) (node (lf 55528357437477) (lf 117111747322053) (lf 1941739) (lf 94568200896536))) (node (node (node (lf 24740957921293) (lf 12214362166) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488486564) (lf 6107603027) (lf 14093889002893577404478)) (node (node (lf 117110136348821) (lf 14228774996) (lf 117110136348821) (lf 117110136348821)) (lf 4362526745) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 103914386137229) (lf 106115691405487) (lf 13208364209916567371846) (lf 3506553)) (node (lf 125906229469349) (lf 1646665) (lf 17114718443) (lf 139648178307096)))) (node (node (node (node (lf 1597603) (lf 105564391079976) (lf 1597603) (lf 1597603)) (lf 100617059360931) (lf 1679555) (lf 1007715)) (node (node (lf 1187857) (lf 15033909306) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 120960574849172) (lf 3522821)) (node (node (lf 1253401) (lf 125358687682646) (lf 1253401) (lf 1253401)) (lf 94905178124558541550600218) (lf 1826911) (lf 3490133)) (node (lf 35736342732817) (lf 1581121) (lf 16712016103) (lf 12214255623))) (node (node (node (lf 73735) (lf 105564659515436) (lf 73735) (lf 73735)) (lf 792726454291169416) (lf 14832771277) (lf 2089191)) (node (node (lf 10403094675) (lf 139650862661696) (lf 10403094675) (lf 10403094675)) (lf 3557187619) (lf 66526426882073) (lf 3490077)) (node (lf 972865490711134356) (lf 35738221977629) (lf 123709890961569) (lf 3424613)) (node (lf 1335331) (lf 1614019) (lf 7449976939) (lf 1835015))) (node (node (node (lf 84122371432581) (lf 109963242962996) (lf 84122371432581) (lf 84122371432581)) (lf 59926403964965) (lf 1712209) (lf 1933532)) (node (node (lf 86321931657363) (lf 17046683715) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 119311307448473) (lf 3522869)) (node (lf 33537051025429) (lf 12684992669) (lf 107598382910851810972958756) (lf 3482023)) (node (lf 55528357404677) (lf 125907571875973) (lf 15906676941) (lf 105563317338136))) (node (node (node (lf 918828891648401540) (lf 13893025846) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702699) (lf 1744981) (lf 17114718399)) (node (node (lf 7822230220957683957892) (lf 1835215) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8120623129) (lf 122060556427418) (lf 3424585)) (node (lf 8117414157133615890572) (lf 140200686117047) (lf 131407143297191) (lf 3416479)) (node (lf 125906229436549) (lf 128107668906181) (lf 17114718383) (lf 100066027552796)))) (node (node (node (node (lf 4630814725) (lf 11274936360) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1925327) (lf 679987)) (node (node (lf 10805715085) (lf 139650460008506) (lf 10805715085) (lf 10805715085)) (lf 97318390276241) (lf 12617996333166656897046) (lf 3326217)) (node (node (lf 84628054144109948558278664) (lf 15302656100) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105016045559963) (lf 123710025195735) (lf 3424599)) (node (lf 123708011454623) (lf 96718788228421268288176160) (lf 16712016101) (lf 12885426183))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (lf 1044931881915941000) (lf 15906611405) (lf 1892535)) (node (node (lf 15944596496403) (lf 1695939) (lf 15944596496403) (lf 15944596496403)) (lf 3959840787) (lf 66526426767385) (lf 3211559)) (node (lf 1269787) (lf 12953559227) (lf 1013431976714764448) (lf 3359079)) (node (lf 11208532131) (lf 55530505183301) (lf 16040960235) (lf 15435874311))) (node (node (node (lf 110512261111941) (lf 117659824472116) (lf 110512261111941) (lf 110512261111941)) (lf 59926403915789) (lf 15101206733) (lf 15839494332)) (node (node (lf 117110136283283) (lf 116561655005256) (lf 117110136283283) (lf 117110136283283)) (lf 12819292311) (lf 136904298930329) (lf 3309881)) (node (lf 85835946946058649289785356) (lf 69823350956091) (lf 130307766132901) (lf 3473779)) (node (lf 125905424130211) (lf 8412634141899923931268) (lf 15906676941) (lf 10201194520))) (node (node (node (lf 647215) (lf 125356540198966) (lf 647215) (lf 647215)) (lf 11745452199) (lf 102762089264516544363790356) (lf 3162371)) (node (node (lf 47832447000599) (lf 15436734566) (lf 47832447000599) (lf 47832447000599)) (lf 3557105689) (lf 1567303803656044572) (lf 3195211)) (node (lf 10805829787) (lf 105015911309471) (lf 66527500755045) (lf 3441023)) (node (lf 1368103) (lf 8560262142083443769540) (lf 15906709713) (lf 109961632350236))))) (node (node (node (node (node (lf 1204357) (lf 126454307012636) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 8560262142083443753096) (lf 130857723297968)) (node (node (lf 1695889) (lf 12482797626) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 121510599237829) (lf 3285391)) (node (node (lf 118207768879251) (lf 117661971955796) (lf 118207768879251) (lf 118207768879251)) (lf 8120705049) (lf 123709890928845) (lf 3178833)) (node (lf 12819095707) (lf 140200551833759) (lf 57731273269289) (lf 10201653272))) (node (node (node (lf 13221568645) (lf 125355600674856) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 7315529805) (lf 7852564565)) (node (node (lf 14027071633) (lf 13893107776) (lf 14027071633) (lf 14027071633)) (lf 106114751733905) (lf 14430036119) (lf 3293455)) (node (node (lf 119307817394327) (lf 136354743648356) (lf 119307817394327) (lf 119307817394327)) (lf 1548349) (lf 140202833862815) (lf 3391835)) (node (lf 106113677861009) (lf 106115624304800) (lf 128108474212521) (lf 1695751))) (node (node (node (lf 22541129293829) (lf 136350985551916) (lf 22541129293829) (lf 22541129293829)) (lf 102815948431523) (lf 647239) (lf 8658034777)) (node (node (lf 29139004497941) (lf 1835203) (lf 29139004497941) (lf 29139004497941)) (lf 93091568025196665124454420) (lf 123709622509721) (lf 3375401)) (node (lf 102815008776339) (lf 106115557138605) (lf 7181475939) (lf 3539303)) (node (lf 55528357404707) (lf 55531042021381) (lf 59930565189677) (lf 17046757502))) (node (node (node (lf 6198790635083801870468) (lf 139650057355316) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103915728511147) (lf 15101206673) (lf 70927023726655)) (node (node (lf 117108257235077) (lf 136352864600136) (lf 117108257235077) (lf 117108257235077)) (lf 3691421721) (lf 1794139) (lf 3350935)) (node (lf 103914386186389) (lf 69823216705567) (lf 129757741613220) (lf 3424633)) (node (lf 95119098552453) (lf 7896134315035445444742) (lf 69826438291503) (lf 125354526933016)))) (node (node (node (node (lf 1335431) (lf 98967321215016) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 876623) (lf 1007733)) (node (node (lf 1695903) (lf 13893058618) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 120960776315076) (lf 3457285)) (node (node (lf 118209782210711) (lf 136353669906516) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 14832804045) (lf 3391829)) (node (lf 1318945) (lf 9371810785588751483038) (lf 66527500509225) (lf 11543830572))) (node (node (node (lf 11074183301) (lf 98967589650476) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 7315628109) (lf 2040039)) (node (node (lf 1543675923) (lf 125357211287616) (lf 1543675923) (lf 1543675923)) (lf 7084346957107568115856) (lf 66526426882133) (lf 3227927)) (node (node (lf 119307817394313) (lf 139654620758136) (lf 119307817394313) (lf 119307817394313)) (lf 33539064504365) (lf 123710025212065) (lf 3514795)) (node (lf 7084274890716363292816) (lf 581699) (lf 136904835670185) (lf 14228185172))) (node (node (node (lf 40134926016521) (lf 105565196386356) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064430763) (lf 1695943) (lf 8255266875)) (node (node (lf 29139004465157) (lf 15436636262) (lf 29139004465157) (lf 29139004465157)) (lf 12148048020) (lf 136904298930389) (lf 3375413)) (node (lf 981871590655615122) (lf 12953559197) (lf 1876069) (lf 3285391)) (node (lf 55528894308389) (lf 112713432342661) (lf 15906726117) (lf 98966247473176))) (node (node (node (lf 42333143965709) (lf 13087719478) (lf 42333143965709) (lf 42333143965709)) (lf 8707709976289488437388) (lf 5704933395) (lf 14093889002893577273406)) (node (node (lf 117110136283269) (lf 14362001487) (lf 117110136283269) (lf 117110136283269)) (lf 8120705079) (lf 14967087323) (lf 3178821)) (node (lf 121508719730837) (lf 106115691405471) (lf 13208337187768711561254) (lf 3539321)) (node (lf 125905424130181) (lf 99135754527527676485877828) (lf 16040943791) (lf 92369446043676)))) (node (node (node (node (lf 873787397950718084) (lf 11274838056) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 1794253) (lf 1007699)) (node (node (lf 5435957257) (lf 125356808634426) (lf 5435957257) (lf 5435957257)) (lf 11879702697) (lf 990910679573102740) (lf 3547567)) (node (node (lf 13745439023113) (lf 126458199326806) (lf 13745439023113) (lf 13745439023113)) (lf 94905178115550791936065562) (lf 69825364451415) (lf 3539285)) (node (lf 106113677910173) (lf 8657575999) (lf 15638257865) (lf 12214919222))) (node (node (node (lf 188423) (lf 13087637548) (lf 188423) (lf 188423)) (lf 1044931881915957412) (lf 15906513101) (lf 2089175)) (node (node (lf 10403111059) (lf 13422362691) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 66526426865737) (lf 3522845)) (node (lf 972861642219094152) (lf 35738221912093) (lf 123709890896033) (lf 3457381)) (node (lf 2617548835) (lf 1630403) (lf 7315742763) (lf 1835143))) (node (node (node (lf 92918464454789) (lf 12080242740) (lf 92918464454789) (lf 92918464454789)) (lf 59926403964941) (lf 44535388905489) (lf 1933500)) (node (node (lf 99516071190675) (lf 17047249022) (lf 99516071190675) (lf 99516071190675)) (lf 3691405351) (lf 136903762026649) (lf 3178809)) (node (lf 51129237069845) (lf 7084401006900703232156) (lf 107598678058756990325784612) (lf 3359091)) (node (lf 55528894275589) (lf 125908377247941) (lf 15906676909) (lf 10201096216))) (node (node (node (lf 918828892453707908) (lf 116560447045686) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 48933972369477) (lf 140203773386943)) (node (node (lf 1237015) (lf 15301640271) (lf 1237015) (lf 1237015)) (lf 4362510377) (lf 1810525) (lf 3457353)) (node (lf 1302559) (lf 140200686117039) (lf 15503777959) (lf 3359103)) (node (lf 6641602578041397330052) (lf 128106595131529) (lf 9372022478413690945710) (lf 102265050841116)))) (node (node (node (node (lf 78582687194285503361908741) (lf 13892911144) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2751782949) (lf 1794243) (lf 13651140117477859147826)) (node (node (lf 10805715081) (lf 12885450816) (lf 10805715081) (lf 10805715081)) (lf 11879686313) (lf 12617969311018801217558) (lf 3162383)) (node (node (lf 88520954929301) (lf 15436873830) (lf 88520954929301) (lf 88520954929301)) (lf 104466222637226) (lf 140202833862875) (lf 3473751)) (node (lf 106113677893785) (lf 106115691421873) (lf 15638241481) (lf 12886007872))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 14832738445) (lf 1761463)) (node (node (lf 29139004465171) (lf 14228676692) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 123709622509781) (lf 3227943)) (node (lf 32437673631771) (lf 103916399665325) (lf 1013431976714698912) (lf 3408231)) (node (lf 11476967587) (lf 55531042054213) (lf 15906726059) (lf 15436144742))) (node (node (node (lf 92919001391241) (lf 15033860148) (lf 92919001391241) (lf 92919001391241)) (lf 90671650296583557193433100) (lf 123709085556881) (lf 2089087)) (node (node (lf 86321931657349) (lf 117661166649416) (lf 86321931657349) (lf 86321931657349)) (lf 12282290327) (lf 136903761928345) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 69823350956087) (lf 128108474179749) (lf 3506547)) (node (lf 99517413499043) (lf 8412670172895966150788) (lf 15906676909) (lf 13892780056))) (node (node (node (lf 9961593105864873607174) (lf 126456051843126) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 102762974726248130400632852) (lf 3187075)) (node (node (lf 47832447049751) (lf 16643981391) (lf 47832447049751) (lf 47832447049751)) (lf 8120606761) (lf 123709890978005) (lf 3244363)) (node (lf 10805829783) (lf 140200551866551) (lf 57731273498697) (lf 3473791)) (node (lf 56627600613411) (lf 7969930299079227113608) (lf 15906709681) (lf 13892812828))))))
set_option maxRecDepth 524288 in
private def p1862554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189c520445b936e116a23cc61308f105d62898174949716b452549bb835627922dcc57d0b712676311899c92ff01944bf45e98c4226ea103c039040d040601b81008a37112c2f443cb875a0f2a1e4c4490a35014e1d683c8806b00d40294459888a11621edc3b507b501ae01e806a80cf00f40334069807a01a2234c44d08d1044601f8110822700fc08942198082086210bc041042d086e020821a943329a448443dd876a0f72294c4510a510fae1db83ea87cf0edc1f345f788a617da1f4c3b707d105a60b48a18951b0dd41d446a58d4a01fa545c40111b51a06340800292b7015c11a46e38dda1b8a36fc7790dbd09e60528278871b1de44ad42a5854a0a4c049438b871a02341c54a8980be295c09d843f005201da543c4af09761f8a542c0f502612a0e2fa860895030c0417f87ca94ff04342544a4f911e293a53ec065027529ee28c85170d4129e62f1860694ef0214041839294eb042c29284a88e9f114422685408d4b1d3c3524a7389761f92534c4af1225297e52f8a6894e30ba418087d087bf0ed41ef44798c3211e42ab4a6f88d611fa536c0bb026929ae086813494d3182c306843d0b7a1092533c02f01e9299621c843507f9298e1b983710125298617482ff1021297652e858f0b0620a252fc3b5076e0ff252ec81b0b0a239252dc2a713510e161c2838701252966086813894af017c0554a5588a611343054a5388d6127a528c2a90751293e3cd8092949b07bc2b14a4b85562926031823a8cfb1dc433e8002948f019411d4a4589361c6437847038bb21952208c7030821196e2e2865a9487140c27a4a4188d612b41df84810e6e154251fc54b0a9a251a51ec5a9137d28ee30b847e931f0efc4c74a3987c615ba51bc2a10522024a51ac56d0bc61822519c301125d28c62a2856c929f253c1634a2f850a182a516c1ed059528ae182882c945316442b14a27830e054237fc6ff0821263e2a285508eaf15142358481131e1c343bc8756944b155c30c848094470efc4cd4a2189ba248a220c3bf08f905d61a7819f0cba11040ba4a1f824a08d2380c5ad0c1917862f0865c8d0f1044343870092bb066c4ae4a1d8a06125238cc7790e31286e1b58320943302d4278814e942f069c15383a886770cec1654a158b4a07bc11c4a13814a024a508c34b0cb1283e0f783d90ac928362f68a0b8b9a1812504c5cb0ac104ce00880f4805b00a40168133094a0ffa503c2ad0532024a37dc4670a8119fe33f86fb082116e631085450aa516d62da85b90aa12816235849c94070fc404b83ee9403187424049ff8c9a0c424fec28304f608ea388c7690e2127ee0d583aa93f3137c4fbc5a90c951bf61e885608d6b1bf420846938d261ad2387c1ed059d1a36346870f09010e0e06c813087030e041c1809293eb0d8c45a49f383b208d2288c511092126ce1b689b293e316ac3254167863e059c19249ef841e0dec17049ed87a2125a4f5c0db059927a628889e7869e19624f2c46109b6150a4f1c37706f2024a4f0c23b037a08f24efc2970475258e4b182c693bb2194315890e93b7077411c49d983be27024ebc35113ab176c32e49d389ee19524ccc29f1331274621d84390ca9273e1098238939b137432549cb8ba619524e4c5ad10a9271e3b28648938b254c2b749c383ca27061a882ca937f136432549bd89be16bc32549bb8a8a15f42ab49b98356137409c49b7876a0edc20149b5929e155a4d9c36f01251cde39b87550e2526b610789ac9363082c170427984f2060404949af852e024a4d6c37105c126ae14a820f04751ade226844f08091a5e34b86b693530a5404947338eea1cca4d3c23d047606f40fd49a583b60b2a4d1c5d30ac526861a582ca933f176c32b499d895e266e23584809333176c306499789be192a22dc4050806116c1ef499581ae0b324c9c34d0cb9177e2ef8656932316b411c48bf917e005a4c7c46b0c4e187a4c6c4610809262e3d788ed012526262308542930f1b2c39ac7690e692226444879b002d261640d85a111c5260e284885e93030aa411d497f8b4e07b411c497d8552182a360c74f0d8125ee2ce864a92f3169432549778ba6195a4bac0e9059925ce1b1866e8d4301fc20886a10ee61bf24b7c4cf12dd25c6288865892df1424248496d8abe124a4b5c0dd05991d063b487408eef1de43bb47678ed21d9a4b4c73d0ec5259e3be871d8ed21c724b2c4b511bd1b5634b86d492c71c54369496181b212424afc8b901d203942b2856308760f6a4aec1a90125175e1ba85d692b71d5c30f4959855206641d44941833a06b404945d786f20aa4049805f128107ce2eb81f30ac5255e2eb85628e2b1a4c38a495585d221524a9c7310e7b1de439e4951800e00440fc4685800601fc34087730d411a0e00186850d05253e368894d8eaa1cda375c6970dd5252e3ba870e9293020c0428388926f18e4438862d11ce24dc17788a2928f000c20886830ec21bfa4a2c5090ca924de31c88710c5a24dc47349438696195a49bc7a511720ba417982f510aa206c3ed834b126d250611d823d037a086a49fc4670556182a49ec599042608ea49dc88b112e22441df847a890b06fc12684218842005a23ec47d0c26121249cc3d1091d24de16582cd01ae03940ed8016926b0b8c177886492671e5c3cf82ef0f8524c617182ed0f9d) (ReplayFast.packedGroup 6 0x2aec2134799830614a2213c631112611ac550857b112e07844478799110e2234316862f0caa227444c84f70a1614042a285a912761eec445870d0e2616cc1df84ad07c61c6439e86b9129a154424d856d07de280c28b85190bce109c3504aa188ea18c4449846b13a62a8249dc46b08ea078444584ad12752a86318889303c2192c319862f0956137426c886911321f4c445893b01fa0f8c550870c9577251444884750b3a158c2b08033147a27441ed41e183c21f4c55f8ad1113507860f08ac315762134315889101ce03644444abb83c22b0c07280d71111078656181e1113618843118625112e224442681e30ba6159c24689ca83c3078456788131586167444b86290c4e213444880e90fa62b2432b85cd157619620f0cac315a61f4c56c8ad501d2038c4268629112e25dc2e9835703c2158a56acad30fa62b5444d8009112218ac313884d112e078c2b285630876265c1ed4ad995a61f4c56c88910c56189c426889706962b6e0f182ca95b32b5444d8ad789ae192a56acac30c46189444880e910992b4e568889b0c42189444b884d03c6268a568cacf102618cc1788868959f2b3c44d86210c4a2b4c44b4a2d869628b2567c5ab0c962b4444b8627159e224255dc88f0a062aea568cad1112218ac569cac110992b463258acf899e2252561cac311292b2e37c874495872b0c4488627112e188c44d8acb0fa62b3626e897a95972b0c448862b109a189c44b870f10262b14564c34b06062212562c6590cae14045624ac783d6076c4444ac5911e173c2ee87ba95872afc44d896f11292afe312884d0c42225c55f8885060a204c560c1ed15712afe312884d0c42225c55ec34b12ed2aee28787ba957316844d14ab7860a204a55ac81905ee2a5a13ec27d038209324d7c2ab135d2ace0f2833f05952ac601780f2955f11842034685891e124407dc03107b903e607d80f90d092aa62b0856300660f6c20c845d155103ae3fa80eb0eb5266e258899a955b0bc4181886a94df12c45374aab94c60e9a554c60d0c0a0a642fb4aa7857a11bc3534aa58bca15b2551c6ff0a921a0a06dc80501b603ac00b47b991ee23243dc86a095431c6424f4a9387562a4c1d34a9f8b3e0f6a3b4c8ed0ed12a764e587e690a70ee42b347298ba61ca23b8c5d90ff51ca647c85d9002a002c429468b88c214fa27ec5d3108513a6274847f085613f2343c34b06a61fe21e5c4110cfe1a2c37782bb0ee20f2a215c47f0856120227ec6870e5213f254dc46d028613e427484ec95330ec41d6848089d311b4274847e952f207c54b477f8efe1aec2b64a97801600540098726952b046c24f4a69869a29a2549c373140d2a4609e851509e91da60058768951f0d4c32c4a6987560e9c1b98a3694bf18cc41847fb914e1fea520c5a911151ece00587b293ab18b44c9c6331105259e2a285810aa525961f8855711af1ccc37948d38e2625342ab48cf8e76155a450c5db1141206642c8818919707342a948c781660442461c875002a002c009875a917f088c1f848bd92ce126a45dc5450add1eee00587ba8f57002c3d548b9848615340dd48a1907617643ecc00b0fb121be2ed899290a7004c397483788de11fa40cc0150026002c3aa47fb802a004c00587588fe3176c32a435586aa27523ecc013002a1c923ddc015002622223d9c01500261d0a3b4c0150ed11ebe36487828f570054009875c8f530904342478f85d60bb43e5432b8f1e1fc419587f68f4b15942b187a188760f6a3c7c32d066e20ca3c4c34b0599091e170863d063e091c10c47798ef225943ed4779896612f43f14775895218ec1f4477380c2119405543fb87f6124a02bc05701551dc62a4838c8297052c20f476980261d822ebc3770bad00862648020802f1edc00b475f8f0e1d7a3aec7c30eb91d6e3cb875a8eb31e7c3ac47558f261d523b0c7af117d1d2e3d9874a8e931efc3a447438f121d0a397c7bb0e5d1cb63e3872c8e4f1e3439347258f1e1c92390c7a50e4110963d584248dcf1ea437343b780860eda1f5c44f07d50f9e22783e687d3113c1f447058f561c12212c7a10849005600a84248017002c21240138026109200bc8c7002d1d7e3ec80168ebb234c00b475b90de005a3acc8a1002d1d5642980168e97230c00b4749919e005a3a1c7fb002d1cbe46580168e5b235c00b47279032005a392c837002d1c8645c80168e0b22f400b46e79176005a20fc41f002d0ede1db8016882b105400b43b5876a005a345c6e70d151b1637386c48d3b1b9c34e407f8e5a01fa001c72d00051a6e396869a8d7f1d8435f46af8ec21aba35ac7730d691a063b986808d2b1dc434a46ed8ee21d2a058c6ed0161007e376801e8d931bb436446cd8dda1b32354c7690d511bd63b486f48d4f1dd435346a38eea1a8a344c72f0d111be639787208def1cbc37c469f8eaa1a7a347c7550d1d1aee3aa87428d731d5437b44ed8ef213b20ddc7790375187e3ae861e8d571d7c30f46a98eb6187a353c7590c3d16ee3a485ba89db1c9427646a38e4e13b2218c705086106ee35c81ba8d3f1aec0dd40b18d5602c204dc6a9013501fe353807e8d2b1a7c03f46918d4601fa00fc695003d1a3e347801e8d131a4400f40038d12000a345c68b00051d5e52a8a5e805b189c3ab4021804200b2512c627144928fe1d98a3e936f)) (q (ReplayFast.packedGroup 6 0x2ccc1f1864b095629142b685e50d9617242aa873b0e721b3437b826508520fba522c73f0e8a1ccc37b86f90aae0fc43098a948d9716ac43580eb10da21cc3178b35167a15fc3188b3307c600e432584ab043a178c2f38a45040e2cb40dc86cb04c2171430286550a662cc2075c327066e03aa596c6f50e3a280c1f88a7b1659291635e86c30d6a01fc28b8471148a280a597c4ab165e2c2259fc3bd0786251a597c5450afe0efc3138ad3162b2cac2ab47878f3e1e5c17687869337229c3ef82ed10e904662d58ad50c6624c4318862f086e0aac32584d313362b740e281ed02321f9c3ed87e30fd215fc2a283e30ade1cfc39987e5099e1f84589c3bf0c4e155a08cc4ab137e2ccc59a8b3d02322c265898b2e82330f8c1df86270afe151408c4add95ba08e24cdc5ab15aa18cc498862f086e0a5c325821b044e004400489a5059e2c244cd8b13899e2cc2584c64b133629e626787e493370d4c07941198ade1cfc3a2894b0df2266c08c8a52886f18bc2d5864b15aa18b42698437099e2c4c22a845d14f218cc58a8931961224c43ea4b1583da1c3c2b2803107b52c4e3068b130c1529e62d5864b086e131426784ab15aa134c3198b15137e2ccc5978b3514f22cf645782ed10f929e61df862707c615fc2a288d71556171453c4b158fb61f843f387e30fd22c5431383bf07c615fc2a285e311ae17143034b158fb61f843f387e30fd20efc1f1857f0a8a2aaa21bc5ab0c5a134c319843695ab16ac31684d30552192c3178633167210de56a86070c1610dc234808516292b56589860d167a02141418ad4967b17dc20c8469162b028c58a4b138b7a17e42fb8b13010a2b564fe8ad5046d2cee303860b086e029c2344b3985522ce411b823b004a01a4042893f08ce17dc2de860c96730aa4589853908ce0ea4140821b001201a44f04b378c1a2c443054b3591620bb443f46ab893e1be43554b3391560bb443c4b3190f60bb44564b2f90ee0bb44544b2d82361282595c6f90e712c6e313898e961b124c248843907b926fe45182ed10e106160598494816f02dc0c244d38c662c3426985af137e2c6a594c1b9040d0d861b085e70cd92c9e02e8b0f83de08f2582c1db03d61cb2572c5af137d0c861a0832081d71fd44f582cb059a076c07544d38b5e134c32584d90c662c34176887a934707b44d144d38b5e192c26c88ad0b5e18b432584d90c5e18cc15484d303b62c1411d8a4b07f2182c30685bd0bee02341428ae4960b2c4c10d8465011a0a04572c3a9074a0d240d844d3855216bc32584d909a618bc3198ae5160a08f402e8b0e964b10ec1ef4b2390ce0b9c4414b2193aa0b9c4334b1f8922123c06e83b4963b22d417688829637217c58cc2e710f52c5e1b583a4962b08ec4f0821a926324c43e84b0d947a1f92584cb09161a21aa584c2f916112c4e306860b05062c462de85f6961f0b2c167834901e6004410d808d050206c41d44b0d909e0b9c3ea4b0b86820b2a584c93110952c1e032823c960b16bc581c06304792c061a0834b11360d744594185830a044257fc06b02712bf609a802302712bee57d881505f21f2a57dc2f705fa1f5257ccaed102a0b8c4084aed85ee0b944354ae7804e0f7a551c237014208e23ffc0d3018e1f823d9c7ff0f65085e10b863d0431284e0be8a12931324042ec85cd0f551e6e0478091072519f619983128a8f13344c441e183c2225222fc5471545078657a8885022e226c18087d303560ba4434867d02a60afc2a7888f0f3629a4419845f09b607842c4888a88bf06ac447879b15f20ea422f8a6283c3074c19c811711360c043e981e1098e136c2688893111622441df80d315ce1c5c38986d5129a2bb4163445f80be04ec09c82db016608d401780f50a12150c231845f07ba123a57cc88f0f360a9c14a8a63012604245798af7845a0b82377c34d053627ea33ec11711360bfc40940538cfa1bbc0294af5822e0bec44d4af3821204e2578c13b02fe04da577c3570cb12bb630d855695d7176c1ab4ae98b221582573c0d3077e2672572c2a9046d2b8e081813095c3173432b4adf833e0eaa4b4c9690ae12b76167802300d12b660c783a895ab0094034472b810a01a21e4c72b07912b4e07e83e314a5235e2a888d707dd2b4639f8a3f929611ea1e0c3c1077628fa567c6bb0e252b261f1849e958b008c0178238815f02bc0804ac38772154208bc117112908861108560957f11ac24d4aab87de15b439e86f0948318642b649a981ce124c013813692cf140c248493b8e7a15b244bc59d0ac210cc443c60d0c0a09ec2fb47bb839e259a110c03307b5068e2bf85450e361c7c39986b90d76155c1f882210add065e0d18aab14c6065c4d483a48347068c15383aa8ab711ac23f849b084f252c38d41178ab6045c44884cf0c95045e49d86311126109c2e2888709b2222c3dd857f022d221e325855b884e17142bd86311126156c4488887158a225c31788991482045e2a2846b03c212b408b83bf09ee2aee2a88aa18e6e11ea443c887127718bc44c4887884e194c2ad88910c62224c2bd85c50b52222c08b87bb8ba6225a08bc4ad07c611ac0f08545077e26dc2a887310e721c6437b849f09360fbc1f8851508aa045c29d84dd0fa5156e21384cf0a12123c4b7855b087600c42d483dc884f109c4a28890884f) (q (ReplayFast.packedGroup 6 0xc1c5aa87de836f113422985ab12fa1104453416990762d6c47e833b08361074394816905a2229c5ad88fd0b8a024404783cb10b21104480857d0c42114443a8639120a0e3c33d81b705c2236c31f85ad14aa110c0e282310b721adc39984ab138d110e11c82cf00ca231a0dbc6210afa229c2a287a708860244047865f0cf60e3c170863f01ee23c425983e30c921d8c3b287190e7a2904399849f09a617942dc855108e211cc0db8b3288a30bbc45344418c6621d417687df153223d2168c88f16b623f42a285c508361074226841308a625f4154857b0b5a16ac480862105a20c9c1a7834b0ca61ecc42c82b303a6154c39d86d5058e0c0405d80d30fbe23b424884d111e90b4646d85450cb213dc22082d110b1110618087df072327ec47a42d18c42269416582cd038a07ac05d85530e0a1ce44ca896b0e2a1f7c47684bd088105a62e2808f0f76114442c832305a228440b482cc85a3114442c8323063e0b440ed86cb07222402228c1d30c52151420d841d089a11442098453130e154c39c87150796229c4be85ad0b56236c48088f516a61ecc32c84f70a1223b406984b70881261e2be857f1202236c4de80ea8f770cf41a088a710b20f2e1e5863305f62402365c8a705f6216419182d103d61c1405a82cc85a3023c5ae82d08723024404785af0c66197c1c8433b8836024420e823f0bb62284394824f049a09f40df833a87970b8c43a433b8b8a1b2c40f833b079623f43dd8b5f120218cc43a82e5130d2d7e17f898696b30244043844d08a60abc30549878596216219dc81f0b8a17fc5af88fd06761eee193833d0682229c42c87bb130e2d625afc5950c7a2404179887496b716641e546cb8d9617fc2d5890116b62c2c42c4b5b91ea0bec18088a70fbe0cf44fd46cb889a114c4be88a716b6240431988750d960b8c42c4b5b889a114c4be8b5b114d2d760b4865896b70bec365885896b30a2c0e5826096af16841548a5480cf04b4011806696ab035c07287048677207c5aa887505d60b94453833b10b12d5620d841d08262c5c45382cb15692d4e0d2850d0a7d2d4653082e511012bb6576884f05d6212a5a7c0cd0fd52d3618282ff109d2d2e28b866e887b195c21e86589693033423f4b478b9617b43044b3d967a19625a2c5cd0cb91d4603f875096870eac1d382ad13c52a7e2b3856308722a7a5a0c5cb0ac52cfe2df831e967b143443d4b358b9a230a54cc4dd13e1225e02f813089d32a6427445d58baa225a3ddc6290f750f2e22784530af10eb61d683ca89d311242744b33875a2cfa07cc03701f129ee2248a7a9537194454d4053875a014a597c0090f492b4e2568ad291730aec45c41e7853a079a58dc57f16352c9e2d38b26965b12bc5024b23947226fa574c5d315d113f62ed84fc8fb320ec3ec47ab92021eaa1f5c04307d50fa602183e89137045c44d4b2184fe0a142e14aa3920a002c55149d589b62aba2d7c62d13aa20b42d78b1d822a03aa4eac9d505e216ba567c4ef0a5128860598138931f0efc32b86590b8a13dc550898e89031514313846b07c612b41df856f159e120250ac4ad07c611ac31385450afe0efc2ab87310e721c6437b8715093e0fc424080f7008a02ec09b45af8c5a1fb451085ae9353016450a823d04ee086a2d7c62d0fda27544f8882d05ca0bac43388b5163a268431689f1105a18bc49685870c62246c2d78911095a2754172886705d611ac0e28b211252189c2a283bf13512c8631688b503c607d4396834b13292c7631689f711d12b7607281eb059d26a64d487310aad28fe162855693530f8c38c873d093e0b64269496d947e1bca2d7c62d0b5e25b456e882d16421fb426b80070c6218cc073805913522c26578811295bb18b44b68add10cd25b64b685af01de0b3a4b6c62d0b5e00cc017896d09252b0e071851092f3171c28d496d899e248a2d7c62d0b5e248a2e8c5d10cad16be316896d1586219c31689d50b5e078c16780e90fda25e4178882c8b5f133c3168b09105a142432a864b091e10ec2d783dc961318b458487ed162b03a44b74b0985e2275256ac3410cb12b0e31684cf15ba27c441641d78c520f0c0eb855692db133c31686330e5a25b456a8ac315ca2c3406c8b230fd92b5631684cf0f8e20b456a8add85ca2752561c62d099e1f1c561496d92f218b4416872d099e2754172864b10ce03744b682ce95ab219c561c509163d25e626789789547241400a80130e592a562a2857f0aa50db61b68323037e0932520c7190e7a290424f495b877e12020f3c1e712b529162e28ac294730c2417e8864937f20ac180880e9337173c32b48bb9356083c14a88bb004a08da1f3c04307cd22ee042806913551e86551806904711e1e1a785130cb9065e1a781968acb159417383011101159643282f51095122e2d2897903da1c3c3c385650ac6122c3d0478780621592365c3411349134e2bf88ba886f0f7424a42898afe151451c411985b215ba075cad50b5618b4269864b095610dc14482ab053e18cc498862f0c62266c3c389af02ee04640fe8add038a07b407587db0fc61fa43e887e707c60b642bf85450d961f9426787e10c4e2c5452946cb877e10a653c87e081d716ac318862f0c9626fc5998b1d166a2cf4597883101d60efc58440eb8b5621ac075862f166a2cf42a2857f0c62) (ReplayFast.packedGroup 6 0xfc435c876a8367281c3c0812316ae100c31e81b2880703a409b82cf15ba00fc0ed83b5092506ce0918781140e06cc31f83eb15ba16b41eacb570806116c4bf88f507aa01041da41b382461e045038b570c7e248448f890911c2244c593867b1432160c311846b07c60b3c165864901c203943b180170e32082c24f80f7068206cc09c4a238c4e288a5acc1ed0b420b3c07287a496af035c0828136940f18cc5034a278b060f8c5134b3f80ca0f442d3840291b70d1432c8657167e236a5aac5ad16a7175c11d4b4b807a04da1e5c7c3124e169c20188f507952d0e1ed85609543039c3ae41b383660b82513ca270c91035608280d5026d289e04887628d3f1a7c30f4617838a2852048c7190122185a4c8c46508090ca6311862510b50a7619683288247048c491428f83b208d4147829d0125048e3198122836706040d9838e82471e045038991020a048c59382ce9323281c456863d0f02289c0328aa101ae0394593801704162642550c63d0f0222b45038a270992244c26a890908d6248455083ed0cf61ed4479891f09560b3c0e281e503da2c9c420891d015a15f432487630eca1ddc39985b90bd210b42e383c7059a0d0444a864d06ba2d2c1d64b2783b607ac00b4a27924219ec48f84ab11c2160c31f891309c20f8c07482cd059e07140ed81eb03da005c48e80b90c4219243b187650e7a1ccc26985e903fa0ee4170808f068228745134a07915a281c4904ae98bae08d235ec6810d7a081a30bc7770c2d2ad60ed81eb0ec12a8603286230c42242c2d381ed11ea0b3c06b80e50ec11c161a082cd134a035c072874a8c2f1c6439e849b0c2e186433787050add1d9e2c183e30ecd2a4e324857b0afa0bec43088f50bae2c9c3aa488f8f36223c1704781915a18cc3c04a8b8a8a0efc55085568f03209418289208ecf1e043be86f90ece126c309864894d3189c49348f1807a23c2531c5d91031296e2e9859f0ac50ca6194884c94ab14140b84a3781ae03943ac4a13860a2092503c2fb10bd06460c881950d2127ee0068005002d1ec601b803b14a61ec215bc2b7020110e6574843913c527ce17d8305101d278e57485d307b600cc51449db81060604098802500d5271e06b80e50eb9037e06a80df0e9527160ed81eb0eb926f616781eb161914460768510806b0fc450180349367074c42049af869a177a4a0c00b002a25024c3c1a70332024a4aec1ef03ba1d724abc1e912ad2506009875e920b04d409d810b00be024a480c00b0026005439748fd81be03543ae48f98bae24f20f3c1e7053a27cc3ae40a98c0a02a430348f58416276a0d9c085036523c6030809291db1b7c4ff432991da0cd419487f691db221419887f891b7141428987aa914f173c2b3450f8a1e2162447c20f012521d60058013002a1d2a42cc0130016005400b458f8b1e162c471483b801607da1ebc3d907ae207e21287df802600541da47bb80260054005874881e302cc07847b387a6125a3d3c0150e411dc62e687708f3700fc02082e08e9f242428688008e0b07f41ac82e08d97142407d406780ce296a35bc0671685196e0338a12832f019c0cb45d780ce26ba2afc067152512f60338a688017019c005401380ce004a229c067146d0056033801488a3019c531427980ce09e21c2c06707090e060338380889f019c4f142a580ce0a92226c067140d110e033895c8883019c4a0441d80ce26ca20dc0670bad024e03380928827123c018849081f7123c24889d101f5028e05180a904750fd601883fe87970f541da408f86a6023a117c3e3093505a627b865a811f0384166408781ca0b4a033c169010e229c47a80670fbe1374047406782d2114c22680670c0a16ac40f82f10c6621d20d1c3e30346126a048c0f70941021e1ca816908361074209822f0b562ad40338091010e11342298609055e0d4432b416982d208be033844d08a618120b4c90100ce024420e844d08a605a4304830505f60c1c40f88590fbe0a7c119822f059e0b2c06b80e506821c1412781c287230d04166436d892a12442af803307ea0f720b4c067089a114c4538169103e0aa43044169914e05a4480433b86960b2c55882cc85a30cf432b416985fe21644a1806780ce05a416888a7060a2402168c2d10bfe019c480816906120bfc3ef885906960e42168c067120205a42e982d111f2171419d88fd0a8a162c18482ff0fbe21641a582cd017603a447688f5011e136c26388db136e23c219dc2f30c7a21d2168c1690bb608745ac408f83561d3a033c41b083a1ca40b485db00ce17fc3198875011e0b9442c408f90ea023c17588a6811f21d420d808f06960eac1d282f10fbe26540cf814f083a18b4165836d0f35019e2a7821d0b8a113c0488087089a114c30582af0c6621d431788fd0b02080c325863111e20b9442c8a1106961e241658489005e019c4768b25151606de2a283e3138a2c6a0b4c5db103e06dc480816903fa20ec2e2844d08a60b4445382a916ae182c47c857b0b3216b411588fd11b615144d0885903a616e4398873d0ade0f8c17488f10c7e21d2168c169036e240420d841d0e520b4417d885885a30b441ca81fd0af616642d6822b11fa236c228887504160b3c05d833b0e0a037431f88ed090223c2168c2d114a90cee07283070fbd0b4611382cf05a20bbc43a42d18416)))) (q (q (ReplayFast.packedGroup 6 0x1ba41ce818f026201140358225010a020c0fe838f05c1013e1f184ad08d60b5438c87770122127c33683610a2e146408085e50d5a1ac435786b50d4a064403784570776013c50186f5013528be2e980e501ae2d7c2b38a9f0e060f6a500c985108e20ac4988b3108ea1e0446d8545077e073445fc5570e621ce439e86f7117e285431f8918917f12ac263891907c622fc144498586a227645b7495f8a9e26144af498d8b5a26324b4c8e709b601942d68461080a18fc1f549318b06161c41548db904e0c14493466b898e29fa231c4b70c91096e23584ad045d03d607a863d0fd103d631987eb05f61f3c5ae87cb01ea2b043f340f58c7e2cc431987eb05f61f3c0708b5d0f96270c3e680f50fb611842d6857d0c462a1c32487630eee096c2e286050cae178c1a0866d0c9a1f4a12dc7eb0c4615f432487650e66252c3b187770a8a0bec3e78b5d0f96270c3e687dd0fae1e1407085530aa207140ea81c7078a2dfc16582cf0c9a2a9c1a980bb0cda1a0c3e48a9b0bca1bfa0f4ca2f012503d62be8623096e0efc32487630eca1b7c4a587330bd22c6c0e2825b04aa2dfc16789ff01762802070cb31072a0d7c07080f51262212c17d8af91532220207ac35d01c22abc1ac84750f362b1c319832903ca18fc44480f505c218f407b810903d20bec495846311ce01945aa446388d612b41f18a530e36252c46d880901a611fc51184f71396249a0f4c3590c66079431f80f50c7a0fac1708109020a03dc444847506521e6c598886510c612bc0f4885509b6019454987650e66118c0e28461080a0ffc2d383b90bd22182231c1e500ca0b84084879b15d107a6513858307c619ac3248a410ec503d61ac835d155e18cc0f2863f11121e6c59881fd0416084c10783eb07ea118c17d80f50f36083c221820b156e1d7402c82df026103d6598879b03ca082c107863f04260fac1fa88e7125607f44448475017612044938969045600bc07a81e9016a0c9413e84190b7e2d0a4b4c4811572249a240c57f0901118e23a832910ca218c42a84af12d10fd622181e509b60194579813b0272024c059846307ea281a4b4ca270b060f8c33589690c912b1e1ca87cf05f62bec510c0eb0fd5059e3cb8211041a110c510875a81eb00bc07a8a07037e059a55bc79b020a04c402f80b9028e024a557caf51099281e3ae82fb0ea9222642e82fb123107960f289f31055079617b830510c903861af835901c2281c3e8834116c503860f2825306ba0d645988889171218cc557899501c2226c5638ab681c326543cd8391005e03845c683051716076c210841f06420c7c0a7808d04992e2e5c58726971b271c5c5c1bf063d2abe1ac879b06ba0b2458083050682204c563810505c208a41078aae97131f4c1c88341064200bc18f80b5037e1d7a444c35d17122e2c16583590f360d7458083050682204c1678add01ae222410589b1021204845744b8b9616045a5c4cb0b0fa52da64e2882a955f110c0984a198fde07ac3a1470b83da28620f8c46b095e11fa011c02300622aba0f2c35d0e1607c40f2834106a220ca0f8c35f140e20c4585839113b207c45b441e58c660792385c7cd0e16270c5ae87ca83cb0b2c4ca8b89060a077e0ef81e503b607ac39241df901a07c40ef87269713211c0ef8b6e9663197c1ca8b3091db08fc4764b8383c6158a5bfcb0b0fa60c1c44d4b5d86060c143f54b3196ba2dfc3198b3096ff2d74183892096fb2c744084a3b8c1e28ea5aec1230fc91c2e1af86330fa11a7634e870a887310e44e549dd85f62482194c32913b92cbe57885d68247048c4914aa383ea0b4a043c9a5132a2c14043872c9353173455144cb801226a2091cb5d0996048c26f89208247048c353c87b05de22b226fc4d713e1132e5ae84cb13e22dfa265c12310f62d742558b7f0996137c4898b8310be2df444a8b2f123a2384484846b0c9a0ae431381190c5e247a08cc3e30afe151435386ab0e7e0462597c5a503da18bc59789a9002e2e1e06b82ce970b265400b4b83915a048c171887a970329341ed49a98b4a26a25bfc8ad024621ec177892096fb0d045bdc9a5132a2b7400b45b58b1216d25bcc2fb110126f607489bc96ef00343ba49bd859e07b44de49a38b32268a5bac23b0472175c1648af0946315f45184b73934a26543b08ab5010d04b609682ce96e326945b7c9c7059927ae1a980e113d627141694b6d889611243384145868a05123bac0d7020e04dc032877496d70d044d2839115ba2da606b875a96cb1fd45b2835313d62d9e0ed81eb0eb52d963fa8353059515662e688588aab1554308855892db17a44584323863e2d94191483792da0fba061c62b018620da5b2c187029d2d8e1c8831f0596035c07281bf0eb52d862e68768914317344504b5f83c607d43ae450f8a06143a0abc15708f52d76456882502460bac43d4b5b96b621ac17988b296b70bac182888094ab2974495858711cd05160a28a5494d307142ab4a1983ea078c3934a0786be0d7443448f5877e17a23c0ca69121d1dae440862310ed100e58680330925048e4918633024506ce47a8b570805048e4568a070f02048c0d988f50c7a1daa47ac06500b203a416781ed16191dae3c081b3140e18fc03280450ed601945ac476b9242247c48488e11226247433d8a190c4215f41f183bf0c92) (q (ReplayFast.packedGroup 6 0xb5c17789270f021abc5b8842b064e0d041a8889b108e0ae41e583f5056e10bc337851509521dd40858add0eba27142eb82cf023e04842a0823508ce0824049442f877e15143c1877b0dc61ccc4ff8b1b04aa155a1fac46b095a04621e5c4ab098e0adc235811885af11d43ca887310da220443e876b16d62d942c184b708c6151443487630eca1934553877712961ccc33688f5163617940e289c3059e20c405d81c703aa172454d8946858321c417788e6856f2464177887884b30ad412c821e856b087c00d87d1051b0bbc510421f80360e54048828b043e03d65ad80f505de2042145caf915da203a10fcb3103e707cc51e887105d6206a0f9c28b043e18c40f9421f966211ac256821f0c1e193408b89cd16160d042bd898f0cae1574146421f895a2cc426e897b051a0efc50a81c5059e02ec240802d043e0b5c408428d90fa0bac413428b90fe0bac41441f390f20bac41140f596b620aa048c78f0fa1006e31e801b051a0bec0f980f5166218fc1f5809105162152048c28d0036190c31f8889095e11ac17d886310ae21443c8862303e60b54070847507da160c1f18a2708c61d8c3b287190eee02444a5873314a60d8433685e5056a21841df8b1b08f610bc160428d8c7a07cc07a8b31051a2a644b440d580ca136c3e18395124e0f2c2d38011020a03544ab840507ea04e429b89ef15dd0a360f9801b1662197c23a83ed0c66219449583290d5e18fc44484ad07c60adc256847500360a3215bc0910e1a1cc433482b6851b0ca443283ed03e60a3415bc927056b16842e9868d13a22e02146c1f3043a0a3438687310cd10a362a283e308d60b5439e8777071a0adc2698361056a1ac436082068123185439e828d01211abe49583ed0af615fc49386a58ba61a3452683db08321174443468d8b42174c2b046698a8a0efc51f8a22809f12b41df804e8583146428b846b0d6a29ec3568a03015e1a3437942b788d60b5438c8091071a294c28c82b684b32a64598404f942a0b1402741f3803618cc0f2404f858200b200dc0f5003607cc027863d166218fc47283eb0515013e00d804f060a0962274c4db088604d409d810911e107ce23a83ed009e0c140f98b5904b318f441441f3809e18fc31e84b70c461ef447d88cd124a245c1df8589011e118c403876500df252c399862308d6267423d80bb01a2030427d84f9059e117c534404f8c6618f4495401b81ea03845988475072a15ac319804f00de0c1400d81f30c7e07b456e83eb059e257c26d80650b4e0f520f9c56b0cbe206c030c63f07d6136c2e984610b3e221c0f984050c1a181403085ef055d006e23a8b3100de15ac00d863f07d609643268add0516222c1a08995134a1c8212cc56b16620fac04789c304b20a2e26d80651319096631188b70f46238c46f87fd107215f423584af0c921d8c3b787650eee1bac4a5866d06c219bc2f2816914f6065627d83c508f505a619b819504b1006e23a8b3100de0c14311881b11b6136c047857d0fde18fc41184af0036192432687651026252c399834116160e440e280bb0b7205a451d401b8afa20743c5881b0c4611ac25786490ec61d943bb894b0cda19bc2f285150a2e118429d84f703e211ec05d801b01820f141c883ad102501be2b5896911ce01bc04788e709b60a2c167839116be041409a819b01720544279846103210a2e47380d716be296a037c985108e20ac145808f10120cdc26d856b0f02236c2a28581039a11840c8842b0c7e0fac037442b8c9a226c1cec3410657196432b8501131106463e1853b0a82142c28084430f5626242f78609020309d42e1406f88c2136c32f85150cde1e0c3bd86eb0d921ccc1ce818f13ca155c28083b90a520ffc084818d008a0b840fe8224809f03d4070804f00de18fc56086230b06118c3b1873d0e3212dc16a87b10322289c1f181010c2a0a36334856c8203146428b83e308d6188c2c184630ec61c6425b849f0eee2db43b686f70eca1ccc4a5876f0dd619b41b085e507c611ac25b862315ba040416780bb051a13a2080c4b70b0607140ed88f511921cbc05686a502010a3623580bb01ae288c215872f0f7227644d2819510860c9c12cc28d07390646311858308c61d8c38c84b70f621ddc5b687650e661dbc3758705122a230404789c30656224c2a283bf0bd22c6c401883f0c9a2a9c0ea81c704b20d843418191073901be027821d07da18cc15f80f505aa11d4186808f0db21b6c5b888090d820d0444d864d0c7e24645ac8927077e15fc2a284750f0223fc468846b095a0f8c03782cf038a155c545873109f613e439e8aa50d6901be25680bb138e288c24081b50e1a081c3bb8360809f18cc07a80e11262013c182806f013718fc411406f8c46118c3b18765011e1fbc03788270eda1bdc4a587770e32207440b878b096e0b542358a2707c6127c28b85190ba6026c1c882cf10261c2c32680ad0cda0d8408085e50d4b1ab435886b50d4a0eec501409b8176035c4ce870b10a501be399894b103a205c3c584b70c4615141df85e9163607144e08b0b059e203440980bb03aa071c2e485c70c9a2a6c5538946809f18cc07a80e1140218fc1f68475123228bc0478809130a211c19b882b051623fc3e088d112620fb432f8391059e226c0e28b5f03ea02b4082806f0c9a013a037c3950d8e) (ReplayFast.packedGroup 6 0xd0444d8b01064e11d43c084610b5a10ac4e1884711fe1f0446887c3022a197c1648103011a017407980ad016618fc48c83eb08d62cdc0838401045a0b840c681810d1613dc28585010ca629bc00986050e1a1c5c2d985e30eee0e3434b86730576058c28b812a820f27441ef405d806211842d6805d0046100426183ea8097006c183806f060620ac17c886505da22045988ac10656249c1a988090c7a03241df84b90cbe11d449586af0c7e24641f18a230e1a1c4c38c86b914a6046c1f8401f80e20754025801f119d040e2d685d701ae083c11b40d78b5a175c5818092812303ac407406f8036018618182ed0c662df2027cac50f41006e598801b0cf601bc3f587c3009e03d4440893516e201842cc80910582136c032860f16e90246037804f01ea006c33d80610b322cc444089351582249c3f58b710682226c15c865f072a0e2c1a88b5b0f860e5c1f680d70122055c0ed825116d1024607a8599110224d41ca8b5b0f86131c1f382cf16d2059c2f985eb088615cc081813100be024c05c81491312024400941038252040c5a940d7910224d407a8b710682226c15c82c901ae0ad2030cb31003619ec037804f01ea220449a8ac10f861fac32f84750a6e018400d867b00de24ac0278881126a03d43f58b710682226c15c89eb166210ac1ca8b5b08ea0fb41f48ac1124e1e041fa83cb056e29d41678b6916ee041c28e812d82a202e2030c01b0cf601bc495804f110224d407a87eb16e20d0444d82b906a2197c4f58b3108561f0c23a89c705922ae4493878108c6239c1f483f507960adc53a85d700c208240e1823504920484254851d13121eac048c50b0ca9018622185d70126119c5448542809f18f403783951662006c1cd83990cf60e5c03081e50fd6197c23a809101aa239c02789270b421a9206ac4db00ca263409b810d07d5013e00d867b00de24ac2a2839516620e6c1cc839700c2219423a832903ca197c35783bf009e0b1416185570e62253438c80d50c7e222206ac46b04b6198c30f409180de0e54598801b07360e6433d839700c207943f584750122153c3468ab9006627441ed863f07d60352048c0bb00de0e54598801b07360e6433d839700c207943f5892712d2013e00d867b00de24ac2a2839516620e6c1cc839700c221940f287eb0cbe11d435780910c7e22241f1804f095a288c330893b0e1902462a2801b0cf601bc3f58b310956131c44483e314461c3438c873d04b619942b6406185aa1fac15f832b0682226c030821d061a1b6c36b86c10c7a18fc48c846b043a2614423808f101210ac16a88ff11a2197c23a892b12d20fb435784ad16b2249c3c08545077e024416781c51516155c27d84f90e6a19fc12285c701c317942dd40918a8a12b41f180bb138e288c24081b50e1a081c39e82730ad9018631e832b0682197c23a809101c20b3c5af8061020a0b3c0fa81e30ba6064410c812d010a01ac5ab4191820a0b3c04782e113b602e44e584f102a104b610c808504ee0a0c03586090a7204c2070c5d3065603941648a9f13950246495882b06560d0444d8985108e023c404842b11fe1f0446887c30cbe11d44938781012215142c081cd11ce136c23081910a2a038431f84e912320234235852909ce140432a85c511961cc439d8777071a1b3433982bb057a09942f2812b80e201cc4a340e186560b2431f82cb138e039426d8461032214544158985108e249c0e6892b0b0210ac32f83eb01c2070c09689e50e0604ac0e0c3df07fd04b628585010ca61eac29482490b82020c157860881c3118426d87c303fa08540e0844313ca142c280865307be1eac1ff85c3008a178c11287af0ce502464c28847124e07342c0854508ea1e041df88be80df2cc41ca863300de024454c828a81232cc454c8b310c5e07ca037c0eb0121006e070801b043e0964146866901ea0e544998b3108ea01bc177812d05ae183c4bf42d783da164c56e87a4825b01bc17780f5072a2d6c4998b3116e204b416084db0b360194307823904762da4164829705ad183e03284db0422083422189c7027504b603782ef01ea2dc41a0889b0572197c1ca838b06a2249c5ad893316621664096815703b62da4164825185ae08442f98297050e181c2e6825085af110c09d813500be040c049415781ea2dc41a0889b0c7603d45b882b7059e035e25680d6825b2cc403782ef124e0efc1f680f516e20d0444d82b90c9a0d4442389eb101211d43c0839516b624cc25584c707ce0adc235812d16d20b240b385e30cda1e0c3bd86e3129619f40ab8a2282cf166449f8579042208a42218ae3012504b62cc812d047208344e382ce81af0c9c05d89c7144608340e188ed0e1901be07a89a301ea16641ca8933166211d443e806f0582136c032846113aa059c0f58b67164a035c597860c82cf019426d8599047a08e42eb8af101ca059a037c0f508ea1dac440886d10e61e5425b8589077e19243b28b6500de0ad631d82b681eb0e5407a428d8c5e087a12cc7d1051a024210fc01b01c2087c15a82590c1e0b5c334c93516f2212a307c87f05de24aa16bcac1072a24cc598865f08ea0b5c29bc2c108c7019426d85ad08c226344ea83eb085e07ac59283df0832221a217c5ad00ca136c11c823d04ee175c221810b02710b5e1ca89331662197c23a83ed07d2))) (q (ReplayFast.packedGroup 6 0x16a431985370c2e123c4c182e507e9185e07389d107b914de5868493000e14da2eac28912a62a5226fc4df153224222e0c77f0ce512961a6899e87a717043f441e38012078c54f43cd87a60f343ef44818c4a18844304425902a129445943b5884a00540058013076a123a1cbc3970faa18cc2ea4397872e16ac30b4397902a12041cb4617939a22b2307c0a1010a119459b454791a60522240c4810c66151c3ea45e18c5226d416345d5963a2ab440a4537804e14da240c481115203a4316896f02451206240862d0245120656689f9115e228c24088ad09ba18c431788ab059e185c4584481915a02ec457863310d618c4455862f11622a6451e88151146080c24045c1853a0bbc31e87d08b770bec14e401b80361f822dac34b15021f3a2c9c31b04fe092a2b9c84f06021f522a3c2f110d5096610582588a6f2c2409b450f807e2d2a278c8af106a073440a44e982fe0442265c463102a129618487d488c70c1c18287ca88bf25b4457444383da168411e44018b3e26421d9c3e30b0615ba1d7c44b0ea2146a1cec3af0762127a1afc1dd046d0c0e0e98a9484370a0410d40ad815a04541af8303060e20b4075892e8723119438043618a0210921afc63904410cde15882b310d10cd62e68728865706041c4432180c61002186c6570cb210f4491850113510bb64e885dd0ac10b161a885de858711b423f42478292109c12d42258bae16ac3064221860e0bb41238880829f0aec12189fe815b0c1c14e408f8442158a021c4a50271008e14e801b0fc2008c400814f104202d41a98b728047006c3f0808f1662053c4108023064e0cd419b82250586216a011c90b10421eb4475829d0cf60bbc17d887710b6270c31f883d120e2dcc1a088910c9a18f448683eb0086008c3b1876f11ba1ddc37582c50cde0d840b486bf01590b163bb873d053a19ec1b083b305120aec1034043853a19ec17782fb10ee216c31f890702ae237426d85ad00ca2d5c4c68ab500860c320abc6210b1212cc324414f860a0a720a5c00d000a1d7a047c29d00360d641af88770fc20d74448808f016b0bec42d408f8f36023c1a083910642055c4ca89a501ca052c05a8109029d0a7614e806109960184490829d00c2110c1ce8509099a0b14230832b0a8e14ec0c18463053a01843e1839d0592040c22f44858826123c1e6881e873b0e74030829d06060be44158ac110c9118e17c8864873b01841ce886505f20a721cec0611242118c030829d022a0e74221848509970bb444044858a121214167849503d61c0c1ee44858a12275c19580ef01ba0b243ae820b03861e844a285bf0bfe093c395823488870184221446380c20a7422fc30310550e76030839c8887012c487442f86820e44244865880c3018414e44298cae19642e6819287eb209426786ca87bf1a54383845887b30bc443d4247872a0bb4123434988262c7a16bc0d915410a7616b829d069224d4440434985ae1fac1a4865f072a048c28484d112c21f0c1fa83d907be01943ae8429085716b42eb89e08853066c57943d987ea0b5c3f583490cbe0e54091850909a2258421483d90eba077455c442986920b5c3f5865f072a048c26886ca842b085417043df81ce1eca1ecc3d907bd0fd616b829d03c90f7e073849687b700cc1da434985ae006c487430d89b601944c689cf085e0faa16bc2d706920c3432f839502460f5628489ca861b0a7416b830d06910f2e2ec8b3487671b7c39e877706220a241b08b28861b0e5432f830d024614241d98ae501f50ece1ca83978c660a2a1a4c2d7072e012c1ca865f0c6621dc09182e506910e5e14e838b8096216a186c4dd02450b5e14e830d0f960b5c4f8430d85ee1f3a16bc04b08510a76025865f072a0c3414e890f01d20b5a14ec30d0cbe0e5414e8b1502450cb6032805916190a76025830d053a197c1ca8123065a0d2654c8820865b0bac43b430d853a012c3f087eb061a1f2c53c89f0861b0bac3e8429d80960a74319890f01d2197c1ca82d782461344162c50912ce262432a429d8c661faa0fac0e503ea0b3a06ac5830afa238a011c0d509b616b4011829c807700ec01c856e84fb1b143a940b586820c7c190827d05960b344d2879b005e02d4210427d938609f41704225865a0cdc1128813138620ca161cadd156626544d28724856b2dac42540c58afe0ad200fc0c5003d0a76032829c851f15fc14742c183de132a15bc4b30ecd08961ca8224856b189c4c7401f8786007a14ec1b307a90a3e3138a8a851b0ecc22f41b78afe06da141c6210b690966007828e84a318ac5a44247955a2df20f8c62303e108960a9829c843f0d2459e4209834e225a0f9c21d14a9064e284850e832308745a84167869626920abc08f06820c84166831f132a1e6c58580e5037e107c0a7808d0212091c2424149895a288a095c5dd0fb104a6009800b0f4d047628585e081e710642ea40ad8a321a42037c05501550176178887c80972cc41ca801b05f20c0c18382ed00de2194440804b11ce0cac1a98809032618f41958353101203245808461105616b4560842b022a197c23a805d059e07ac0568a4b0c7e24641f581070962100402282310c16183459b85e30ca60234142888f035e03dc345811d0a2a1acc3bb8672815b083c1138b3680bb2b04493892b0a8a0cac1a988090192) (q (ReplayFast.packedGroup 6 0x1430f4225800a0892215c0050855035e00280d6869300141a44103800a040a232c005130d114e002890488a300143174067800a019a227c0050d6d1136002865a832f00140cb4421800a175a20fc0050abd107600284bc882b001422943b5800a107a1c2c00508410e0e002845084f3001413c4381800a0e121bbc00507010c86002844e854b00141524123800a113208ec0050839024e002809281130ccc26f4081841a106a020c6390eb500f60028395007e1d7c32f8123082a107c210803d070500fe183875d053a18b4396403d89a2064c1da400f8b5a1194190400d8bea0ddc33c4005801a001400780170082003c002800d011217dc01f803d13721d7c04087268113003c0068005011204722fbc0890f8515ae2b585f683d315ac0f4463d8ad61aba307c56b0d2108e62b5860e80c308e4030445f8ad6117a31dc56b166d10e621c8060858315ac16041f38ad607ca31ac9e300c118be47c80608be715ac44345f194520182079c56b01e517ae2b58a5c8423084403045758aea0182106c20d00c10f961f280608b9717cc03045b18bd60182109c21300c115de2bb80608b3718d403045998c7601822cbc59900c116562cd80608b2315ac2d845798c7a0182287c59700c108662b58218883715e403043eb8be201821f4c56b07d50f562b583e8871f24f403043618b220182187c59500c10be63178060829715ac320408185e20202020c089001e00140068041023b04743ac829d0f8d0476044862d0f85010604487c30b56010401e89808117172c302408981020224174879281130224045834b0f3d022e17780808113047432b8659087a0be2040c08b01121e5c040830f0c72052c1c7879a8297052c3c9834b1422195c21e87b705f317341b0414b82961e5c02086330f860afc01e800f000a0bfc3c687b705521bbc11d8235053716840fd414b8f2e18cc3e1800f0602052a040c797011202040458a4f0c7218cc14d836b0f8e003c00680050eb2005c00783d50a12106c0a582f915aa1e4a20dc00f000a0034268850f01d2281a1eac00f000a00341c1c04b0ec10a6e3cd8796823b003c4fd4061870622c408e841b10c6018414d890d01a6201c48f83830d9622c214dc3d50d91018633f80611256247c26e89f110520184495841b10c60b94319887e80c3018433589170d92243420d8863124a074c3148383116219fc48f86d9137623940a486d70e2e0a6c15486d50d4a0b1a36cc91f00c2249433589170d92243420d886303a618a41c188b109ee14340f888070e2e0bfc19c86d510520b1c15486a48d93247c284867f09a20e0c45889bb01f519ae33f891f098e106c4318383116206ac36486db0a8211841f4866b0db11b6e48f867f070622c40d587bf0a4a11341d446c980c21b6c32f867f123e131c3218253070622c40d587bf0d92149422686e9010a119c2a18b370a16143437a8a890b611bd63b9802100ed1ba620d8863070622c43df86e88d93106c431891f0cfe0e0c45887bf0d921ba622886d88db718dc49643d587aa247a36cc2e910fd01861c1806111611b5e20d886305fe20a21b7c5cd0ca9047608e8844853719fc1c188b1064e247c0d5841b10c61efc1d583a700ce0a6c1b78845065e2262365c50d13cd1b260d486fa8707106c43182fb070517de14285f68cdb1734168411d923e0d342e8811d0cd91a9620d886305620acc352887e8cdb19b432c467f8fd2106c431830105fa19fa264c065021a13244d689868d8f121c246813a8ba30d342e846c1930e049c4d646b389aa2cfa264c4c914b10a861d583a7054210721fcc33d0cb1086e1d383ab055a10720f4c5ad05520e941d581e913c2086c11d41e98302027c1fc81e88d630d3c56f46a58d4a2262357c465010a16b43058b1107211a9619e8b1680c3106c43186a512561674319864b10fe0b9c17287e91052265c03046a58836218c3df82e905fe0c0443f88290fd20aa42d0869106be1d2434ac059161d0d7e105835e8d230aa42e985a10c0e04144d68987151a0ea42fb8451083208241c880d9011d1a36260849089c30acc18b441b89c222c41c184e11162106c177887e8d1719344b941b1810a02340d844e18696138233fc82901d624aa336c5010f75138648f8a110a16140457087ba888303bc169441b88361efc1a5891f09c2157c1b884408a6f0eac1d3837300cd13861d283a70532110220dc639125a22c420d804b1219106e319892b1162247c20d87e909a206cc1828828883718cc495830711610e0e49582df853a16ba030c0610f7e0aa420d866d0c7e0b7c27081ab1552172c1d4837108a217dc49f42df85521efc50782df00be04bc29b42df8f7e278411d89ab0e920b7c4c3838288370aa420d8959142e0ea404981ab025e27f459d466d80c21904263891e80c3190c2d7862d0c6601841cb891f139a2ce211cc0650b3608e2334c589072e22ca331c2b30c9a0e32330c3a105ba04d230fc3ab074a069c20e45c18b8219cc30c88bc89bf193418989ff027e05043d4446989be0fd4234885b0c3e185c0d589088c3f11a442d834b055a0a644c5819913f20e9c0c4861f0c472bf457f461f89ba242230bc34b075511a6410863305ca21da21ac43508d114de22883a887eb135c31886330c9616742d4853701d20fd4365887a87eb135c318864b0b3a) (ReplayFast.packedGroup 6 0x131400b44cf899e005a0d2c1a5002d133626680168a2716c4505450989c61952280c5cf0df9138e284801689bf140400b44d9809623aa25ec0150026002c373448d867a0aa425e4487815a1f72242c48511fe0cb4174857910e5121619682f888a3136400b432d88a20cb447f848510e60b94221881c890b0cb431988fe88a30cb447f87dd05fa03ac40e44439532005a21ac44b088e11142a2857f077e2aaa219c9cd002d0fe62a2857f054101462248447088a01442c383f30de21c6439e849b07b3186415043d785a2226a1e0c2a11596126a196c2fb114a0ba443983010fba0bfc40e832d0a8a23dc55c85a109be174c0ee83db0ac10cb619682fb11490cb619688f70afa0a843a0877d0892112c17f830105d220743ee8873055218e448185df002e22340d5864d07520d64339432d85fe20742d0830105d20bec3ee8873114a0aa41af869509be1b9a18fc2a9148d0b06259822e8543111c225856c850f0c0417d87d483d311941078a1f135906c62d68b0681b703dc56440c38212188a04fc3bf0059005e04f8921002e0b7c4564017813e248417c80db002e24742a280c310be027c490834b16f620942c08631122625d43c48657121202ec2e289b70541036e04f89210fca036c31983d913e2209206dc0c310be027c49087e501b606c4412809f124218cc1ec41b186960be431981e881b7036c04f89210c62138a0c9c18d074d036e14380c310be0d2c5708192813f030c42f81b1115a0d2c160809f0a2614142ac8656813f06c445680db0186217c1a5809f065a0c7c43d82cb083e0e3c19d897712a10e3e2fb819902450cb61a5899e863f027c1798824858306c445682878186284442f40178186217c1a5899515b6005c1438aa281b7030c42f81b1115a0d2c06d86588363027c50941378ba617c204fc09f115a2cc44918639013e1a9a08bc5970835036e32b843d0a06156204fc0c310be0d2c0b38117121204dc06d8153050e29cc3f282a90c2e0e940d881810126027c221891d058218e4228863d11c218fc489846b01890b0617a887a850f030c42f80e5170904de061878910bd045e4b58017164e1102061c0c31242045c1c788ad07f204dc28182e906020bfc43d87e5104a272c48e884103a6140c31287b5118a23cc15486390cb219544f4831f0582248c19385c5100a22542bc85b90e621cec36f86d5058e02ec06789670abe0ea41ac8383012a18aa09bc0c3026e248418087e48493064c242413787f20e3c08b80c3124204dc17f8824841316c42e14137908222b44908209026e21641eb83cd087610cc48e81d3078223842c483b90af215142f4863f0e62244c39e83e30c5d04de4568489041204dc307887a826f22b42d2848d090e16fc32b8435065a0a1c363813708ca0e8c082820f04920f6c11a4435890e123431f83e90d66198421a4287890e123419686c708ca0e841d1820f0bde0a1a2dfc5cf0b7a16fc329832d000a2bc4232806706e2083c14345a588321692307c2e9124110d650b8435142e0aa44ac861f0c11082645689210c1e08241e044898b2e1222317c2a91469187e2f7809289130aa42e685b10c0d082630f84890abe08241d4806702122bdc098420989120e0c16e82088c57053c044461f8926036407380170c3e0dc41c182dd08ca017c09c461f9362042408f80670751183e38185a58ab21952226c46502710fe61c784a51159045e08b88ad071f030c4ee4117818624841808116863f0acc44a82c1867a0dac18f8a1b000a2c5c13a844c822f030c49087e50582209448482a907f20ba443d85a5022e285c4ac83a90af2223c049855f021a04941078913135608d42d085ad038a247450a88e0822f0aa42fb834d0bbe225415986b1100a034c15f838300be0e3c31e88e10c1e168448e8545077e045a307c2a90706017c1c7823d0476278416d8209005e269c26f80168bef107c1d2837108c9177e19e84bc8b4b15ec2d288e10b0615e22d2c2a900ca15e44d5863d08ca168e1c183a88ac716b411d43f98c720f06174887a8583030c17f8920819b042417040c38bee2424061804b0c5a248a061c5f70b5e242406188ad019a183a08bc327069a26cc2f040cd923a18ac3188913019a0fe408b82b313f2238432c8327069a0d3c420880503a6034c4b18148819b0334150c9f911c1033648e84f7019a21041a682a1022e18c4489846b0c560efc256847b0e1a198c2a282f882eb0cc416340cd8c62244c23581d313f22384256828f05f1030e45686430186226c19e8976818724244e584f7115a18ac159817501861f940668977069a194c42082c1058e1b4c38a8a6f0c62244a160c1c5039620942d2856282eb0c9c19785df1081030e48481750c62244c17c82b309ee18ac3da88f30b46238406182c7058226bc42041758176034c402834f02ea14144cd8858818712b4235864d056618ac36786d30e320e3438a825b08f6030c28b83c085830be40e281cb0c6620942d282c10f49168e2d189970c1f18cc58c87e48bef18cc43d8b190fca135c4f882e51049175e074868c8b830f8c5298b2b16350c0e3148302882b19341b285e70b810a8615084bd0332105229bc2a714ad0016002853689930014264455f800a1b02150c0050541086e002821a83d300140f444df800a183a1e6c00507990f6e00283da897b))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc44141b389a206ca30fcac10c3e03a4335840389a2100a335c61f160a1354330c4e312c119061a580868c3f03a4167456188c2023a05ac1ed016914162828a8e83db07b448886410c3e22a40f689110c5a15821fcc5d30b7d07b61fc8abd07f222a414e8661060a0c1c41087e103da16840fa8b8717061d82330c5d307f1064e091839f0325183e26f860e8cb7067429280168c7b0aac31e46418c7221da317c5ad05521d5a30fc34b08791586177890e87f315841fc86391221184e2ec86118a1619521fcc5610c26243c30f83f9060e22a21fcc5610c3e0454308834b083e0fe4136461f8fc2008c454834b06591586309890f10ee0bcc2b08820878707541e185568ac321dc309890f05de0bd445485610fc1184e321850711520a74316891086770de41908067035a0eaa13fc383035a0012137c14102861212136c2cb074a0e9c0d2819d0676019c4a8409d84de09b404e818104fd18461a8899e8c1f142c3b445f18b7215e22efc4c30a750cfe19f899e854b0a9430445cb833a06b40494587860e008a25ac5d916c110f632b8659087a173425a456186962dca2aec461080914e623380168a6f06ac1d4452f88ce14e42d145118b52114432545078c6621dc23487e105e203ac410450185520f6226cc4df0a7d09fe13f809287b316b41ec44bd89be142c01e44b589be1da2061c08301850f962308486814f118428784c307ca121c0538543080a29945734487835a06742b0408b8b62022a1e8c3d10a02287400942d386960b4a17bc04b10b60bdc410405180a214da044c05101111216028894687bf01441ef428d80a20a32225c051166503e602880f88893014435043ad80a20eb2223c0510d691046028841080ff014403f444580a21bfa21ac2ff1031103e5a7890e881b11742a14409800e00440fb43f9835a0e0a1e6c7f501a621da1e0cb4d102900f63fd8013002a002c01e438f802a20ea196c38f083d0b362fd819285430aa41d24223833a024a0c9c5270cf1029e1f284c307f901f622e85070a7501e6233832080a312f44528223097a2294028807909c6136431b890280f312f4452805100f2148c48184d9097a22940c98587065a17c442b407b86de092203cc193097a01442c3832d10ae14f429d80a708c20f54254817f00f2144424880e9035d01e60c9853b08c223642c3840f081a102403e807b00f223ac25b843513961ee20c9c4bd114a014426384868237142c32e40518b0e23bc19688570236064c452834b00a2183c47f405191de046c0c988a50b0e0cb442b834b00a21f7426e81ab0c96005c30183aa80a3161c1968857081e1034204807d00f601e415084ab08a2133c46c88eb00a210d440e848b0f710a862c3832d10ae22941a58449088e192c16582cd0cae28442ae80bb09ee138c47b88eb0c4e12c42ad41938326088e16f88fe83271124223819311d602b423584af0fba126c38f86bb0446236423082a109b614ec00b84df03360fe20c9c4e303260f0215bc4e3056e14ea1e0c53b0caa0ade23085d301f5064e26885ca82370f0408d890311de064c45282b70852136215bc67b0b0e0cb442b844908960d0426c888d09c60d74338877b056e1ccc46c84cd0caa17142ef89ed092e23dc1dc85450c4215f42a841938236161c196819310ad0f0608d89030b0e0cb442b829d114a064e1a5865909be14bc0c985288237197c08d85af11fd046e28f85270b0e23bc2248447023623641fc83cd088a184430983c0879b161c1968857095612bc25a88eb0fba138c07483cd0ca91116224844705421cfc3a287330df22afc24d88eb0c32133427189390caa123c52288f687f3161c2bd85850afa207419a842107b3118430642a18b0e0cb442b840f081a102403e807b00f2112c22382a10ae215140fe87b9090a22941828307103a25fc3ee411b91de046c38f86bb0445046e22285870b0623bc259844707b21bc41f783b907e61124250861f02361f72111c4450b0e160c259844707b21bc41f9832d10ae103c206840900fa01ec03c844b07f215c43dc8ac10446207230fc58711de0cb442b8449088e2afc47580e90c3d0f6622487190e7a0f64117462b8b8a142230fc4d10925183e30781ab033a06b43ee812305ea0e941c188728c1f0eac20f82a910e60bcc40e45bf8682195a2ccc59907cd12162428abd10ad161e25e88a50b0e15e42df45f781d216922f8c3070fba0c14177881d036621ca2efc0e90b970c1c3ee45bf85de21ca2d2c4e309210f3624b85cd0799161e17c88fe897b121442b834b0b0e196421e84df0979161e242885706962b822b0c0930246172c305455989b606ac2a14537866618aa01cc0390d7909262668248863f16b418f41a7834e14da2a0c4e30e9d005e2a080168a7f14fc00b453d8a7a005a29dc53b002d150e2a18016835306a400b41ad835a005a0cdc19b002d06760ce80168a3b147400b44ff89fe005a29ac535002d06ae0d580168a6314c400b44bf897e005a263c4c7002d130e261801689b7136c00b45338a66005a29cc539002d119e233801688c3118400b452f8a5e005a296c52d002d149629280168a4f149c00b45218a42005a28fc51f002d148e291801688bb117400b45078a0e005a285c50b002d06860d080168a1b143400b452b8a56005a268c4d1002d137626e8016898b) (ReplayFast.packedGroup 6 0x14455870f01d2037a086c005115616ec48d40df8096241a05fc0b9028e27bc04940878366008a02bc20b03ba070c1af827508420a7c08482e106fa2d041274005800a07a406f8231024a187a002c005021a131c0cf4005800a015c0668067035618e4017c3af0a6e14a4277838308ce150a002c02f000a041431c805702da0b82017c55f00ae033403380df0012076431c85370a5e0e0c52b818d0d6201da002c55f00ae033403380df000a1984233802a800b001415f855f00ae0334033823b01be107414d40058abe00bc3aa834b000900be2558057010e15e406f81c503d607bc017885d10c20a9c07b810902de019c2b1885480af037c11380bf05b614da015c02b00ad02fe0de8375041e11940f38138810f021c4d58465034e05e405f8761020a04e431c81e7037a0b820f3c4c702d906f611680de817f021c4d580df005e0a9c08480be834f037c0de89e100ce03361b980cc82f313444d58465033e2bcc05fc067012608ec16d8a16810f16b406f822b0466021c05f8179005e00ac0d5853702760e0c2978a5682f3037c119876103b218fc31c81ab0a6e0e0c0cb8467087e069a05fc1050c7e26b4170863908ca05b409c408783ce08a418f826b010e18e43964087804a18fc1cf857b01be06d40ec81dd03b6120431c87c511aa21244948867065a0c9c0bc889d017e021c405417981be0774119836b13620ea42af811f161902fe2bc8545004a12cc1f180df038a0e5416a821d056605e43678731058e17a42dc81d7017602fc1de85c7054e121407b829482f30acc2a283e30dbe1cf4144856d04e6081c35f86e50e9a146c3278245062213840bc8368873f18e448d426b863e197c114863f01be08cc0d584d104d62bcc071839f076a14a41d7c1ab0a6e14e41c1439f8356037c11981d90a6e0e0c2338a890a850c7e06f802f04d50b5e1de85c911ad0a5632884710d5509ae0d584d10275079e06f88dd045209ac39081eb03de079a135c0df03ba076c0f3c1e710a908a608280d9054d079e012857901be238c2018625038a02ec07187fd091a222c0ba86d1129a18ac2dc419f935a1132012c63303ce037c01288e7033e08a447e419f83ce067c012849511cd079e10e80df03ce2da4432895d124e18a42bc8545004a239c264891900ca0714404829511360b5c4878a6708d6034c15381750d9e198c497837504d50b5e06f802511ce11d418f822905ad0c7e01288e703560eba14ac1e7004a239c06f829507b61d7418f802f09aa124a18fc0df03ce0dac10e8b69004a239c0328a6704d60a9e4d6846502610a5606f802511ce08a60de831e83cf00944738105135a11943354175856605d2012c025021a26b40f48465098e04e2012c0df038a15e411480f7020a009425581e712322574493816f09a2243a0f3c4dd004905be1f18a53165604862a2857f1625009601281ab02dd0096114810507da037c0e28579004a048431989190eba07744938b0d142a243a0b7c22902de0e0c135416f827608a40848067020a09ac16d823b04fe16ac23381e70a8605bc544426b8212019c29b4229935a11940f4813901be08a4170822d844e14da114c63902db0e0c15380df135a11940f48131005e09fc2978a5704d605b421f41e981be08a402f838305c1037e31c81e9000a19041058295045a04e4098839f05520ea41c184c70a5e037c52b8029031a0d3403b439f8cfe07a40028295045a04c409c8a51073e0e0c0b6852f034d19fe11681e9000a18e414a8131027229441cf8383093214bc52b8029083a10fe03b818d887e06322d1c5a110c102260a78088845b19040f4805f045a168a335c06509b604e214ac641041e0a52320c1e9000a1904033839f01990a5608482db142e024a0f4c29503d119861c1853685af0b5c48741e183c21fda320c23503d2187e02f85a28aef06a40cd8092894f094c1ab44a38a7e14f423084e4892f13342308542831b105c22e853f031a14a2169c4e3092d059e268866081cb0d2c4ca87ef02ce1d0c50c80e505a5125626d8a7c84230a642cb8211046d0a5614a846482e305c40148172841b08341da445b90261f4c44287f705521ac2220c7cf101e1234427442b902a2af4413440b86820d2c44243af80ca135409d43498f9206cc3f7427f855209fc1d2421f9096087c3fa426d869e14345a2408785fe021c416425b88c2068426d8542810f018443382fb05d222d40cb888280c3021c0308633125d018612d8061060e1fb206ec007002203741a48495099a0f7212dc8b5010e018412d834b145a270c13f826c84b70d2c4b589a5160a1104396408780c21fb444185af05ea24ba030c5af125e190445a866b00c223a42d7892f0c3e244425b8ac1125216241df87c50af218fc2a2891b07c6021c39f871b0de60a242b6825b14a6280c1f7827302f60f7c20583ae810f187c488863f123611ac03088e90af216bc49784b7158224a41df862712961ccc23d867f1635018626d8065010e2b74560861f0856165422d857700c208ec1648af1084110ae30f842b00ca2b7456083e90d1910ae0328add1582187c2d6845b0946129c5bb81390e5a066c21544078b5a118420346a188de1212348c21113bd1a362d6845a8ce317242e386708cff17144e944798c4e252c399847b08fa11b423780d108f219c60e384848cd7)) (q (ReplayFast.packedGroup 6 0x9cc01d84b30206076c36183b1073a01fc0bd822e83d3151431085890aae1ccc1cd876502ad079e17782fb060e079c0f441eb8fc212fc3f141e990221f4443c8877109613044de41e78136021c31f87e283bf18842c483c283bb20443e882b510d1076e1f1856d04e600ec08180390d8611cc03f849f02f60b020ecc103006a1a6c36141d18c7218dc43c41bd8666193433e814f04dd06ce23684f908f505861df84b708fa1c5c3898697129a23d458d81d5038e172412e826f02c1038e07188a9069e10f20d2c2bf16462a043f540e7857e159453887ea81c725c41a780e70faa038c268896702bb1dc428440e792e20d3c1cb834f06a6213c18088b2818f039c41880c702ba0ba4417415d834a05720d3c2b906c619341898a910d15069606380e705ea20c20aec15d106a0d2c06380e710621f344ca81a505e6077a0d2c15d134220d20cfc53b0a3a01ea0c2c4e307ca125a0b3c0ad00450576073883105de031a095c4db080d03ce0d283aa81cf03cc073812b06e20dcc0ae40f381ce03cc1a5882e82bb172c09183aa8257039c04ec3a5074e06740914067813a084c2ca806681e703cc073400d801a172c29f41038ada15bc139820681cf20d406382fb01cd03f60e2810281cf20d441780fd107a031c0ae80e902560b3c0ed80e682bf118429d415d860e1f32095c80d060a031a07ec835009618e442440f3818e0bfc18080f31019031e42382f9108e059c06380fd0cae0d2c0ae882e81fb211c52f85c5108e04ac267883d08a220e4262883f0956031c07e82f10b822034421848b030904ae42380c70c6620c4318883f01fa067c2e2812b1086057c41e84b10b8227dc41c415f82ce031c08a84e31422057c417412b82ce211c3198831033e031c09584df142206120cfc167018e195c1a5818585ce20ba095c5cf0255059e0d38846818f211c52f87cd108e0be40c2883d02ce2034101819f053a20d44fc8631018e20e441f85c5036e13f20cfc19f108d06163e68847030a16742d484d705f218cc4188167101a03ec45080c7034f20d414e819f8c5a2122063c2d1018e20ca07dc50301f5065e281848e830b2b5c4234167908e16ac0b3416f89c603ea0b3c433108d057e42387cd02bb18cc173883081e700143e640c78c5a27e441c8631107e190c15c821d10920a74326883508d20fd423584ad0112210c31381188113174c2ce80f3011d017e038806d00570ae404440259056017c0b6882b0056017c0b3802506ea083c03140a382ea226a012c82b004a15e40b3805f0056083c03187eb0146067c1c140a3925e219410781fd0f822344493862904fe0c9c1a7834d067a2024423889b018e074c32681750d9e22e405188e7013a018a051c0c70c52074c0ba86d1129a1b4c34986cf0dbe0acc2a2857f0606007c0c285c7085a09bc18b867d04ae0d6456c815c813b18f41c140638146088c1d4402b80be059c2bc8025105605bc432802b121e103c194815f06d6226c159838300c6292c493819711ce15142bf83bf1012061419888470bc210741a685db038a02720afc1b30c7e246423587eb096218e449788650f82234442383a9034e063c27b827f04a20c9c1a7833d0e1a1c5c404889b0cc61b5434b854d0a9605d40b1815f03a201cc13741a78c7e272c0bc4185865e05fe0e985e0805705bc415805f02ce15e401287eb0056069c170863f075205fc2748093118e001c0de88bb00d208d42718509030a10ec1b641bd85c202cc0de8237046a0fdc1fd41bd85c202cc0088007037a12940fd86fd0bba0f420dec5a703f606ce1a6827e834f1fac01580a3835a0ea2015c02b10c9018e2d085d301461832015c36b11360acc1ba838304fe06b42718327069e0d344048847018e018c11a84670a8602ac01584bf087d018e271806311ce14242e289cb124e18a40e9894f060503c620980f10921067e2d084670c1618342de856a82f30b841d484e9035a05fc003801103f608d4081806882df20ac02f816d869609fa0b3c82b0552017a0a8c53f002e138c272406786e60e0c0338a48828f16b40c640259056009402fc05f116504fe28f84d881cf13440b3814681b316bc49740b98022023410b80b9030e0b8202fc29d0c7224ba02bc057022a017c011816e80bf13440a8805f023e036423384e30a8503662bc808700ae21840b6815101ce03643aa805f021218e44338093053a04fc271867b0416134424783b902f208d413a81c282f307142f487330eca055c4e4405f82da054407380d90eaa038c268800500be04e40cd809304b227bc1ab842882db054407380d90eaa06d402b886110a2021c16a821d008a019442a86390af2219c2a2857f07c60a7433d84810966055c51387630eda145c39e86f709a615b41f885e70bca0ef410386c50821054626885a4828f0f6c16940bf888e0f2202bc05703de0164003854f0b46051c0b6810903362bf409884d10062037c2b483870599015e2a78057020a04242d1816c80af05bc0bc854f0b46015c3aa838b09a2036405c8135092202fc0d0819b09fe05420c6c06509b615720bcc05f09a20e2a0b7c63910cd05b6210814780ae1a543aa413f841e108411d4033801e00cc06b4125828604fc224410d8c36185418940df90b6012c433405f80be06a409c40878c7e18e400288ab12360454086885d010e) (q (ReplayFast.packedGroup 6 0x9a61348ab08067073c01942a5839a00ce26e8a14801f020c1c8800f00662c92151c30101d6009201fc015007d000e06980c901a2030418580030db90a862ee8610853f137c3fd429b88de030423f429590d602b43e8426b8c860a744c940cb878e032c512403f8026002c01f875e819f0a54067826a852b0a441cb405d80ba1f9a149c627077e151a148c64305bd0a261348b86818f26bc0634253867e031a0bcc25302f10a0e15280c684fb094c1c7427b84a61022139c5d1018d09ae4cf80c684d3094c4a8426784a613c2130c4a5018d097e1aa80c684bb21bc06342599332031a12bc267018d094614980c6849f0a44063407784a601da0fcc25303f107de12981f680eb094c03a424d84a60aba125c253049908e6129824a8467094c12742318bb6031a116c343018d08ae14f80c6819f0d1c06340bd8696033a058c2bd028202f423980b10e46127a04dc24504c5021e043809a827721ac043881482730d6c4fa40b3827202cc09d422988c2167c306419b88c2136c27180e9092e14ec4b3819b0a51089626f851f02bd088e2f685c307f20b140f1824b0b2609d433c852d168d07ae0f6885a820f0f3c08341e7815a094423f80c90d0e1fca0cbc351018d03b631e8578819f0cec150409f8a3a14f200dc0e70fda006c3ea80ed032e033c28887db14221f3c19e87d3056619341a787c905f2079c25584c5099e1f8c3f087ff0112027c3f341e793e218cc0f387ca819f039c3f6801b0faa03b450887cf019e06920edc4610a1e121a067c0e70fda006c3ea82a901da272c3f58a110f9e29c40ed83a900ce033a0edc0e70fda006c3ea819701da284443781da819f1f6c07387ed00361f54076886f1422272c3f587cf14e20aa406387e703a618940cb833d0fa60d3c3e483270f0a1f5c1d4835907060254067857901ce1fb400d87d501da28443e7886f018e272c3f381d30fd623d4181862b0fc1033e15987310e761b7c36a8051019e0b1a0edc2a90742172c107863f02f1065e076865882ff29c413f8a8081db039c3f6801b0faa03b42e6817f12861f3a0bfc197034a065c3f580ed0b9a039c3f6801b0faa0aa41ec817e832f065c07685cd01ce1fb400d87d50cae0d2c3e781db03d61f2c11285ab0552023431d41eb8c66079e17287d083b70c3c289419781da173407387ed00361f5429981970fd627c432b87cb0c660d2c3e882e50f9d065e230817f81da17342d984e30a1a1f2428584f701ce1fb400d87d50cae0b442e887d3018e05fc07387ed00361f5407685cd0cae12242da417f86961f3c3ff83270fb61f843c287d702c216d43f3808f8b42023a073c0e7032e03b42e685ed141a181c054852d0202024c33c862d06f20e1c0bf41978cbe076c32a85d90b9a250428f81e7001a1f54177819683cf17642e689410a3e197c23385f90cf216bc31c832102ff1fac0bf87d081cf039c1b781e70fd6039c31c87030caa1f444a085fd05de147c00687d483cf197c2d740e78cbe039c0edc5af0fd5039e07381978c721f42073c0ed0b9a039c0bfc2ef0fa9039e32186391286039c3e740ed89be03b20b4c545077e05fa076c50b128100762e685d90079006e00d84e3153a0f4c0f3829d0c4219ec2be86490eca1ccc3b786eb0ec61ddc39e87190dbe151400d84e308ea0e543eb8509085217142e685db0bb20c9c2dc8551018e00f400e81c707720bec0e68a1d032e1f3c07684cd03d610bc3e487db0fa60ecc1ae81a702d2076a0f3c29d03ce0bec3e741e78036138c11183d30956006c32f8395151e272c11481e708c218f429d81af0a4201ea0f3c223043a006c23a829d0fb612cc0f342298956089e2a1849708ba1a12111c4630539085e42e891905d221e2103c4cd09c610da0f7c46103dd015e0488865060e1f3c048886505de27cc02b884a840b142c28984df1201080e3f880c683f711842ac408b8ac2022a0f7c577002d014e596849d08e6014a0cfc2b906c627fa081c4e308c2067a048c1ef0122040c3e740918c66212c08a809083df16743258633109613743e7809185e202420f4c41d018d06e6064814883330a8c063418d8b9a298a081c4dd0205062e1f1846b15a215b20aac0830332062c3114103820618b4433410390c2040c321829d109e18c442e82f913e21294234880f018e073450a410393ee2152021c59f09b625dc23086550c1a181426f850b04f61fec2bb8b410bda144c00b826900860abc049818d0a4a0fa2021c59f010608e42948043080103961a680c680ff0c0417487c9000a1fd2026c2f505d21f2407287f2807727fc0aa8318806b110442640198e3211c41c684eb045d00061f184b30a8a18842c48035000207540ef81e912ca1cc439d8733009a0064177873d0d9a1d9408182890ada192435f82730cf60e643a6825f04ca16dc28d403587c612cc2a286210b1200ec0f485570e621cec39c873305de0c14183873d0d9a1bdc3b281d9006a0a242b6864903721a64102867b07320984376897880770f8c25985450b1207340e3807f00761c7c35c82ef060e076203fc3e30966151431085890e7e1d1439986f70aa20fbc50185c9060e116434e80348077071c0e683e3096615143108589051215b4139803b14061bcc37b87330eda0a0c324867b05de146c13e810280770a242c48545038e073417783e30ada) (ReplayFast.packedGroup 6 0x22445780a10a7e09e431b86750c1222ac2e282f50036136c45185c105b206da050c4df0a161fea044c01913960a8414f4019806617b42e68509014219e432b86391642170c32a831b011214cc50686090326095c4a480b5049a00642d68936811317b40508679017e022419040bf8b9a17b405086790cae170c18d8b210c721424019832b002e118405a8937017e2204435815105f6212a0a8c0330bda18e4440816f0b9a195432b859b0a120314111887d02030efc00040bf8142166c2f680330b9a142433c86570b860c6c05a816f164218e4195801708c224dc1f184ad08aa1954286804d09ee16cc05f88d10f8222cc1718091018a088c3c08927077e15142bf82d707de11e437940bf85d20bbc42780a10bda19e42e686570b860c6c59086390656005c23080bf126e00cc28480b50712062432a850d009a13dc2cd85b3018a088c536817e817f00cc31c80e7052a02b417a88b2816b243c05a88a8814317342f685c30c72149c2f685cd017e182409184210cae040414184190a12283404980a106de14ac2cd863707d2054411c8341051505460198009037e2a7c0e08590817f17342968654803317343048101141a15ec2d9816f095a0fb423586370cbe00cc23a859b0cf2195c1f1863904f20c9c0c985c30caa054418d8257047213dc28681150712252400481bf009a129c0bb824d153e0afc10e82cf017605fc0cb88d11102226c3c08927057211fc2ad83bf0a8a1c3455d80190b9202fa0cbc2ef03ba21f4436879502c105fe19388b3113e1e742058161115d05be31b81970cf205fc4558321035a119c156853f0c1217340b741978a3e18dc0cb816f0e0621d20cbc5cd0caa173401986371232149c29686090842048c4118305115505fe019863712320bbc0e8416f89be142c43a4091812221920aac29d116504ae09580f581ea0552083c3fd080a041c5734155869620520a2c1230a6d04ae019882a81eb04ac1ca84cb01ea134441040f58c8603d4025863900c104ae32180f503ca0e54265863900c2012c2fb8820823b10a4575850882270acc15881e110220cf419640f38672074c31482c7010e1b4c38a80f3000a07ec31f84f703e2208a079c629058e1b4c38a84750c86153c15f80f30afa07ec05384f703e2085a079c629058e1b444a686d30e2a29845128065077204aa043c1d3067203cc40d858905d203ac408861b0526021a079c33903a6001417488710b1203ac246833681d70efc31482c70bc21b4c30c871512b5036625b80d910360014174887081b306ac25784ab03f6118400b84ef0c5e208c31f8a60819f018406782ff0a9e11d40b380d301b22054174886b027612640a383e90af103660e988a30b120ba443582ff0276030c14940cf80c201342a7847502ce074c31481150342143412d88a30b120efc17f82e910d604ec23580c30aae0a4c39880bb0cc6116c1a281450ee21972061c5450af1027e2a18acf002d018603080d8813b137c04f4061813a01841748866813b030c416888300c2219c04e80050b5e22d417d892e8187036403082ff10cd018603088b506960c32030c0d900c228aa04ec0c30fd902260d6853880ff022404e404d809a033c03f87f30696150432c40cf806620243fc82fb0fe600cc40482ef0fea0134400803310120c1c1828348809b01343fc803310120bbc02687f90096202c31c87f4809b01343f9807f8066202417f807f0fdd013655e80331012033c07587c906021fcc06787ef009a0e54343827e809b033c019804d101103ae3f7803310120014026c04d0fe9033e019880908ea0bcc3fa80eb01ca0314067817f0fe503ae10e8033101203ac17f87f281d70e5434389a10f120cb413440cf81ca07a42328371049e0e92062c231032e195a061c033125e030c4338061061220b2061c033146502ce11583d880fb123c20983dd082e117403e87990a85022608e81ad04350176297860c80670174288863310e200cc07587db05e2206a02ec291072e02cc325830f13e201742a785110066006c319863102de098428380c50972048439c8715018606e404440c390460bc443c40b380ba0a441cb8033099e131428380b3018618cc00d82f90192033c41188110292109c56940cf806603aa062c1c503a6268404840c38c6601742c680b305220e5c2678507098a00cc00d82f905fa03242a28091019e0734178829310f102ce0598291072e18cc019801b05fa0bc410f40b385f218cc14883970066006c05987ef102214341738a11012102ce019801b05220e5c2678507098a12ac02e82a90112200c1a780f2811311ac062834b069e024417387f480bb144431682f900ba167432584cf0111017605980330c660172059c03301d6209a019c0330b3a18b44fc8ad701120be2019c44313f200cc316864301660e5c14e882d05d60e5a059c4dd00660b5431681ab0c96030c29b83ab01660cf453b40b389ba192c06185370356055401982d50c4602cc31881128167001c03580b2806713744fc826b13e2192c18780c30a6e11a41538383006621f443888110122033c31882a510f10a9e26e89f904d606ac4f8864b018614dc0aa862d08ce005c2a184ef0c6214a2019c38310fa21c440880330c6221e20aac0830312188a061c1ab0246180c0aa8016805f06ac0618123005d09ae316826b072d)))) (q (q (ReplayFast.packedGroup 6 0x2174280864d057212bc235808f10aa046443040698b9a250c28482e910b5011e17f884a804b00342e6894301221424019890f01a601a402380251056220415484890a020ac447384b9003606ac246889b07560cc4072808f02d2249a047c5cd0832023a023c4ab02a617344a180910a1200cc487821d008e249c13980a1077228242b3859f04f6239c53384b9095a0b9400d8919110206ac53540a18b9a250c04885090066243c069827303960ca4168889b02ea1b4c38a865509ee120c2358919006618fc0c840478b9a250c04885090066243c06987c111a20ca42d9800100c2073c336889b0c9a0acc19881750d9e1b4c36886df0e2a253405086190a8a1524104823f06220c5c1b2836702860504053848309f605641378449008e1a3a053c3bf078a0f1c1d640a18cc611dc2ab4069801a173403483d6812f1184287851280d300342e6894301220cc4034801b05661424019890f01a61f0446883290b66195413984f7012e249c0e982c701d61b3c36986d111ce1c544a6846101962a6c512829b14de0f141468919090a029c2618243037618bc0ff882a812f0cc415980d3006601e416386d30e2a11f41dc8a090b42069203cc033012d01a600685cd0a1200cc48780910652034c034892704e601e40ba8097838a072c55c882a80f3173432a84f700661b4c38a847d08fe0ee42358a091232168431f8191105501a600685cd0a1206ac2d9806901ca06641d540698a9e02441598033121e034c19487c111a2074c16380eb0d9e1b4c36888e70e2a253423084db03f62a6c51284f70c5e0f141e3829b08fe20ac2228683051a11ac12181bb123207fc053400d806600344c487ab0a16046c3c389cb04ba0c9c19e834b009a249c44d809103a60acc03481ab03f6103447384ab09a2243c06980ea80d3046c1a580910036010601982fd034a0a8c2b2400d8c26003201fc3110cfa0904092401980320bcc4254019843a2982006c00b002a003410e801906962af406281f90595006621a800d801a250c3098a9710320c04174801b000a230a006c00d0032006a01bc5970552185c0ed85cb035a01a434840198bb20c0418482f510322a5c0b683ca801b06ac2ec800d10320d2c20f83ab07960aa41798a96801b176417482ff0796001454b40018066000401b801914220034293851f024626240c68301003606ac54682e90795003600c8001001a01e404b4019806e176400080190066137c4c4803f01ce137c1808819017a0c2454b403f806e194c00081ab089d00de00080190066250c01b845d0caa137c31c87ab0082206201bc001007e06ac0198943003204fc01b850b0f56206405082ff152d02864a1881900661eac002804185d2230a01bc001006e00fc01989cb001a07ec29381230126182430683eb0cee285c2c8403f8002250c284803301ce010405080370b9602b4006803f0a4e048c1ec89be815b039c0508001006e172c09f8943003200cc28587ab06022062050c0190066117432a84df0c721eac17a88c28083039c0008943006628e201fc033001a150c29184e4806f0a6454140018002184400c80370ff618e4461803305de1eaa01bc00109be1952000c0010032176402080ad007e02843fd851f056e057c29d88a91146115401b80968083000401989890a3e137c15b815f0a76025c48788e708aa17e431c816f095a02fa01fc5d90ba6000400c80ad060a0bec177803f0082147c26f80fb126e14ec04b81eb08aa00da020c0150016004c020403f8032089400a800b002600fc54b83b7028d02b62ec8001003202b407f82b702be137c30780150016004c25786370e9503fe291851f10ea12bc1248768815b176400c80ad0a46147c43a84b3025102b600082b7126e12cc25b8637120d00de31c80be8003006401980010a46147c29589cb006e1764118877110ea00fc26d84d1025212d4056859a806f00042958654800312ac019800108aa11842998639006e134449b8097016a02fe4e5859b006619d432a816f0b8a0f8c05f892710fa0bbc45740bf8a8a15fc31383bf11ad02b63d581011201025e33c85f90ca900de0738033012e22cc007c2f510d5000600c80010cf218e42fa800f015a024c01b85350aee05f438184f5007d00de01980190a7e04fc01b40ad800219e40078639003200cc056853f027e143428587ab0016230c01f82f3152e0b8c1558a57103201dc06240ad800219e400785f50c7215dc04bc22101cd003e2fa86390066006445980a110d614fc2bb82f501cd000600c8001015a028429f81a904f2003c454815d017e025a007c0e7006622cc007837f01130bd414a400f88ea166c04489490c7e021401983e909ca003c21240ad8002021400c80ad003606a429f813f0a1a142c04b8013002a0dfc46182e31032094c1a0824b0645038e42d82e910ed02fe214831d1485025e31c8948800300640198001016a10a4271850909a214fc2ec8181035e05940718a43007d00061c08019006602fc00084df006f142c3d582ef118500062cd8033017e02b400d84db126e0e041bb84ab139614fc13c832b034204bc33a860904e20a04026816f0c161714118857b0b2208d40e28001124e0bbc43e400187c611ac01986270a8a0efc2e0828f12ca235c000803709f6025c44080ff07bd02fe1c0859b0956006401988b310d6) (q (ReplayFast.packedGroup 6 0x170c05785e306ce19ca01ac46b0c9a0e3415e8024806311ac257847b0e6e117a012c46b0c9a0f141e38025014d00be179863f10d500ae26d83d9052e108429281ee80531e7444f85450afa188422f855103aa19c2013c0270b9a002400680158a1200a4059801480530004030803302aa006405a4027801a11840008061001200f42ec85f30b5a142400a401980c2002c0b38011109d00560008061006605540b383c0801b00040308009001a003e01e84bd0e05003600080610066055406a85b30b9a14240058621016a059c006889f0f3a228c2c883bf096e087400a884f018a195432b84f7064e102c343817f0c9a02ec06480d10182006c01388ab0276003c09c82b900320a5c2f787310e761ce439a86090dbe1b3422a803b037a017c01482550861009e32683bf0a8a11ac1478abb08f6071c2e486710e1a009613780218a2e13b200ac00100c200cc0aa84b7077e15140088013009a034c00a865d09ee11f438687130e7a1ae44a6812103ae0a1c0e4811505d207641f1813a802b034c25b83bf045a0ba4442864d06020acc00d802d0275004e286825e801b000403085cd0a12002c019815501aa0f540b388a3001a20545a685cd0a1200040308167102a00cc0aa84b70016031432a826709ee0a3c5ad846b0c7e22aa006c00100c200cc0aa84b7077e1e7444f85450c4217342d9800d04b2183430282970bc6004442786550cae13dc193840b0d0e058405d80c90036003c0c588aa801f15dc2638452801b0efc00080610066055431085cd001e181c210800d0ca900460678286801b115425b84f70a6614b400688ab08d60f8c41b400f88ce115400080610066055425b83bf0a8a17342f185ef1556024c1f188ab0a4a1954299800d8952042c087800f0035002e0b388ae801300cc004857b0016262400682a90a021834473845d0f561224284857f011e249a006c03300162624004882b001a0044493858d11ce025c30987aa8023002c004857b0066272c17684e30f56025c31a400d8af60004019858103e6249c230897704520b4455e89cb018e17cc193834f0246226c04884f709c6282403c804d0566243c19483b901a60b1c369871508fa120c255846b0cb62462005c0090af60e54000803300160044009857d0b0a17ac006833508562084407846112ee08a44e583290be60c9c19e834f024613dc5a08a09102601340e283b90566034c16386d30e2a267423e88230956196a009c009001600442bd8013157a031c1768439026e025c13e401380160024009850b002a162c2c48a97012e206a00ac57b040a209c230858e8027002c0048013104e163c04b87031201004e00580090b16162440d80970e062a5a008c57b09c6272c00681850b1e206c2c48826801b15f42c288268017002400584e3139600342c1857d066a1404471400d801600242bd8489030a14242ec80110e51002e004800d091200842ec8729002a002c00983b70b121c842bc814714e200dc3aa4021801a122415480090af61404306843908ba2404008c5890251003615480090af6160c2be83350a021834471845d011e04a2004c00d0b661734284826d009a00945708327067a0394004801b00220084280808f06021424280894303d621443c8884d10aa218406489d302c1008600d85cd0066250c59140118b9a00cc4a1848916450026006826d009a009400484890b9a250c2bc801114c20bcc4074011808e2042004c1ab001a09b4026802515c2039419e83270b9a142420c800100c20024263801108c2196c00b81230c1217bc0498773004201da008c04d0b9a250c31f8011004e212c1e6833705fe21c425b85cd1286212c0508810804f04542e68943072a2554179803306520ba43c888510b66203c01a808f05720d8c43083bf00321cc439d87390e6a1b7c366819f00be009c01481d5005606f422b802e80530ae41b1819f00be009c1df864d04ca00a401581bd013200be27d843080530efc068868902c2012427d803e804f0efc32682550b9206f401f80d100921a2200cc3bf0a8a0ae432684b711ea077c58d81c704aa17240cf86e10e221aa40d986a0802317344a180e280130034136804d004a2b84072833d0b9a250c2848019000a009c00482ff10b50026006826d009a009400c800902120b740a24009801a1734284803312860ca4136804d004a2b840728019067a001401382ff0062215442e879110a2000401782d50356045420c80610022048c0a285290a5e01741c1853f0c12164427b85e30012011402a806f005204c2022c1f7153d002604a83e308d612bc0268009036a01dc055804500d2034406086830d021c24356806b0de21c64520849b02f602ba035c3f107e60eec22c406987c612bc0f8855b0e1a1c4c28c873d0d7215c41f883f304020eec1ef4011800a023404180cd04320044004806b150900c600281ab04da17344a185090002118426d809f011a0424066813515fa04cc10c4027835609b402685cd0a1200cc4a18329101e2084409882301a60acc257846b01e6209c4e584f703e21c3438b87190daa05d40e288a7153e296c01380311036036c0984019822a2b84072833d04da01342e6850912860064034884b102221dc43c80d3066e140425780a1811e03cc43e4069800201842e68509128600cc1948019072a01a4174880f006a) (ReplayFast.packedGroup 6 0x2b0c00e400f80120064290801b0c7e003400080610066055426f89cb001e118404f8577002a08c400e8961023a1244209837b023e08541da401d803a018200ac00d0012137c4e58014801f018401981551396003a00cc01b001a0004030803302aa002426f89cb0a761184007c0fb00310036000806100660554011800d0c7e0454044400d8046045400080610066055401480890012137c01181150056145401980250946272c000806103da059c4558505009a032400586550b8a00340aa85790afa15144db800e80570094019800909be272c000806103da059c45580230a0a0134064800b022a00340aa82f510d600ac25184cb0af2091c007c8a308c216b42bc863b0c7a003a015c001001200cc26f89cb00c20554012800b005615f42bc402b8002002401984df139601840aa86550b8a008c012800b03da059c45580290a42141402680c909760034211802b0e36281407b80c30af226dc45184610b5a18f4305856b111d00ae4a58733029217c407e88a28053045426540258046045400484df0cb219542e28505009a2b54062800d0002018401981551396105c06e802508c2125c266853b0922148416481af010a035c095830508490096030803302aa009418388ae804b01840198155060e018401981550c4204543bc8327113e102c45588a30cd20bd443580250be21cc439986df0e321cf43b28649061215e406185d507c628c400f85e70cca199c160814f08e600e2012c423038a099c16780ef076a082c0e182350e5608ca011c00909be272c000801b004613442eb819b00f9008e00d800909be19542e28505009a2b54062800d0002018401981551396002c01181ed113e1e74012821d005622ac01481c5038e2e1c0d888a30cd2000c2cb823d046e01641064003895e15142e081b7136e0b64001402b8a3a131c5bb84f50a7a05f40a64029804a002426f865908160c9c32a85c50a0a0134062800d00020184019815509ce22ac01588a3028e0fa4014402b8f3a227c33480208053165c230814700ca182c2ba823a804b0004030803302aa002426f8659025603144e58267081619343ce889f0c420c9c32a85c50a0a01342738b5b0c7e22ac23584af0be21cc439d87390e6a1b3438a81950af2151401a838d057a00940538027848a0382012c4af08d6267423d80d102b6026c242402188d618841df84b70aaa1cec39c86cd0e2a26740ca847b01a203040ad826304860914242400d8002018401981550012137c4e5800d004a031432a86590b8a17ec30085ff0a8614fc25585150a421474210812b004e006c26884db0016008c0f68621039a22ac451802105e607f443585d50af1009e00484df004a196400686550c0214fc290842102560004030803306120552012c00100c200cc00484df1396009c012811502aa15cc2c38060804f009408a80330012137c000806102aa003428486010a7e148421084ca804b003400484df1396006c01284d1044d009600d800100c200cc0aa800909be272c00cc00b0046213c45480cf0405003600484df0cb2029400484df001a141400c81af02fa060c27a40198012137c00686550bfe18042fd85c5018a09e40008061006605544e581150aee0a5c13b812b003214ec28a851d004a03a4248402582aa002c01181ed0c42073445584af0042041c1f08abf0e361ccc2f88b5a804322ac23583e71146106c1df81a280330454268812700460b8401b400d84f20004030803302aa002426f89cb001a04542bb81a104a209d4253801909a200760058023109e033c45440198012137c19284f30031005e42782e910d5003600484df0002018400680170306006629d86010ca9005e0198155014a10840d7816b12ce0bdc2b9400d814a002426f8531001a06bc0b284f4801b05f427a400980020184004801d0a120032007c08d035d003600080610012003c0008061002e00340b386570032165c004881500660024006857916b50066004801700020184019800d012e02d42d8820902aa181c054827504ae093400c8341047216640404017801a002400080611396174c1b0850b09c6022c25e400d80020184019800902aa00344e584e3002e008417d80de8043174c00080610066272c25e84e302aa213c1438043011e0f0200bc00d0ba6195c004800100c200cc4e584e302aa078c56085bf03da04ac02584bd0a1a0bcc43584cb146e07d41c28105017204b2006c00d002e138c03d4017804e003400080610012059c3b8800f000201840f681670f3a227c0058545006605542be8621018a16cc32a865709ee102c343802b022a12ec01088ab0996130c0648657064e195428684f708c2000403083d90b5a108430281770bc61494083801707c2063c2b687470e7e1b8c34b894b02c6079c161807300da01c430e81bd06ca1122010c0c90c9a1e7444f85450c4211ac537870d0e260e344a682bd057600940148143004100ae00d802f028e00ac1f4402f8036136c0008061001607b40b386570d0e102c32a84f700660554062846101ea00bc018403785e621aa017c00100c2059c019802f02a900d615d824303fe1a7a018c2670c9a16cc3ce889f0a8a18841f683e9115612bc23582f3051200c41dc83c5078e0ffc02d8385036a09bc01a870d053607c424286810176145c35186ad059e1c6c3bd81bf00a6))) (q (ReplayFast.packedGroup 5 0x272c0268003124e024448c88e7121e074c06981490e2e004436a80a28007013400684ab000e002426f800b04ba272c008800305d20bfc0098005066e21f400788768027013441388210226003a001c00909be195400484df001609745088011109a0ccc4e5886103f621542c4800d098e217400381eb0f2221441ca84e70002171401081c5039a071c4078003055200141088537072614840c384f48023002c19e807e801f034c079400d8012137c32c800b067a00cc00484df1396002c12e8a11000e06ac0fd809d0a7a148409184170a86119c279800d009a003c04983e706520004030853706e20a14140801110c207ac426885d10aa212c32684af08d60ae41798119022e203a008c04d05d20bfc43b887d079a0364043400f8652249c048891911ce243c0e980d302921c5c1d586d5067a028a006c34f02e605c403a40078016002426f89cb000e07ec26880fa800f0034005800909be284400d800700820242006c00909be272c20b84bf02061a12003c0010036002c00489e909be28440198b230aca001c266849700ce03b4078819d111d001e00080610012137c0058a1108520cf400d8301109a19340198b23055221744e588610f22214400686450c8e1594240832713d2013428485c504ba03ec42a80070a5e030c4d68011003e172c1ac83830a7e025428a800f0aa21cc436f87190eee0144339861d0bc608bc2cb897c801f007c27383b9143a004c2a987310dbe053c0078578802707140e3800f0b2e084c027400f8c9a0f8c20a80f9094202c438e802708950036019800909be002c5088001003610a44f4800d099a040c24b80f10742076c008814a801b002426f89cb00162844240800100c210a419e83270a12171412e80fb097e001c00787630eca1b7c3bb87330602218442688550b121e440d3800d10960d64008c00909be002c508803316460aa44d68062801f0c04430885502ae2172006c64d09ce053c3378515148604f4189810d062a0af42a882450895002e006800b00ae0004030803302aa0bec005c00b006600040308155001a005a005c0330012137c4e5800100c2055400c85870002018400484df13960064005800f095618fc006884f115222ac00882310026197400a804d045a228c06981e1077e1934159802d0af1004600080610066002426f89cb0032002c0aa800d109e00444544019801e00cc000806102aa0034268801b00320004030800f09a2006c019830702a9001e2688417016e001c2908a42800f13444638111000e081a007c033000201840aa800d001e0c1c00cc301109d003e006800100c200cc0aa800909be272c00d800f04be) (q (ReplayFast.packedGroup 3 0x137c00286588003001c00680330006003c272800b0002020c23381ad013d001600780110006006c00484df00162844019800507061592008c003000e002c00484df0066048c1d185210945001600780030036002426f800b1422097401989cb0022172c00980051645004e001801b0012137c0058a1100661592008c3a90015003e00580330012137c001801b142218fc2b2400d8012137c230800d0a3a177a006c0030036002426f800b142200cc591856508c2000c00484df0016284412e89cb00020aa42d6857900ce18ec002c20f02f1000e00484df0016279c00684c70012137c00581fb142200cc003832904ba) (ReplayFast.packedGroup 0 0x10012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862554 : (runProg 6 (evenMask 217) (s1862554,get4 s1862554 0) p1862554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h120 h122 h123 h126 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862554 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3971,(R u1 Z6 1),(R u1 Z6 1)⟩,Z924,Z1867,(R u120 Z2901 120)⟩,⟨⟨(R u71 Z319 71),Z4047,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),Z2141,Z3319⟩,⟨⟨Z514,Z4127,Z514,Z514⟩,(R u28 Z1410 28),(R u126 Z2358 126),Z3666⟩,⟨(R u71 Z739 71),Z1594,Z2651,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3990,(R u65 Z62 65),(R u65 Z62 65)⟩,Z973,(R u101 Z1899 101),(R u57 Z2948 57)⟩,⟨⟨(R u71 Z366 71),Z4066,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1222,(R Z2195 u59 59),Z3384⟩,⟨⟨Z574,(R Z4150 u48 48),Z574,Z574⟩,(R (R Z1496 u89 89) u125 125),Z2412,Z3722⟩,⟨Z797,Z1635,(R u120 Z2686 120),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4010 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1025,(R u101 Z1941 101),(R u123 Z3050 123)⟩,⟨⟨Z447,Z4087,Z447,Z447⟩,(R u28 Z1290 28),Z2253,Z3503⟩,⟨Z605,(R u126 Z1533 126),(R Z2486 u128 128),Z3787⟩,⟨(R u65 Z849 65),Z1727,(R u101 Z2742 101),Z3933⟩⟩,⟨⟨⟨Z185,Z4028,Z185,Z185⟩,Z1098,(R u120 Z2054 120),Z3213⟩,⟨⟨Z478,(R Z4107 u48 48),Z478,Z478⟩,(R (R Z1388 u89 89) u92 92),Z2270,Z3593⟩,⟨Z677,Z1562,(R (R Z2588 u113 113) u122 122),Z3854⟩,⟨Z897,Z1765,(R u126 Z2799 126),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3977,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R u37 Z1873 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4052,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1182,Z2156,Z3325⟩,⟨⟨Z525,(R Z4133 u48 48),Z525,Z525⟩,(R u28 Z1414 28),(R u126 Z2367 126),Z3691⟩,⟨(R u71 Z748 71),Z1600,Z2661,Z3898⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3994,(R u65 Z66 65),(R u65 Z66 65)⟩,Z999,(R u37 Z1909 37),(R u57 Z2955 57)⟩,⟨⟨(R u71 Z370 71),Z4070,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 Z1226 120),(R Z2218 u105 105),Z3394⟩,⟨⟨Z581,Z4157,Z581,Z581⟩,Z1501,Z2434,Z3746⟩,⟨Z802,(R (R Z1657 u92 92) u128 128),(R u120 Z2690 120),Z3919⟩⟩,⟨⟨⟨Z154,Z4016,Z154,Z154⟩,Z1062,(R u37 (R u7 Z1973 7) 37),(R Z3073 u59 59)⟩,⟨⟨Z453,Z4091,Z453,Z453⟩,Z1331,Z2258,Z3515⟩,⟨Z638,Z1538,(R u57 Z2497 57),Z3805⟩,⟨Z873,Z1734,Z2772,Z3939⟩⟩,⟨⟨⟨Z189,Z4034,Z189,Z189⟩,Z1113,Z2059,Z3225⟩,⟨⟨Z482,Z4113,Z482,Z482⟩,(R u28 Z1398 28),(R u37 Z2278 37),Z3614⟩,⟨Z685,Z1578,(R Z2593 u122 122),Z3861⟩,⟨Z903,Z1814,(R Z2830 u56 56),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,(R u37 (R Z1888 u5 5) 37),(R u57 Z2916 57)⟩,⟨⟨(R u71 Z332 71),Z4056,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1210,(R (R Z2166 u105 105) u122 122),Z3336⟩,⟨⟨Z541,Z4139,Z541,Z541⟩,Z1469,(R u126 Z2374 126),Z3710⟩,⟨Z761,Z1604,(R u120 Z2674 120),Z3903⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1008,Z1931,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z410,Z4074,Z410,Z410⟩,(R u57 Z1239 57),Z2227,Z3427⟩,⟨(R Z593 u92 92),Z1506,Z2468,Z3775⟩,⟨Z806,(R u37 (R u1 Z1677 1) 37),Z2697,Z3923⟩⟩,⟨⟨⟨Z161,Z4020,Z161,Z161⟩,(R Z1074 u69 69),(R u101 (R u71 Z1999 71) 101),(R u57 Z3124 57)⟩,⟨⟨Z458,Z4097,Z458,Z458⟩,(R (R Z1339 u89 89) u122 122),Z2262,Z3568⟩,⟨(R Z649 u69 69),(R u126 Z1544 126),Z2562,Z3824⟩,⟨Z881,Z1752,(R u126 Z2788 126),Z3943⟩⟩,⟨⟨⟨Z264,Z4038,Z264,Z264⟩,Z1129,(R u57 Z2076 57),(R Z3236 u59 59)⟩,⟨⟨Z487,Z4117,Z487,Z487⟩,(R u28 Z1402 28),(R u101 Z2311 101),Z3652⟩,⟨Z701,Z1584,(R Z2619 u59 59),Z3866⟩,⟨Z907,Z1842,(R u120 Z2837 120),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3986,(R u1 Z36 1),(R u1 Z36 1)⟩,Z966,(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z344 7),Z4060,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u120 Z1217 120),Z2170,Z3351⟩,⟨⟨(R u28 Z549 28),Z4144,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1473,Z2401,Z3716⟩,⟨Z790,(R u28 Z1619 28),(R u120 Z2680 120),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1020 u92 92),(R u101 Z1936 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4080,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 Z1248 57),Z2238,Z3477⟩,⟨(R Z597 u92 92),Z1517,Z2479,Z3782⟩,⟨(R u1 Z823 1),Z1712,(R u37 Z2712 37),Z3927⟩⟩,⟨⟨⟨Z181,Z4024,Z181,Z181⟩,Z1089,(R (R Z2035 u48 48) u56 56),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z470,Z4103,Z470,Z470⟩,(R u28 Z1349 28),Z2266,Z3582⟩,⟨Z661,Z1553,Z2567,Z3835⟩,⟨Z891,Z1758,(R u126 (R u120 Z2793 120) 126),Z3947⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4042,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1163 71),Z2126,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z497,Z4121,Z497,Z497⟩,(R u28 Z1406 28),Z2336,Z3658⟩,⟨(R u7 Z719 7),Z1589,(R Z2643 u113 113),Z3881⟩,⟨Z913,Z1862,(R u120 Z2888 120),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3972,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,Z1868,(R u120 Z2904 120)⟩,⟨⟨(R u71 Z320 71),Z4049,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),Z2142,Z3321⟩,⟨⟨Z520,Z4130,Z520,Z520⟩,(R u28 Z1411 28),(R u126 Z2361 126),Z3670⟩,⟨(R u71 Z740 71),Z1595,Z2655,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3991,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z978 28),(R u101 Z1901 101),(R u57 Z2949 57)⟩,⟨⟨(R u71 Z367 71),Z4067,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 Z1223 120),(R u123 Z2213 123),Z3385⟩,⟨⟨Z576,(R Z4152 u48 48),Z576,Z576⟩,(R (R Z1498 u89 89) u125 125),Z2414,Z3724⟩,⟨Z798,Z1646,Z2687,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4011,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1028,Z1958,Z3052⟩,⟨⟨Z450,Z4088,Z450,Z450⟩,(R u28 Z1291 28),Z2254,Z3505⟩,⟨Z609,(R u126 Z1535 126),(R Z2487 u128 128),Z3789⟩,⟨(R (R Z859 u89 89) u113 113),Z1728,(R (R Z2748 u113 113) u125 125),Z3934⟩⟩,⟨⟨⟨Z186,Z4029,Z186,Z186⟩,Z1101,Z2055,Z3214⟩,⟨⟨Z479,Z4108,Z479,Z479⟩,(R u28 Z1395 28),Z2271,Z3596⟩,⟨Z678,Z1566,(R (R Z2589 u113 113) u122 122),Z3858⟩,⟨Z899,Z1773,Z2806,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3979,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R u37 Z1876 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u71 Z328 71),Z4053,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1193,Z2158,Z3327⟩,⟨⟨Z526,Z4134,Z526,Z526⟩,(R u28 Z1415 28),(R u126 Z2369 126),Z3696⟩,⟨(R u71 Z749 71),Z1601,Z2662,Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3996,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1000,(R u37 Z1910 37),(R u57 Z2956 57)⟩,⟨⟨Z386,Z4071,Z386,Z386⟩,(R u120 Z1227 120),Z2223,Z3410⟩,⟨⟨Z583,Z4159,Z583,Z583⟩,Z1502,Z2462,Z3752⟩,⟨Z803,(R (R Z1658 u92 92) u128 128),(R u120 Z2691 120),Z3920⟩⟩,⟨⟨⟨Z156,Z4017,Z156,Z156⟩,(R Z1070 u69 69),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2259,Z3530⟩,⟨Z644,(R u126 Z1539 126),(R u57 Z2499 57),Z3818⟩,⟨Z875,Z1735,(R u120 Z2780 120),Z3940⟩⟩,⟨⟨⟨Z190,Z4035,Z190,Z190⟩,Z1119,(R u57 Z2067 57),Z3231⟩,⟨⟨Z483,Z4114,Z483,Z483⟩,(R u28 Z1399 28),(R u37 Z2290 37),Z3619⟩,⟨Z690,Z1580,Z2594,Z3862⟩,⟨Z904,Z1817,(R u120 Z2833 120),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,Z952,(R u101 Z1889 101),(R u57 Z2917 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4057,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u120 Z1212 120),(R (R Z2167 u105 105) u122 122),Z3337⟩,⟨⟨Z545,(R Z4140 u48 48),Z545,Z545⟩,Z1470,(R u126 Z2375 126),Z3712⟩,⟨Z770,Z1605,Z2677,Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4001,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1009,(R u101 Z1932 101),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u65 Z415 65),Z4076,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1242 57),Z2231,Z3432⟩,⟨Z594,Z1508,Z2472,Z3776⟩,⟨Z808,(R u37 (R u1 Z1678 1) 37),Z2700,Z3924⟩⟩,⟨⟨⟨Z162,Z4021,Z162,Z162⟩,Z1076,(R u101 (R u71 Z2000 71) 101),(R u126 Z3204 126)⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,(R (R Z1340 u92 92) u122 122),Z2263,Z3569⟩,⟨Z652,(R u126 Z1545 126),Z2563,Z3825⟩,⟨Z882,Z1753,(R u126 (R u120 Z2790 120) 126),Z3944⟩⟩,⟨⟨⟨Z267,Z4039,Z267,Z267⟩,(R u7 Z1148 7),(R u57 Z2080 57),(R Z3237 u59 59)⟩,⟨⟨Z488,(R Z4118 u48 48),Z488,Z488⟩,(R u28 Z1403 28),(R u101 Z2317 101),Z3653⟩,⟨Z702,Z1585,(R u123 Z2638 123),Z3868⟩,⟨Z908,Z1843,(R u120 Z2839 120),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3987,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨Z360,Z4062,Z360,Z360⟩,Z1219,(R Z2191 u59 59),Z3357⟩,⟨⟨(R u28 Z554 28),Z4146,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1475,(R Z2406 u48 48),Z3718⟩,⟨Z791,(R u28 Z1624 28),Z2683,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4007,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1021 u92 92),(R u101 Z1937 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z440,Z4083,Z440,Z440⟩,(R u57 Z1253 57),Z2239,Z3483⟩,⟨(R Z598 u92 92),Z1527,(R Z2482 u128 128),Z3783⟩,⟨Z833,Z1723,Z2722,Z3928⟩⟩,⟨⟨⟨Z182,Z4025,Z182,Z182⟩,Z1094,(R u120 Z2049 120),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,Z1384,Z2267,Z3585⟩,⟨Z670,Z1554,Z2579,Z3837⟩,⟨Z892,Z1760,(R u126 (R u120 Z2794 120) 126),Z3948⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4043 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1165 71),Z2138,Z3271⟩,⟨⟨Z500,Z4122,Z500,Z500⟩,(R u28 Z1407 28),Z2347,Z3661⟩,⟨(R u7 Z723 7),Z1590,Z2647,Z3882⟩,⟨Z915,Z1864,(R u120 Z2889 120),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3973 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,Z930,Z1869,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z321 71),Z4050,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),Z2143,Z3322⟩,⟨⟨Z522,Z4131,Z522,Z522⟩,(R u28 Z1412 28),(R u126 Z2365 126),Z3674⟩,⟨(R u71 Z742 71),Z1597,Z2656,Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3992 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,Z993,(R u101 (R Z1904 u69 69) 101),(R u57 Z2950 57)⟩,⟨⟨(R u71 Z368 71),Z4068,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1224 120),Z2214,Z3386⟩,⟨⟨Z577,Z4153,Z577,Z577⟩,(R (R Z1499 u89 89) u125 125),Z2415,Z3733⟩,⟨Z800,(R (R Z1654 u92 92) u128 128),Z2688,Z3916⟩⟩,⟨⟨⟨Z141,Z4012,Z141,Z141⟩,Z1032,(R u37 (R u7 Z1962 7) 37),(R u28 Z3070 28)⟩,⟨⟨Z451,(R Z4089 u48 48),Z451,Z451⟩,(R u28 Z1302 28),Z2255,Z3506⟩,⟨Z635,(R u126 Z1536 126),(R u57 Z2490 57),Z3791⟩,⟨Z864,Z1729,Z2753,Z3937⟩⟩,⟨⟨⟨Z187,Z4031,Z187,Z187⟩,Z1102,(R u120 Z2056 120),Z3219⟩,⟨⟨Z480,Z4109,Z480,Z480⟩,(R u28 Z1396 28),Z2273,Z3609⟩,⟨Z681,Z1568,(R (R Z2591 u113 113) u122 122),Z3859⟩,⟨Z901,Z1799,Z2817,(R Z3953 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,(R u37 Z1879 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u71 Z330 71),Z4054,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1196,Z2161,Z3331⟩,⟨⟨Z529,Z4135,Z529,Z529⟩,(R u28 Z1418 28),(R u126 Z2371 126),Z3707⟩,⟨(R u71 Z751 71),Z1602,Z2663,Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1002,(R u37 Z1911 37),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z387,(R Z4072 u48 48),Z387,Z387⟩,(R u120 Z1228 120),Z2225,Z3424⟩,⟨⟨Z587,Z4161,Z587,Z587⟩,Z1503,Z2463,Z3756⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),(R u120 Z2692 120),Z3921⟩⟩,⟨⟨⟨Z157,Z4018,Z157,Z157⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57)⟩,⟨⟨Z456,Z4093,Z456,Z456⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2260,Z3534⟩,⟨(R Z646 u69 69),(R u126 Z1541 126),(R u57 Z2503 57),Z3821⟩,⟨Z877,Z1749,(R u126 (R u120 Z2781 120) 126),Z3941⟩⟩,⟨⟨⟨Z261,Z4036,Z261,Z261⟩,Z1124,(R u57 Z2070 57),(R Z3233 u59 59)⟩,⟨⟨Z485,Z4115,Z485,Z485⟩,(R u28 Z1400 28),Z2299,Z3620⟩,⟨Z695,Z1581,(R Z2615 u59 59),Z3863⟩,⟨Z905,Z1818,(R u120 Z2834 120),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3984,(R u65 Z33 65),(R u65 Z33 65)⟩,Z954,(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨⟨Z334,(R Z4058 u48 48),Z334,Z334⟩,Z1213,(R (R Z2168 u105 105) u122 122),Z3338⟩,⟨⟨Z546,Z4141,Z546,Z546⟩,Z1471,Z2382,Z3713⟩,⟨Z772,Z1606,(R u120 Z2678 120),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1017 u92 92),(R u101 Z1933 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u65 Z418 65),Z4078,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1244 57),Z2233,Z3456⟩,⟨(R Z595 u92 92),Z1512,Z2474,Z3778⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z178,Z4022,Z178,Z178⟩,Z1083,Z2011,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z467,Z4101,Z467,Z467⟩,Z1341,Z2264,Z3570⟩,⟨Z658,(R u126 Z1546 126),Z2564,Z3830⟩,⟨Z883,Z1754,(R u120 Z2791 120),Z3945⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4040,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1158 71),Z2117,(R u123 Z3255 123)⟩,⟨⟨Z491,(R Z4119 u48 48),Z491,Z491⟩,(R u28 Z1404 28),(R (R Z2325 u105 105) u125 125),Z3654⟩,⟨Z704,Z1586,Z2639,Z3875⟩,⟨Z910,Z1858,(R u120 Z2841 120),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z362 71),Z4064,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1220,(R Z2193 u59 59),Z3359⟩,⟨⟨Z568,(R Z4147 u48 48),Z568,Z568⟩,Z1476,Z2409,Z3719⟩,⟨Z794,Z1630,(R u120 Z2684 120),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4008,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1022 u92 92),(R u101 Z1939 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z441,Z4084,Z441,Z441⟩,(R u57 Z1254 57),Z2243,Z3500⟩,⟨Z599,(R u126 Z1530 126),(R Z2484 u128 128),Z3784⟩,⟨(R u65 Z840 65),Z1724,(R u101 Z2729 101),Z3929⟩⟩,⟨⟨⟨Z183,Z4026,Z183,Z183⟩,Z1095,(R u120 Z2051 120),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨Z476,Z4105,Z476,Z476⟩,(R u123 Z1386 123),Z2268,Z3586⟩,⟨Z673,Z1557,Z2580,Z3839⟩,⟨Z894,Z1761,(R u126 Z2796 126),Z3949⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4044,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1167 71),Z2139,Z3317⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,(R u28 Z1408 28),(R (R Z2353 u48 48) u62 62),Z3663⟩,⟨(R u71 Z733 71),Z1591,Z2649,Z3883⟩,⟨Z917,Z1865,(R u120 Z2897 120),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3975,(R u65 Z21 65),(R u65 Z21 65)⟩,Z938,Z1870,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u71 Z322 71),Z4051,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1177,Z2154,Z3324⟩,⟨⟨Z523,Z4132,Z523,Z523⟩,(R u28 Z1413 28),Z2366,Z3689⟩,⟨(R u71 Z745 71),Z1598,Z2657,Z3896⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3993,(R u65 Z65 65),(R u65 Z65 65)⟩,Z997,(R u37 Z1908 37),(R u57 Z2954 57)⟩,⟨⟨(R u71 Z369 71),Z4069,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1225,(R u123 Z2216 123),Z3388⟩,⟨⟨Z579,Z4155,Z579,Z579⟩,Z1500,Z2418,Z3735⟩,⟨Z801,(R (R Z1655 u92 92) u128 128),Z2689,Z3918⟩⟩,⟨⟨⟨Z153,Z4014,Z153,Z153⟩,Z1054,(R u37 (R u7 Z1971 7) 37),(R u28 Z3071 28)⟩,⟨⟨Z452,(R Z4090 u48 48),Z452,Z452⟩,Z1313,Z2256,Z3508⟩,⟨Z637,Z1537,(R u57 Z2493 57),Z3792⟩,⟨Z871,Z1732,Z2760,Z3938⟩⟩,⟨⟨⟨Z188,Z4033,Z188,Z188⟩,Z1104,(R u120 Z2057 120),Z3220⟩,⟨⟨Z481,Z4111,Z481,Z481⟩,(R u28 Z1397 28),Z2276,Z3613⟩,⟨Z684,Z1569,(R (R Z2592 u113 113) u122 122),Z3860⟩,⟨Z902,Z1813,Z2824,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R u37 Z1880 37),(R u57 Z2915 57)⟩,⟨⟨(R u71 Z331 71),Z4055,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1209,(R (R Z2164 u105 105) u122 122),Z3334⟩,⟨⟨Z538,Z4137,Z538,Z538⟩,Z1447,(R u126 Z2372 126),Z3708⟩,⟨Z758,Z1603,Z2667,Z3902⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3999,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1003,(R u37 Z1913 37),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u1 Z389 1),Z4073,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1229,Z2226,Z3425⟩,⟨⟨Z590,Z4166,Z590,Z590⟩,Z1505,Z2465,Z3763⟩,⟨Z805,(R u37 (R u1 Z1672 1) 37),Z2693,Z3922⟩⟩,⟨⟨⟨Z160,Z4019,Z160,Z160⟩,(R Z1073 u69 69),(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57)⟩,⟨⟨Z457,Z4094,Z457,Z457⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2261,Z3563⟩,⟨(R Z647 u69 69),(R u126 Z1542 126),Z2541,Z3823⟩,⟨Z879,Z1751,(R u126 Z2784 126),Z3942⟩⟩,⟨⟨⟨Z262,Z4037,Z262,Z262⟩,Z1128,(R u57 Z2074 57),(R Z3234 u59 59)⟩,⟨⟨Z486,Z4116,Z486,Z486⟩,(R u28 Z1401 28),(R u101 Z2304 101),Z3632⟩,⟨Z697,Z1582,(R Z2618 u59 59),Z3864⟩,⟨Z906,Z1839,(R u120 Z2836 120),Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3985,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z964,(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z341 7),Z4059,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u120 Z1215 120),(R Z2169 u122 122),Z3339⟩,⟨⟨Z548,Z4142,Z548,Z548⟩,Z1472,Z2394,Z3715⟩,⟨Z787,(R u28 Z1613 28),(R u120 Z2679 120),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1018 u92 92),(R u101 Z1934 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u65 Z424 65),Z4079,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1245 57),Z2237,Z3458⟩,⟨(R Z596 u92 92),Z1514,Z2476,Z3780⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z179,Z4023,Z179,Z179⟩,Z1086,Z2024,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z469,Z4102,Z469,Z469⟩,(R u28 Z1343 28),Z2265,Z3581⟩,⟨Z659,Z1547,Z2565,Z3833⟩,⟨Z884,Z1755,(R u120 Z2792 120),Z3946⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4041,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1161 71),Z2119,Z3257⟩,⟨⟨Z493,Z4120,Z493,Z493⟩,(R u28 Z1405 28),Z2329,Z3656⟩,⟨Z705,Z1588,(R u123 Z2640 123),Z3880⟩,⟨Z911,Z1860,Z2858,Z3964⟩⟩⟩,⟨⟨⟨⟨Z61,Z3989,Z61,Z61⟩,(R u28 Z972 28),(R u101 Z1898 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u71 Z365 71),Z4065,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1221 120),(R Z2194 u59 59),Z3382⟩,⟨⟨Z573,(R Z4148 u48 48),Z573,Z573⟩,(R (R Z1495 u89 89) u125 125),Z2411,Z3721⟩,⟨Z796,Z1634,(R u120 Z2685 120),Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4009,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,(R u101 Z1940 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z446,Z4086,Z446,Z446⟩,Z1288,Z2250,Z3501⟩,⟨Z602,Z1531,(R Z2485 u128 128),Z3786⟩,⟨(R u65 Z843 65),Z1726,(R u101 Z2736 101),Z3930⟩⟩,⟨⟨⟨Z184,(R Z4027 u48 48),Z184,Z184⟩,Z1097,Z2052,Z3211⟩,⟨⟨Z477,Z4106,Z477,Z477⟩,(R u123 Z1387 123),Z2269,Z3589⟩,⟨Z675,Z1560,Z2583,Z3840⟩,⟨Z895,Z1763,(R u126 Z2797 126),Z3950⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4045,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),Z2140,Z3318⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,(R u28 Z1409 28),Z2356,Z3665⟩,⟨(R u71 Z736 71),Z1592,Z2650,Z3884⟩,⟨Z921,Z1866,(R u120 Z2898 120),Z3970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862554 ok1862554)
