import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2373542 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528793629) (lf 69823350956079) (lf 141302345441441)) (node (node (lf 95118293049477) (lf 16912449543) (lf 95118293049477) (lf 95118293049477)) (lf 100617059360931) (lf 117111747289221) (lf 137455463973042)) (node (node (lf 99516339626131) (lf 11543371820) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 14430150867) (lf 3187075)) (node (node (lf 10404368998033204142098) (lf 1695811) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565532897432) (lf 68725987057755) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (lf 87046201075363972919820304) (lf 140200686117047) (lf 1925227)) (node (node (lf 1695919) (lf 117657945423896) (lf 1695919) (lf 1695919)) (lf 10994736881380318601250) (lf 1679555) (lf 16980599003)) (node (node (lf 30238247673875) (lf 13893009460) (lf 30238247673875) (lf 30238247673875)) (lf 105564995944592) (lf 121510599237781) (lf 3195149)) (node (node (lf 15944730714125) (lf 647240) (lf 15944730714125) (lf 15944730714125)) (lf 9224227823600260169882) (lf 123709890928845) (lf 3375425))) (node (node (node (lf 188423) (lf 10200743943) (lf 188423) (lf 188423)) (lf 1335331) (lf 1581121) (lf 13429788191944845393964)) (node (node (lf 7674638256168252833928) (lf 13892812828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90671650296583557193433100) (lf 14027432133) (lf 141304224653533)) (node (node (lf 118209782145171) (lf 123157516910646) (lf 118209782145171) (lf 118209782145171)) (lf 103915996995749) (lf 122610110881943) (lf 3424537)) (node (node (lf 121506840682645) (lf 983119) (lf 121506840682645) (lf 121506840682645)) (lf 68723839311901) (lf 69825498701911) (lf 3162443))) (node (node (node (lf 84122371432581) (lf 1105987) (lf 84122371432581) (lf 84122371432581)) (lf 24741763391493) (lf 141300197695665) (lf 140203773485231)) (node (node (lf 1220629) (lf 647208) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 1712335) (lf 141304358887615)) (node (node (lf 101715094462613) (lf 138550948364346) (lf 101715094462613) (lf 101715094462613)) (lf 170427993604118) (lf 1794139) (lf 3211559)) (node (node (lf 6375596055) (lf 15033303136) (lf 6375596055) (lf 6375596055)) (lf 139101174472877) (lf 9371950412022486253726) (lf 3490139)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 18143888220177) (lf 69823216705591) (lf 9445746397716005126304)) (node (node (lf 918820095555379332) (lf 10200875032) (lf 918820095555379332) (lf 918820095555379332)) (lf 819750800901554310) (lf 12027628456416746422278) (lf 1024085)) (node (node (lf 99516339658901) (lf 123156845821996) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 14430134419) (lf 3293443)) (node (node (lf 102814874558611) (lf 14228676692) (lf 102814874558611) (lf 102814874558611)) (lf 1414164371881811994) (lf 53332555767837) (lf 3408183))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (lf 123705863954585) (lf 105015911309471) (lf 15906726059)) (node (node (lf 3288473609) (lf 138548666662936) (lf 3288473609) (lf 3288473609)) (lf 102815948431523) (lf 1925327) (lf 17114816699)) (node (node (lf 47832447000599) (lf 12080513076) (lf 47832447000599) (lf 47832447000599)) (lf 12148170899) (lf 990910679573217428) (lf 3260687)) (node (node (lf 85835946946058649289785356) (lf 15033172040) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026781) (lf 123709890863261) (lf 3506497))) (node (node (node (lf 1237127) (lf 327687) (lf 1237127) (lf 1237127)) (lf 1306066984232058915) (lf 1441187619047702576) (lf 16980484301)) (node (node (lf 1812127763) (lf 10469900316) (lf 1812127763) (lf 1812127763)) (lf 130303739125925) (lf 14832738501) (lf 1153060609606910172)) (node (node (lf 7896026205551489900678) (lf 139650191573046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103916265447573) (lf 9076798002144061571222) (lf 3195163)) (node (node (lf 8117288054694580748428) (lf 17046683727) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187757) (lf 69825364418591) (lf 3342667))) (node (node (node (lf 1155085) (lf 1695751) (lf 1155085) (lf 1155085)) (lf 11611185315) (lf 9445602263833815416992) (lf 1657386792662171728)) (node (node (lf 29139004465171) (lf 15033172008) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 1712209) (lf 9445881521099197104318)) (node (node (lf 119309428007061) (lf 12885491776) (lf 119309428007061) (lf 119309428007061)) (lf 135802505339063) (lf 14967087323) (lf 3408169)) (node (node (lf 10805829783) (lf 983152) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 1585320401457348688) (lf 3277151)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (lf 53328528777233) (lf 69823216672799) (lf 1613989)) (node (node (lf 1187975) (lf 102264782405656) (lf 1187975) (lf 1187975)) (lf 1333088032240467976) (lf 1477224663142154308) (lf 17114783959)) (node (node (lf 117110136316053) (lf 139649520484396) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446953) (lf 51132995510293) (lf 3424517)) (node (node (lf 120409073901723) (lf 15033983072) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648923) (lf 51132995575837) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (lf 123705863938201) (lf 140200551833775) (lf 1126030764565946538)) (node (node (lf 82209907429036952849055752) (lf 98966515908636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129205167055019) (lf 1053962173398220994) (lf 2072701)) (node (node (lf 84023517438318590189256710) (lf 102266795671606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824099) (lf 1761367) (lf 3457297)) (node (node (lf 85837127663781805736230924) (lf 17046683720) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064438813) (lf 139103053717661) (lf 3227973))) (node (node (node (lf 22541666164741) (lf 12080021511) (lf 22541666164741) (lf 22541666164741)) (lf 11476983971) (lf 1441187618913386528) (lf 1135037413930401964)) (node (node (lf 12013707411) (lf 11543085096) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488486564) (lf 14832738445) (lf 1153060608667254972)) (node (node (lf 13745439023113) (lf 12482838586) (lf 13745439023113) (lf 13745439023113)) (lf 846777897163571348) (lf 123709622509781) (lf 3391773)) (node (node (lf 8117414157133615890572) (lf 14227996756) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665309) (lf 140202833862875) (lf 3211601))) (node (node (node (lf 24740957888517) (lf 14228185172) (lf 24740957888517) (lf 24740957888517)) (lf 11611185285) (lf 1630403) (lf 1657386792661942320)) (node (node (lf 29138736029701) (lf 17046683688) (lf 29138736029701) (lf 29138736029701)) (lf 16040452267) (lf 62128917192777) (lf 141304359002305)) (node (node (lf 7969714099905612644488) (lf 117660629778496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076626847213796245654) (lf 14967070931) (lf 3522857)) (node (node (lf 12819095707) (lf 17046683768) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 1585320401323032608) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (lf 53330676293657) (lf 106115691405471) (lf 1958055)) (node (node (lf 1302663) (lf 10201137176) (lf 1302663) (lf 1302663)) (lf 32438747504683) (lf 1477224663142137864) (lf 16577650871)) (node (node (lf 117110136283269) (lf 12080144436) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 121510330785989) (lf 3547567)) (node (node (lf 981886983952629915) (lf 1597560) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227824150620029098) (lf 139103322218715) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (lf 123705863905425) (lf 9371810785588751548574) (lf 68727060930637)) (node (node (lf 14026940557) (lf 10469531676) (lf 14026940557) (lf 14026940557)) (lf 1053944579064430763) (lf 7315529805) (lf 141304224768189)) (node (node (lf 118207768879251) (lf 12214460470) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136010772) (lf 188022327394326) (lf 3277079)) (node (node (lf 103914386186389) (lf 15033172047) (lf 103914386186389) (lf 103914386186389)) (lf 35738221977629) (lf 9298167940976811278492) (lf 3375433))) (node (node (node (lf 40133852274697) (lf 12483354682) (lf 40133852274697) (lf 40133852274697)) (lf 1351717) (lf 141300197744801) (lf 69826438324271)) (node (node (lf 14161207443) (lf 12885426216) (lf 14161207443) (lf 14161207443)) (lf 3288719399) (lf 663631) (lf 210015244501054)) (node (node (lf 1261021641035644936) (lf 117660227125306) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1499191) (lf 123159866687700) (lf 3522847)) (node (node (lf 6375612447) (lf 123159664394326) (lf 6375612447) (lf 6375612447)) (lf 139100906021021) (lf 140202699612375) (lf 3424599))) (node (node (node (lf 9887797121270329483268) (lf 917511) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 30239321546787) (lf 46734143692805) (lf 2023603)) (node (node (lf 46731190509573) (lf 105564659515436) (lf 46731190509573) (lf 46731190509573)) (lf 1450033) (lf 101553901283135817486237712) (lf 141304291885248)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 16846119067) (lf 3375405)) (node (lf 14966841503) (lf 69823350956091) (lf 141302345474265) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3260783) (lf 1106053) (lf 1106053)) (lf 35736342749209) (lf 69823350956063) (lf 9445746397716005191888)) (node (node (lf 112710479093893) (lf 16912539772) (lf 112710479093893) (lf 112710479093893)) (lf 11745419427) (lf 14295801989) (lf 1024121)) (node (node (lf 117108525670547) (lf 13892943916) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446959) (lf 14698586323) (lf 3195139)) (node (node (lf 10404369013426501148690) (lf 1597519) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105565532881048) (lf 53332555816989) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (lf 88521357631641) (lf 140200686117039) (lf 7449976939)) (node (node (lf 927837191354318982) (lf 123155503644696) (lf 927837191354318982) (lf 927837191354318982)) (lf 96218878664867) (lf 1794253) (lf 16980598971)) (node (node (lf 47830433718291) (lf 116560312827956) (lf 47830433718291) (lf 47830433718291)) (lf 12282405043) (lf 119311307415701) (lf 3162383)) (node (node (lf 51129237069845) (lf 1695816) (lf 51129237069845) (lf 51129237069845)) (lf 1548349) (lf 139103322218709) (lf 3408193))) (node (node (node (lf 319495) (lf 10201653272) (lf 319495) (lf 319495)) (lf 2617548835) (lf 35738356260913) (lf 16980484331)) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (lf 90673421238059478307651620) (lf 14832771277) (lf 141304224653501)) (node (node (lf 118209782210711) (lf 12214730806) (lf 118209782210711) (lf 118209782210711)) (lf 103915996995733) (lf 122609976631447) (lf 3473689)) (node (node (lf 121508719763613) (lf 1695864) (lf 121508719763613) (lf 121508719763613)) (lf 33538661785629) (lf 53332690001951) (lf 3195211))) (node (node (node (lf 79174032212100) (lf 1597575) (lf 79174032212100) (lf 79174032212100)) (lf 29139809902597) (lf 141300197695649) (lf 17114718383)) (node (node (lf 15944596496403) (lf 1695784) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 1695943) (lf 9445881521099734106334)) (node (node (lf 119307280507029) (lf 139650460008506) (lf 119307280507029) (lf 119307280507029)) (lf 1396149973036613654) (lf 6376104027) (lf 3227943)) (node (node (lf 6375858207) (lf 15033368672) (lf 6375858207) (lf 6375858207)) (lf 139101174472861) (lf 1843297) (lf 3195229)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (lf 35736342732825) (lf 69823216705583) (lf 9445746396616225063072)) (node (node (lf 918828891648401540) (lf 94568200896536) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786663433) (lf 12027664488512300269574) (lf 1024053)) (node (node (lf 117108525703317) (lf 11543642156) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 14698569875) (lf 3326211)) (node (node (lf 120407060603027) (lf 14362001475) (lf 120407060603027) (lf 120407060603027)) (lf 1414164371814563866) (lf 68725987057741) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (lf 123708011454623) (lf 140200551866551) (lf 16846282987)) (node (node (lf 5435957257) (lf 139648178307096) (lf 5435957257) (lf 5435957257)) (lf 129204227498147) (lf 1794243) (lf 16846250171)) (node (node (lf 30238650327059) (lf 12080578612) (lf 30238650327059) (lf 30238650327059)) (lf 12550856883) (lf 972894631594852500) (lf 3293455)) (node (node (lf 85837127663781805736280084) (lf 917576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311931) (lf 139103322218653) (lf 3522881))) (node (node (node (lf 1368199) (lf 1105960) (lf 1368199) (lf 1368199)) (lf 11208532131) (lf 1441187619047702560) (lf 16980484269)) (node (node (lf 1234000593027235859) (lf 10469965852) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 97318390243469) (lf 15906480325) (lf 1153060609606910140)) (node (node (lf 7896026205551422750854) (lf 105565599039546) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101716973625493) (lf 9076770979996205891734) (lf 3244315)) (node (node (lf 8117414157133615939732) (lf 17047347326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 105784551419033653416149022) (lf 3440973))) (node (node (node (lf 24740152582149) (lf 1105999) (lf 24740152582149) (lf 24740152582149)) (lf 12148056227) (lf 565315) (lf 1657386792662171696)) (node (node (lf 15944596496389) (lf 917544) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 53331750395977) (lf 9445881518900173848766)) (node (node (lf 119309428072601) (lf 12885549120) (lf 119309428072601) (lf 119309428072601)) (lf 7010591510958326464662) (lf 14832853203) (lf 3424553)) (node (node (lf 12819112095) (lf 16912449648) (lf 12819112095) (lf 12819112095)) (lf 139100905906333) (lf 1585320401457348640) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (lf 53330676293661) (lf 96114251522628260181950494) (lf 15906414757)) (node (node (lf 1302673) (lf 105563317338136) (lf 1302673) (lf 1302673)) (lf 1333091880732508168) (lf 12101424440460528091144) (lf 17114783927)) (node (node (lf 99516339626117) (lf 100067638165556) (lf 99516339626117) (lf 99516339626117)) (lf 62125695639569) (lf 1531274456545656852) (lf 3449251)) (node (node (lf 120409073868947) (lf 917571) (lf 120409073868947) (lf 120409073868947)) (lf 105015911276699) (lf 68725718491165) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (lf 123705863938193) (lf 140200551833759) (lf 1941613)) (node (node (lf 9731940489) (lf 100066027552796) (lf 9731940489) (lf 9731940489)) (lf 129205167022243) (lf 1679437) (lf 1711436585126035516)) (node (node (lf 84023517546408279781031942) (lf 105565330604086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824083) (lf 52232641372183) (lf 3490065)) (node (node (lf 88521223397525) (lf 14227767375) (lf 88521223397525) (lf 88521223397525)) (lf 68723570860077) (lf 139103053652125) (lf 3211591))) (node (node (node (lf 40133852209157) (lf 12080701492) (lf 40133852209157) (lf 40133852209157)) (lf 12013854883) (lf 106115691421881) (lf 1957999)) (node (node (lf 14161191059) (lf 12080021544) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488486540) (lf 15906480269) (lf 2089087)) (node (node (lf 18143619751945) (lf 12482895930) (lf 18143619751945) (lf 18143619751945)) (lf 828761849185206420) (lf 119311441764505) (lf 3522845)) (node (node (lf 1302559) (lf 14228062292) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 123710025195679) (lf 3375445))) (node (node (node (lf 42334217674757) (lf 14362402902) (lf 42334217674757) (lf 42334217674757)) (lf 12148056197) (lf 1728707) (lf 1657386792527724592)) (node (node (lf 46730922074117) (lf 98967589650476) (lf 46730922074117) (lf 46730922074117)) (lf 12819226791) (lf 53331750363153) (lf 141304358772929)) (node (node (lf 7969822190145161576596) (lf 123158187999296) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653869361651826838) (lf 16846151899) (lf 3244331)) (node (node (lf 14966579355) (lf 139654889193596) (lf 14966579355) (lf 14966579355)) (lf 35738356244535) (lf 123710025212121) (lf 3440993)))) (node (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (lf 53330676293649) (lf 140200686117051) (lf 2023591)) (node (node (lf 1433735) (lf 10201194520) (lf 1433735) (lf 1433735)) (lf 32438613270563) (lf 876621) (lf 3080313)) (node (node (lf 6641530511650192507012) (lf 13087703092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105564995961004) (lf 121510330785941) (lf 3383707)) (node (node (lf 981886983952621714) (lf 16912449603) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227824150620029082) (lf 139103053766869) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454617) (lf 9371810785588751483038) (lf 68727060930605)) (node (node (lf 10805715081) (lf 13087506460) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 7315497029) (lf 139105067180253)) (node (node (lf 100615985504407) (lf 13893025846) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447603) (lf 1540282755446259734) (lf 3326231)) (node (node (lf 121506572230805) (lf 15034081376) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311925) (lf 1826911) (lf 3424585))) (node (node (node (lf 40134926016521) (lf 12885426183) (lf 40134926016521) (lf 40134926016521)) (lf 24741763391523) (lf 106115557171377) (lf 13503521126143666798638)) (node (node (lf 12013756563) (lf 548904) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 647239) (lf 1720444884026638398)) (node (node (lf 1261025489527685128) (lf 123157785346106) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 34638307581975) (lf 119311374647448) (lf 3178785)) (node (node (lf 2080595991) (lf 14362214486) (lf 2080595991) (lf 2080595991)) (lf 106115557138605) (lf 8265145767599913156766) (lf 3490135))) (node (node (node (lf 86321394720901) (lf 1106032) (lf 86321394720901) (lf 86321394720901)) (lf 30239724216359) (lf 46734412128261) (lf 2056403)) (node (node (lf 86321931657363) (lf 11543273516) (lf 86321931657363) (lf 86321931657363)) (lf 26941189365801) (lf 123159329751244) (lf 141304291655872)) (node (node (lf 32437673631771) (lf 139650862661696) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719513) (lf 9224371956933029675162) (lf 3391789)) (node (lf 1318945) (lf 35738356211759) (lf 141302345474257) (lf 3539297))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 53328528793625) (lf 34638576148527) (lf 8302034753247350751392)) (node (node (lf 112711552835717) (lf 17046757502) (lf 112711552835717) (lf 112711552835717)) (lf 12282290339) (lf 954875284410613892) (lf 991317)) (node (node (lf 117110136283283) (lf 116559775957036) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 14295916691) (lf 3227907)) (node (node (lf 87421711769747) (lf 1695939) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 51133398294557) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (lf 123705863954589) (lf 140200686117023) (lf 7449960491)) (node (node (lf 1187857) (lf 10201464856) (lf 1187857) (lf 1187857)) (lf 102816082665643) (lf 1925325) (lf 17114816747)) (node (node (lf 30238650343447) (lf 117659824472116) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 121510330671253) (lf 3211535)) (node (node (lf 51129505521685) (lf 14227767368) (lf 51129505521685) (lf 51129505521685)) (lf 35738222026805) (lf 123709890928797) (lf 3440961))) (node (node (node (lf 581639) (lf 10469212167) (lf 581639) (lf 581639)) (lf 2885984291) (lf 35738356260897) (lf 15906726061)) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (lf 90673421238059478307651596) (lf 15906513101) (lf 141304224522429)) (node (node (lf 6715326495144419672198) (lf 12214796342) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 99517816152213) (lf 9076798002144061571270) (lf 3490073)) (node (node (lf 121506572181645) (lf 16912449615) (lf 121506572181645) (lf 121506572181645)) (lf 68723570745373) (lf 69825498701855) (lf 3244363))) (node (node (node (lf 83572078723204) (lf 589831) (lf 83572078723204) (lf 83572078723204)) (lf 10773132750418740527108) (lf 9445602264933595545760) (lf 1144045712696787118)) (node (node (lf 29138736029715) (lf 14227767336) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 1827023) (lf 9445881521099734106302)) (node (node (lf 119307817394327) (lf 12885450816) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091751) (lf 6376087579) (lf 3309863)) (node (node (lf 86441664369572614550798358) (lf 138553498501216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103915996946589) (lf 53332690051153) (lf 3211615)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (lf 53328528777241) (lf 69823216705567) (lf 1941701)) (node (node (lf 918828892453707908) (lf 98966247473176) (lf 918828892453707908) (lf 918828892453707908)) (lf 1333091880732508196) (lf 963883583311200390) (lf 696373)) (node (node (lf 99516071190661) (lf 11543707692) (lf 99516071190661) (lf 99516071190661)) (lf 62125695672337) (lf 8043744303020015894674) (lf 3350935)) (node (node (lf 120409073885339) (lf 14362894422) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559987) (lf 53332555702301) (lf 3473719))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (lf 88521223381137) (lf 140200551866543) (lf 16040943787)) (node (node (lf 5436088337) (lf 10469310492) (lf 5436088337) (lf 5436088337)) (lf 129205167038635) (lf 1925315) (lf 16846119099)) (node (node (lf 47832446984211) (lf 138550545711156) (lf 47832446984211) (lf 47832446984211)) (lf 12282388643) (lf 990909030104334484) (lf 3326223)) (node (node (lf 85837127663781805736280076) (lf 983112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 33539064504365) (lf 139103053717709) (lf 3547567))) (node (node (node (lf 1630343) (lf 11543085063) (lf 1630343) (lf 1630343)) (lf 11476967587) (lf 11806208975238779502624) (lf 15906480301)) (node (node (lf 10134659219) (lf 138548935098396) (lf 10134659219) (lf 10134659219)) (lf 130303739076749) (lf 13758931085) (lf 1153060609606779068)) (node (node (lf 1253401) (lf 12482797626) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 9076798002144061472918) (lf 3277083)) (node (node (lf 8117414157133615939724) (lf 117661971955796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 105785658223678075989245982) (lf 3457357))) (node (node (node (lf 24740957921293) (lf 1695879) (lf 24740957921293) (lf 24740957921293)) (lf 99517413499013) (lf 581699) (lf 13577312605488510795824)) (node (node (lf 29139004497941) (lf 983080) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 62127843418185) (lf 9408965512754617893054)) (node (node (lf 119309428007049) (lf 13893107776) (lf 119309428007049) (lf 119309428007049)) (lf 9076653869361651925158) (lf 16846135515) (lf 3457321)) (node (node (lf 14966595743) (lf 17046683760) (lf 14966595743) (lf 14966595743)) (lf 7084401006900703232156) (lf 12986944728738600452128) (lf 3342687)))) (node (node (node (node (lf 873787397950718084) (lf 3506545) (lf 873787397950718084) (lf 873787397950718084)) (lf 35736342700049) (lf 106115691405495) (lf 15839297700)) (node (node (lf 1433745) (lf 10201096216) (lf 1433745) (lf 1433745)) (lf 1333091880732491784) (lf 1477220814650114056) (lf 2023639)) (node (node (lf 117108525670533) (lf 102266661453876) (lf 117108525670533) (lf 117108525670533)) (lf 62126769446929) (lf 121510599237843) (lf 3482023)) (node (node (lf 837756402579759250) (lf 1597552) (lf 837756402579759250) (lf 837756402579759250)) (lf 102816351084699) (lf 105181121517887267174711324) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (lf 123708011454621) (lf 7084410014100092207262) (lf 62129722712109)) (node (node (lf 10805715085) (lf 102265050841116) (lf 10805715085) (lf 10805715085)) (lf 837765199746654370) (lf 5436448837) (lf 141304224768237)) (node (node (lf 87421443301523) (lf 13087719478) (lf 87421443301523) (lf 87421443301523)) (lf 6863008549520194945170) (lf 188022797295686) (lf 3424531)) (node (node (lf 103914654638235) (lf 14228774996) (lf 103914654638235) (lf 103914654638235)) (lf 68723570860061) (lf 9298167940976811344076) (lf 3227975))) (node (node (node (lf 40134925950981) (lf 12214919222) (lf 40134925950981) (lf 40134925950981)) (lf 12013887651) (lf 141300197744829) (lf 69826572574827)) (node (node (lf 10403111059) (lf 12214255656) (lf 10403111059) (lf 10403111059)) (lf 8707709974640019669132) (lf 8707854109071898083468) (lf 210015244632158)) (node (node (lf 10330320810210796666888) (lf 13893058618) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846776247694688404) (lf 123709622509721) (lf 3359007)) (node (node (lf 2214846487) (lf 138552693194836) (lf 2214846487) (lf 2214846487)) (lf 103916399599773) (lf 140202833862871) (lf 3391829))) (node (node (node (lf 42334217805837) (lf 15033171975) (lf 42334217805837) (lf 42334217805837)) (lf 810742502000967812) (lf 1613893) (lf 2056439)) (node (node (lf 46732801155093) (lf 100067101294636) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 62127843385361) (lf 141304224555201)) (node (node (lf 7969822186296669536392) (lf 12885819456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076653868811560468630) (lf 14967070875) (lf 3309867)) (node (lf 12819095703) (lf 35738356244527) (lf 141302345490653) (lf 3473761)))) (node (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (lf 87045020344130017658339344) (lf 106115691372719) (lf 1630375)) (node (node (lf 1433759) (lf 13892780056) (lf 1433759) (lf 1433759)) (lf 58827831877675) (lf 12175328519692063703106) (lf 17114833147)) (node (node (lf 7822122132367603810436) (lf 12080185396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318457409680) (lf 117112149942421) (lf 3178761)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 9224227824150619963546) (lf 121510733455517) (lf 3277119))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (lf 123708011454609) (lf 9371810785588483047582) (lf 62129722466349)) (node (node (lf 11879587985) (lf 10469572636) (lf 11879587985) (lf 11879587985)) (lf 1417261) (lf 6241755149) (lf 139105067180221)) (node (node (lf 118208171548823) (lf 116560447045686) (lf 118208171548823) (lf 118208171548823)) (lf 101716973740197) (lf 119311441748167) (lf 3375385)) (node (node (lf 103914386186381) (lf 917583) (lf 103914386186381) (lf 103914386186381)) (lf 35738221912093) (lf 53332690034775) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 12886007872) (lf 40134926082057) (lf 40134926082057)) (lf 29139809902627) (lf 106115557171361) (lf 13503584176538449985582)) (node (node (lf 14161240211) (lf 1597480) (lf 14161240211) (lf 14161240211)) (lf 7449485359) (lf 778319) (lf 1720444884026638398)) (node (node (lf 1261025489527668744) (lf 12483166266) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170428463505446) (lf 123159866687640) (lf 3391779)) (node (node (lf 6375596059) (lf 14362280022) (lf 6375596059) (lf 6375596059)) (lf 106115557138589) (lf 9371954918371161129118) (lf 3539287))) (node (node (node (lf 95118293082253) (lf 983047) (lf 95118293082253) (lf 95118293082253)) (lf 10846892702916925472774) (lf 11953868503918561476612) (lf 2056371)) (node (node (lf 99516071190675) (lf 13087637548) (lf 99516071190675) (lf 99516071190675)) (lf 62125695688749) (lf 114912791199888) (lf 141304157438144)) (node (node (lf 32437539397651) (lf 589891) (lf 32437539397651) (lf 32437539397651)) (lf 106115288703129) (lf 1810525) (lf 3522861)) (node (lf 18144022470681) (lf 35738356211743) (lf 141302345474209) (lf 3178861))))) (node (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 53330676293663) (lf 34638576148511) (lf 9445746397716005191840)) (node (node (lf 112711552966797) (lf 85772107743256) (lf 112711552966797) (lf 112711552966797)) (lf 12282355879) (lf 1630279) (lf 991285)) (node (node (lf 86321931657349) (lf 117659287601196) (lf 86321931657349) (lf 86321931657349)) (lf 26941055115281) (lf 14698602707) (lf 3252619)) (node (node (lf 102815008792731) (lf 14227767363) (lf 102815008792731) (lf 102815008792731)) (lf 1414164371881812010) (lf 53332555767885) (lf 3359031))) (node (node (node (lf 78582687194285503361908741) (lf 3187075) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677910169) (lf 105015911309487) (lf 16040960235)) (node (node (lf 1140957193) (lf 10201530392) (lf 1140957193) (lf 1140957193)) (lf 129204361732267) (lf 1794255) (lf 17114816731)) (node (node (lf 47830836387863) (lf 123157382692916) (lf 47830836387863) (lf 47830836387863)) (lf 12148170915) (lf 990910679573217476) (lf 3244303)) (node (node (lf 51129237020685) (lf 14362001480) (lf 51129237020685) (lf 51129237020685)) (lf 35738222026797) (lf 139103322218701) (lf 3473729))) (node (node (node (lf 1122439) (lf 10470088732) (lf 1122439) (lf 1122439)) (lf 2886000675) (lf 11806208975238779502624) (lf 139104127639725)) (node (node (lf 1812111379) (lf 123155772080156) (lf 1812111379) (lf 1812111379)) (lf 90673421238059478307602444) (lf 14027432077) (lf 139104127525053)) (node (node (lf 7895918115861830975622) (lf 138550679928886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447589) (lf 8191327264458147414166) (lf 3522841)) (node (node (lf 6936696433977169445004) (lf 16913129596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187765) (lf 69825364451415) (lf 3293515))) (node (node (node (lf 83572548509830) (lf 1105992) (lf 83572548509830) (lf 83572548509830)) (lf 99517413499043) (lf 9445602264933327044768) (lf 62129856946257)) (node (node (lf 46730922074131) (lf 14362001448) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 1958095) (lf 9445881521099733975230)) (node (node (lf 119309428007063) (lf 13087801408) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091735) (lf 1558297154291458074) (lf 3375401)) (node (node (lf 10805829787) (lf 139653010145376) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 53332689952801) (lf 3244383)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 35736342732817) (lf 69823216672815) (lf 1941669)) (node (node (lf 9961593105864873607174) (lf 100065759117336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10920688686960707141640) (lf 44535120437257) (lf 2089207)) (node (node (lf 117108257235077) (lf 138550008840236) (lf 117108257235077) (lf 117108257235077)) (lf 35737416572945) (lf 1744981) (lf 3391749)) (node (node (lf 102815008776339) (lf 15033172035) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559979) (lf 68725987057693) (lf 3506487))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (lf 106113677893785) (lf 140200551866527) (lf 16846250155)) (node (node (lf 5436219409) (lf 94568469331996) (lf 5436219409) (lf 5436219409)) (lf 102816082649251) (lf 1925339) (lf 9372081034554964132026)) (node (node (lf 47832447049751) (lf 139650057355316) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 990910679573102740) (lf 3375377)) (node (node (lf 85837127663780156267462668) (lf 16912449608) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 33539064504349) (lf 121510330736797) (lf 3178821))) (node (node (node (lf 1122313) (lf 11543830572) (lf 1122313) (lf 1122313)) (lf 12013838499) (lf 1441187619047604256) (lf 139104127393965)) (node (node (lf 10403094675) (lf 139648446742556) (lf 10403094675) (lf 10403094675)) (lf 6936768500368374268044) (lf 15906611405) (lf 1139548160517701820)) (node (node (lf 18143619768341) (lf 13087752250) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571364) (lf 9076798001593970114710) (lf 3326235)) (node (node (lf 8117414155484147122316) (lf 123159530176596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399665325) (lf 123710025195735) (lf 3178833))) (node (node (node (lf 42334217707533) (lf 14227767303) (lf 42334217707533) (lf 42334217707533)) (lf 12148121765) (lf 1614019) (lf 13577312605488510795824)) (node (node (lf 46731190542357) (lf 16912449576) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 62128917192781) (lf 141304359002337)) (node (node (lf 6789122479188201341064) (lf 116561118134336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653869361651925142) (lf 14832853147) (lf 3506473)) (node (node (lf 10671579287) (lf 16912449656) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401632412) (lf 1585320401457250336) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (lf 53328528744465) (lf 106115691405487) (lf 1958087)) (node (node (lf 1695889) (lf 13087473688) (lf 1695889) (lf 1695889)) (lf 1400875) (lf 1477224663142154248) (lf 2023607)) (node (node (lf 117110136348821) (lf 105565196386356) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783085) (lf 119311307530437) (lf 3514795)) (node (node (lf 981871590655615122) (lf 983107) (lf 981871590655615122) (lf 981871590655615122)) (lf 7010609527555859234970) (lf 123709890978005) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (lf 106113677861009) (lf 9371810785588751548590) (lf 68726792478765)) (node (node (lf 11879456909) (lf 105563585773596) (lf 11879456909) (lf 11879456909)) (lf 1053937981860438178) (lf 6241787981) (lf 141304224768221)) (node (node (lf 100615582834835) (lf 12214403126) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 188022797295638) (lf 3211543)) (node (node (lf 121506840682651) (lf 14362992726) (lf 121506840682651) (lf 121506840682651)) (lf 35738221977645) (lf 8265136760400524181660) (lf 3342663))) (node (node (node (lf 22541666230281) (lf 12482723847) (lf 22541666230281) (lf 22541666230281)) (lf 801734203301724323) (lf 141300197744825) (lf 69826572574767)) (node (node (lf 12013723795) (lf 12482723880) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488437388) (lf 1695823) (lf 210015244632126)) (node (node (lf 1261025489527685140) (lf 116560715481146) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846777897163456660) (lf 123709622493337) (lf 3490079)) (node (node (lf 4228128799) (lf 139652204838996) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 140202833862815) (lf 3359063))) (node (node (node (lf 9887797112474236461060) (lf 15033491552) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1368103) (lf 42336097181701) (lf 2023635)) (node (node (lf 29139004465157) (lf 102266124582956) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715651750) (lf 62128917192721) (lf 141304291885280)) (node (node (lf 7969822190145161560200) (lf 12885884992) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719541) (lf 14698569883) (lf 3326251)) (node (lf 14966579351) (lf 35738356244511) (lf 141302345490649) (lf 3490145)))) (node (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (lf 87046200935750735069642768) (lf 106115691372703) (lf 135255903748262)) (node (node (lf 1695903) (lf 116558433779736) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 1695949) (lf 16980599019)) (node (node (lf 1237015) (lf 12080242740) (lf 1237015) (lf 1237015)) (lf 105564995960976) (lf 121510599237829) (lf 3178765)) (node (node (lf 18143888236565) (lf 17047249022) (lf 18143888236565) (lf 18143888236565)) (lf 9224218816401005428890) (lf 139103053766813) (lf 3350935))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (lf 8265006124671624741008) (lf 9371806279240076607646) (lf 68726792233005)) (node (node (lf 14027071633) (lf 10469629980) (lf 14027071633) (lf 14027071633)) (lf 59927477723173) (lf 100344827939109294114897932) (lf 139105067049149)) (node (node (lf 118209782161559) (lf 117659958689846) (lf 118209782161559) (lf 118209782161559)) (lf 101716973740181) (lf 122610110881991) (lf 3408153)) (node (node (lf 121506572230797) (lf 1695856) (lf 121506572230797) (lf 121506572230797)) (lf 68723839311917) (lf 69825498701915) (lf 3490121))) (node (node (node (lf 79791760605864921497911300) (lf 1597447) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 29140078370853) (lf 141300197728417) (lf 17114718443)) (node (node (lf 7748434236364146507923) (lf 589864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468971) (lf 909391) (lf 141304358953151)) (node (node (lf 88520954929301) (lf 12483231802) (lf 88520954929301) (lf 88520954929301)) (lf 170428463505430) (lf 123159866671256) (lf 3178789)) (node (node (lf 4228112407) (lf 138552827412566) (lf 4228112407) (lf 4228112407)) (lf 139101174472885) (lf 9371954918370892693662) (lf 3391835))) (node (node (node (lf 112710479126669) (lf 1106040) (lf 112710479126669) (lf 112710479126669)) (lf 10846928735012479320070) (lf 14295867589) (lf 1728691)) (node (node (lf 117108257235091) (lf 11543314476) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 123159329751184) (lf 3162371)) (node (node (lf 50031738724379) (lf 1597512) (lf 50031738724379) (lf 50031738724379)) (lf 105565532897460) (lf 53332555817045) (lf 3375413)) (node (lf 35736342749213) (lf 69823350956087) (lf 141302345441489) (lf 3162479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfcc4fac30b0891 0x24344f489f7874e 0x16342f849f992be 0x170c29b49fb89de) (w 0x12b400a49fd825e 0x8cc11280a2895b 0x27fe4178780844b 0x1f12500c3df0d95)) (q (w 0x424e87051032 0x24c04a84349407 0x1f5641787d4940b 0x281e2a7811f06bd) (w 0x28262cd85ad0961 0x1c12505c7190f55 0x1c1e00087058e0e 0x23c38188290e49))) (q (q (w 0x5f40bd8a0d8002 0x283e0d881ab00e2 0x2074508c81f0f49 0x1e1a50ac44b1427) (w 0x28663d08a17906e 0x254250dc50b0d01 0x20bc4164a1d87e6 0x1e8a510c7a3143f)) (q (w 0x163c2f54a23905e 0x23c386872c944b 0xd523dbc7b70e5b 0x209c38e4a27822e) (w 0x17e047805f0e46 0x1c7607f85050a51 0x1e063c0882f0e7d 0x1e12514c5010a89)))) (q (q (q (w 0x20dc3d047858e32 0x12c428186809457 0x26bc48e86490646 0x268c4bf86830d0e) (w 0x28be40f87d8945b 0x20ec3c5c81f0f15 0x28ce2d886ce9463 0x26b251ac719107d)) (q (w 0x46400a4a378d0e 0x26943218a2c9473 0x9cc00a4a2d8d0a 0x82c2284a3b84d6) (w 0x23fc45e8305147b 0x1b3c1d183e707d2 0x1e9451d86150a32 0x141434d881d0e26))) (q (q (w 0x2694433897f0d02 0x22641918a2d0d0a 0x237c1bb896906f2 0x28b651b891d135a) (w 0x11fc30a834b0a59 0x1a8435a86b70962 0x17aa51fc67b0d3e 0x1a5c5164a418b82)) (q (w 0x26b434289a5147e 0x28dc48e89a312fe 0x1c6c3eb8536945b 0x26a440d85c11487) (w 0x1bc437a869b1362 0x26b449b81290702 0x291e4d38a459132 0x29260f780d50289))))) (q (q (q (q (w 0x292e19483270029 0x14b4526c4830029 0xcfc1948327149f 0x294634a8680867f) (w 0x28ec1aa8111148e 0xcfc35a86c3145a 0x192432184b10a06 0x28dc48e86c11346)) (q (w 0xd52523c97f10ce 0x291c082852d0c26 0x24744338503067e 0x12c436186c1146e) (w 0x268c4bf86490c86 0x291e34289ac867f 0xcfe19f8a53934a 0xca41938a4d0c29))) (q (q (w 0x269c2808681067a 0xcfc5168867148a 0x26b434289a5147e 0x25fc4d18a37123a) (w 0x14645258680949b 0x52525c6150906 0x1a0412b84830a0a 0xe1c13b82970c2a)) (q (w 0x1c6c3c3879306ba 0xc141f984490f42 0xcec1a388ff12a2 0x25fc1d183e707a6) (w 0x1414340471b90ce 0x1b3c525833d1476 0xdf44b488df0e36 0x28b449b8867149a)))) (q (q (q (w 0x1a144d28a3f067e 0x268c51b891d135a 0x29044d8471b92fe 0x26a434a868f134e) (w 0x11443d487170fee 0x26a41098305077a 0x291434a89a68e2f 0x28b451b891d06fa)) (q (w 0x1c5c47f4a458e36 0xe04088835504de 0x16c445e8a4512d2 0x24742be86c50b46) (w 0x1a144d28a2d146e 0x237c38d8679135a 0x1c6e40f881c8e2f 0x1124522ca130d35))) (q (q (w 0x254418283f31497 0xf7c1e988ff12d2 0x1c5c36783a307ce 0xcfc516893711be) (w 0x26b434289a5147e 0x25fc4d18a37123a 0x1c5e3518680867f 0x1852516c8371069)) (q (w 0xca451d4a3f8906 0x17aa526c35106ae 0x295e2c48a558426 0x1e4252cca371239) (w 0xf7c52647918e32 0x1a1c4d2891d0222 0x219c4bf89ad0d0a 0xe8c5254a4d867e)))))) (q (q (q (q (q (w 0xca4188835114b7 0x219c4bf8a3b11be 0x2976343891d067e 0x293a52fc4830a59) (w 0x19fc19483270d8a 0x44452e835306ae 0x1a1434389a5123a 0x219c4bf89ad1356)) (q (w 0x293e5268969067e 0xc8c1928a1d126d 0x1a4c09b836e943b 0xfe41f989b1126e) (w 0xd4c1e98a3b12a2 0xfc4433897f06a2 0x4445294a61943a 0x29344b4833f14c2))) (q (q (w 0x1b62526ca59149e 0x20d23d5c7ab146a 0x33c51d48359456 0xf4c1a8834f0736) (w 0xfc41fc89510d46 0x1b5a515c86712fe 0x28745154a35906a 0xc44522844e943b)) (q (w 0x247450e88df1457 0x293e4d6833f146e 0xfa408b8a5d06ad 0x2264527820b117a) (w 0x28dc48e8a1d149a 0x26b434289a5067e 0xc2c47f4a1d9356 0x293e1d183e708a2)))) (q (q (q (w 0xca451cc3271471 0x1e94527834f06ae 0x25fc34d881d0e26 0x28dc48e833f10ce) (w 0x1bbc4d482191356 0x1a144d28a4d1132 0x294e50e89b1135a 0xd4434d8a13149d)) (q (w 0x294c51d8329020a 0x26ac10c8685134a 0x26c437789a9135a 0xcfc433897f143a) (w 0x28dc48e8a4d1132 0xca40828350943b 0xd3c51c8356949b 0x1a144d28a4d1476))) (q (q (w 0x28744b483df135a 0x25fc19f8a37123a 0x28b4405433f90ce 0x203650f880c943b) (w 0x1fc251cc5010a95 0x1fda416c82d105e 0x293e3d487f78ff2 0x1a0c4d64a538bd6)) (q (w 0x14a219fc33f135e 0x1a743654a5d8b46 0x298e2d886cc94c3 0x51a532c5a50a51) (w 0x299e1b6837103ea 0x1f0a534c4af0b71 0x23c24e87251052 0x1e1c41b873c94d7))))) (q (q (q (q (w 0x1b62536c1570f0f 0x7cc0cb4a6f8812 0x29ce50b876694e3 0x1b5453aca2d0fdd) (w 0x29e641a844c94ef 0x236251aca350891 0x1bbc4b94a7b86fa 0x253c42c801494fb)) (q (w 0x29fe28280de929f 0x2a0643889b50145 0x1d424c4c9890029 0x19f43674a239446) (w 0xce44ff87a29507 0x2a1e32586ca950b 0xca4544c0fd06a1 0x2a360828a7e9517))) (q (q (w 0x1d223bdc82f0ef5 0x2a3e39b87499052 0x1b2c368869f1411 0x1c4e38987f29523) (w 0x140c2944a938be2 0x2a5e193834e952b 0x1e0a3a9c7190ea5 0x10741b54a998e2a)) (q (w 0x2a760f580a29537 0x19e41b94a9f85d6 0x2a6e54d841d06e7 0xe6a550c4190145) (w 0x284c2284aa38cea 0x1c5638a8820954b 0xd3a553c69d0d91 0x20bc3a84aa987ce)))) (q (q (q (w 0x2aae1338aa88ea3 0xf9c556c26706a9 0x2ac617780a2955f 0x24ac559c68d13a5) (w 0x1a3434589d4956b 0x2ae615482d0956f 0x2aee1db83a511ed 0x2af62d883e30d99)) (q (w 0x2afe34f86a10961 0x1b32560c42b06dd 0x7ac5584ac387b2 0x1b62558c39b073e) (w 0x105c5504ac58b82 0x1c3638687c89543 0x42c2d885010a51 0x2b26154839e958f))) (q (q (w 0x1b9a565c40912f5 0x2b3637785d50d22 0x10be216842f0145 0x1142567c3a712c1) (w 0x109c1cc4ad1950a 0x2b561f9838895a7 0x298256bc7c30939 0xa945694ad98de2)) (q (w 0x61c214839a95a7 0x2b4e56980a315b7 0x124256ec40906bd 0x177256fc4950156) (w 0xe62570c1f30aea 0x189c33282f505e2 0xc5427b867295c7 0x2b9e414870295cb))))))) (q (q (q (q (q (q (w 0x1c0638087c10939 0x149a3e0c10f0a55 0xffc2244ae98a06 0x2bb609d80a295d7) (w 0x2b62577c3df0d99 0x140c2964af187be 0x2bd623f852695e7 0x104c39488050f39)) (q (w 0xc941a74413811e 0x2bde1be879d878e 0x33c57cc56f032d 0x1f5e41b87d695f7) (w 0x65a579c59b15e5 0x1a041d0850303de 0x2bfe28e848495fb 0x2c06020804306c1))) (q (q (w 0x125a581c13f06e1 0xab416a4b0589e2 0x121c30f4b0787ae 0x19c424886531613) (w 0x2c3650887409617 0x208c3a2c7f90e89 0x2c4634d8157161f 0x17434d8b0f02b1)) (q (w 0x2c4e0f7819a961f 0x101613d840506b9 0x112258ac08705ad 0x98414a4b17874e) (w 0x2c6e23f86149633 0x73258ec4cd0c29 0x1a1c497407f80fe 0x2c8602e815c963f)))) (q (q (q (w 0xfc41b64b23841a 0x2c4e06a8b12964b 0x152a593c21902ad 0x82c2254b29827e) (w 0x1f163e2849c9657 0x17c2596c3a91655 0x28443dd4b2f89e2 0x2846508876a9663)) (q (w 0x2c8a599c3f106dd 0x1a144f84b3581de 0xd5259cc69d166f 0x207c3b54b3b84de) (w 0x284650882948ed7 0x130e26284c30da1 0x84c552caa50d35 0x1c5638a876c967b))) (q (q (w 0x66a59fc08705a9 0x5a42964b4183e6 0xd425a1c67b0a4e 0x4441a84b45822e) (w 0x2c7a5a4c3df168f 0x2a442968615069a 0x2afc33d864908fe 0x267c59c89d71412)) (q (w 0x2a4634e89cb0d3e 0x5725a5c30b1679 0x1c9404747818f02 0x1a7454889f08e4b) (w 0x2d361858aa49523 0x28ea38cc7190e8d 0x14b44f88b1f020a 0x221433d847f0c2a))))) (q (q (q (q (w 0x2ce44eb8a09157e 0x1a744e5869f133e 0x1d023a3ca910d6a 0xf6c1a74a09903e) (w 0x207c3f98b2e9477 0x8342f847418e82 0xc6418b80a2957f 0x2d3e094835e862f)) (q (w 0x12623b6ca990ed9 0x2d4602e8a9989e2 0x2d4e09281211419 0xfcc2238a19169d) (w 0x2d5e1ee835696ab 0x13c434d8a931039 0x2d6633f852a9527 0x19fc1aa4b5b86a6))) (q (q (w 0xbcc54e4b5d8a56 0x125a54ec37106de 0x166c2bd4b5f89e6 0x2d8e2d8852896c3) (w 0xe825b2c6330d9d 0x2c342284b67856e 0xf3c1aa4b6982b6 0x28642254b6b864a)) (q (w 0x1f263e4849c96db 0x17725b7c4d10111 0x2dc62a5854d0a0e 0x1a02389c7130fb1) (w 0x207c40747d98d1e 0x4a40ac481d903a 0x1ec640c87b096e7 0x1bfe41386ff0001)))) (q (q (q (w 0x2dd603e822d03a1 0x95a5bbc1890395 0x18b415b4b798552 0x47c2dd854896f7) (w 0x2dfe42c80a296fb 0x19ca5c0c11f0a91 0x19d43744b8389e2 0x1f5c40d46e98dd6)) (q (w 0x10c421980a28dd7 0x107c20e80a2970b 0x2e1e08f8536883b 0x15225c4c13f0a91) (w 0x17044ac4b8b8272 0xe6a5c6c95b12c6 0xe5a2b6c56d0ade 0x1ca21cbc39d0cfa))) (q (q (w 0xdc30a439d900a 0x151c33b854c8e53 0x153632f86e48a8f 0x1d6e39188270eb5) (w 0x187a10ec08f043a 0x1d6c0474b8f8d2a 0x2e462dd85e88eb7 0x2e3a5c9c6750c3d)) (q (w 0x171c5354b9584ee 0x1a542a44b978b92 0x2e6e0cb839a9733 0x1a025cec6790731) (w 0x2e743724b9f84a6 0x2e7635586270c52 0x2e8635582ad0731 0x197c3764ba38656)))))) (q (q (q (q (q (w 0x2e9e1ea8ba0974b 0xdd25bfc95516fd 0x12402588850d26 0xcac34b836e9753) (w 0x1a640a1836e9757 0x127438687768287 0x28b440d470d853e 0x1f0c41488008eef)) (q (w 0x10da3e1c49d0cb6 0x1d2a21bc439013a 0x10e60c080010e0a 0xe62382c2ab04ad) (w 0xaa41cc474b8d56 0x2ebe0a0836e975b 0x1e4a54fc0bd153d 0x1eb43cd4793906e))) (q (q (w 0x2ec62dd86ec8f37 0x1a025d9c2ab05a1 0x1c0c0004bb58d2e 0x1a4c35486ec8e07) (w 0x45738736976f 0xe740474ae78262 0x2ee60948536873b 0x2b82524c0491491)) (q (w 0x6ec57d4ae189ca 0x2dee1788b7a95f7 0x1232032c04700c9 0x13942ef448d88e2) (w 0x176e27285da8bbf 0x19922f0c4e50bc1 0x11cc286466589ce 0x177627285dc8a1b)))) (q (q (q (w 0x522144c04b0511 0x1240a241498092 0x52e024814a828b 0x13ea0a3c049028d) (w 0x138427f44fb89c2 0x13f627084fc89ff 0x18a033c04700cd 0x11bc2424047808e)) (q (w 0x12161938aaa80c7 0x4c2555c42b176d 0x10409941318082 0x122602284888267) (w 0x11f2245c0450915 0x13742e5447d88d6 0x173626e85cc8b97 0x196a32ec4df0cb9))) (q (q (w 0x136427c465b89be 0x9f6021827c89f3 0x2aba13fc04304fd 0x191c5834aaf864e) (w 0x2bfe2378afe960f 0x17a5b0c50316c1 0x139c571405f807e 0x2ede1de8b4a95c7)) (q (w 0x2b4a3e1c4df0f85 0x1045a94ad38656 0x283e1d88a0e96a7 0x2385c70b0001) (w 0x1c3c01340018e12 0x9e38880268e13 0x23a387c727011d 0x1cac04747118e46))))) (q (q (q (q (w 0x1c8e39780b0811f 0x2c2393c7330161 0x1cd406540b18e62 0x1cae3ab81e48197) (w 0x792397c75503c9 0x1d7412441e58eb2 0x12763e3849c8493 0x12fa398c7cd097d)) (q (w 0x1f7c2b344bf8f96 0x159e3f085668e67 0x1ef2397c8370e5d 0x204c40847359026) (w 0x2c640980b08eab 0x1efa398c8130e61 0x1fe43ed47578ff2 0x1c9e3fc87268eb3))) (q (q (w 0x159a395c7f90e55 0x20bc3ca45678ff2 0x1c2641787088ebb 0x1cca124c82f0491) (w 0x207c3dd4733905e 0x9e40f80268f2b 0x1df2065c81f0195 0x1eb43b8477d8f5a)) (q (w 0x7963d681e48ee3 0x1c423d6c8270ffd 0x20a43904711904e 0x1eee41487e28e43) (w 0x2b5a381c8290e05 0x20643da47bd9052 0x1d8e40c87628f6b 0x23dfc8051005)))) (q (q (q (w 0x1fac04740018fd6 0x12763f5849c811f 0x1d3a39dc79f0e75 0x1e7c385474f8f3e) (w 0x11be23780148e17 0x52250c4a10029 0x11c400a447388e6 0x12ae255801488e3)) (q (w 0x523cfc85f0029 0x261400a47c79306 0x1f364bf80148f97 0x523edc8fd0029) (w 0x267c00a47df91ba 0x1f8e45d80148fc3 0x523f5c98d0029 0x259c00a47f99236))) (q (q (w 0x200e49a80148fff 0x52402c9990029 0x267400a4811912e 0x20664c880149027) (w 0x12c200ac9950029 0x2425840118022 0x4e00984b08013 0x1222258c8630961)) (q (w 0x11b4245448988da 0x122626d84888917 0x1f2a245c4db0915 0x138c24647cb90da) (w 0x11c60268470891b 0x1f1a3cfc03d0f3d 0x21b425847c790d6 0x207e01b8afe8963)))))))) (q (q (q (q (q (q (q (w 0x1f32413c6a116c1 0x213c3ed47cd90ce 0x1f7e42587de8fb7 0x1f8a3f0c8850fc1) (w 0x21cc3f547e3908e 0x20a643889888fd7 0x1ffa3fcc8530ff1 0x215440147ff90ba)) (q (w 0x201643f88049007 0x204a408c8431021 0x21dc40c48139106 0x5643d80149033) (w 0x222417c3d515a5 0x1f2c05140898066 0x14b241bc2a50552 0x44414484388de))) (q (q (w 0xaa41568009108f 0x64c255485f936a 0x218c199839e90c7 0x14b2438c6ad0956) (w 0x154c0a548778cfe 0x14aa44bc17702de 0xcc41cf48bb8cf6 0x15bc356887111bb)) (q (w 0x28c0c3839690e3 0x63c06f48fd9542 0x4d61998505026a 0x2a8a0c7c33314fd) (w 0x218c1cd491b8cf2 0x132c29648638d5a 0xcc42554935899e 0x173c2bd49678666)))) (q (q (q (w 0x15ea4bfc6ad0326 0x2e8400849838d5a 0x1d2c00949858666 0x197c31849898552) (w 0x1fb639687ec931b 0x263c4dc88751419 0x264633d852890eb 0x26560f780d50295)) (q (w 0x1c9a4ccc27b06b9 0xd724cec06d09e6 0x267e4cc8b5304f2 0x17402b897d1342) (w 0x28240ab815d00a2 0x112c3d087a5142e 0x2b4e586815c9547 0x2544182805d08a2))) (q (q (w 0x2a8e55183f311ee 0x2b5e1d483bd11ed 0x2b5c45783a71169 0x136c3db848a95af) (w 0x9e412d82908f6f 0x9ec17d829295ff 0x1dac40742fb96a6 0xc243394b618ce6)) (q (w 0x5643c38adc9743 0x2ef613c8b529777 0x15c0288a17133d 0x2f0614c8a0c977f) (w 0x6c413c806d141d 0x285c3a8835d1332 0x2012507c73d0e7e 0x2ef25e1c0130022))))) (q (q (q (q (w 0x9843844bbd84f6 0x3e4038847900aa 0x11e6009884681f3 0x267a384c05d1609) (w 0x267a423c98f1372 0x17c428984d908d6 0x14402b88470b12 0x211e077815d02ae)) (q (w 0x263e00980110fc5 0x26e60098011129d 0x2f1600980111021 0x28245e3cb211359) (w 0x82c5968bc98f4a 0x232c1f98bcb81de 0x2f364e988a712be 0x1c3613c817f0e19))) (q (q (w 0x267e204899f15b9 0x1a7c350864f1785 0x2cd25e7c6cd0da2 0x2f4610685890e82) (w 0x1e8a58bc305162d 0xe9c22483890eba 0x18cc3394bd3860a 0x2c427b85ca97ab)) (q (w 0x1f9432d8057042a 0x1d343a487bf073a 0xa740e6818100d2 0x2f4c1c381790aca) (w 0x137c0ce8305074e 0x126428885f08f7f 0x144602e84f11642 0x3240c08a8f0261)))) (q (q (q (w 0x4400987da8263 0x48409287be8fcb 0x2b7458086d70db2 0x1efe1f98999169e) (w 0x2a42288c2190a21 0x285c3d386cd0f7e 0x2c5c3d08a2d0f26 0x193c0044bd387e6)) (q (w 0x1b34368869f0d42 0x43ba829e97af 0x29aa5edc62517b3 0x4041a84bdd89de) (w 0xc9c4094bdf8652 0xc9c133834e97c3 0x44c080880497c7 0x19f416686ce97cb))) (q (q (w 0x2f941a8835703a2 0x2f345f3c48507ce 0x24ac1ac84410702 0x2efc0ae4bcd93de) (w 0x8641f98b27177f 0xc9c0188804964f 0xd5c0e581d101b6 0x278c59380e106a2)) (q (w 0x2f4c3df89f10dde 0x1e9c4e0899707d2 0x1e845168793142e 0xfcc58b87a51412) (w 0x82c0778aa28f7f 0x24341d387bf1196 0x274c4f7892b179a 0xd642208381114e)))))) (q (q (q (q (q (w 0xc444f447bf92be 0x274c34687be9547 0xd7451886d68f7f 0x280a593c27b0cae) (w 0x243ff4bcd8caa 0x1fe25e9c0130022 0x2fa600980110012 0x1f925f5ca1d0ce5)) (q (w 0x83442347e58012 0x1b416348478bc6 0x15c5a94bed860e 0x24325f7c15d02ae) (w 0x4c5f24bf18c96 0x2fce4e18355162a 0x9b40e880871785 0x2f9c2308bf30696))) (q (q (w 0x1a8434f867d1386 0x29aa5f3c3df0d9e 0x1b5c32a85c509ee 0x17c43c585bf1076) (w 0x1fbc42389fb0bd6 0x834593873d0fa6 0x2f444d647d38b12 0x2fc45f388cb108f)) (q (w 0x27a437a89e3121a 0xa525f3c9771256 0x2fce4d68bf180ba 0x179c3394bf58ece) (w 0x267c3c5883b0db2 0x98412d8bef042e 0x2c9c4e0899717ea 0x2fbe405873d0612)))) (q (q (q (w 0x13bc02b82170161 0x16fc2e287c90e1e 0x1e343c5883b0db2 0x54427b87228f1b) (w 0x2fd656e899f029e 0xa7438587070f19 0x1e243ae838b0536 0x72c034817917ea)) (q (w 0x38407380f303a2 0x270443e899717de 0x12fa3c6c309164e 0x161c039847b004e) (w 0x1cb402887c909de 0x9e56e8125133e 0x2c4037806b1405 0x85c27b815d0e86))) (q (q (w 0x9a039c30900ae 0x484039899f04c2 0x1fd42f8402795ba 0x13dc3e480b10b0e) (w 0x7444cf870b00d2 0x384079814f02a2 0x9e42df8655004e 0xd7436c86d70242)) (q (w 0x1e3450b8a2d15ba 0x2c9c4e0887d132e 0x2efc0ab40278612 0x8342c487d3141e) (w 0x572039c3b101de 0x29aa058c057042e 0x26b2079c5bf0b8a 0x49402887b7160a))))) (q (q (q (q (w 0x1e445a78add133e 0x265c07986d9107e 0x53e59389c110fa 0x1c8c070806903a1) (w 0x15c10b84f70162 0x1a639e87b9029e 0x47c2dd855f0a91 0x2d3c56e86d913ba)) (q (w 0x19d40348a17145a 0x18d431e86cf0cf6 0x1cc46580270c66 0x24ac1ef8be70612) (w 0x27a44e0887d132e 0x1bd44f186f113e2 0x9e4e988a712ee 0x1d3414f81810715))) (q (q (w 0x1a6047839d0eea 0x9e4e9868d004d 0x1ce4e18bd7179d 0x19240a7c0091785) (w 0x1b4434f86a102a3 0x2ad44e183df0d9a 0x1b341ef8ab488f7 0x25dc013847a897f)) (q (w 0x2ce437884be804f 0x274c013840913e2 0x26e2013c7bf12ee 0x9c4af447b8012) (w 0x12fe3ca880e804f 0x122638787b50911 0x1ef2013c02713dd 0x13ac07947238caa)))) (q (q (q (w 0x194c33544eb89e6 0xf8c0e8474d8eaa 0x1e5450485108f1b 0x14463d487f70f4a) (w 0x113a3dfc7f71029 0x1f4e18882190a22 0x4c00480111005 0x82c46347f59276)) (q (w 0x47c0ac49b98432 0x9dc1a9837101c2 0xc8c14a829304b2 0x2c164908be8941f) (w 0x2c125dfc3f91589 0x283a5e1c6490c86 0x2b42507c7710e32 0x244c74bcf84be))) (q (q (w 0x2f4e4b68bd2931f 0x2f5e13b811f06e9 0x2cb25f3c3e90d99 0x2423c4be987f2) (w 0x66c0e6811c88f3 0xaec18f800f0126 0x133416a82d705ce 0x1a8430a814f006e)) (q (w 0x192c1aa86cf0d3e 0x2fbe4e183e704de 0x8644f886ef13c5 0xe9c58b845107f2) (w 0x1e943b58bf297eb 0xb125f9c31117ea 0x190c3674bf7852e 0x18144f14bf98d3e))))))) (q (q (q (q (q (q (w 0x274c4d6855b0a22 0x13a42838571114e 0x19243398681029e 0xc444e186330d6a) (w 0x19925fdc7a70eaa 0x47c1ba861f05ea 0xa4c0ac848704ee 0x11d44d6805d092a)) (q (w 0x2fec367869d0c2a 0xc8c1aa80e117f2 0x1e943ca876b1412 0x199645383110d2e) (w 0x2f1e10580ef178d 0x96433283e91196 0x2fd43d28a0917e6 0x257c4e98bef121a))) (q (q (w 0xc4445384410646 0x2fbe50e866a8ccb 0x2fce04e8093063d 0x19964f486651289) (w 0xddc5fac26f069d 0x2f925fdc32307be 0x34c3404bfd84d6 0xd41918bfd023a)) (q (w 0xc8c1a783510d2e 0x1074589807e97fb 0x2f94125836d06e2 0xddc191887f1386) (w 0x17c43fb876e80ff 0x26b402e84f1051e 0x1624066837104ee 0x1fc465811d041a)))) (q (q (q (w 0x19d434f86a1029e 0x2fec486830917fa 0x278c4f48259006a 0xddc37a8351069e) (w 0x274c332897707be 0x251419189c3114e 0xc445e4845080ff 0xe8c10580ef12ee)) (q (w 0xfa446589770d9a 0x1b42332c6cd07be 0x1a840a78b138c92 0x1fc332869f1386) (w 0x2f2a5e4c9d3114e 0x25dc4658bcb87f2 0x2a445e483df07d2 0x257c45389d30cca))) (q (q (w 0x1b6203fc9e900fe 0x47c0ab4665881a 0x2fee3aa87829793 0x9e013807f1569) (w 0x114203fc3f10dad 0x144618882190a22 0x1f7a013c02713dd 0x2ff600480130022)) (q (w 0x1b3a5ffc26d06ad 0x238c5fe4c018d3e 0x9e01388ec97fb 0x1b5a2afc5e30abd) (w 0x30162058c038cae 0x19cc33584ef0e45 0x19962e286648e47 0x15c18984f70e4d))))) (q (q (q (q (w 0x137c26e86d4980f 0x302e13f82929813 0x1b62110c75b0441 0x301a606c1d703b2) (w 0x178c37d4c07842e 0x1b3a608c6d3181f 0x1bc448b4c138c96 0xfd42244c15925e)) (q (w 0x1bd44f042ff85fe 0x1d863818760982f 0x30664e486f112d5 0x306e02880250529) (w 0x307626c84dd0bdd 0x1a6a60fc4730d01 0x208c34d4c218e36 0xf9c1f488ae9847))) (q (q (w 0x12dc25a8512984b 0x136426f8670896b 0x29f653e897a896f 0x309e37886f513cd) (w 0xe02614c7451845 0x30ae1aa83570646 0x30b6191837706a1 0x22da617c8090cb9)) (q (w 0x56a618c3df07d2 0x17aa619c041007e 0x1741484c358afe 0x30e61fc8b16986f) (w 0x30ee1fb82071455 0x4a61ec3a91679 0x112a58ac267162a 0x31061d48c3f8426)))) (q (q (q (w 0x19cc39184f70e49 0x310e10885f08e47 0x2f12622c64b0c29 0x2f1644e869f0d42) (w 0x2c42623c6a108f5 0x77c5884c498416 0x44c4a741df840a 0xddc1a74c4b8202)) (q (w 0x103c3924c4d8646 0x1a140134c4f8822 0xc2418888f898a3 0x315659c86cc98a7) (w 0x315e18882191549 0x4c00480110029 0x316e3248c59937e 0x57262ec64f18b1))) (q (q (w 0xa5262fc0570412 0x1a845e94307860e 0x82c5524c618d3e 0x2f12632c30518c7) (w 0x1a8434f889d0012 0x16542b08478978b 0x1eec37685bb0bd6 0x19ac39284ef0ca6)) (q (w 0x193c3238ae50ce6 0x24f436786930c66 0xfcc1fa87f70eaa 0x208c410890507e2) (w 0x1a6c1d383a91456 0xc4462b82191876 0x1bbc4b789cf13a2 0x26d4437869d0de2)))))) (q (q (q (q (q (w 0x26d423c45959366 0x1eee5228c3888f3 0x1d5460286650e45 0x1a6c40d8821145a) (w 0x1eec4b786f5139e 0x274423c83090ac2 0x2fe43258649120a 0x26cc4c3886f0c66)) (q (w 0x2c5261dc59513ae 0x20a404e8093063e 0x73408081130336 0x11e44da808703a2) (w 0x319e1058a2a962b 0x11041fc8b151186 0x118416b4b1592ae 0x9bc30a834f099a))) (q (q (w 0x11e433e8b1512de 0x2c56367869f0d42 0x2692634c7bb13ad 0x26925a8c47516a2) (w 0x2d4430a825917e2 0x209441187710eae 0x25bc37a89cf0d36 0x2c54482830918d2)) (q (w 0x30ec4e889d712ae 0x11222cac9570b2a 0x2c561fc8311074a 0x112a5a8c6871245) (w 0x16545a84c3b8432 0x273c62b89d08b2b 0x315e37886ef12de 0x25bc46183f918cd)))) (q (q (q (w 0x315c4eb83df07d2 0x16544e88b510746 0x192423c459592ae 0x1b44366869f0d42) (w 0x319e1058b4c98af 0xfa44b789051186 0x2d441d183df07ce 0x31ae2dd86d898d3)) (q (w 0x227c62b8c6913a1 0x9c628889f0b2a 0x2400888128b2b 0x280a628c9c70026) (w 0x101c1af40e781ce 0x2f5e5eb8292880f 0x275262bc27b06c1 0x9c2ca8c698d0a))) (q (q (w 0xa5412182928b2b 0x2f5e5eb815a8487 0xd52387c2150e1d 0x1d7c1324c6d8cfa) (w 0x96c13c828c84cb 0x2c660288b188ebf 0x1f7a637c5070d01 0x1a144724c7184d6)) (q (w 0x9e013859518e7 0x31d612382450521 0x1b5a63bc3291005 0x9ec1494c798caa) (w 0x18b437643018602 0x17424a4c7b8b76 0x814092815a98fb 0xc3c10a845098ff))))) (q (q (q (q (w 0x196632c86d69903 0x384641c26f1855 0x321e204838a990b 0x9a644c4090dad) (w 0xa1430f4c8b8d06 0xa141b64c8d8ca6 0x32461398356991f 0x28ea649c4f11131)) (q (w 0x5e40e54a3b84de 0x313c6018a6a992b 0x22e45354c038f7a 0x1d9413f4c97908a) (w 0x3266021827f811e 0x99614a86ff04c9 0xa32203c125080d 0x20a216ec2e305ba))) (q (q (w 0x196a64dc1130202 0x7842f5465b9002 0xca434041d583aa 0x28c45a748018a16) (w 0x201264ec409158a 0x28f264fc329064e 0x4041aa4ca18622 0x44c4014ca387ca)) (q (w 0x9cc3ed4ca59166 0xca4193826f194f 0x17a2654c35106ae 0x82c5904a7794ee) (w 0x1fce50487f29957 0x14da656c6610dc9 0x4a41b1878f0eb2 0x49c0918a0c995f)))) (q (q (q (w 0xcb4197846e824f 0x32ce15982569963 0x32d6191837906e1 0xdb41b7828715d9) (w 0x572576c37b083a 0x52a028c05101d6 0x7a40a24cb781ae 0x55c5be85ea9973)) (q (w 0x2c925bec7450fee 0xffc1af4b2584ee 0xccc0c4839a9977 0x2eb61988bac997b) (w 0x1e9a65fca0902b9 0x81c2254cc18eaa 0x3316241846e9987 0xd5419483270c2a))) (q (q (w 0x22442ab8528998f 0x25645c681290b46 0x28b41af86d90d2a 0xffc22487a1142e) (w 0x24c2664c9630cee 0xc141d18cc90d2e 0x1a1c48a83e711ee 0x3326347868312c2)) (q (w 0x168c665cb3d12b5 0x155c6654ccd8a52 0x252a666cccd1997 0x1a0c4b083df1992) (w 0x332646b8687122a 0x25846338ccd1121 0x23dc18286770d06 0x33241aa88d704de))))))))) (q (q (q (q (q (q (q (q (w 0x333634389150cf2 0x333e29686130d9d 0x9bc56b8ccd12b9 0xd5466785b1116a) (w 0x19dc34389150cf2 0x332433a868312c2 0x33465498950999b 0xdf4448895d041a)) (q (w 0x22d44ad8ccd1296 0x333c2be85b10b46 0x19d4664835506a2 0x1a0c4b086790cee) (w 0x2ee2664c687122a 0x300a5c6c959171a 0x13dc32a84110b06 0x17bc36a86d90bd6))) (q (q (w 0x17424c4bb993f6 0x1794296847512a2 0x2ee466885010afa 0x25344a98963171a) (w 0x28b43eb820d10ae 0x208c3fb87571036 0x11ea2f2c95b0d36 0x190c32486cd0b36)) (q (w 0x255434e8ad90de2 0x1b343248c46929b 0x1bd42d186d117f2 0x9cc4a74b8d92aa) (w 0xd441ab8a4d049e 0x22442f2895c9773 0x2e3446b8bb906fa 0xf7c6168931129a)))) (q (q (q (w 0x1a1c48a868312c2 0x1a8423f847a8bcb 0x2fe44a6cccf0a5a 0x141459e895b0b46) (w 0x9cc1358305129e 0x320c61588f715ae 0x2e364a588b512aa 0x253c23d848315e5)) (q (w 0xca419386430c92 0x255442c8355198e 0x311e34f86809807 0x14a423f859b08f6) (w 0xc142828ccb0a56 0x23dc56b894f171a 0x9bc135833d11ae 0x25545dc8c0304e6))) (q (q (w 0x2baa5c6c94b116a 0x258c49888251416 0xd4c37783790d36 0x307c321826b0d92) (w 0x19fc281850508f6 0x216466585291322 0x168c23f848312aa 0x257242ccb3d12b6)) (q (w 0x2ee6448820b169a 0x14a242cc30510b2 0x216446b4cc78cfe 0x3336363861490b3) (w 0x33342978ccb1771 0x1a025dcc3050746 0x253c282852d0d7e 0x2ee41a0827304d6))))) (q (q (q (q (w 0xf9c47b885911ae 0x17944a58b8d0746 0x24543418961116a 0x25322f2ccc90d0e) (w 0x9cc135894f0a0a 0x16c41f48bf91806 0x1a1c4b089150bca 0x11422f2c9550d06)) (q (w 0x16ec5cc46bf9422 0xc9c6624859823e 0x25361a98b5b0652 0x2554321864908f5) (w 0x9a413884ac971b 0x300e1888bf09773 0x1efe2f887bf0ce5 0x113a2f2c5e512bd))) (q (q (w 0x1a144af4cc59432 0x17962f289571993 0x11ea665c20d02ad 0x1a8434f8b8d1636) (w 0x17465f4ccd92aa 0x319e56b8c66997f 0x334641287191645 0x1a1c4ab81111229)) (q (w 0x1efa669c5e50d0a 0x1efe2c484f10426 0x140c28e8b8d0c29 0x255c34189610bca) (w 0x1a1c48a826b0d0a 0x4a45874cd592be 0x1a5c34a893112b2 0x224446b85e501c2)))) (q (q (q (w 0x333466a868119a6 0x2584342895704d6 0x1a1c48a83270d06 0x253a666c95112be) (w 0x255c48a81050232 0x33342f286850d0e 0xc4457545e592be 0x1db63b68bf0999b)) (q (w 0x1e1e1b0878702b1 0x1b32669c219089d 0x19c266ac6a10b36 0x28641af4cd789e2) (w 0x2c8a66cc44f1433 0x13dc5ee4cdb81da 0x33762cd852897bb 0x43c295802d02e9))) (q (q (w 0x3386280852699bf 0x338e2008303089d 0x1c7e388871f00ed 0x2dc433f81f90285) (w 0x335a5b8c5470a96 0xd7a672c6db143a 0x3842954ce794da 0x33ae27885ee99d3)) (q (w 0xcb434b828506e9 0x33be1df844899db 0x33c6088826f1299 0x10ea679c2591805) (w 0x56a67ac6e105ea 0x29aa67bc44b161a 0x29aa67cc6570caa 0x52a2dec5c30b7a)))))) (q (q (q (q (q (w 0x86c228414b83ee 0x12fc24c45c3861e 0x2fbc36b44bf8ce6 0x299608b8a6497df) (w 0x33ee36c8a750bd5 0x33f61938329129d 0x28320a2c1f70289 0x30ea506c27b04f2)) (q (w 0x28b46354cff906a 0x340e10c84509a03 0x11ea682c01b08f9 0x13440454d078b66) (w 0x341a684c1cb038e 0x2bb2683c9550b3e 0x16fc2f44aed8d2e 0x154c51c4d0b8b06))) (q (q (w 0x17a2686c13f0d32 0x16fc2f54d0f89e2 0xf945134d118b06 0xd4c1ed83809a27) (w 0xcd460f4d1586aa 0xcd600880090962 0x46a68bc25f11a9 0x15ea68cc0110012)) (q (w 0xcd2285c50b019e 0xec41c443358026 0xca41be8a889a37 0x2a5e1358a969513) (w 0x31ba58ec4d31639 0x95a637c6a70d22 0x3142179c2ef05e6 0x54268ec6a30d5a)))) (q (q (q (w 0xdaa0a8c9c30c86 0xc44224436b86e6 0x263a68fc3bb06e7 0xcb423848c19182) (w 0x34861428370931f 0x1a9c3734d23865a 0x154452e4d258ba2 0x3c4029815c94bb)) (q (w 0x7be0f7814681e3 0x25da693c2191641 0xf4c1ef895f07f2 0x139c27286e29a53) (w 0x34b61f283569a57 0x94e12983290ffd 0x1b62697c3290fc1 0x34c662787250b8a))) (q (q (w 0xada699c629056d 0x4142374d3585de 0x30b269bc5290a4e 0xc2c4824d3987ba) (w 0x1f5c5c34d3b92de 0xc941e9839a970f 0xf441a84d3d8d46 0x19be329866e9a7f)) (q (w 0x7ba6a0c4091589 0x33429641ef81aa 0x9641a94d438a0a 0x17c441686b29a8b) (w 0x22da416c20d0b1e 0x12c1b84d47876a 0x6240c74d498092 0x352e03d81c6831f))))) (q (q (q (q (w 0x153a6a6c4f11059 0xdc0314ae195c2 0xdc40fa836c9a9f 0xf540c481ce9aa3) (w 0x355627985ee9aa7 0x13ce279821b0be1 0x355e1f185b30da1 0x50e20e81430145)) (q (w 0x299a246c04d0919 0x190c3654a679a92 0x45408187f89ab3 0x35762d68b049ab7) (w 0xb5a6afc1151009 0xcbc4024d618c96 0x218c69a839e9ac7 0xccc0078005095e))) (q (q (w 0x93415b41938326 0x105e20b839f10c7 0x34d64e9850113b9 0x113a6b2c4c109f9) (w 0x443f04d678f4a 0x11a6b4c9cb0026 0x35ae0b981750176 0x55a5fdcbfb0ce5)) (q (w 0x2db41ae4b0d961a 0x332e0948cca96db 0xe7a6b6c6470d95 0x3840ba4d6f855a) (w 0x35a26b8c11f009e 0x2eca6b4c9cb0012 0x13340444bb384d2 0x13361928cfc8113)))) (q (q (q (w 0x4d267ec6ab1a39 0x270c0a7413581fe 0x11ee4aa847a829f 0x26323f2c9030fc9) (w 0x309c53e498d8d4a 0x309e3218c5a94fb 0x326a62ec64718b9 0x14244bf4c9b822e)) (q (w 0x1ede02287b692ff 0x32ca651c3291945 0x1a645944cb38662 0x64e35681929653) (w 0x2a725d9c6451765 0xcc44c44a9d9a92 0x23f61e588fc9313 0x325a4cec2111339))) (q (q (w 0x137407948bf917e 0x2e5e26e8b9681e7 0x2832093c041024d 0x13742de4a0d8086) (w 0x2f7626c8bdc8b7b 0x13aa64bc4df19f1 0x67463344eb89ba 0xc6c04a832098cf)) (q (w 0x1a94353847a8637 0x140452e43218d52 0x64e005819294bb 0x1b22633c2bd18cd) (w 0x260a67cca910b36 0x18a41d04983831a 0x1d6c10f4d1d8d56 0x1d6e1bd836e843f))))))) (q (q (q (q (q (q (w 0x976131825d0e0d 0x1aba131c1091a7d 0x34fe60f84ad0956 0xdb412b82ef0875) (w 0x170467d4d519aa2 0x35d62c782131ae7 0x4ca6bbc05d02b5 0x14b239cc39d0e72)) (q (w 0x8c45bb4d79822e 0x2e2a5bbc0fd07a2 0x18a43a54b8b8a12 0x1ab40c6839a8e97) (w 0x237635588dc9af7 0x31da6bec05702b5 0x9ac1aa4c77864e 0x36060c681cc9aff))) (q (q (w 0x344a6c1c2b311b9 0x120c43b4d8584de 0x31562d58c549b0f 0x2fc26c4c7771589) (w 0x322a38ac69b0e2a 0x199c2f44c8b88c6 0x2b226c5c5bf0daa 0xf540c686ad12ce)) (q (w 0x192c35086ce9593 0x16b43fa4d8d87d6 0x12945344d8f8b36 0x3646192835094d3) (w 0x22a6c9c40906b9 0x36560e581cf016a 0xd525afc05b16bd 0x133c3664a839506)))) (q (q (q (w 0x82c5684d978d96 0x6ec2954ad181da 0x19340094d998a4e 0x193c32380129b37) (w 0xbd416686309b3b 0x7c4417843d05e6 0x2a8421788dd0d56 0xcc4043807d0026)) (q (w 0x340038ac907aa 0x4a46bb42f38552 0x23763228d9a905f 0x35de474831113c1) (w 0x2c6e134864d1635 0x366e494831111a5 0x367e13488dd05a9 0x26226d0c6a314c5))) (q (q (w 0x2b241ea808705e6 0x742179c00d000e 0x122c5af49898b5e 0xaa41798d9e9b47) (w 0xf5400680071592 0x33b40b0836c85e7 0x34aa0b0c697050a 0x1bc43744ac98de2)) (q (w 0x4a695c41b0dd3 0x1e226cfc5b30b3e 0x4643e54da58eba 0x369e1928355020a) (w 0x1bb26d4c20b16a9 0xc861f883f30642 0x25326d5c3f11589 0x1a645144dad8222))))) (q (q (q (q (w 0x26dc417889c9453 0x18242a8855703f6 0x168c27084e50c06 0x99c13687ca905f) (w 0x34e608b8d389b5f 0x138c2738b9506b9 0x138c2738b92972b 0x139c13b861e9727)) (q (w 0x14b26d8c67509c6 0x86c3964db38c22 0x36de1378b6a9b6b 0x138c27285511451) (w 0x36e61e983509453 0xde421e88630731 0x12a4084826306aa 0x218e19280a1013e))) (q (q (w 0xadc57d824d06a9 0x27c25483990736 0x30fa6ddc3250142 0xfcc6204c3f8772) (w 0x248443188c09b7b 0x127c48183b7077a 0x1a8c4b684a70952 0xc8c1bc835090c7)) (q (w 0x370612f83389b7f 0x139424f84e70641 0xc8c1bc83528643 0x371666086709b87) (w 0x371e5ca8b4f136d 0x187a6e4c2510511 0x139c19183270512 0x372e33c84e30142)))) (q (q (q (w 0x2d126e6c2590d7d 0x1a8c3674dcf864a 0x9dc347861e9ba3 0x374e27184e706ba) (w 0x270a190c68f0641 0xc846e94dd58d0e 0x374e40d869a8643 0x270c1908dd7942e)) (q (w 0x376634d89c28643 0x1b3a6edc6851385 0x9641468db10c1e 0xd3a6eec9bf0622) (w 0x155c1c08ddd1b96 0x376c4da85a30c0a 0x2bac22783a303f6 0x37644128a0b0ee2))) (q (q (w 0xc4422084e109ca 0x372e1ff8359137e 0xfa45318db106b9 0x23041098a2a9bb3) (w 0x129c254849f1bb2 0x37664dd89c3137e 0x37646eec6851369 0x1bec6eb83ff1386)) (q (w 0x248419089cb1b96 0x270c22089c71baa 0x2bec1648b6a8643 0x27c36686cb1b76) (w 0x3d45884dbb8d46 0x2eac6d0811f136a 0x24841c183b91182 0xcac1cd83991b76)))))) (q (q (q (q (q (w 0x1bec1fc847b0d46 0x129c254849f1396 0x282c66983f10882 0x2a941d1869b104a) (w 0xc444dd889d0432 0x1bb26e5c9c3137e 0x372c6ecc69d0d26 0x139c44e8cd307e2)) (q (w 0x282c4dd831109ca 0x270c4df869b104a 0x13942738dd89b97 0xf6459e88c09bb3) (w 0x129c254849f0746 0x377e4e189bf0622 0xe646ea8dbb1241 0x1a8c1958ddf0736))) (q (q (w 0x272c37d83f908f6 0x12a424f83f11bb2 0x36ee4dd8441094e 0x218c6efc6fb150d) (w 0x139427386a31556 0x11241d18dcb0882 0x1a6c4128a0b1b76 0x218e4e189bf0622)) (q (w 0x24846f0c1091b7d 0x23044318955074a 0x113c22482130746 0x20945058dcb1b76) (w 0x12a424f89bb0d36 0x270c4df8311094e 0x300c12c8d1290c7 0x268c6f0889d0b2a)))) (q (q (q (w 0x248446083230b56 0x2c5c1d283a91206 0x7ec50587710892 0x127c34d8a2b104a) (w 0x26fc18884a70952 0xc8449d88631386 0x37726ddc955138e 0x13943028dcb8b46)) (q (w 0x13860fd89c309c2 0x155c6edcddb1369 0x218c4df8a2b09c2 0x195c13f44e19386) (w 0x19ac149824304ff 0x1b3c4d1863300ba 0x20943b8886909ae 0x26fc34d88210eaa))) (q (q (w 0x135c13f4ddd9386 0x90c36b89bf10d2 0x1dc44d1805d0526 0x20941018215145a) (w 0x227434d8a2b1036 0x36ec55589cb09c2 0x26fc18884e509ce 0x271c190893b1386)) (q (w 0x270c4df831114b6 0x135e343892084ff 0xfe423d89c307a6 0x138625484a7093e) (w 0x248452dc1111b7d 0x22743428687136a 0x37644e584e11386 0x16ac6ee4aab87e2))))) (q (q (q (q (w 0xc446408ca11182 0x1a8c270840310c6 0x37644e583f908f6 0x12a4253849f07e2) (w 0x2aac34d88251416 0x32064e189bf1276 0x2c4451480f51369 0xe0c5d5811f03de)) (q (w 0x270c0a68441066e 0xadc1648da6936b 0x28a436781ef19da 0xe6c05084a90b46) (w 0x376c351832b0732 0xe6c22289b51242 0x2aac0a6832b0d46 0x272c1fc847b09c2))) (q (q (w 0x12a4253849f1bb2 0x9fc640886307e2 0x9fe4e383211276 0x33c01a8837056d) (w 0x12a46268c2d049a 0x21b4050809f012e 0xcac1e683990736 0x14da04bc4150d46)) (q (w 0x25c26b43218b82 0x270c13f896d138e 0x138613587ca812f 0x30b401a837717be) (w 0x1f2e13f896d189a 0x47c64b807f06dd 0x834688815713f6 0x26fc4c088690cca)))) (q (q (q (w 0x1bd46e586cc80ff 0x230462f807f1376 0xddc61680e10f96 0x1fdc6ea89210646) (w 0x20944118a2d0e32 0x12a424f869b1036 0x272c04b8955094e 0x271c13f896d1592)) (q (w 0xd4270407f9386 0x24846268a891b7e 0x270c13f896d0d0e 0x1fe34b807f113a) (w 0xa341848a3b1205 0x37544908c4d04b2 0x9fc4b68b9304ee 0x1a6c41287710cfa))) (q (q (w 0x1fe4e189bf00fe 0x1fc1bb8dd51241 0x20ea03fc27f12da 0x138656280979842) (w 0x1fc26bc3df09ad 0x9fc4b689c71386 0x272c3478ac880ff 0x135c4e347cb9b62)) (q (w 0x135e4e1827f12da 0x2d1a41bc57d16c9 0x1c64417486386fa 0x24ec34d89a3104a) (w 0x25b437a89c300fe 0x20be6ed89c704fe 0x272a434cdc71139 0x139c1f884090dd2)))))))) (q (q (q (q (q (q (q (w 0x2b143e546e989ca 0x1ba41ae8b95136e 0x1a6c40d8a2d142e 0x1fc49d882f1376) (w 0x270c4e3827f12da 0x138c2738b8e8dd3 0x1f2e09489b709c7 0xd6c2718321136d)) (q (w 0x26ec34d881b0fae 0x34ac4e589c3105e 0x9fc4b684e709ca 0x2841cc8dc91276) (w 0xc944e386a307e2 0x11ec26b8dd51242 0x12a4253849f0dd2 0x1f2c1b044e380fe))) (q (q (w 0x1a6c40d8a1709c6 0xe646e489c31276 0xc944e386a307e2 0x129c24f86e908f6) (w 0x135c6ea89210952 0x65a050c0a100fe 0x22741be8a8904c6 0x27c1f8839b0142)) (q (w 0x1a8c26b827f12da 0x1ba423d8325138e 0x248425484a7093e 0x105c1cd40a19baa) (w 0x1e740cb8daf082f 0x12a41be8a8904c6 0x21a419284a7013e 0x1ba423d86a30142)))) (q (q (q (w 0x248434d881b142e 0x1fc49d84d71baa 0x127c4e3827f12da 0x1fe4e184a70952) (w 0x1fa04fc3c11941 0xd8203fc9c30d06 0x164c35940a1941a 0x1184654427f8c72)) (q (w 0x44c04081ce893f 0x1fe03f88e2894f 0x151a254c5531b59 0x13dc62144d79792) (w 0x86c18a845089c7 0x13961db89f4862b 0x1122273c2131525 0xfa46f0454787e6))) (q (q (w 0x6e00d805e8dd3 0x1b3a02fc3a70a8d 0x371422747cb87ae 0x21a61d2844a905f) (w 0x21a2436c32b06e1 0x1bec531486987f2 0x2302471c3d9113b 0x240e2d8859b0b5a)) (q (w 0x23342d7859d18a1 0x16c44f7492193aa 0x241249dc9d31196 0x300c4d649559826) (w 0x24f42d888b292db 0x1bec3684981928e 0x14a401b8cb09347 0x12bc2cd8920936b))))) (q (q (q (q (w 0x24343518c12936f 0xe8c1d283b712be 0x60454781329377 0x1a7c6b649bf8192) (w 0x169c2cc814f1387 0xc244f449c780e6 0xcc58e80629397 0x28a6283898293eb)) (q (w 0x2a3e34f86a1029d 0x53a2b9c5730d01 0x14a2555c59b0b5a 0x3682564c527006e) (w 0x271c4864b9387b2 0x1aac356814e972b 0x257a5d5c47f0d02 0x14046cc4bc9875e))) (q (q (w 0x7442b7819a9807 0xcc43ec4c43838e 0x1fc1124c818d52 0x28e03f80a2844b) (w 0x2ac2550c07f1541 0x1fc54e4ab180fe 0x10be03f842e953b 0x2a7a5c2c07f1709)) (q (w 0x1fc20e4a9f80fe 0x4e03f8012883b 0xc5a47ec07f11f9 0x1fc4c2431780fe) (w 0x4603f8010930b 0x2bb2004c07f0011 0x1fc5b84aed80fe 0x50e03f814296e3)))) (q (q (q (w 0x346219ac07f0669 0x1fc1794d1980fe 0x237603f88dc85e7 0x367a695c07f1b39) (w 0x18bc12b407f80fe 0x35b61f08a868c5f 0x158e2f885630b99 0x18520a2c1450a89)) (q (w 0x16b45e94d998a32 0x1a741f58a869b3b 0x367e4ea89051186 0xa226d3c30b1a05) (w 0xfc45d842898496 0x36be2cf84789b5b 0x36c64e785ab1185 0x26ea6ddca9114c5))) (q (q (w 0x26ee35883b91276 0x18526e2c3eb1825 0xcb46b14dc784b2 0x372e19586809ac7) (w 0x372a6eac0130f99 0xab44c64dcb8d52 0x376e1888aa49bb3 0x2b02533c28514cd)) (q (w 0x166c0a74ac18656 0x2af26eec6cd1b2e 0x19245534de38de2 0x11ba6f3c5ad1bcb) (w 0x11fc25880110026 0x2413a447f8906 0x37ae18487149bd3 0x4400480131031)))))) (q (q (q (q (q (w 0x1a044da8ce09bdb 0x26d62d185010aa2 0x2400880130fd5 0x37962d38de49bdf) (w 0x263a6f8c5070af5 0x1424340498f865e 0x16b42cd8d689be7 0x37de1ec839a9beb)) (q (w 0x37e628789031241 0x37ee215832b06e9 0x1a026fec5ad1bd9 0x190c30a4dff8d4a) (w 0x167c2d9814e9c03 0x26fe0ed89be9c07 0x38164a583af116d 0x1fd62cf85b30fe9))) (q (q (w 0x381e4b783a512ad 0x38264b783bb13a9 0x22d2705c64f056d 0x381670283b9074a) (w 0x357a706c65f0c3d 0x2ebc4024d5f8206 0x30e44864baf9ac6 0x383e1ec83eb12be)) (q (w 0x335a708c6a108fd 0x1840bb4e138622 0x385e52784509c2b 0x1bf270cc5a1029d) (w 0x3ec4024e1b8bc6 0x191c6f64e1d820e 0x44034e1f9212 0x38861eb86ca900f)))) (q (q (q (w 0x11ca711c22d0145 0x444084e258a12 0x1934322814e9c4f 0x38ae70188ca9c53) (w 0x28a716c4e90931 0x1852113c237044e 0x16d2717c48304e2 0x1aa465e4e318992)) (q (w 0x38d6241852a9c67 0x323e6b18c8f1009 0x38de35385d90dd9 0x38e631e8075058d) (w 0x1f022a6c6a50a99 0x29141b947c18906 0x89c1438a9a9c77 0x191430a4a9b86f6))) (q (q (w 0x14a42be85ea9c7b 0x38fe28085490b76 0x389a720c7b70921 0x16b4713c0090026) (w 0x343466f84709c87 0x37a66fc13f0aa6 0x46460f4e458312 0x3c5334e47820a)) (q (w 0x1a8c57186ca94cf 0x333c5fc8e109c93 0x392e1168a9c9c23 0xdd2726c07f0395) (w 0x393e34b8287084e 0x20125e7c305179d 0x3ec0838d631a42 0x154c55a4d218d2e))))) (q (q (q (q (w 0x394e28a86809ca3 0x156272aca0b0891 0x140c4c14e579ca2 0x368637d8da09cb3) (w 0x21a41c481fb1929 0x2efc41f8a0b0f36 0x36844af83a507f2 0x1a2c4f78e570b62)) (q (w 0x27c44f18e5113ba 0x348264ac92b12ee 0x325664a816902c6 0x27a2690caa308a1) (w 0x1ea43fb8e5799d6 0x1142690cd211cb7 0xee42e083051cb6 0x20d45df4e5b8426))) (q (q (w 0xfe472fcc411cbb 0x26b2731c95f1cc3 0xee41098d219a42 0x25dc4768c951196) (w 0x39444ee85c11256 0x27ba64ac9e313e2 0x399e1ec8e658d16 0x20fc5058e0f1cc9)) (q (w 0x24ac733895f177e 0xf5c7314e6793ba 0x27bc4d68e5b121a 0x325473388cb0d16) (w 0x25dc4f888ed13ba 0x3256728892b13c6 0x394607d81071051 0x11a725c1651c95)))) (q (q (q (w 0xa1465a4e5b8126 0x3f408681631032 0x1a244f74e638d2e 0x3784734c3e91ccf) (w 0x2efc31d8bea9cd7 0x27741f2895f121a 0x154c5a284f104c6 0xc4473589d3135a)) (q (w 0x278c1bc832313d2 0x396a5f5c6e913de 0x98c1a9843b0056 0xe8c6df4e5b8212) (w 0x27c45f589769cdb 0x1b2a5f5cc9511da 0x27bc4af8e6f8d46 0x11341d183c10752))) (q (q (w 0x1efc3fd86331416 0x27a437d8311165e 0x278c2c489770426 0x3f408688048f7f) (w 0x5bc01580469ce3 0x399a023c09303d6 0xd4c023843b07a6 0xa1c1428e7106a2)) (q (w 0x156409f8cb506de 0xde419186970a1e 0xc1453c8bbe9ce7 0xf9c1e9890d12be) (w 0xdba53cc3a31a52 0x28941f887ef170e 0x170453c89ef1aea 0x154c088835113ba))))))) (q (q (q (q (q (q (w 0xc8c34b8e7313a6 0x84c4f888ed06f2 0x278c4bb8beb1196 0x81c2f54b87992a) (w 0x325637d86ca97d7 0x1bec7244e738c86 0x20c0e84e49971e 0x23ca73bc5b31ceb)) (q (w 0x39e655d8915074e 0x1a8c6a48285183d 0x39ee34b832b10da 0x153a691c6971a45) (w 0x1a145c34e7d8bba 0x39460858e509cff 0x248a740c687170d 0x368673f8e811b42))) (q (q (w 0x249440d8a2d177d 0x245449185530d36 0x39fc5c38da11d02 0x275c37d8dba9b43) (w 0x23da6d0ce7f1b42 0x23ca6ddc907177e 0x24bc46989150f76 0x36841f583d90d0e)) (q (w 0x1a0c4964da1970e 0x36845c38e811cff 0x277c5df89609b43 0x39fe3438e7e9d07) (w 0x242a742c6fb0d99 0x3a12743c2131bb6 0x376c4f64e899ca6 0x2a4c4944e8b8426)))) (q (q (q (w 0x3a3648e82130b12 0x22c47468e891245 0x1a5c19586a30d0e 0x22d2744cda1170e) (w 0x3102746c8c5177e 0xfe4509c69b1426 0x1a1c49789151162 0x3a266d08b871d12)) (q (w 0x112c1eb83f91229 0x20941828a0b11e6 0x22c4109869b167a 0xe8c740892f11a6) (w 0x36866d08b871d12 0x39fa740c6831199 0x12226d0cb871b42 0x170429a448989b6))) (q (q (w 0x3a3e1eb8c129d13 0x249a471c6a311c5 0x2e1c6d08e918d0e 0x35561088d549b43) (w 0x3684749c687122d 0x9cc4094da1970e 0x3a56341835304d6 0x3a5274bcc3912b5)) (q (w 0xc8c34b8cb5026e 0x3684374810906f2 0x396c0b74e99970e 0x4241bc832306de) (w 0x4dc1398d3e9cb7 0x35241a982631cb6 0xde41918e4b0212 0xa1c6d086e90d2e))))) (q (q (q (q (w 0x1ffa69fce99050a 0x1a0c4bc4e4b84e6 0x3f40868c1e9cb7 0x35241e986a31b7e) (w 0x253a74cc3790646 0x3f408687e31882 0x3a7602383529d37 0xfc474c843b1d36)) (q (w 0x3a7e1bc832306de 0x112c1828213115d 0x3a861d183cf0892 0x11c425584731cf9) (w 0x23ba73ec0fd021a 0x36fc7508ea38d06 0xfc46a484291cfa 0xde4191813f06de))) (q (q (w 0x3a0273ec8251416 0xd5a750c44b0426 0x3a6c75080470746 0x282c74f8e7d0876) (w 0x4fc1b783f1104a 0x31a273ec3790646 0x39f434d4e9f8d06 0x3a9634289ce9cfb)) (q (w 0x154c69f8b871cfa 0x32d414383791a46 0x39f634b8da1027e 0x112a753c68513ad) (w 0x235a736ce9b1cda 0x39b274dc8e7177e 0xfc474c8e8d0426 0xc8c34b836f1a46)))) (q (q (q (w 0x282c40d8a2d06f2 0xc142284ea9904a 0x3a341098e9b1d57 0xe8c1f383d31b76) (w 0x28b475481631b7e 0x3a6e4128a0b1036 0x1f8c40983c11d41 0x3a82754c0fd021a)) (q (w 0x2e1c7548dbf0746 0xfc469188251416 0xde4191869706de 0x34fc73e8e9b1b42) (w 0x58c74a4ea19b42 0xc8c74d8ea1026e 0x39f469f8da106f2 0x39f65c3869b170e))) (q (q (w 0x348c1f88e991cd9 0xde4191869706de 0xf9c75589109cdb 0x39b40b18dbf0746) (w 0x27ca736c8cf0426 0x282c7368e9b8d06 0x39f4478869b104a 0x34fe69f8da1170e)) (q (w 0xf9c1e98e971211 0x1a0c4f24e6d9b7e 0x20945058e6d1cfb 0x2e1c4f38da11cc6) (w 0x2e1c69f88e90d36 0x3f408687fe9a7f 0x36ae6d5836e9cc7 0xc8c34b8e9d06dd)))))) (q (q (q (q (q (w 0x3a6421d8e6306f2 0x32d41b78d23050e 0x398e1bc83230d2e 0xd4c74bc26b1c95) (w 0xc8c731813702c6 0x2e1c69f8e5b06f2 0xc142244b879b42 0x71a6d0c3b71a7f)) (q (w 0x72a731cc4303e2 0x1a1c4584e998b3e 0x381670289149d3b 0x3a861098c410896) (w 0x3aa61ba82510731 0x14ee02080450a75 0x3ab61de83051679 0x234a757c6871249))) (q (q (w 0x16cc6b44eb18d0e 0x3ad611181c69d67 0x262e2368e891315 0x241a710c6a31c41) (w 0x23143f583bd090a 0x1a6c3bb8e8c9d13 0xf046f088c28eef 0xe8c5a383a313aa)) (q (w 0x2ad2746c3790646 0x3ae62878eb78d0a 0x277a111c2231c45 0x11cc4214e238d06) (w 0x295c34488cc9087 0x3aaa75dc8230fee 0x33f45584ebd876e 0x19fc4c78b2899fb)))) (q (q (q (w 0x30d62df8c349653 0x230a75fc57d1d09 0xef47554ec19206 0x3a12762c2131d87) (w 0x25c5df4ec78746 0x317662e86ce9d93 0x30e458a8e0f121a 0x140c5df883f1416)) (q (w 0x2b1c4c8852913ba 0x274c35888cb1276 0xfac4c886ce9d97 0x2ec54e4ecd8b62) (w 0x4fc0bac17502e6 0xf4c1a74a9d8d32 0x121475589069d9f 0x231474487eb0426))) (q (q (w 0x38161d48e049d13 0x1ba453c82131195 0x5cc09b88049da3 0x11340fd827304d6) (w 0x61c75a4ed3860a 0x311c76085289d6b 0x2d4276ac50f0a02 0x39fc4718ed78d0a)) (q (w 0x2cbc4944ed99d3a 0x1fdc1098589123a 0x38fc4914edb9046 0x249434b813f1db6) (w 0x208c3fb82130d0e 0x23cc1eb8c5c9c7f 0x14a47558ddb0a06 0x15f434389231d8e))))) (q (q (q (q (w 0x38fc2e085eb14ae 0x282c3fb8e7f0d46 0x84c5c388251046 0x275262eced90d36) (w 0x98c7404e3f8d06 0x3b6619583791b72 0x3aac1a883cf121d 0x170475d8a251d1a)) (q (w 0x3b640ce82131c46 0x20944118a0b0fee 0xcac1bc8a9d1b72 0x31765c38c5d0d36) (w 0x39fc5c38ac71dad 0x24545df89249d1b 0x3a7474686871d77 0x3a3640d8a2d18ba))) (q (q (w 0x3a8476cc3f90bc9 0x282c62e8e8d033a 0x3aac6dd4e8d904a 0x1ddc1d183e70426) (w 0xde419186e906a2 0x36ec3418e829b77 0x3a341918379153a 0x206c4128a2d1416)) (q (w 0x317634d8c5d170e 0x24145df88351871 0x3ac26ddc957139a 0x20d46204e8398ba) (w 0x235c73087769d1b 0xde41918db90dd2 0xde454e8ea311ce 0x2e1c62e8e830646)))) (q (q (q (w 0x3a0e1f8816098bb 0x209474e8a0b1d41 0x11c438b8e830d36 0x3fc51c85011652) (w 0x4fc76b810b021e 0x28e662e8b870d32 0xfc42be8ec70895 0x84c0b085c10bd6)) (q (w 0xcac45887f9124a 0x43c07f86870d46 0x282c3fb8ed70216 0x28e462e88251046) (w 0xfe47464b298d36 0x1a1c2f287771d76 0x2ca43428b510216 0x1dde73f8c5d1472))) (q (q (w 0x47c09f83211d11 0x20943eb8a0b1cf6 0x28e634d83791036 0x4fc5b88d2308e1) (w 0x20a42428dbb0d2e 0x3a7c1bc8a390d0a 0x3f4084810d0222 0x28e662e8b870eee)) (q (w 0x28e43bb811118e5 0x2a146d0477798ba 0x2ad251cc3b704be 0x238c7324b298eee) (w 0x257c7658e6491c7 0x2e1c0ce810b11c6 0x3482471c50f1256 0x24ac1dc82130b82)))))))))) (q (q (q (w 0x2d4469a871696a3 0x2d46195850f0d2e 0x277469a85bb1711 0x1e845168bbf0db2) (w 0x2d444af83f910d2 0x232c109868b13de 0x24ac594850f11c6 0x1ddc34b88ed170e)) (q (w 0x14362bb850c90d3 0x4fc54e8d231ce1 0x36aa471c3790646 0x1f5c5168537023e) (w 0x84c2c485eb0fde 0x1a5c4e98e6b1196 0x27742e083790646 0x18ec4f44b2991c6))) (q (q (w 0x2d463d18a1f0d66 0x22ec53482b715f9 0xa1440280390a5e 0xdbc1b68137050e) (w 0xc145a8844d07e2 0x232c48682130b1e 0xd4c34b8263079e 0xd4476889ef0746)) (q (w 0x27741bc83230222 0x33c4486426391c6 0x2b1441f8a0b1da6 0xe8c131895f07f2) (w 0x2ca4088835306a2 0xc8c1bc88e313ba 0x1ddc476887f10d2 0x263970e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,89070240825456),(13,193140409339130255956431208457),(19,8117522257818525302908),(35,57732997031599028166639764),(40,10330361346456203501573),(47,11806208973589176516653),(49,116561924366468),(50,10201669764),(51,10201727113),(52,234972378682401629920674220171352545369729375154601990),(57,9445872497403912102008),(63,1139539363417579677),(68,108312365498509),(71,14942214005766452543494),(75,3137657),(79,96718677764131256136867865),(80,51509167028039284333773623038140612612),(81,95668115996806),(88,10330613552982870097937),(101,1896029738250698771),(115,144294679113628446740587202770715113734148),(120,10330505473189352775685),(121,2576128492272046993798200480104454),(124,126033652970105136648265733),(147,1764762774112797123438590556241924),(152,27204003916433218269806615),(153,10256777044239291965458),(154,959369535638675603),(161,532372554352735999789439778950),(162,4990007617582793537179848369430674),(163,963857191877664914),(164,963870386419859607),(165,1004420376862843026),(167,128657491853432),(168,139104127500408),(176,7010587004608913285269),(186,609131788111892360949530804372),(199,7859155234852317593747),(201,986391685037916307),(234,1585320401322631191),(239,4464548949638263283732),(242,130869688240410236721250326),(247,117658147291287),(270,1582186419313723367543556622385158),(271,1947304454500553425822304321011718),(272,1947304459941199242945950717706246),(273,783714856385847430),(274,1013405584475791494),(275,869290396399902854),(289,1333091880732483592),(292,1878024136908111907),(297,7084364974254520827968),(302,119988322805682997972582406),(305,628941246887245566039978418241),(306,402905289620160521229942052066356835172356),(318,1324083581899038754),(319,14020088508100255383581),(324,100067236438181),(366,1333126515751460900),(377,102815948365981),(381,3300616468448258166928639950385675899053867012),(383,11806208974139200757801),(384,10920981428633671639048),(387,10920675176161690656776),(394,11806425167262682415121),(395,869292046472691846),(397,12886352044),(400,1540300898059345942),(410,619044377214654560521313239220),(415,2105416),(437,855785096552431766),(441,11806425149670295044137),(459,855787295844155546),(462,14794640053176776130566),(514,1396148323769245737),(515,1396148323769114649),(521,2555776747748960717202868393869318),(523,5071181815188910778404036479852698),(526,869299743725060230),(535,1148522920890466438),(539,1144019871287689398),(540,1825580282690812405835944039596036),(567,887298196832829572),(568,109412279795844),(569,950348591616016516),(572,1053962173800874068),(573,1053962173263855674),(574,1459212463857246212),(575,128657491927237),(578,1139511872942612643),(580,2656650927478499573766),(581,21878194247),(582,1753287),(590,14942340130748496445506),(591,77680605200228623989243948),(592,923326993851793540),(595,66497856869822970247463045),(596,64987621946023566655037574),(597,986377388634980484),(598,1058434982672908420),(600,128657491853447),(602,1531270607986597908),(603,202317723459632),(607,34156139261161302376448008),(609,1153060606855192764),(614,99517815881786),(619,693313525352763388478915551252),(624,572023679639806014),(625,12987016787981905403921),(626,11806425149670294986797),(627,36574175444402937182822429),(629,2576128492272047016320048250077190),(633,12986944727637813633041),(636,12396716465226405969936),(637,15034097868),(638,14027423888),(639,15034097808),(645,9224371956933029175443),(646,963886882651070610),(648,279803768465896887926265290777),(669,188022797295623),(675,11806208974139200823344),(678,1153061708850094270),(687,119311239938145),(689,7140274776597630169522229465055262),(691,1932095923363209242),(694,8154447273364238590130),(697,1108008118578200754),(714,66498742336049359281422377),(734,2150175607069896720337866078683142),(737,11806353092076122742801),(741,12913153249393756520478),(742,12913288357382577635358),(749,1008928926708973726),(750,1144037465621479582),(751,1144037465621446814),(752,1144036915530088606),(754,1523770),(791,9261323968782303264931),(812,1720444883825049647),(813,1765472634030342190),(814,1648386740300103726),(818,1720444883153936415),(823,13577880060690826919984),(863,19647258394221893753503752),(884,1139511323186667673),(885,3088727),(895,14351864145614343290884),(896,14352044320389790793794),(897,14499438098204019703812),(898,8670771450496058425507),(899,14647012050793696116740),(900,99136086609449551411879961),(901,15089733908562725355524),(902,9683318179836781399130804282615724925999397445659),(903,980472087565787576298069237766),(904,14351918195407746891782),(905,2892119),(906,4464440855001540362265),(907,1139545959749345458),(908,3547417),(909,3449209),(910,990910679572750483),(911,1582216129874555527191914881269764),(912,3219725),(913,4103509998749566675668713971934376837274386438),(914,14462598659850004201478),(915,129660245848911147956273160),(916,129753379152005),(917,129660762420795607546544150),(918,15089787958356128956422),(919,124825059142337090847719446),(920,128452353245149422426816524),(921,1878052727834763290),(922,3481929),(924,1744480360882367976155257424183302),(925,3350807),(928,10367579129515149434912),(930,3514649),(931,16980598910),(932,3219739),(933,8744815141316982169778),(934,1914161240856166448),(935,3350811),(936,3416349),(937,3547421),(938,3481969),(939,3514697),(940,3514711),(941,74356059205296692592320662),(942,3416379),(943,10920720216006859235363),(944,10883876259756947587076),(945,3252519),(949,3449129),(950,11400416626716331769881),(952,3547433),(957,3416365),(958,3547437),(960,1391629878721413128),(962,3547445),(963,2029312998639262662664),(965,3449143),(966,76472675527300427052908684),(968,3547447),(969,3383611),(970,3449161),(973,3547451),(974,869297544769216676),(975,89070240825351),(981,176480139853886),(982,3187055),(984,3252549),(986,3252551),(987,387348603703902224),(989,4686017966015225634857),(990,14499618272979467206722),(991,5152286694497991080971751974576157),(992,972894631594500229),(993,33854018603825024037568558),(994,14610298737421724516418),(995,89070240825423),(996,15053020595190753755202),(997,9335178530961013301421),(998,89070240825416),(1001,279803768465896887926399508505),(1002,3416405),(1003,3383639),(1004,140204511477938),(1005,774708206148550700),(1007,89070240825384),(1008,1144003375592931454),(1009,729668911339962396),(1010,1053962173263740972),(1013,963859390498111574),(1014,12949965645805820968966),(1017,2892057),(1018,9335106465118087782454),(1019,3514721),(1020,810737003167514676),(1023,864780198695960640),(1024,1126035161471164563),(1025,819744202422255670),(1026,89070240825464),(1027,13540207406371123019780),(1030,3121521),(1032,729666712316706840),(1033,1134996176338190460),(1036,1008895386771816544),(1038,3088753),(1039,116012168552597),(1043,1139532766214004890),(1044,954852191243370580),(1046,37782916796570231319535641),(1047,34156213048133198765490208),(1050,3137857),(1051,1139548157295566941),(1057,66498779121444518171295876),(1059,36271943989495429450670105),(1068,972895731105652759),(1071,65894279507321682803384404),(1073,7859182273494592667801),(1078,9076640358562769715350),(1080,66801232054392092378579076),(1082,554626153516774707917492453380),(1083,990909029164671124),(1099,4320608862524291282464005604655240),(1102,628950013739444765226236870813),(1119,386269332112014665571836854288),(1120,1053962173263609884),(1134,130306759041187),(1150,58337570662409229239976070),(1153,1139539363417989148),(1165,1112493574183149722),(1168,9298212976966775767068),(1178,1067470223769706644),(1181,995363695423553564),(1190,65289853400927223948673158),(1191,837758600931737658),(1194,76473782453570628947181612),(1203,986391134744920196),(1206,89464938379002743993171993),(1215,8302025745498272915603),(1216,8154280603887161753628),(1217,8191345281055680061597),(1218,65893984296366659362726035),(1220,64382863906313925882445964),(1221,1540348728828502083),(1222,140203572158634),(1223,109413689352324),(1224,1130524467246309524),(1226,117659959255191),(1228,1396149973036687401),(1230,1062181872851422762905601449992),(1231,51510160895823749418672850371321397252),(1233,76776124661002921754230972),(1242,626473226818939845815429423238),(1243,8154447286004326498332),(1244,1008892082800304153),(1245,9334592979436168519733),(1247,3320801272524366372887),(1249,1153060608599883949),(1251,9445872500152691171448),(1253,65973986369577),(1274,116561454334093),(1275,11806425149670093676589),(1276,11806753971270857531447),(1277,12987016787980898795549),(1278,1540284404713578527),(1279,3416373),(1280,9445872513899807908021),(1281,2150158270771006118228631549427716),(1282,864796144299327633),(1283,767597181486164828240636002359),(1284,3449113),(1285,3547457),(1286,1582191373794258791636246970105860),(1287,8782892480497841726446253493133320),(1288,1445681871416754184),(1289,4464548950739855564829),(1290,1697892797807820832),(1291,3383607),(1292,176475777458198),(1293,1126035161471139987),(1294,3137905),(1295,3416445),(1296,3121473),(1297,2629917),(1298,12987070831177568092189),(1299,7859159751647963676829),(1300,8191345281056015605917),(1301,4464621008333893345312),(1302,3383679),(1303,3449175),(1304,3137847),(1305,9335178530960543547549),(1306,4685968426419526008880),(1307,589877),(1308,2398355981899217051668),(1309,869295895300423853),(1310,11806208974138462412825),(1311,129756667609221),(1312,12987079838376689066016),(1313,227055460081686),(1314,2629753),(1315,696392),(1316,100065961246871),(1317,544971293200973872),(1318,959370087072440467),(1319,2892097),(1320,137453383598258),(1321,1445708813008863264),(1322,12986944728738600329245),(1323,12986944728738130567197),(1324,1474632),(1325,959370087005331609),(1326,1139534415213011092),(1327,990909030103941253),(1328,1153061709319864508),(1329,9445872513898264363165),(1330,8302007727800892956829),(1331,74356833941526190629347480),(1333,2150158270771006118235229424582662),(1334,1400637077976170516),(1335,1720444882952609847),(1336,1004422574141300882),(1337,2548009),(1338,3137889),(1339,4685968444013859799120),(1340,42040669190285736690028922988904390688),(1341,833265447134036008),(1342,1157564200911634496),(1343,7859114700806403817619),(1344,954858789118541908),(1345,76473265944723370471096468),(1346,1445688469291827220),(1347,1153060609606516909),(1348,869298094323474579),(1349,846777897163366547),(1350,7859128224799693914259),(1351,139105066909816),(1352,140754468954238),(1353,4464621025928092917792),(1354,990912329042010260),(1355,103366442524835),(1356,12101573072442572177416),(1357,7121267459704650645638),(1358,65289927187904619238072468),(1359,105015240040582),(1360,869299743993495686),(1361,65975060144169),(1362,544971293066657824),(1363,1153061709319864540),(1364,9334881263146218397860),(1365,1139539363417989240),(1366,6936791021115491508372),(1367,1139510223138218132),(1368,619026846056096037842839535750),(1369,14228062261),(1370,14228553848),(1371,16913170485),(1372,71333560175304735051776163),(1373,837764093053476917),(1374,9445872513898264404125),(1375,12986944727638283100185),(1376,9408947465916891193494),(1377,9445872513898734117021),(1378,1720444883154165822),(1379,9335025397028340605081),(1380,990910679573217413),(1381,9371810715761507786807),(1382,9408979025751650787518),(1383,9297996750854388424749),(1384,19647258416743740181028889),(1385,1445673074249859080),(1386,11584848045254686203930),(1387,837764099160416317),(1388,1148557009039663292),(1389,75564800543959785789448349),(1390,1396185707433091094),(1391,1477220814650114065),(1392,628947897159989213746773057686),(1393,76776013994056423057088690),(1394,13577312604388260847633),(1395,1744450644276205706123557501714436),(1396,990912329042010308),(1397,11806488200064943972400),(1398,7121267469050499432582),(1399,9445872513898734166197),(1400,1148557009039663285),(1401,1139531116543770772),(1402,990910679573217485),(1403,869297544567750809),(1404,995382389537726610),(1405,121506639339669),(1407,10920720214357323309064),(1408,20804198407),(1409,74356870835014338048475289),(1410,1053962173263806516),(1411,9335110950025413558412),(1412,135255903486023),(1413,7464738897164648659755831371792432),(1414,1445673074249875476),(1415,4464440851152175808532),(1416,544953148775776276),(1417,1153060607593390268),(1418,96718751551107552183230505),(1419,11806208975238712369193),(1420,10920688689159931633669),(1421,117111747092643),(1422,13758660749),(1423,139650057355385),(1424,10330505466592283009044),(1425,84628386370159656615223316),(1426,9076626847213795401767),(1427,4685981935568670810153),(1429,11806208975238779346969),(1430,11806208975238712238105),(1431,12987016787981905764384),(1432,2695489),(1433,9076626847213796114495),(1434,84628386424220445135052825),(1435,17046683733),(1436,139105066270805),(1437,846776247694762132),(1438,4464548950739721256989),(1439,71334187369105191335133341),(1440,1004422576154566802),(1441,9261256434031359631513),(1442,7859159753297432559773),(1443,7859159753297432559769),(1444,76472417272896590869577881),(1445,36574175444388092903268381),(1446,4464621008333759160352),(1447,1396163717401862169),(1449,1582191373794443236556237485244420),(1450,215421214094099937019488895001),(1451,7121271974300132548756),(1452,972894630655189140),(1453,65289853454972069885542548),(1454,65289853454974268908798100),(1455,12101501001654193168401),(1456,1337631218984419376),(1457,9335025395928627650708),(1458,1139548159443697773),(1459,5071181814282179479670321510105242),(1460,19647258394216945212899336),(1461,842272647731773588),(1462,2398355985748178812960),(1463,995381289220677764),(1465,10330568524683177787400),(1466,66497856833785376866992273),(1467,68010194762987969937875091),(1468,6899884019419941470371),(1469,131403183644834),(1470,71284841281583696477548920407461142548),(1471,837765198806908986),(1472,9076798002144061571095),(1473,13577312604388260913200),(1474,1148522920622030982),(1475,9371954915070881226905),(1477,9076798002144061104275),(1478,1139541012483883066),(1479,130856313733286),(1480,1585389670891225168),(1481,1153060607123480733),(1482,9445872500152690737196),(1483,2576128491667288936085706539925510),(1484,999917878962176150),(1485,5071142200200959281524266887250066),(1486,77380661362296176107815099),(1487,1126035160867070115),(1488,13577312604387119833129),(1489,8670825501939333521581),(1490,9408965512754416566462),(1491,8670825501388973645981),(1492,855784546460819582),(1493,74356797165139330707374200),(1494,9224227824150619988131),(1495,609131486101802892525762019448),(1496,9408965512754617630815),(1497,1058449278337654947),(1498,137453047832754),(1499,4464621025926280749085),(1500,1058441031262027910),(1501,38385571736276898901295112),(1502,1582191373794258791633498526580740),(1503,14093884482798926438459),(1504,106179065807071620372715647736749119029252),(1505,1139541012483833908),(1506,1139548708125474840),(1507,84629234974443437727916057),(1508,837735505482653725),(1509,314473040889314287644366315545),(1510,172882219992847520165363537198432517144580),(1511,19647258416742091249156116),(1512,34155733455309677091069977),(1513,1053962173263904832),(1514,1657454962584191024),(1515,402940850404186847824350041696658451013640),(1516,2150098839976533167854894152990724),(1517,2251510887994791519974630409420804),(1518,2292174757820739162940200003551238),(1519,846777897163399315),(1520,9297974263098257735804),(1521,846777897163530403),(1522,815240603533222008),(1523,9445872513898734067869),(1524,11806488200064876650521),(1525,12986944728738600329247),(1526,742796666782169733297973993489),(1527,4685981961960506769456),(1528,10920801280799883427865),(1529,12886352031),(1530,846777897163571373),(1531,90675745743992145096056844),(1532,139103993299132),(1533,1391674414512865328),(1534,128657491853352),(1535,6936804533563640938629),(1536,1139540463869198524),(1537,7969961830873553936539),(1538,1720444884227678255),(1539,129661463554701342867070988),(1540,25636626511),(1541,732949361297151356018886983688),(1542,210015244001311),(1543,141304291393633),(1544,141300130111585),(1545,1139548159443697837),(1546,9482765963556937007156),(1547,1157564205408059488),(1548,1157564200911495232),(1549,10920783266401373855749),(1550,193520556695584),(1551,75566940325728392431321220),(1552,3448953),(1553,3506297),(1554,1139514621720625180),(1555,139104127500400),(1556,2302073),(1557,7084396500551222886548),(1558,869298094457921684),(1559,1837537924649664558),(1560,1139514621720789020),(1561,153933775577095),(1562,12987079838376621940768),(1563,10920801276951391404057),(1564,11806488200064876781609),(1565,11806353092076257116185),(1566,4464548950739654148125),(1567,11806353092076257058845),(1568,11806353092076257107997),(1569,465521675725584822268471689356),(1570,139101375668388),(1571,1139545961427255474),(1572,4464404815758087077908),(1573,6863004036023486423098),(1574,869298094457921700),(1575,118479416146543790589607942),(1576,1135035763589218428),(1577,864785694038827049),(1578,77380587521250845002809429),(1579,1396146124209070102),(1580,128657491853424),(1581,1139541013557887088),(1583,10330361344806667583505),(1584,1139548708125802560),(1585,4464404832802060869657),(1586,36572404390312834182127641),(1587,56219515233088589376233497),(1588,138552693194873),(1589,210021687222334),(1590,1130506872711053460),(1591,140202431144114),(1592,815242252062326824),(1594,1333089131953414152),(1595,819754649997312054),(1596,1720444884228071486),(1597,77078245480484178364817503),(1598,12101392913613734617113),(1599,10330613560679854186504),(1600,140201826934947),(1601,7084396500551826866324),(1602,7084396500551826866197),(1603,11585127267881558818842),(1604,1720444884026351671),(1605,636367678935053050150688850041),(1606,1107994372266549359),(1607,74355948497810650423132280),(1608,846777897163325573),(1609,684609272277508120),(1610,76776124724059913875620028),(1611,2576145827663652890332513010057222),(1612,23576045938032255156076560),(1613,815240603533221972),(1614,4685909891718796730393),(1615,99517815881848),(1616,96718234826097956214775833),(1617,815246651317002387),(1618,55012803243485373355442204),(1619,6678496064539347533868),(1620,846777897163325484),(1621,84627500890415321537781780),(1622,77380661420849021597499567),(1623,3468379733113528696857),(1624,887309743919513732),(1625,1058448727910678691),(1626,9076622342513851834518),(1627,963870387829194903),(1628,819743653069250706),(1629,1396185707835744278),(1630,9224227824150619857043),(1631,15532487295378376564756),(1632,3023169),(1633,11806353092076257116191),(1634,1400655222401269792),(1635,990910679572963476),(1636,12482945082),(1637,84628386433217747979804692),(1638,96718751551107552250355753),(1639,626473225859655108036547354772),(1640,113944837495814414101848084),(1641,11806353092076257017881),(1642,1153060607526346940),(1643,13577312605487772540976),(1644,2398355982998929932310),(1645,84628386370166254490329113),(1646,9335038908376978964628),(1647,532378599941069271115811201170),(1648,990910679707459780),(1649,11806488226453558517792),(1650,314470926191611300160465256496),(1651,2287643980713353723924),(1652,972894631594852373),(1653,12987016787982039982112),(1654,104465886896278),(1655,11806479192865823391789),(1657,89466598585973777509982233),(1658,9482702919763586662558),(1659,19647332235236435579551752),(1660,9445872506202085826686),(1661,4685909895569302077472),(1662,4138077081123561902506967917707388),(1663,14130642845363660619801),(1664,227064117452862),(1665,11806353092076122800153),(1666,1459212463857246217),(1667,9335106465118356217914),(1668,465517444485211665817465389188),(1669,12987079838376621899805),(1670,968391031162069145),(1671,12987016787982040137801),(1672,12987079838376621506589),(1673,7859128224800969097373),(1674,55012803315556162741665940),(1675,819684822552518693),(1676,70730204146705234585125013),(1677,11584834533905108541466),(1678,8744815141316914987162),(1679,96718677764131257546350633),(1681,101167352012950),(1682,9445881518899301408958),(1683,84628386370172851560062996),(1684,9334903781140932263999),(1685,1139541012483776675),(1686,6789217065776431997076),(1687,9371761239394169684094),(1688,7951650389208442629143131976761350),(1689,1067448780742549666),(1690,116006530498644),(1691,544758907139085341769740632196),(1692,959372835784401053),(1693,7822284272946888998961),(1694,1139515171880214682),(1695,11806208975238779478057),(1696,14093884482798926389303),(1697,990909029164441747),(1698,828761849185075237),(1699,7084252354570109820987),(1700,1107986675685277831),(1701,56825417187140972093513861),(1702,309519165960682791220285775897),(1703,116561924366485),(1704,42207978814358774201044346730204922019),(1705,66497819940297229112336524),(1706,12986944728737324965905),(1707,9445872506201146138781),(1708,1153060609606901948),(1709,7859123712404174839860),(1710,76473192162267170082291764),(1711,959355791609077880),(1712,9334899274795613192332),(1713,100617327509624),(1714,14027366544),(1715,1891547581784653856),(1716,1144042962843959422),(1717,7969822186296669536388),(1718,1153060609606557869),(1719,75566534542408513138040986),(1720,7969822186288145670153),(1721,4685909894469454905376),(1722,38388006895679900658155549),(1723,123151745294385),(1724,8117526774614708363421),(1725,8080529691580627828893),(1726,10330361346455935041553),(1727,846776247694680212),(1728,66499000599488434414002316),(1729,1058449279075770522),(1730,959366238379024541),(1731,990909028023566469),(1732,1697926885017313342),(1733,945892580172138578800318054491),(1734,1139531666702049437),(1735,9335106465120168362038),(1736,846779546632364180),(1737,1396185707433091110),(1738,544755279439118144216222564484),(1739,1153060609606656188),(1740,1062971022390223012),(1741,98960409002033),(1742,76473192162267170082390080),(1743,77380661249645155413491740),(1744,11806208975238309716009),(1745,99143944922432098707775505),(1746,2580791),(1747,96718234970215894344900633),(1748,215421214094099937019488870425),(1750,9408965512754616852543),(1751,76473192162263870943240276),(1752,9335047913369357680668),(1753,990909030104080532),(1754,1012664271464551554390421651462),(1755,102816485318804),(1756,9334894775594569318548),(1758,11806353092076055748637),(1759,846777347407552660),(1760,11363464594522804396052),(1761,824258248618221716),(1762,1139548159443574941),(1763,15839297573),(1764,100067236470951),(1765,1148553159004086455),(1766,49870588406075404371361800),(1767,7859159754946901352605),(1768,1139540462862303419),(1769,3375225),(1770,8634058123374821933128),(1771,2547833),(1772,1148547663123669165),(1773,4464621008333759127584),(1774,77380587633866128213115000),(1775,76776124724053314658336941),(1776,846777347407585433),(1777,9408979025750845300893),(1778,1153061709319774413),(1779,1153061709319676109),(1780,70730204146705235658973346),(1781,36574175336290705454956569),(1782,1053965472738410592),(1783,1053962173935091798),(1784,9224371956933029716122),(1785,1126035161202704531),(1786,9372085528807870210174),(1787,76473782318448895560229018),(1788,1053963823134769180),(1789,9408947465916823945366),(1790,76473192175779618567659616),(1791,1148553160681996466),(1792,139103993102500),(1793,1139539363417530488),(1794,58035302341031319535329309),(1795,7822284280641524047925),(1796,9298113881829370470453),(1797,76473302901271258052518050),(1798,1148553160681898150),(1799,792358096674310396061489307689),(1800,626464158657740063340095643796),(1801,111225344864155832655814697),(1802,65288783381669163501232261),(1803,1589806406616612896),(1804,8634089657922894864504),(1805,141304157175905),(1806,729669461565677688),(1807,76473302856242410617045036),(1808,1153060608666984621),(1809,138552827387990),(1810,968389929234120836),(1811,1053962173263577112),(1812,130306759041144),(1813,1139539363417227292),(1814,1477295581642129416),(1815,129756667682949),(1816,9298167940976811344069),(1817,9408695264887715373203),(1818,972894631594459269),(1819,9408947493956786774206),(1820,742798178566701107933872422941),(1821,4464621008333893500969),(1822,129205771018404),(1823,138552693170260),(1824,812114660628139026813890576400),(1825,76473192162267170082062360),(1826,63475505413778654446649491),(1827,619044376439724661944037318790),(1828,42208120870462927505743229975505813670),(1829,7084364966557604003904),(1830,626468388975559821331197542548),(1831,842273747579035798),(1832,729669461565677652),(1833,9224480043873708187826),(1834,1950094376940568624),(1835,12987048313179431575584),(1836,8191345281055881388189),(1837,138551350992960),(1838,11843381705806361141307),(1839,38386973832963681820303389),(1840,4685909891719199416349),(1841,472949921383446610264605212812),(1842,16912416821),(1843,16912416853),(1844,851279845912412245),(1846,435603471037880823179491412406837604524073),(1847,1153060608666992827),(1848,815240603264786552),(1849,76776124724059364119806140),(1850,66498484090639526938181765),(1851,76472122102460217629507717),(1852,837768498280669245),(1854,138553498476640),(1855,16912908409),(1856,138548935073820),(1858,76776124724053316537417916),(1859,425887947099175274361567649821),(1861,628911625584839991207479549981),(1863,1139548159443689645),(1864,123157382897760),(1865,105565196853312),(1866,76169115852790162143723641),(1867,864790645331607616),(1868,76472638611294281497002132),(1869,139654889193593),(1870,98966516473884),(1871,16913170553),(1872,6490846498365312264250346283974685),(1873,16912425000),(1874,123159530381408),(1875,139652204839033),(1876,5071211524843159262822411359510678),(1878,4464548950738714566685),(1879,117659824758870),(1880,12080586792),(1881,76776124651994073097543806),(1882,56826413320329801267052684),(1883,14228553813),(1884,1474645),(1886,11806208970289970487328),(1887,76776124724053314658336861),(1888,9335106465116342353948),(1889,11806208965891655467037),(1890,11806353092075116109853),(1891,76776124724053316537417789),(1892,4686017983609290891323),(1894,76473265926722715320033428),(1895,9334894775594569318564),(1898,5132058761513128342860163120791580),(1899,14228553849),(1900,102263104741439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373542,get4 s2373542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c43bbc9911d09 0x25da434c10b07d6 0xa5c12b48bb8d0e 0x29a6749897691c7) (w 0x166c6ce4afd84c6 0x2d4662385291653 0x1a5c5a885051d2d 0xc8c1bc811106a6)) (q (w 0x2bf472d868512de 0x98e5c3826312ee 0x278a57ec68713c5 0x29fa5a8c2631d22) (w 0x9ac1398819026e 0x1e4c1fc838902f2 0x39b46dc87a112b6 0xd441d1835311d2))) (q (q (w 0x39f41bc83230222 0x25cc4f18b511d4a 0x1dac14a426384c6 0x2d4630686ce94ff) (w 0x23ca5b8c10b1d99 0x43c4024b8787ae 0x2d8e0858b629713 0x1b34365874b1c05)) (q (w 0x1cd44104c5d87b2 0x31ce09b87e08e6b 0x98c4eb8263166d 0x348634389f099e3) (w 0xb742de4d9d84c6 0x98c6ce892e8b7b 0x36ae3748e9a9b3b 0x36ac6ddce8b119d)))) (q (q (q (w 0x4441a883a313ce 0x36744f883790646 0x33c4131897b11e2 0x33c62848e4484c7) (w 0x2b862848ae101bd 0x36764a286851279 0x24c26d5ce9706a9 0x2cea722c3ff07f2)) (q (w 0x9cc4014e6b87ce 0x31c61398c709cdb 0x39ee4a28683128d 0xbbc04580930879) (w 0xe6c1cf84d11d07 0x62435181c70396 0xefc1d389ef12be 0x13461d18805121a))) (q (q (w 0x62465e867b01bd 0x2e3c02584729d13 0x3a2e34a8ae10a9e 0x442d986491345) (w 0x11c43408c470d42 0x1b5c3298e8b0a7a 0x33c44ab453d8d2a 0x1a144828829074e)) (q (w 0x3a0a4d1c16702d2 0x3a140e3839f0b66 0x277c74486a30312 0x1fac1d383bf12b2) (w 0x9cc13589a3120e 0x98c1d18b3b06aa 0x268e0b3816b02d2 0x1a0c29f853d121d))))) (q (q (q (q (w 0x112418287db15c2 0x206c4128a2d1416 0x59c0b4869b0d2a 0xd54139826b0ab2) (w 0x14f64d181691676 0x3a7a29fc683121d 0x38c229ec53d07d2 0x7440e3803b0ade)) (q (w 0x14f41bf49a38102 0x5e41c4453d84c6 0x1e8406f895f0f26 0x1344224850919e2) (w 0x9cc1358305100a 0x39a459d8355121a 0x5a429e89d313ba 0x98c1bf816702d6))) (q (q (w 0x268e6ef89a28a7b 0x20945058b17120a 0x1a144ab88290d36 0xc9c19483250cfa) (w 0xcec0b6816b02d2 0x15f42794ae1867a 0x5e406481cb141a 0xd741af83890cca)) (q (w 0x285c3c98a2d0fee 0x2c5c1d387a10f52 0x38c44d1890c9c63 0x327c4af89ad002e) (w 0x2b844e08997128a 0x19f419d8325067a 0x5b40b581690a7a 0x307a0b6c26306fe)))) (q (q (q (w 0x39ec139826b0d46 0xf441ff885506aa 0x33c434a8e45064a 0xffc722893f064a) (w 0xdfc0b3816902da 0x134c045416984c6 0x2c5a0b6c1d10d9e 0x14c42ac453d906a)) (q (w 0xfa4751416982d2 0x268e34288ec906b 0x5a60b48ae191ca 0x25ba718cc311cb5) (w 0x3a2e4bb8e838d0a 0x192c710416982d2 0x3a5e19287169d1b 0x377a755c60f0d95))) (q (q (w 0x278a6efcb3b0cfa 0x2b410f4ebb9d4a 0x3a660c68e98843f 0x3aea677c30519dd) (w 0xccc678416982d2 0x113c2f386d89d97 0x1edc24a84910516 0x274a145c4f303aa)) (q (w 0x32a2279ceb91dae 0x32a22f3c3a3077e 0x9b44824ecd8746 0xc9c4ab8829162e) (w 0x2f7c1a88357064a 0xeac1c44ed187d2 0x33c406f895702f2 0x20a419485090272)))))) (q (q (q (q (q (w 0xf941ab826d04ce 0x3b444ea8cef120a 0x206c41287931416 0x4242ac86850d36) (w 0x3b4e1398c9e9da3 0xd42678c13919e1 0x274c73483571da6 0x282c58b4edb8212)) (q (w 0x2efc29e890c9dbb 0xc9464f895f04da 0x13cc7688eda8a7b 0x39cc3fa4ed182d2) (w 0x251c35183d91d0a 0x39141ff89450d06 0x392a3faced104c6 0xd5c5ef8351064e))) (q (q (w 0x36e2718c19d1c62 0x4247184db9864a 0x1fd44bb816909e6 0x1fd67398bd282d3) (w 0x2b82678c33319e1 0x1a144f1416982d2 0xc9c13988189c63 0x3b4623f852c9c97)) (q (w 0x2fe476dc67b0d42 0x3abc4ee4edf9d0a 0x383a771c5531dc3 0x39761ec895f1cba) (w 0x39743438ec91229 0x16c476f83d91dc6 0x3b7a72ec1690216 0x23b2771c5b107d2)))) (q (q (q (w 0x42c7718e5d1d62 0x39fc4a24e5d82d2 0x3b9e73f89dc9dcb 0x24aa732ce7f1cc9) (w 0x3bae7328ee99cfe 0x3a24736c26b1cd9 0xfc45a28a2702ce 0x24c456283d1064a)) (q (w 0x1a6c40d8ec9145a 0x42c2a98945127e 0xeac18885469ddb 0x241c6db895913b6) (w 0x1a6c4128a0b19de 0x42c2a989dd13be 0x28b45624eef87fe 0x3bce1ff84e09de3))) (q (q (w 0x257c4f483ab1999 0x33bc4868ccd9b6e 0x27bc562883f1416 0x3bb41ff8eef1de6) (w 0x23b2776c10b1dd6 0x39747768eef9d46 0x36aa72ec16904c6 0xc945a281671d12)) (q (w 0x252c343891707a2 0x28b456283f10812 0x25dc4b8869b1036 0x154c1318e5d1266) (w 0x3a425a2c1690216 0x5a44f1810b1dc6 0x2d144f18e7d168a 0x2d161318d9c82d3))))) (q (q (q (q (w 0x39762db86fb1b2d 0x3a461d18d3f1849 0xd8e020804306c5 0x84c776ca2b13a1) (w 0xffc34288c31deb 0x26b277bc169168a 0x274c5a283ff0f7e 0x5a477b88cb0f7f)) (q (w 0x3be673389d29def 0x81c6da4e9f9d3e 0x3a2c77b8ae09b6b 0xc141de84489def) (w 0x3bde77b8eba9df7 0x22cc4658ef31189 0x4441e98ede9dfb 0x2894489857d128e))) (q (q (w 0x24c43fb86870bd6 0x170434d8ec91046 0x28961098945127e 0x112c75086a31d8d) (w 0x33ec41f857d1416 0x84c77085c1158a 0x1a1c48e4ea187fe 0x277451589da9d8f)) (q (w 0x39ca764c3ff0426 0x29e476f8aab0d3e 0xffc76484e10426 0xe8c2254a799d42) (w 0x20fc2be8a0b1dbe 0x29e2764cac519f6 0x3bf45128ea10222 0x98c77b855302d2)))) (q (q (q (w 0x388e71189dc94f3 0x388c7798d7513dd 0x3bf451283ff14f2 0x98c0b48ef70aa6) (w 0x234c0888ec8944b 0x3bbc1ff85c10d0e 0x289446a88ed11ce 0x5a41318efd0426)) (q (w 0x1fd2512cef70aa6 0xf4c742859b0b5a 0x22ec48b8e5b0d46 0x206c77884091296) (w 0x24cc4bb89710d36 0x3bdc2a98263144a 0x9bc28f86148feb 0x28961f38edf0c96))) (q (q (w 0x29e634f86471929 0x242264ac59b1bf9 0x249c1ff8efb144a 0x1a6c4128a0b0d0e) (w 0x44473e897313c6 0x231c4f18687124e 0x3bdc3fa894111d2 0x33c20b4c26302d2)) (q (w 0x1a144a247f581f6 0x33c605585f0944b 0x11c4239804b1c91 0x3a5c1aa826b04e6) (w 0xfa408487f5064a 0x9b41aa4d758d2a 0x19fc5c0835e9bfb 0x241476e88249703))))))) (q (q (q (q (q (q (w 0x35d46ef89570d36 0x38fc1ff83e90212 0x388e2798b450d0a 0x257c48687ab162d) (w 0x1eae0848d751bbe 0x35d613582731009 0xffc4e98e690f55 0x39266ba83548f57)) (q (w 0x39f608487f5064a 0x152413582731c49 0x2b745c0811f06aa 0x243458b87a1142e) (w 0x39f44af86951bbe 0x4240b487ab0b76 0xffc4e98e6910fe 0x377e13688048f57))) (q (q (w 0x2d1471187ab09e5 0x2dac1798dde8f57 0xeac1df895f121a 0x274c3d58e669bbf) (w 0x13423d5cae11c46 0xc14224844f03f6 0x9ac1378273121a 0x86c2f544d18a7a)) (q (w 0x3a1400b857d141a 0xd5433e8c9f06ba 0x27f429b812d09a2 0x282c3c887590fee) (w 0xffc562883f107a 0x17044cb89c107d2 0x4245a2868513ba 0x134613187ab09e6)))) (q (q (q (w 0x25c4e683ff1589 0x1eac5a284d113a6 0x14f63428e6689a3 0x3a7a3acce3f13a5) (w 0x232a268cae109a2 0x134446187ab8d0a 0x1a141ff8ef489a3 0x113a4fec4d1168a)) (q (w 0x1efc2684aa39546 0x99c55c44d193fa 0x3f408687de8f7f 0xc943258b3b0f7e) (w 0x3a2c2688ae08f7f 0x9c4583800889a3 0x304c2cf85b30102 0x424fec6a307b2))) (q (q (w 0x2ae619981891ade 0x2b861f483eb11e5 0x1b6250dc3331435 0x2ffa518cd931462) (w 0x7c40cb4b45821a 0x388e64b86d697ff 0x3882712c6871289 0x216436c4e678df6)) (q (w 0x285c5168cbb10b3 0x26ec109844b0f42 0x140428786871196 0x5a45638e2507fe) (w 0x23b2734c26309a2 0x9ec1454e7d8d0e 0x3a2e73f89ee8517 0x39a4732c3371cc9))))) (q (q (q (q (w 0x84c43488ca9cd3 0x282c6d0844b121a 0x26ec4ee8ac5107e 0x98c71283ff0d0e) (w 0x39a426881690a1e 0x2e02434ce651cfa 0x3b5450b8a2d18d6 0x1a6c088881b0d2a)) (q (w 0x311a563cac71162 0x166c23f8b818d2a 0x44426685290a56 0x282c620844f1b36) (w 0x14043e08213104a 0x1f0464f8a50988f 0x14a4555869f1c4b 0x10f2734c5010222))) (q (q (w 0x39a44954e9f812a 0x31dc5c08d8e9cd3 0x244c08887c10a52 0x311c34d4b818a02) (w 0x39a45c083ff158e 0x13440b4886904c6 0x243c1d588f6958f 0xd7c145835c9703)) (q (w 0x28b450587570fee 0x206c4128823142e 0x15f423a89af0d36 0x1a0c08885290a56) (w 0xd7a145c3ff1cfe 0x311e50b8a2d10b2 0x344c4af8c411195 0x33bc486826f1b6e)))) (q (q (q (w 0x1f0464f8c470f42 0xa2c4f7892b0222 0x5a41318e7b07fe 0x1344280853110d2) (w 0xa2e5638eef158e 0x3a1447a8ec51301 0xf4c35186b11b6e 0x310604b8944958f)) (q (w 0x15f44c087f714a9 0xf4c5638e850f52 0x31045df89310d46 0x24fc48985c10222) (w 0x1344287826311aa 0x24c6358828b10d2 0x24fe1ff84e11249 0x260634d8d891189))) (q (q (w 0x15f46b98ead120d 0x1a8c1e98db71d0a 0x295677189810426 0x260452a8a130bc9) (w 0xffc49f81111dc6 0x24c4145886909a2 0x19ec37d8be6927f 0x1e824c0cb630b62)) (q (w 0x84c1ff8aa31de2 0x277449589811196 0x21a42688169127e 0x33ea49fc9310516) (w 0x235c35183d31d7e 0x260445682131cbe 0x24fc47388d30b82 0x13440b4893107fe)))))) (q (q (q (q (q (w 0x277a498c28b10d2 0x39ec1ff868309c2 0x24340888ccc927f 0x20fc50583ff19de) (w 0x277449583ff158a 0x3bbc49f894513de 0x98c434828b1262 0xcc438b428b89a2)) (q (w 0x24c65fc87e490d3 0x24fe1cc8bff073d 0x29a24c0cc7106a5 0x2d8c33d889d1862) (w 0x396c4bb489d833a 0x5a444e8e5a9427 0x2276145897709a2 0x22ea52ac6471ccd))) (q (q (w 0x17745cc4aa38516 0x14046d581350272 0x206a563c3250222 0x25dc499869b188e) (w 0x2b1a5b1c50104c6 0x2d8c204894b07a6 0x245c08885290b36 0x24cc0b485011546)) (q (w 0x2b1e268828b04c6 0x65c01581e702e1 0x79e281850508e6 0x79c5b1c6110a55) (w 0xd541cc8995049a 0x1a8c1e983251a7a 0x3bc41f884091296 0x245c088869b1036)))) (q (q (q (w 0x5a456389711546 0x25dc42e893309a2 0x396c44e82630516 0x343a0f3c28b12ee) (w 0x79c75d428b8b82 0x22760f38afc89a3 0x231c551ca451df5 0x98c4a083ff1dc6)) (q (w 0x2274493811111d2 0x79c4b989e309a2 0x1ddc53c8c94958f 0x5a4563890907ce) (w 0x79c44e89270222 0x1a0c4f1416989a2 0x79c0b489e509a3 0x84c1de844a82d3))) (q (q (w 0x1dde1ec8e9883cf 0x137e26f84dd0db5 0x86c22780af0be1 0x29e62e28bea913b) (w 0xa2a563c0e106ad 0x285434d4beb8afa 0x2ffe2818cdc942b 0x3482620ca8b1031)) (q (w 0x16c5064ccd82d2 0x5a475389f099bb 0x34860888ee29a27 0x2541758b6f05a5) (w 0x261432382ad087a 0x16b43f08d69026a 0x2abc742826d0b36 0x258c48886a316d6))))) (q (q (q (q (w 0x348446783a9077a 0x2dbe088897b0746 0x344c5b78d211b75 0x3334497826311e2) (w 0x5a44bd89e713e2 0x24be0868c9084c7 0x3b425b7ca970fc2 0x324633d86ad0d56)) (q (w 0x98e0b482631d35 0x27c2666c1091a59 0x1b62131c16904c6 0x193c3674d138b7e) (w 0x325a696c5b31a43 0x13bc2f84d738b8a 0x167c6c044ef8b0e 0x191c15682d09b03))) (q (q (w 0x1b5c6b986d89b13 0x2b0e3518ac29ae7 0x229a6c7c6490d9d 0x36ee1318dab8d0a) (w 0x8fa35bc6b70b29 0x167c5144e5b812a 0x397e342887c9453 0x1f3c3de86590e21)) (q (w 0x57227cc4f90fa2 0x29c14e829b01ce 0x1ae16382c300d6 0x39e03989c31c05) (w 0x29e42f884f71c45 0x13bc61a87a1145a 0x196610c87a90fee 0x18cc6b983a700d5)))) (q (q (q (w 0x15f456186d112be 0x1fdc61a84ef0cb2 0x1ea4516877b1412 0x113c3d087a30f4a) (w 0x39c486830b0432 0x27044cb887d13d2 0x1ae6dd86fb0d0a 0x113c073c31111d9)) (q (w 0x2ac64b46598432 0x29e42f884ef0dae 0x28243fb815d186a 0x86432c87a50f52) (w 0x36ec077887d132e 0x27a403588cb0b12 0xc4400d40ab8d0a 0x144c53c889d165e))) (q (q (w 0x1fdc2278ce302ba 0x20f450587190faa 0x27a4055883f1072 0x36ec07789c10432) (w 0x1ac34288cb0b12 0x123c6b984f88037 0x15bc7018e5c80d7 0x2e8c3518d3d1d0a)) (q (w 0x1a144a2895f121a 0xfe41ff83f11d6e 0x1bec62e40ab8036 0x3bc277c8cb091f) (w 0x288c0d544f98d46 0x13bc32cc3bd08a2 0x34f40bc821909f2 0x1a8c24744ef8d46)))))))) (q (q (q (q (q (q (q (w 0x23b418284ee891f 0x1a144a2895f0646 0xfe41ff83f11d6e 0x2ae0558dbb0036) (w 0x123a00cc0190e3d 0x25144af88cb0646 0x3adc05585890d0a 0x6c1fc83ff07e2)) (q (w 0x12d4235806a8037 0x30cc26f815d0a26 0x1e9451687d51412 0x17c461a87a10f46) (w 0x2ae2e28cfa80d7 0x28243fb8cf102b9 0x359a247c7a50f52 0x864058830f1412))) (q (q (w 0x2fcc26782d6896b 0x13be2b68afb0b6e 0x1fdc10c80ab00d5 0x79c247806b8f52) (w 0x123e342890c8157 0x162407782190155 0xf9c2478ed90157 0x36ec1f483d30f56)) (q (w 0xd5200dceb70036 0x1fb42e544f984e6 0x6e00d8e308a27 0x363a2e5cb0d089d) (w 0x1a0c47646fb8b66 0x1c7e34189e88e23 0x229a3e7c68513dd 0x6c29e47d18d06)))) (q (q (q (w 0x1f563a8873e8037 0x1ce23f6c2f317c9 0xf3c5fa40418082 0x1104287801a8e73) (w 0x1fb4465401b8da6 0x2f944654839921a 0x22761928ece907b 0x13ba4e1c4411b75)) (q (w 0x2eb43f68805005e 0x33c351850f1d0a 0xc941e983551a7a 0x232c0dd8e84805f) (w 0xbc48683050cb2 0x5e435182190882 0xf4c1aa80e11a7a 0x1a1475f8259064a))) (q (q (w 0x270c3e783d30d46 0x6c34483f10882 0xfe42f289a30da6 0x34ac15582d4805f) (w 0x13be0e2859f00fe 0x196622086d31b75 0xc443f6c68513d1 0x12d403589c399a6)) (q (w 0x265c6b989e880d7 0x270c3d08a2d0d0a 0x12d4035857f0b0e 0x397c12c8c2b01c2) (w 0x6c017865904c6 0x1eaa00dc6d30882 0xfa4342890d0156 0x1a243e7801b07ce))))) (q (q (q (q (w 0x1a144768659005e 0x38c400dc50f09e6 0x1ae0dd8d82805f 0xe62055c2150e49) (w 0x27bc73886a3049a 0x12bc3558b9a896b 0x161e12c8ac68aff 0x196613582730029)) (q (w 0x12143e7ce7106a1 0x9dc14749c387ce 0x11c143843a9447 0xa1444e8d5094f3) (w 0xc8c07e8e711aea 0x29e41b74ac78d2e 0xd4c6ba8137196a 0x27bc34b8ac71b72))) (q (q (w 0xc8c36984410d12 0x9b4133880494f3 0x24fc2bb839e958f 0x325a57dc6a31d2e) (w 0x5fc0ee84f509da 0x1d5468d86d90ce6 0x1e843d38793145a 0x16a40e84b0d97de)) (q (w 0x85402c8b689737 0x2ae43558010842b 0x302450e84b69573 0x2fd61218c0a943b) (w 0x14da387c2030e1d 0x18f45014b97972e 0x19543d18b0d01f2 0x30263d08a2d0dae)))) (q (q (q (w 0x302e00880091ba9 0x2aa61ac6490fc9 0x3bc2e540ab8406 0x1a6458142038416) (w 0x257c41c8db68b97 0x2012581c92b121a 0x2c0a671c1d10102 0xeac5814cf18782)) (q (w 0x2e6a67dccef0892 0x2014112814f0102 0xe6465e82a5055a 0x2e6e179887f1af6) (w 0x354610580ef02ad 0xde46df84b5069d 0xcac1f886b11a52 0x201473a814e896b))) (q (q (w 0x359e15782b11c3a 0xffc4a284b51d71 0x14f445383f912be 0x164403a81ae896b) (w 0x21241888292835f 0x389a021c03f0086 0x2f0c36745918c92 0x24c637d89309093)) (q (w 0x227225ac6850969 0xde44e14d739aea 0x2e1a6c1c90d1256 0x2a5c3f14b8787a6) (w 0xc8c63b4d8f821a 0xbb61768dc898ef 0x38324dbc50f136d 0x1a3c2a64dbb8d1e)))))) (q (q (q (q (q (w 0x2b063498ac08a9b 0x38da6e4c6931bf5 0x1bbc6f24dd58d22 0x37ee1958e4e9bcb) (w 0x363264ac5a31929 0xf942534d8d8b3e 0x5861968160894f 0x37da6e5c6931b95)) (q (w 0xf5455c4df78d46 0x38160ce8e049573 0x122256dc32b15b5 0xf5c6c44489808a) (w 0x36061ec8d809b13 0x36a2696c3eb1a59 0xcb45334da98752 0x38361998e8894cf))) (q (q (w 0x13ba718ce951cfd 0xee456844ef87d6 0x337e2808cde95a3 0x2eba647c697191d) (w 0x7d40234baf8d32 0x2f3e1db8bce808f 0x6271bc32d1d51 0x10245184019814e)) (q (w 0x87e26c821e814f 0x3172518c40f164d 0xf5c3df4b278d46 0x2bee1928afa8f7f) (w 0x378a5cdc3d51735 0x9a46224c5d8d3a 0x378e2208e04988b 0x299a39cc3250e71)))) (q (q (q (w 0xfc00c4a678d2e 0x26d634c89b48033 0x395257dc3d315f5 0xde453c4e058622) (w 0x1a143468dab1256 0xf641eb88ae94f3 0x232c374892a9c9f 0x234c3df88d09cbb)) (q (w 0x14f4185831105f2 0x12d422483111112 0x1664154893e8f7f 0x2cec60980fd1ce2) (w 0x397e48683250d46 0xbc29e88a71256 0x1efc1de83a3033a 0xb123dfc68d0d0a))) (q (q (w 0x126c31e80750542 0xacc73883548543 0x2e2c0a78d7515f6 0x1b3c2aa86950b4e) (w 0x15842e3815113ba 0xa8436c8e230b76 0xe140ce808f0eea 0x137c3d1877b0d46)) (q (w 0x21f445387a1145a 0x1d7c1e98325132e 0x23e4a287a50ed6 0x1b3c1cf863317ed) (w 0x6c40d4857d02f2 0x5e40d641b18d46 0xa5c367839f0afa 0x9645f682c10c66))))) (q (q (q (q (w 0x1b40d880e106aa 0xf4c19286a3041e 0x285c0ed835e835b 0x32e09580ca83b7) (w 0x83e3af8bcd0cd5 0xa862e4812f0e5d 0x16143678633041d 0x6ac0d780710afa)) (q (w 0x1dac35181b10196 0x35d2065c99710fa 0xd540d7c6951be6 0xa844ee80cb01c2) (w 0x6b404781ff03b6 0x1dec3a886a3005e 0x1e9c3aa87a50f46 0xc441928a2d09be))) (q (q (w 0x24ac1e988ed1332 0x285c53c89450a7a 0x397c25a87bf0f42 0xf4c453819d005e) (w 0x2662047c53d1256 0xef472f40cb942e 0xbc49583d3011e 0x1a34453819d0a7a)) (q (w 0x30244d6408f8d0a 0x9e44e0899710fa 0xb4405b8088835b 0x9bc325861505aa) (w 0x6740d6890d07ce 0x2b740648d930a7a 0x5fc1c38297142e 0x1e8475c87930712)))) (q (q (q (w 0x12d41d483110892 0x29e44a2808f12be 0x5b2044c68511da 0xc416681871d3e) (w 0x1b3c0e883550396 0xf6435183250212 0x2de53c8a24811f 0x2e6c6b3824d1a65)) (q (w 0xe64367877706aa 0xc945bb8109011e 0xf642d582310d46 0x5b670e8ce2811f) (w 0x229c465808f1569 0x1b4c28786850882 0x22453c802f0a7a 0xb34600814e811f))) (q (q (w 0x21c0b68ca30316 0x4240e881cb155e 0x27e47078b151256 0xbdc05141ad92be) (w 0x5b465181850596 0xa5c4868b75155e 0x5e41c4838b074e 0xfa408481d10396)) (q (w 0x1b5c13b86531d72 0x285c3c98a2d1b26 0x8c42d581ad0f42 0x257c453887f1196) (w 0x22425a853d005e 0x110453c808f086e 0x22634280b70da6 0x268a047c21f0ce5))))))) (q (q (q (q (q (q (w 0x293c59740898112 0x2de2c48213089a 0x504765416d8752 0x1bec5fc814e830b) (w 0x6b635185ab1af6 0x6c60048013183d 0x1a040ffc0dd0a19 0x1a8c34b83230a1e)) (q (w 0xfc4107c53d1a7a 0x4740a88728843f 0x3a5c1aa85090a0e 0x53428781ad035e) (w 0xf4c35186970646 0x2fd43b1870e835b 0x6b2150c35917ae 0x22429e821f0d0a))) (q (q (w 0xfe466483f1005e 0x380401b8354835b 0x5442e78a28843f 0x1e945048bc68597) (w 0xc44166c20b089e 0x156c30242f78112 0x3a5c6c085710172 0x16ac11286cf02a2)) (q (w 0x109c05182f71196 0x534287820f0852 0x21fc0d6802f0112 0x14f41e986a30d2e) (w 0x16ac16586ce841f 0xf4c10782cd1196 0xc4429e80890d46 0x187a107c1ad005e)))) (q (q (q (w 0x2f2c0444225891a 0x30aa165c20f12be 0x2c845f880e104b2 0x1e94504876b135a) (w 0x16ac2ca81fb089e 0x83c16588cb07d2 0x1ac40a6850f0882 0xbc04483110a7a)) (q (w 0x26b20d6c685035a 0x2f7c6b9420f8fa6 0xfa40a684410702 0xffc09482031196) (w 0x22418881ad128a 0x7ec66242cb8a7a 0xb2c4af859515ba 0x4a410188cb0b56))) (q (q (w 0x14f4358814d0a1e 0x25141ff80890622 0xffc17b4203835a 0x1a8c0d7889c8597) (w 0x161c5f842cd864a 0x28243b589ad1642 0x16540fd844f0f4a 0x232c1f485ab059a)) (q (w 0xffc10189dd0596 0x143c22089450702 0xc4429e86b1029a 0x1a1401781ad0112) (w 0x285c5a741ad91da 0xb2e0ff8e968407 0x2432166c6850359 0xbde49588ed179e))))) (q (q (q (q (w 0xb3475c438b87ae 0x109e5e388ec859b 0xa3221bc2cd13d1 0x9cc1a9444d964a) (w 0x414408449b821a 0x155c0b444b58232 0x14145b141698da6 0x155c43f894d1aea)) (q (w 0x444369844104c6 0x137e453843713a6 0x14361f38ac706a9 0x19cc2be84e90c05) (w 0x1c341c445858d66 0x36dc4af8d93070e 0x161431c863b121a 0x1b6436b85bb0caa))) (q (q (w 0x28b40658a1f0eaa 0x1e8c3d38a170f26 0x265c1e08aeb0f42 0x1be418883ff1382) (w 0x161622086d30d62 0x16943d08d010c0d 0x16144658cfb0462 0xffc19b86b10df2)) (q (w 0xc44369844104c6 0x9dc58545858222 0xd7436b86670b0f 0x28b43ca8755161a) (w 0x1e843d287a7142e 0x2bac486895f1196 0xe8c1f383d307d2 0x14bc367867708ea)))) (q (q (q (w 0x168c0a885291322 0x26b42c289ef17fe 0x44443e89970622 0x11044a2826307fe) (w 0x23b40b489e90da6 0x137c4e988a706f2 0x38520b4c441086e 0x15466e44df821e)) (q (w 0x18e635680128b0b 0x1ab4333c47f0a4d 0x274a386c67b0d56 0xe42374729886e) (w 0x338434c8baa8073 0x24aa397c32b0a02 0x1efe0b487519cca 0x1f4e241810f0a5d))) (q (q (w 0x14bc3088cb308fd 0x257c0b0828517fe 0x1f4c40283f107f2 0x1efc2d185570e3a) (w 0x1ca4369844104c6 0x1a5c6464161914e 0x12344f48311146a 0x143c4dd88ed0e5e)) (q (w 0x155c38e87d3100a 0x1b4c22082630b46 0x229c39481691256 0x12340708a5c8e5f) (w 0xa144ff861f0672 0x28d434b87a30ca6 0x26ec4768311162a 0x1c743e988050a1e)))))) (q (q (q (q (q (w 0x110413185a30aae 0x1ca40b4892b0da6 0x584397895f114e 0xa520b0c9e90f7e) (w 0x1dac65d83391ae2 0x1e8c3d28a1713fe 0xffc18883730f42 0x155c28789bb13d2)) (q (w 0x1b4c45382630f7e 0x23b44a287291256 0x584220816906fe 0x1cbe3518e8e82c3) (w 0x20123e5c6a30f95 0x1dca4fcc7d30e3a 0x189414f817d04ba 0xe1c1c48c050dae))) (q (q (w 0x2c543d08793145a 0x2dc44af88cb07f2 0x97c486864b0e5e 0x26ec0b0887d132e) (w 0x168c4fc82410a1e 0x110413185570f7e 0x1ca40b4892b0da6 0x2e220b0c8ed114e)) (q (w 0x165c70c416981fe 0x5860b089e884bb 0xd5c1a783271935 0x46408280148ee7) (w 0x2b24081846e8f7f 0x4643f149bb8a4e 0x1c245988cd2944b 0xc1435f4a358622)))) (q (q (q (w 0x285c42c8adc94f3 0x2a142254859945a 0x125a542c20b01da 0x74201fc045007e) (w 0x26ec2944045822a 0xbcc64d8db69377 0x2bee2808680956b 0x1a02585c6ad08fd)) (q (w 0x41440c4b0d8d5a 0x1c3457d4b158232 0x21c6a98ac695f7 0x35ec0a78b6b0b52) (w 0x232c41c8ba307aa 0xe8c1df83c1121a 0xf4451345a98656 0x1dac34b82a0964b))) (q (q (w 0x82c22887a51412 0xcac02e89c110fa 0x26b40b0840107e2 0x1aac23f42a1860a) (w 0x35d47068d43197a 0x45c1e88a271af6 0x18e45d644018b4a 0x4145d188051636)) (q (w 0x18e66db83cf0232 0x1a0257dc55115f5 0x2bec12e8b318d56 0xa84465425d8a02) (w 0xcac4f785a90802 0xa861f88639121a 0x26b44ee85c11cad 0x16a434c8bd68b53))))) (q (q (q (q (w 0x1ea4504876b0fee 0x278c10c8d030f4a 0x243418282a1077e 0x58402e89ef0c72) (w 0xa861f8832b135a 0xa842d4c68b1255 0xa8647689ef0e52 0x18de31f86370f91)) (q (w 0x69c3e486250589 0x1c2c31b86b30b26 0x1445b4815d0246 0x35d22c9c3050416) (w 0x373c5138367031e 0x232c08b83d10802 0x278c2e382430b26 0x1dac56286d90dae))) (q (q (w 0x28b43bd8a1f1412 0x33bc3d087a30f4a 0x270443e8997060a 0x2774195805d13de) (w 0x112a0c7c9ad02c2 0x36dc10580e115a6 0x1740c7890d1606 0x26b40b08337070a)) (q (w 0xd9e1df8cf0831f 0x163c68886370d65 0x4cc2a8873b13c6 0x1b642dd81e11732) (w 0x33dc0ae811f018a 0x26b402e89c1132e 0x1e8451685010a62 0x1e9450487a3143e)))) (q (q (q (w 0x27bc67787a90fee 0x289a062c1610416 0x232c0c283d11aea 0x282469380c501c2) (w 0x278c1ac8cef0f4a 0xd9c0c7869904ba 0xcac4f78385066e 0x349a200c161135a)) (q (w 0x1e946db8a0901c2 0x278c2008c3b121a 0xd9c0c7869904ba 0x5844f789ad066e) (w 0x1ca42d4832b070a 0x63e47689ef0542 0x8400e8637058d 0x48c0c084390e9e))) (q (q (w 0x56200eccf702ba 0x1d240c08123018e 0xe1c14c801d0156 0x171c12185930712) (w 0x1dac36c86d70b92 0x28b43bd8a1f1412 0x1e843d187a50f26 0xeac1fc83051872)) (q (w 0x189463a8bd8803b 0x1b5c028838705be 0x1e4c5168a090ed6 0x33dc3d087a50246) (w 0x21f44cb820b165a 0x5841d583f900ba 0x2ae1918d848043 0x84063c8cb0b52))))))))) (q (q (q (q (q (q (q (q (w 0x265c4ee801d121a 0x23b402e89c110fa 0x63c4af89ad02c2 0x31200ec72913de) (w 0x741d583f906b2 0x63c4af88ed0e52 0x864289402193de 0x77414c8cf7042a)) (q (w 0xe241c38565137e 0x1e4c51680210db2 0x21f41828c390f42 0x23b402e83591382) (w 0xeac1fc89ad02c2 0x14c44f7818f12be 0x12e43de4021803a 0xc3c39387370d66))) (q (q (w 0x10409981a30342 0x18941058cf702ba 0x5f40bd817f05be 0x282436b8389070e) (w 0x1ea43c98a2d143e 0x2cb43d087a30f4a 0x58402e89c1132e 0x27bc1d583f9135a)) (q (w 0x8448680c70a62 0x63c4af8729003a 0x761ac89ef11da 0x861d583bb06cd) (w 0x31608c81051009 0x4a41ff8a1919dd 0xf9429e8772818f 0x232c063890d04de)))) (q (q (q (w 0xe0402e8cf70416 0x24ac0a6844111da 0xffc01081290d16 0x31e0b089ef128a) (w 0x2772099c3251649 0x31e00e89ad018e 0x278c2438a3513d1 0x311c13b8551171e)) (q (w 0x31c0b089ad06ba 0x28b436b8653142e 0x60600e894507fe 0x1e8429e89d31a6a) (w 0x25141ff89ef19de 0x23b40638531003a 0x232c2a88a64831f 0x1e8461d8b2d13c6))) (q (q (w 0x8439c895f0302 0x11041c083ff13de 0x14c469a8161029a 0x243429e89d3018e) (w 0x744a288ed031e 0xce200ec9ef0b52 0xccc23840c78f02 0x3b406341818e2e)) (q (w 0x63e67f8bbe818f 0x19ec34f86a10ccd 0x28b46358b988347 0x976314839e842b) (w 0x23b20c0c8690301 0xef422887a5197e 0xd5446580e10416 0xc2c0c98d750266))))) (q (q (q (q (w 0x1cbc367890d02a2 0x27a40d689d30b46 0x26b40b0832507a6 0xe2a150c01d0d46) (w 0xf6446580ed0416 0xa844958161003a 0x3b410582f6858f 0x2ed2187c92b02c2)) (q (w 0x140c1ff89450656 0x1a8c2d186cf02a2 0xb1c4f482cd13a6 0x34044c14367803a) (w 0xc3c27288cb0f42 0x24340a8850306ce 0x274c2d1872f0d9e 0x24ac16389e9059a))) (q (q (w 0xa8600e86a30542 0x232c163c0ed05ed 0xf4c1eb83d91256 0x278c0b08219003a) (w 0xc1447642f78542 0x2e8c48683bd08a2 0x282c1f883ff128a 0x8642e085eb0ff6)) (q (w 0x9bc6c4430f82c2 0x79c49582f9121a 0x282c1878c3f089e 0x2aac49d85eb0ff6) (w 0x274c17b8e850afa 0x278c00d82190b82 0x1ac422086a30542 0x5844ee86d3003a)))) (q (q (q (w 0x27a46028bf48543 0x2d5409180010eca 0xc14028824319ee 0x277443e899700ba) (w 0x1e943b58a09135a 0x82c22587a1145a 0xa844af83f902c2 0x24341d1800191da)) (q (w 0x741f488cb07ce 0x257c1d380008487 0x33cc61540018542 0x45c0a6844111da) (w 0x1e943b580011196 0x5841d3830b0892 0xa844af83f9135a 0x90c4f481ad13a6))) (q (q (w 0x185429181a28003 0x192c1378c131506 0x274c2d18001121a 0x7412189e9035a) (w 0x6b608b8ede8003 0x274c465893b07d2 0x44f1801b1cc2 0x277400e86b10882)) (q (w 0x6150895f0da6 0x30e4182825f1421 0x26b40b088ed00ba 0xa844af80011256) (w 0x91402c81268037 0x3c40ae815705be 0x28b450483870dae 0x2cb43d087a50f26)))))) (q (q (q (q (q (w 0x82c1d283f9150a 0xfac465812781da 0x265c0b0801b121a 0x744ee89ad1382) (w 0x449582a112be 0x63e1fc818e8487 0x68c04385ff09a9 0x2fe4609814f08fe)) (q (w 0x232c32589c71b1a 0x274c093890d0b46 0x90c4f482cd0036 0x24ac1d2818f13c6) (w 0x2774150895f0002 0x27044cb801d02c2 0x21644a24001935a 0x168c2a881a3136a))) (q (q (w 0x1e8421b89d31a6a 0x14c443f8161165a 0xf4c4af8d290002 0x6e00e83e91196) (w 0x209c093ca491731 0x68c23f89b50b9e 0x168c2a8852717f2 0x27a416689d31a6a)) (q (w 0x21fc0b0814d0036 0x6e00e80010a62 0x1060208299070d 0x1020c7c17b1a35) (w 0x26745b480e3133e 0x1741828b2100a2 0x282450b87a90432 0x1e843c9818f0f4a)))) (q (q (q (w 0x232c476804183ce 0xf9c1f4895f121a 0x265c1d183d31a52 0x7400085311382) (w 0x5844d6801b13c6 0x29346ba834e831f 0x2aac59886990702 0x140435183251d0a)) (q (w 0x232c49d81ac83cf 0x2c820d6c50f0d62 0x104504890d190a 0x6b459683a90f4a) (w 0x1ca40f3895f07f2 0x534369844111da 0x26b44e08997003a 0x58410c80010a62))) (q (q (w 0x6e0c7801b13c6 0x24ac020ca3911d9 0xbdc4af83f90036 0x1ca40008a5d01c2) (w 0x8543d0418f803a 0x232c08d8be9019a 0x2b240c7890d07d6 0x5342d1855114ba)) (q (w 0x140400e81610036 0x257c1fc80010e52 0x3240ab418f85ee 0x67421c40e581ca) (w 0x6b615e829b07da 0xfac1228a851195 0x3940d6890d17b2 0x3c431282df0b7e))))) (q (q (q (q (w 0xe1c33286d70db2 0x1e4c5168a090712 0x86461d87a10f4a 0x257c1fc818f13c6) (w 0x7422083a305ee 0x24ac4d6887d132e 0x46a0c7c1610036 0x5442e7897f1452)) (q (w 0x154452e86cf1592 0x6b635185010b46 0xaf474282c71275 0x24ac35886d30882) (w 0x278c10c86a30a1e 0x6c0c78729035a 0x5840a6801d0002 0x3a1452a8aaa83cf))) (q (q (w 0x1a8c0d681e7121a 0x5840a686d30882 0x1ca40c7801b0002 0xfe402041ad803a) (w 0x6c49581ad12be 0x1ca40008a5d01c2 0x68c6094041803a 0x168c2a88041121a)) (q (w 0x74394818f0002 0x1c1c2c687c48003 0x38476f40418872 0x15f402082450672) (w 0xb7c2df84eb0be2 0x1b6407880e50c4a 0xe241c386650dae 0x28b44ff8a090fee)))) (q (q (q (w 0x1e8c3d287a90f26 0x278c10c8c3b0f42 0x257c1fc83a50002 0x24ac0c78729035a) (w 0x21f44e089ad0036 0x1b4c220801d132e 0x290c3f7400182c2 0x1a8c1e986ce8037)) (q (w 0x98c017889e803b 0x2042020c6d30882 0x2292072c00b0006 0x1a1400040f1859a) (w 0x2e041df8ace82c3 0x21c03e8cfc831f 0x35ba0d6c1cf0396 0x1aac12e41cf8d56))) (q (q (w 0x1e625e807883cf 0x23aa10ac29b070d 0x9161858243860a 0xb14161801f00ed) (w 0x1de08984f8803f 0x307a12ec0650181 0x17445e429b8226 0xb1e08988048543)) (q (w 0xc946528ba90535 0xc3e54989b085ef 0xd421b3c1131bf9 0x15d4538438b8702) (w 0x10de6ed88e68803 0x12f64af83f31289 0x24aa272ce291219 0x1aa44b045138776))))))) (q (q (q (q (q (q (w 0x16646f745938d3a 0x17fe1c08db88b53 0x16a2312c5890355 0x1b2c36683990c52) (w 0x277c37783d31b2e 0x86421b45a9864a 0x23b428889ac8c6f 0x15f45f388ca8a23)) (q (w 0x1b9c2dd85eb14ae 0x199e28889e28c73 0x27a40b08b39159a 0x1c2e00881b08e0f) (w 0x2cec65184ef0535 0x1c1a14dc3e904de 0x1c1e29e83f10d0a 0x276238bc6ef18a9))) (q (q (w 0x27741f487170c6e 0x10da31bc9db02c2 0x277431b88c50416 0x14f4383892513b6) (w 0x18de0948944886f 0x42383c3e918a9 0xe642008d970c5a 0x2a1a393cd3d07a6)) (q (w 0x15d4393472987ce 0x257c1928d3d164e 0x1c9e1f8894507e6 0x1b92385c4b10e15) (w 0x2ce41f886e70e4e 0x18a40a7472782c2 0x365c36686cb0ada 0xfcc4af83d30732)))) (q (q (q (w 0xfc43938679128a 0x1892393c1611672 0x8640778d510faa 0x1dec00c82c48c4b) (w 0x369c18587a316d2 0x12cc6968633121a 0x2704701814f003a 0x17fa00cc8cb0432)) (q (w 0x35ec00c82b3107a 0x5e414b86251196 0xc9469e83d30732 0xfcc1fd83fd12be) (w 0x1c9c377894513c6 0xfc4220814d0c6e 0x664f481611672 0x2f9c36586271c05))) (q (q (w 0x15340a745ff87d2 0x18e2312cd251bca 0x232c1058d03149e 0x58459c86e50bfe) (w 0x278c34986248bff 0xfc407386930bfe 0x199a00cc9e90032 0x664f480190dde)) (q (w 0x34f22ffcc270d95 0x1a1400c42cb8596 0x143c21b853d09e6 0x10de72d81d08033) (w 0x1a02312c3f3128d 0x25622a1ce370a86 0x1c1c2d488c50752 0x16a659c86ef159a))))) (q (q (q (q (w 0xd4444e824d17c9 0xc941cc84410702 0x5341f881611672 0x18e60a683808c6f) (w 0x14f41d186850c6d 0x20dc2f846378032 0x179227bc4f715ca 0x1dc40c46378c6e)) (q (w 0xc8c7198399049a 0x1c9e08f8e368ccf 0xd5407082f71622 0x6744f186670e6f) (w 0xc8c719869306b2 0x1d3437646679672 0x55c2a18b650e86 0x34f407082c70376))) (q (q (w 0x1a4c1918e3313d2 0x38cc34982c70e4e 0xfc41918e331c92 0xbdc73b80148377) (w 0x28c15882af0e16 0xd640ce814d047e 0x38cc1cc86931752 0x8fe56d83231af6)) (q (w 0x15f4367874b18b5 0x1a6c41187f70bd6 0x8fc052841303c6 0x35ec1ac8879137a) (w 0x8fe1f88b390646 0xb240188437056d 0x9343678c1f0e96 0x3842f583550afa)))) (q (q (q (w 0x13dc20981df03c6 0x1fdc3aa8c33183a 0x209441188210e32 0x11040a6823f0d36) (w 0xe645d4869306b2 0x2ce41918adb1c66 0x1cda0efc3f102c2 0x20943b8828d04b2)) (q (w 0xd640ce88eb0d36 0x8fe1918e330d26 0x16cc2f58c7b0e15 0x19ac31986cf0afa) (w 0x208c41087f70eaa 0xb94170823f0d36 0x110c33381bb03be 0x1a4c34485a9088a))) (q (q (w 0x58429e8b390732 0xe8c31b83231af6 0x143c16583f10032 0x18dc34983f10a7a) (w 0x194c6ea8b8c8377 0x15f436786330cd6 0x1d541f881e30bd6 0x1a6c41187f71042)) (q (w 0x13bc62541df92be 0xafc367835511ee 0x19ac146863304b2 0x77c20982e505c2) (w 0x1dc43fb875509ee 0x1a6c41288231042 0x254c42b895d11ae 0x6ec4ac895f12b6)))))) (q (q (q (q (q (w 0xe8c31b83590646 0x16a459c84450886 0xfc434480190a7a 0xe0424241bb82c2) (w 0x6740a68101194a 0x11040a688f50716 0x6cc2ec8df083bf 0x13bc36780271a56)) (q (w 0x14320d9cbe504ce 0x277448681b31be6 0x1a14349850f029a 0x58459c868903be) (w 0x23d41368c2a8367 0xca41918c77194a 0xe9c1f981b3064e 0x5340ce81bb070a))) (q (q (w 0x6429e83a30882 0x22740678ac68367 0x211c47641bb86a2 0x16a44f188cb13d2) (w 0x1a141f881610d12 0x6ce00c853d0366 0x19c42f786531761 0x6ce0d98eb883bf)) (q (w 0x34f40ff868f1d2d 0x14f40d985310a1e 0xa6c367423f87e2 0x1c2a14dc87f0c8e) (w 0x34b4349829b1b1a 0xe9c1f9890d128a 0xe8c59c823f12be 0x1a140b0853d0032)))) (q (q (q (w 0xef43778b94847f 0xa6e1d188cb13c6 0x6ec6e584410c71 0x257c4868d3d03fe) (w 0x143c46583a9077a 0x8fc34285310746 0x14f40d9801907e2 0x256c1f989408033)) (q (w 0xc9434284bc8367 0x1a3475c80190646 0x6ee1f486ce8033 0x6600c8161166d) (w 0x278211fce051065 0x1a1c4f742c79c76 0x232471d88ac8597 0x14f437787070032))) (q (q (w 0x1bbc38388cb02c2 0x27a2170c1610a7a 0x1a1417089e30a22 0xc2c525892a85c3) (w 0x58438b8ae11252 0xb84458853d0032 0x104e34d892a85ef 0x86422587a50e36)) (q (w 0xb8400c82f7124e 0xbde34389e885c3 0x232a17ac2f50869 0x1a3417044378d0e) (w 0x110e21985da85c3 0x111c3d28a09084d 0xb8410587ed01ce 0x82c00c8a150032))))) (q (q (q (q (w 0x294c22540e785c2 0x58407389f085c3 0x6471d89ec884f 0x58407388f1084e) (w 0x109e1358c1e81cf 0x179c65e842b0701 0x110446588391bbe 0x1aa41df83c10746)) (q (w 0x39c0a683ab12be 0x27bc073851313de 0x111e0948ce6888b 0x278c107c20f13d1) (w 0x39c1d180190e2e 0x12f64768161088a 0x23b425e820f0535 0x1a1422280e70032))) (q (q (w 0x39e46e86148033 0x660b0801913e1 0x44e08981010fc1 0x1aca00cc6850031) (w 0x83e31d8da71442 0x185214dc4cf0ca1 0x163c597444588fe 0x13de281870a897b)) (q (w 0x388a286c3f3169d 0xdb2288c4ed09ea 0xd7a289c32306ee 0x154c601453d83c2) (w 0x92c127836c8a87 0x1414281819a8b53 0x18de35386808bcf 0x204a31cc6a70af5)))) (q (q (q (w 0x14146ba86678d06 0x1a4c03b826b0d02 0x1a361918a270b62 0x1a946fc8683029d) (w 0x1a342d7859d033a 0x37fc3418df88d1b 0x1c1e3498323033a 0x1a4c1918dff029d)) (q (w 0x1c1e38385af0b3a 0x109a38bc26b06a5 0x45c1a98d4904e6 0xc8c383867b0a0a) (w 0x110c37144278d26 0x185431386fd0dca 0x1c2c21383470d26 0x1c1c33d85010a32))) (q (q (w 0x16942ce85af0d1a 0x1a4c69c83230b62 0x23e41d9894a884f 0x11ca0c7c18f12f2) (w 0x1dc5d4844384d6 0x1aa40998cbd1b96 0xc8c36983d10856 0x24c033803a8d1b)) (q (w 0x1bb20dec5e7037a 0x1bf632f854d0bee 0x72401d823300cd 0x2c7437e80088e0f) (w 0xde434981bd0e0e 0x1dc281867b0d1a 0x109c08b852f0646 0x1c1a37ec48304e6)))))))) (q (q (q (q (q (q (w 0x1bf40de8b8500f6 0x120c139852f0aba 0x14042828c1f00ee 0x1a4c19181170cf6) (w 0x6f63468379084e 0x14b46ff863708fd 0xc8c08b81bd0c6f 0x220a0dec4270d26)) (q (w 0xae237ec1bd0d06 0x95c6dd861f05e2 0x14043498285091a 0x1bf4383c26b0c6e) (w 0xc8c08b80ab0d1a 0x333a37ec4270d26 0x45c37d8bf909ee 0x1a7427bc3e9144e))) (q (q (w 0x1c6e21386930646 0x2ac34687070379 0x109c3498323022e 0x2ae38d86fd10fe) (w 0x9ac01c85050c6d 0x352408b8353084e 0x6f634983230156 0x1414221c2730885)) (q (w 0xd4c6a481bd0a5a 0xc8c34984270156 0x1a740dd40ab822e 0x14d409784888377) (w 0x1aac49f41bd8a6e 0x14d635186cc884f 0xd4082826b0ffd 0x73a37eca690d1b)))) (q (q (q (w 0x25c2383c0cf01a2 0xb7c36b47279996 0xad216fc40b070e 0x9341c7c38f05de) (w 0x22da205c98d0a9a 0x3d4076896f0b62 0x14b437e86148e6f 0x1a7c6308b290c92)) (q (w 0xef4228473b8cf6 0x166c721474d8426 0x1d961e68e6e8e9f 0xf7c3c0c6871119) (w 0xe240ee86d88f93 0x9dc47141dd881a 0x1e6c3c8835d070e 0x3c6078889e881b))) (q (q (w 0x1aca3eaca970969 0xd5241bc63b078a 0x6c52048398746 0x2c2a00dc20d0252) (w 0x7ac73148478d56 0x215e1938aac83d7 0xa32050c4070141 0x102442c486984be)) (q (w 0x238e189829290f3 0x149a4bfc6770e15 0x24008846f08e6 0x19ca4cec4b10026) (w 0xc2c4dac69b103a 0x271e3528cac937f 0x57e0af80cd1971 0xe1c0bd817d1781))))) (q (q (q (q (w 0x9cc30a49ff8712 0x163c41b4a118906 0x28662ba8b40942b 0x288612d82611405) (w 0x11ca514c68f1bfd 0xbea51ac50501ce 0x42c3c642fb95fe 0x120c57980088f1b)) (q (w 0x62c6ca4a3997f2 0x11604080449487 0x292610983b908a1 0x28d6281851d1469) (w 0x2afa35bc6b10d6d 0x4641ab4a4b8b12 0x295616c87b694a7 0x55a503ca17140d))) (q (q (w 0x122252bc12503fa 0x295c587853918ae 0x35f2244c12918be 0x4a419045398412) (w 0x32e20780ca94bb 0x2e82532c3091631 0xca45464a718c76 0x31e02e80c6950b)) (q (w 0x2a3628085530a51 0x340a556c1871bed 0x2a464b4abf8622 0x2b261888a48958f) (w 0x12f2566c3e11825 0x325c36a44bd8426 0x16342f78d550402 0x13c4685828b0b82)))) (q (q (q (w 0x2b4e1f58a32959f 0x1c2256dce17165d 0x2c42028afb8f6e 0x10041cd40b1880e) (w 0x1002581c00f0662 0x2dec1cc83970666 0x1aa437286e71606 0x2c0e0678a188803)) (q (w 0x12c2585c68b1dd1 0xe646bd874b1c16 0x26c00683d91466 0x2c9e34b8854964b) (w 0x1ffc5a0c6830001 0xc1958375082a 0x3724442800d0016 0x214a5aac0490096))) (q (q (w 0x2dde65a8b718d0e 0xdd420a87ff0002 0x3400580030656 0x1240258dc9110a) (w 0x1a8c27b83829703 0x39400c8a810b62 0x3400580030ffe 0x21b4048809b0132)) (q (w 0x12c1ba84151702 0x2d54441832b0092 0x212c515887a90db 0x39443687e30416) (w 0x1ffc00083f11702 0xc1958375082a 0x3724442800d0016 0x2dfc59380490096)))))) (q (q (q (q (w 0x215404d80990122 0x2216341887e90db 0x220a593c68710fd 0xddc6a44885910a) (w 0x2d5642a800318ee 0xdd43f183f11659 0x3941c18c770e36 0x21b442a804b0092)) (q (w 0x1ffc34d88251416 0xc00587e1110a 0x1245bb887f001a 0x39643f88550096) (w 0x2c07286851051 0x39643f800d0006 0x3941b8832316e1 0x2154025804910fe))) (q (q (w 0x214c343800081cb 0x1b4c21d83750646 0x12400587ff01ca 0x264025800d0006) (w 0x21b41c288550136 0x2d5459388528093 0x12642a86970092 0x21ec2c28511092d)) (q (w 0x219c2e3812d0a66 0xf45c788731096 0x134025886110d6 0x1d5c40d8a2d0092) (w 0xd7432981e11046 0xf636b86d906be 0x28b450b804907fe 0x304c15b40e59036)))) (q (q (q (w 0x2c942bf839915f2 0x2dfc26686a31a7a 0xc00583f10812 0x26c04c8091001a) (w 0x21741ef803d0092 0x1a1c429804901ca 0x1a1454086831106 0x285c048809b0132)) (q (w 0x12c201ec81b145a 0x1b346cb86430b36 0x1f841ef86f115b2 0x1d1c00680030016) (w 0x166c6dd84b081cb 0x220c026804b0b5a 0x2643428a810d06 0x1f8a025c0910136))) (q (q (w 0x13343a6839f031a 0xc2c258881916fe 0xadc32486ef13ee 0x1b3c366887b109e) (w 0x1240258c1317f2 0x1d1c3f088251416 0x2a0401e80e50ffe 0x24404d80990d0a)) (w 0x1a1c42986831106 0x12e006800b0006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523808833),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,89070240825456),(12,5704785945),(13,314466089898014509437425000473),(14,1139540462862295221),(15,49851485795126144171606686325478227984),(16,68727530332221),(19,8117522257818525302908),(23,123153825833025),(28,887299847174111366),(30,207267002572921),(31,180325276262407),(32,1008922873286893592),(33,162735304744967),(34,66498779238551853317988485),(35,7047484989208865742996),(36,1105974),(37,207270559408249),(40,10330361346456203501573),(47,11806208973589176516653),(49,116561924366468),(50,10201669764),(51,10201727113),(52,234972378682401629920674220171352545369729375154601990),(53,71032546210019588858683541),(57,9445872497403912102008),(59,846776247694631045),(60,9887873682463994781700),(63,1139539363417579677),(68,572019280787808280),(71,500914421643799816345522471678986669981702),(75,3137657),(79,96718677764131256136867865),(80,421963096293707725014234013504468852801540),(81,95668115996806),(83,572008833682432038),(85,1148535015250239645),(88,3657744209219276163850182791594565065387483156),(91,2292152471272627305893066048929821),(98,959366237305086072),(99,180757381578499278764184412185),(101,1860056468783751209),(114,9335011874132682924158),(115,981892482517467299),(120,954846692409614360),(121,2576128492272046993798200480104454),(124,126033652970105136648265733),(137,9371761230047985442942),(147,67103352950441142543147160),(152,27204003916433218269806615),(153,959369537115160733),(154,959369535638675603),(161,532372554352735999789439778950),(162,4990007617582793537179848369430674),(163,963857191877664914),(164,963870386419859607),(165,1004420376862843026),(167,128657491853432),(168,139104127500408),(175,100066363891861),(176,8523522113),(180,959355791340642424),(182,2292152471272627305893065981820957),(186,609131788111892360949530804372),(192,9335160502267443372164),(194,7932942225441276723347),(199,1135012671697289277),(201,986391685037916307),(209,1139548709199741141),(214,36557583440134051293880069368828706940),(215,9224340410292409507960),(216,619044377214654560520776073350),(217,8264979114614571147327),(221,9408979018054733570205),(222,103366625956789405524279312),(231,8670816494189718904986),(234,1585320401322631191),(237,1860020734655717403),(238,14094726672420107149343),(239,500954135312069447823262015902007232430112),(242,130869688240410236721250326),(243,8744815140217403359386),(245,472949921383442106664977842316),(247,117658147291287),(255,117661972979867),(257,1860034479021023257),(263,309519165554831899202492407833),(266,11584834534455804010531),(270,1582186419313723367543556622385158),(271,76473228907116186484113541),(272,1947304459941199242945950717706246),(273,783714856385847430),(274,135255903879334),(275,869290396399902854),(287,14056927926662860341289),(289,61577013633069),(290,4362477613),(292,1878024136908111907),(297,7084364974254520827968),(302,62870636594534175841812612),(305,139653010686105),(306,402905289620160521229942052066356835172356),(318,1324083581899038754),(319,14020088508100255383581),(324,100067236438181),(325,106390158108042179981795401),(333,1135037413930541228),(336,702584083737419785),(355,67704310442866374011748393),(357,16912449589),(358,69826572361793),(366,1333126515751460900),(367,14094726672420107149359),(368,29319919527907518889558048),(374,12215214247),(377,102815948365981),(378,8818408463377465000094),(379,917557),(381,402907283746125264517656203410067324731396),(383,11806208974139200757801),(384,10920981428633671639048),(387,10920675176161690656776),(391,76771438670033211229962272),(394,11806425167262682415121),(395,869292046472691846),(397,12886352044),(400,1540300898059345942),(410,619044377214654560521313239220),(415,2105416),(433,170428463505415),(435,6936791021115491459205),(437,855785096552431766),(441,11806425149670295044137),(453,58035376137028565107671188),(455,860291444220715170),(459,855787295844155546),(462,14794640053176776130566),(512,633902378211769004919182688412),(514,1396148323769245737),(515,1396148323769114649),(517,77380661357792576413204645),(518,1072109877271378346065797799991),(521,25234407476),(523,5071181815188910778404036479852698),(526,869299743725060230),(531,581897711858115769205664219282),(535,1148522920890466438),(539,10469416988),(540,1825580282690812405835944039596036),(545,950359038251647110),(546,1062978169551364260),(547,3210012722241076404244),(550,6004202364797562864862927991939108),(567,887298196832829572),(568,109412279795844),(569,950348591616016516),(572,1053962173800874068),(573,1053962173263855674),(574,1459212463857246212),(575,128657491927237),(578,1139511872942612643),(580,56830785060065280800306661297829912596),(581,21878194247),(582,1753287),(583,11543420972),(589,828761849185116293),(590,14942340130748496445506),(591,77680605200228623989243948),(592,923326993851793540),(595,8117382639083049926789),(596,64987621946023566655037574),(597,986377388634980484),(598,1058434982672908420),(602,7859128216003466666008),(603,202317723459632),(606,106390084321065883868340253),(607,34156139261161302376448008),(609,1153060606855192764),(614,99517815881786),(616,15033409632),(619,693313525352763388478915551252),(623,65289853400915678338359429),(624,572023679639806014),(625,12987016787981905403921),(626,130306758606892),(627,36574175444402937182822429),(629,2576128492272047016320048250077190),(631,76472712330718781350584469),(633,1736884),(635,626473226818917326715633418397),(636,846776247694557317),(637,15034097868),(638,14027423888),(639,15034097808),(645,9224371956933029175443),(646,11437373174605591011353),(648,63473212944551049391439238714722861062),(649,9076667383459068944550),(666,1153060607593251003),(668,10330361344806667599889),(669,188022797295623),(670,1396168115448373279),(671,138550008815660),(673,7933059326178413994137),(675,11806208974139200823344),(678,140754603040958),(687,119311239938145),(689,7140274776597630169522229465055262),(691,1932095923363209242),(694,8154447273364238590130),(697,1108008118578200754),(706,1582208708279871308746537518120969),(707,7464738897162693156261381829689383),(712,9335119983066211352600),(713,140204577882170),(714,66498742336049359281422377),(724,9076653869361651818659),(734,3300661392367683694741657975685453377106477062),(737,11806353092076122742801),(741,7932928714643804045465),(742,12913288357382577635358),(749,1008928926708973726),(750,1144037465621479582),(751,1144037465621446814),(752,1144036915530088606),(754,1523770),(755,959382731590189211),(767,9445872513898599907440),(786,9297978736455878959163),(791,9261323968782303264931),(795,77078097789425905091100820),(796,9408839397670125191322),(812,99516876472432),(813,1765472634030342190),(814,1648386740300103726),(818,1720444883153936415),(819,1134996176338190457),(823,13577880060690826919984),(838,7859177766045600620608),(859,636377654011996476981967519785),(863,19647258394221893753503752),(884,1139511323186667673),(885,3088727),(893,1139548158437064861),(894,959372284820365376),(895,14351864145614343290884),(896,14352044320389790793794),(897,14499438098204019703812),(898,8670771450496058425507),(899,8670816494189383164051),(900,99136086609449551411879961),(901,9224480051020600803506),(902,1130524467246309563),(903,119686534126683053747281926),(904,1024040),(905,2892119),(906,4464440855001540362265),(907,828761849185198228),(908,3547417),(910,990910679572750483),(911,1024112),(912,3219725),(913,4103509998749566675668713971934376837274386438),(914,14462598659850004201478),(915,5679604585391300159576001891999764),(916,1153060609606459565),(917,129660762420795607546544150),(918,15089787958356128956422),(919,139102986395821),(920,128452353245149422426816524),(921,1878052727834763290),(922,3088713),(923,76472712416232191306178581),(924,102816686710957),(925,9335183021914646380608),(928,10367579129515149434912),(930,3514649),(931,16980598910),(932,3219739),(933,8744815141316982169778),(934,11806353092075317469213),(935,9335106465120168116248),(936,16912908408),(937,3547421),(938,3481969),(939,3514697),(940,16913170516),(941,74356059205296692592320662),(942,3416379),(943,10920720216006859235363),(944,10883876259756947587076),(945,3252519),(946,1153060608667033787),(949,3449129),(950,11400416626716331769881),(952,3547433),(953,6936804533563037032532),(955,9335038892430503157908),(957,3416365),(958,3547437),(960,98966248038424),(962,3547445),(963,2029312998639262662664),(965,3449143),(966,626464158657663481803384758412),(968,3547447),(969,3383611),(970,3449161),(973,3547451),(974,869297544769216676),(975,89070240825351),(981,10469679132),(982,3187055),(984,3252549),(986,3252551),(987,387348603703902224),(989,4686017966015225634857),(990,14499618272979467206722),(991,959366237305086064),(992,972894631594500229),(993,33854018603825024037568558),(994,14610298737421724516418),(995,89070240825423),(996,9334921799939165986840),(997,1139540462862295213),(998,89070240825416),(999,56826302738956096288006264),(1000,10201571352),(1001,990910679572750469),(1002,64382236699012565784764440),(1003,3383639),(1004,140204511477938),(1005,774708206148550700),(1007,89070240825384),(1008,1144003375592931454),(1009,729668911339962396),(1010,1053962173263740972),(1013,963859390498111574),(1014,917589),(1017,2892057),(1018,968376734759198867),(1019,3514721),(1020,810737003167514676),(1023,864780198695960640),(1024,1126035161471164563),(1025,819744202422255670),(1026,89070240825464),(1027,13540207406371123019780),(1030,3121521),(1032,729666712316706840),(1033,1134996176338190460),(1036,1008895386771816544),(1038,3088753),(1039,116012168552597),(1043,1139532766214004890),(1044,954852191243370580),(1046,37782916796570231319535641),(1047,34156213048133198765490208),(1050,851279845912420392),(1051,14020088508101261893661),(1052,815249400095998013),(1054,815240602996113436),(1057,66498779121444518171295876),(1059,138003005087931),(1060,76473782453573927482851380),(1067,846776247359135892),(1068,1022603762377029074482115338295),(1071,65894279507321682803384404),(1073,7859182273494592667801),(1076,10920711208807604494374),(1080,66801232054392092378579076),(1082,554626153516774707917492453380),(1083,990909029164671124),(1084,124829560837039681943593015),(1099,4320608862524291282464005604655240),(1102,1139513522411446436),(1117,12885426229),(1119,386269332112014665571836854288),(1120,1053962173263609884),(1134,130306759041187),(1137,10920981420936486068232),(1150,58337570662409229239976070),(1153,1139539363417989148),(1165,1112493574183149722),(1168,9298212976966775767068),(1175,846777897163366533),(1176,626473225859677613938982494252),(1178,1067470223769706644),(1181,995363695423553564),(1183,619035913036677177452637946002),(1190,65289853400927223948673158),(1191,837758600931737658),(1194,76473782453570628947181612),(1203,986391134744920196),(1206,89464938379002743993171993),(1215,9224425999028509573298),(1216,6789217068524137234472),(1217,8191345281055680061597),(1218,65893984296366659362726035),(1220,64382863906313925882445964),(1221,1540348728828502083),(1222,140203572158634),(1223,109413689352324),(1224,1130524467246309524),(1226,117659959255191),(1228,1396149973036687401),(1230,8634067138275356352716),(1231,51510160895823749418672850371321397252),(1233,696360),(1242,544997684567212080),(1243,995415928467324956),(1244,1008892082800304153),(1245,66498890031626627358892166),(1247,4464621031974601498669),(1249,76471347307693821115179128),(1251,9445881518899972260015),(1253,65973986369577),(1274,116561454334093),(1275,11806425149670093676589),(1276,8117540287060575985784),(1277,12987016787980898795549),(1278,1139513521673052293),(1279,3501323175235175789213328727151058178417934340),(1280,9445872513899807908021),(1281,2150158270771006118228631549427716),(1282,864796144299327633),(1283,1022612829578953164869855592503),(1284,3449113),(1285,3547457),(1286,1582191373794258791636246970105860),(1287,8782892480497841726446253493133320),(1288,129756667748485),(1289,16913006656),(1290,14020088508101597437981),(1291,3383607),(1292,122608030015634),(1293,1126035161471213715),(1294,69826572312624),(1295,3416445),(1296,17614096554156082120578501895277133830),(1297,10921224619164856254472),(1298,64381978345502597952192540),(1299,7859159751647963676829),(1300,140203504844978),(1301,4464621008333893345312),(1302,3383679),(1303,3449175),(1304,572019278774394921),(1305,9335178530960543547549),(1306,64383085199691014472777860),(1307,589877),(1308,76472675617396610936504453),(1309,869295895300423853),(1310,11806208974138462412825),(1311,129756667609221),(1312,12987079838376689066016),(1313,4462672392202728040652061304578180),(1314,2629753),(1315,696392),(1316,11806353092075653038109),(1317,12986944723789992402969),(1318,959370087072440467),(1319,2892097),(1320,137453383598258),(1321,7859159753297432445061),(1322,3173159763192238555152),(1323,10330424396301230874644),(1324,1474632),(1325,959370087005331609),(1326,12618144956902162227225),(1327,990909030103941253),(1328,1153061709319864508),(1329,9445872513898264363165),(1330,10920981423135710715909),(1331,963871487609299096),(1332,12886376512),(1333,2150158270771006118235229424582662),(1334,1400637077976170516),(1335,1720444882952609847),(1336,13577366650331427348521),(1337,2548009),(1338,3137889),(1339,4685968444013859799120),(1340,19647258380711094871392264),(1341,833265447134036008),(1342,1157564200911634496),(1343,1896041834153803784),(1344,954858789118541908),(1345,76473265944723370471096468),(1346,959366236768223379),(1347,1153060609606516909),(1348,869298094323474579),(1349,846777897163366547),(1350,990910129816936596),(1351,139105066909816),(1352,140754468954238),(1353,4464621025928092917792),(1354,990912329042010260),(1355,103366442524835),(1356,12101573072442572177416),(1357,7121267459704650645638),(1358,65289927187904619238072468),(1359,105015240040582),(1360,869299743993495686),(1361,4464404833901371269149),(1362,544971293066657824),(1363,1153061709319864540),(1364,9334881263146218397860),(1365,1139539363417989240),(1366,9334908288042517389469),(1367,1139510223138218132),(1368,619026846056096037842839535750),(1369,14228062261),(1370,842272647731716180),(1371,16913170485),(1372,8043699253277296402579),(1373,837764093053476917),(1374,9445872513898264404125),(1375,96718234970215894344867865),(1376,1148520721666203798),(1377,1153060607593242781),(1378,1720444883154165822),(1379,21103786620220644477603957024688775174),(1380,96718234970215893875105821),(1381,9371810715761507786807),(1382,1139548159443738797),(1383,63477776521381144031096923263240216582),(1384,2398315446753187569689),(1385,9335178530960543424669),(1386,11584848045254686203930),(1387,837764099160416317),(1388,1148557009039663292),(1389,279803768724151304958199070752),(1390,1396185707433091094),(1391,1477220814650114065),(1392,1139514620110077996),(1393,76776013994056423057088690),(1394,13577312604388260847633),(1395,1744450644276205706123557501714436),(1396,990912329042010308),(1397,11806488200064943972400),(1398,7121267469050499432582),(1399,9445872513898734166197),(1400,1148557009039663285),(1401,1139531116543770772),(1402,990910679573217485),(1403,869297544567750809),(1405,54500639979653125647731306255031148560),(1406,15033172021),(1407,10920720214357323309064),(1408,20804198407),(1409,122608030015637),(1410,1053962173263806516),(1411,9335110950025413558412),(1412,135255903486023),(1413,16912908413),(1414,1108005918950777010),(1415,4464440851152175808532),(1416,544953148775776276),(1417,1153060607593390268),(1418,8265100711259184210016),(1419,11806208975238712369193),(1420,10920688689159931633669),(1421,117111747092643),(1422,13758660749),(1423,139650057355385),(1424,10330505466592283009044),(1425,84628386370159656615223316),(1428,9335106465120168443968),(1429,11806208975238779346969),(1430,11806208975238712238105),(1431,12987016787981905764384),(1432,1108014715043799218),(1433,9076626847213796114495),(1434,84628386424220445135052825),(1435,17046683733),(1436,139105066270805),(1437,846776247694762132),(1438,4464548950739721256989),(1439,71334187369105191335133341),(1440,8523849793),(1441,9261256434031359631513),(1442,6936804533563640979589),(1443,7859159753297432559769),(1444,76472417272896590869577881),(1445,36574175444388092903268381),(1446,4464621008333759160352),(1447,1396163717401862169),(1448,1139548159443771580),(1449,1582191373794443236556237485244420),(1451,7121271974300132548756),(1452,972894630655189140),(1453,65289853454972069885542548),(1454,65289853454974268908798100),(1455,12101501001654193168401),(1456,1337631218984419376),(1457,972894631594598548),(1458,1139548159443697773),(1459,5071181814282179479670321510105242),(1460,19647258394216945212899336),(1461,842272647731773588),(1462,2398355985748178812960),(1463,76773726350062514892587134),(1465,10330568524683177787400),(1466,66497856833785376866992273),(1468,6899884019419941470371),(1469,131403183644834),(1470,71284841281583696477548920407461142548),(1473,13577312604388260913200),(1475,1139514622123343916),(1478,1139541012483883066),(1480,1585389670891225168),(1481,1153060607123480733),(1483,56827072948294402598061191660564512774),(1484,999917878962176150),(1486,77380661362296176107815099),(1487,1126035160867070115),(1490,9408965512754416566462),(1491,8670825501388973645981),(1494,9224227824150619988131),(1495,64986773395797275392901240),(1497,1058449278337654947),(1498,137453047832754),(1499,4464621025926280749085),(1500,1058441031262027910),(1501,38385571736276898901295112),(1502,1582191373794258791633498526580740),(1503,14093884482798926438459),(1505,1139541012483833908),(1506,1139548708125474840),(1508,837735505482653725),(1511,2398315445104255696916),(1512,34155733455309677091069977),(1513,1053962173263904832),(1514,1657454962584191024),(1516,2150098839976533167854894152990724),(1517,2251510887994791519974630409420804),(1518,2292174757820739162940200003551238),(1519,846777897163399315),(1520,9297974263098257735804),(1521,846777897163530403),(1523,9445872513898734067869),(1524,11806488200064876650521),(1525,106393626158987228589252681),(1527,4685981961960506769456),(1528,10920801280799883427865),(1529,12886352031),(1530,89471357580218671389024264),(1532,139103993299132),(1533,1391674414512865328),(1534,128657491853352),(1535,1139531116745236628),(1538,1720444884227678255),(1539,129661463554701342867070988),(1541,128657491853384),(1542,210015244001311),(1543,141304291393633),(1544,141300130111585),(1545,1139548159443697837),(1546,9482765963556937007156),(1547,1157564205408059488),(1548,1157564200911495232),(1549,10920783266401373855749),(1551,75566940325728392431321220),(1552,3448953),(1553,3506297),(1554,1139514621720625180),(1555,139104127500400),(1556,2302073),(1557,7084396500551222886548),(1558,869298094457921684),(1559,1837537924649664558),(1560,1139514621720789020),(1562,9335119983066211516460),(1563,10920801276951391404057),(1564,11806488200064876781609),(1565,11806353092076257116185),(1566,4464548950739654148125),(1567,11806353092076257058845),(1568,554653963902589310454398484576),(1569,465521675725584822268471689356),(1570,139101375668387),(1571,124829560837039681943617591),(1572,4464404815758087077908),(1574,869298094457921700),(1575,118479416146543790589607942),(1576,1135035763589218428),(1577,864785694038827049),(1580,128657491853424),(1582,1148557007496159389),(1583,10330361344806667583505),(1585,4464404832802060869657),(1586,36572404390312834182127641),(1587,56219515233088589376233497),(1588,138552693194873),(1590,1130506872711053460),(1591,140202431144114),(1592,99516876472360),(1593,76773541783527192697798782),(1595,99517815881782),(1596,1720444884228071486),(1598,12101392913613734617113),(1599,10330613560679854186504),(1600,140201826934947),(1601,7084396500551826866324),(1603,11585127267881558818842),(1604,1720444884026351671),(1605,636367678935053050150688850041),(1607,7010591510956178702456),(1608,1130524467044769940),(1609,684609272277508120),(1610,1139539363417989216),(1611,2576145827663652890332513010057222),(1612,23576045938032255156076560),(1613,815240603533221972),(1614,4685909891718796730393),(1615,99517815881848),(1616,96718234826097956214775833),(1619,6678496064539347533868),(1620,846777897163325484),(1621,84627500890415321537781780),(1623,3468379733113528696857),(1624,887309743919513732),(1626,9076622342513851834518),(1627,963870387829194903),(1630,9224227824150619857043),(1632,3023169),(1633,11806353092076257116191),(1635,990910679572963476),(1637,84628386433217747979804692),(1638,6789217065776431997081),(1639,626473225859655108036547354772),(1640,113944837495814414101848084),(1641,11806353092076257017881),(1642,1153060607526346940),(1643,13577312605487772540976),(1644,2398355982998929932310),(1645,84628386370166254490329113),(1647,64987621946024666032447634),(1648,990910679707459780),(1650,314470926191611300160465256496),(1652,972894631594852373),(1653,12987016787982039982112),(1654,104465886896278),(1655,11806479192865823367209),(1658,9482702919763586662558),(1660,9445872506202085826686),(1666,1459212463857246217),(1667,9335106465118356217914),(1668,465517444485211665817465389188),(1670,968391031162069145),(1671,12987016787982040137801),(1672,12987079838376621506589),(1673,1720444883154198590),(1674,55012803315556162741665940),(1675,819684822552518693),(1676,70730204146705234585125013),(1677,11584834533905108541466),(1678,8744815141316914987162),(1679,96718677764131257546350633),(1680,9335178522163913654445),(1681,101167352012950),(1686,1139548158436941981),(1687,9371761239394169684094),(1688,7951650389208442629143131976761350),(1689,1067448780742549666),(1690,116006530498644),(1691,544758907139085341769740632196),(1692,959372835784401053),(1693,7822284272946888998961),(1694,1139515171880214682),(1695,11806208975238779478057),(1696,14093884482798926389303),(1698,828761849185075237),(1699,7084252354570109820987),(1701,56825417187140972093513861),(1702,309519165960682791220285775897),(1703,116561924366485),(1707,9445872506201146138781),(1708,1153060609606901948),(1709,7859123712404174839860),(1710,76473192162267170082291764),(1711,959355791609077880),(1712,9334899274795613192332),(1713,100617327509624),(1714,14027366544),(1716,1144042962843959422),(1717,7969822186296669536388),(1718,1153060609606557869),(1722,99516876472440),(1723,123151745294385),(1724,8117526774614708363421),(1725,8080529691580627828893),(1727,846776247694680212),(1728,9335038892430503157900),(1729,76471310400681127361019948),(1731,990909028023566469),(1733,945892580172138578800318054491),(1734,139102919172253),(1735,465521072037429256651474616348),(1736,846779546632364180),(1737,1396185707433091110),(1738,544755279439118144216222564484),(1739,1153060609606656188),(1740,1062971022390223012),(1741,98960409002033),(1742,14228570166),(1743,77380661249645155413491740),(1744,11806208975238309716009),(1745,99143944922432098707775505),(1746,2580791),(1747,96718234970215894344900633),(1748,26296534919090384597655577),(1749,10201243672),(1750,9408965512754616852543),(1751,76473192162263870943240276),(1752,9335047913369357680668),(1753,990909030104080532),(1754,123616244075262640916799494),(1755,102816485318804),(1756,1139513522411446420),(1757,140203504746662),(1758,11806353092076055748637),(1759,846777347407552660),(1760,11363464594522804396052),(1761,824258248618221716),(1762,1139548159443574941),(1763,15839297573),(1765,140201826934967),(1766,49870588406075404371361800),(1767,7859159754946901352605),(1768,1139540462862303419),(1769,3375225),(1771,2547833),(1772,1148547663123669165),(1773,4464621008333759127584),(1774,77380587633866128213115000),(1776,846777347407585433),(1777,837768491099987997),(1779,1153061709319676109),(1780,70730204146705235658973346),(1781,36574175336290705454956569),(1782,1053965472738410592),(1785,1126035161202704531),(1786,9372085528807870210174),(1787,9334908288042517373082),(1788,1053963823134769180),(1789,102816619552918),(1792,139103993102500),(1795,7822284280641524047925),(1796,9298113881829370470453),(1800,626464158657740063340095643796),(1801,111225344864155832655814697),(1805,141304157175905),(1807,76473302856242410617045036),(1808,1153060608666984621),(1810,619035309570008661301602230392),(1811,1053962173263577112),(1813,1139539363417227292),(1814,1477295581642129416),(1815,129756667682949),(1816,9297987773347518365817),(1818,972894631594459269),(1819,619044375591205964700001263766),(1820,742798178566701107933872422941),(1821,4464621008333893500969),(1822,129205771018404),(1823,138552693170260),(1824,812114660628139026813890576400),(1826,837769594772398143),(1827,619044376439724661944037318790),(1828,6936791021113813647480),(1829,8264956594971798028384),(1830,626468388975559821331197542548),(1831,1139514622123278364),(1832,729669461565677652),(1833,9224480043873708187826),(1834,1950094376940568624),(1836,8191345281055881388189),(1838,9334876744149534933020),(1842,2064437),(1845,1139510223473844372),(1846,819754649057902646),(1848,815240603264786552),(1849,76776124724059364119806140),(1851,76472122102460217629507717),(1852,837768498280669245),(1854,434216),(1855,16912908409),(1856,138548935073820),(1857,116561118437440),(1858,76776124724053316537417916),(1859,425887947099175274361567649821),(1861,16912908412),(1862,140754468429997),(1864,792358096674418448363793227804),(1865,105565196853312),(1867,1139545959749345461),(1869,139654889193593),(1870,98966516473884),(1873,16912425000),(1874,123159530381408),(1877,1153060609606516901),(1878,4464548950738714566685),(1879,117659824758870),(1880,12080586792),(1881,76776124651994073097543806),(1882,56826413320329801267052684),(1884,1474645),(1886,11806208970289970487328),(1888,9335106465116342353948),(1889,11806208965891655467037),(1891,12080586824),(1894,828761847171096620),(1897,99517816152184),(1899,14228553849),(1901,9335183033461129257108),(1906,138550680387638),(1907,138552827871318),(1908,16912908340),(1909,2064564),(1910,64077532929979290959028256),(1916,16913170552),(1917,11806208975237772812317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373542 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253c42789f710f5 0x1ffc02583d307ce 0x2094505803d01ca 0x12400680030016) (w 0x1a0c441868710a6 0x26c04c86851502 0x1f6a001c69b0122 0x814588400b8e5e)) (q (w 0x1bc4577400d824a 0x1263088354807b 0xa42025c26f1c79 0x13602e8bf114aa) (w 0x13f2048c1b7072d 0x36cc1aa4099898e 0x3960d2815a8137 0x1b72001c00310fd))) (q (q (w 0x1fac2a786530b76 0x2d3c13b811f0c3e 0x285c5168d9315ba 0xc204847308e2) (w 0x5160a2854a834b 0x20140dbc6870ff1 0x14340948a6c8707 0x1a4c34888030fd6)) (q (w 0xfcc5228b2c8877 0x53c21d81b118ee 0x38464d87e30416 0x1ffc00c88291086) (w 0x12ac2568383007a 0xc4a7869d0942 0x155c64a899c8363 0x45c0db43838bc6)))) (q (q (q (w 0x12c640880191052 0x3254263c3d30a69 0x46c34188130dde 0x12b423d814f0962) (w 0x178c3f084a10956 0xc40880191052 0x1f8c08b88428963 0x1f845df8be9192a)) (q (w 0x143463b8c1f0d3a 0x209450b8a2d1416 0x3a5c4a7869b1036 0x20a423984ad036e) (w 0x1e2286c0030032 0x1c840d48ec300a2 0x34f439281790fbe 0xb6c1f884030152))) (q (q (w 0x1144225815d08f6 0x326c3f1820b17d2 0x12b42be884301c2 0x12843e3879f0956) (w 0x6dc3a987191416 0x1e600180191052 0x11ec0bc83f11a79 0x82c5f481ab0896)) (q (w 0x12b40708c9b0fc6 0x282c00c84a10956 0x3a5a054c0030ea6 0x1fac23d88030d32) (w 0x30ec5208be907fe 0x210c64a89030432 0x12ac25680790152 0x209450584730942))))) (q (q (q (q (w 0x20a40db88230fee 0x1e600186670032 0xe2c070852109ad 0x11ec2668e970d32) (w 0x29045f485bb0fd6 0x325448182190bd6 0x128425584ad08e2 0x282c0a6844108e6)) (q (w 0x208c3fb88250e32 0xc1d180191052 0xef4005847a8153 0x210c64d87e317d2) (w 0x282c25084ab095a 0xc00c8829104a 0x2c2be80a88017 0x2e33381b700f2))) (q (q (w 0xe2c3f580e11995 0x3a5c6e586911006 0x240c1d4847b099a 0x128425584ad192a) (w 0x20a40a6844108e6 0x1e600183a30032 0x20643f18ccb0fd5 0x12c464d86911006)) (q (w 0xe1474b8dcb01c2 0x53423981b11086 0xc00c88290fc2 0x60c21d850c8153) (w 0x55c06485650b9a 0x1d2448187530356 0x2bc1ce87e90e4a 0x1e7c22882db0be2)))) (q (q (q (w 0x1f8403c844b03c6 0x208c3fb85eb1416 0x2a464a82190afa 0x209438c800b036e) (w 0x1f1c25680191052 0x282c6de40798006 0x1a4c41288030153 0x3254481850d0d36)) (q (w 0xc25680191052 0x1e842dd8a06815f 0x31dc1f98dbd05c2 0x2bc3f58691183e) (w 0x6dc34e847308e2 0x325410c89030afa 0xc25680191052 0x372c1e9838a815f))) (q (q (w 0x210c057847b099a 0x11cc25084ab095a 0x6441481b7029a 0x1a6a057c0030882) (w 0xe2a03cc0e100f2 0xea423d84cd1b96 0x210c05789030746 0x12ac25681b700f2)) (q (w 0x53422084730942 0xc3f080191052 0x2be341880480f3 0x53c03c800b0d35) (w 0x12ac25680af1026 0x52005c0030942 0x98c1c18829059a 0x128425584ad0da6)))))) (q (q (q (q (q (w 0xc00588110882 0x37e4728884280f3 0xc28784ad0fc6 0x31dc3498c1e815f) (w 0x520c1c0031006 0x210c2be87cd1526 0x84c34387f90222 0xe0c40c86b1015e)) (q (w 0x1284256800b1022 0x5620d4c0030956 0x1c6462f805d05f6 0xf0c6e041ab8ee2) (w 0xb6e1d889fe8363 0x24a2170c2f71251 0x1a144e842fb8d16 0x28e00180a28707))) (q (q (w 0x2ac21c5c0031541 0xc217439d8006 0x10be0018a9e8807 0x23f220ec0030839) (w 0xc250443b8006 0x128600188708897 0x12b2239c00308e5 0xc25544ad8006)) (q (w 0x11be001846e8957 0x259a18bc003062d 0xc60f44b18006 0x1436001894c89af) (w 0x2ee2290c00315d9 0xc65845338006 0x50e00181428acb 0x12a22bfc0031a6d)))) (q (q (q (w 0xc72344a98006 0x199e0018a9a8b9b 0x210a113c003044d 0xc4dd46dd8006) (w 0x6b600181ac8e37 0x88a01cc0030071 0xc22142238006 0xe0018a348887)) (q (w 0xd5238fc71f13d5 0x1d2619287bf0cb2 0x1d4e2d6859b18b1 0x28e4170c11905c1) (w 0x309a3cfc6290ea6 0x1e7e38f879f0946 0xe6433f875314bd 0x24a23f4c2e10d46))) (q (q (w 0xb846dc88438d0e 0x14d44f487e908ae 0x143a442e18ea6 0xb8438f4749800e) (w 0xbea170c79f12ea 0x12bc61389eb0e92 0x305c2d1853485f7 0xbec170474993c2)) (q (w 0xcc4199801485c3 0x1e7e2808a5085f7 0x1c7a3f4c37d1691 0x972425c4af184e) (w 0xabc0c880a309f6 0x4cc1cc839b011a 0x196422b846308c2 0x1a8c17d87e9152e))))) (q (q (q (q (w 0x5429a87490bc6 0x309c32488430326 0x212c3a989e90c96 0xb864ae897505c2) (w 0x3c15482f3127d 0xb86170871e85f7 0x56232cc1111519 0xc2443441238246)) (q (w 0x7860f086d88e3f 0x28ca3a4c643154d 0xcb4340484b87b2 0x4843b0484f8d2e) (w 0x9f66c98add04fa 0x5740ac820916a5 0x214e10a82da8ec3 0x2bf4493810d1881))) (q (q (w 0xc0c1fd844e90ab 0xfee1de8b4c8607 0x273a42ec8c71372 0x228c1c080191b9e) (w 0x644e748618882 0x279437480ab1146 0x2c5a433cafd124e 0x20945058771089a)) (q (w 0xde4191849a889b 0x21a608684f88937 0x1a7419485050fb1 0x3a9457e892713ca) (w 0x21b60d98e3a90d7 0x1a04221835306f2 0x2bf4493811111d2 0x21c4191886c90e3)))) (q (q (q (w 0x27844748afd124e 0x21b64f2869d0d1e 0x38046f686490c29 0x249c139848315e6) (w 0x21b2438c9e515fa 0x3a944ad83a710d6 0x23a40d982c690d7 0x27820d9c95b074e)) (q (w 0x219c43588a310ba 0x2ac43041b38366 0xf4c4f0814d10ba 0x279457e89270366) (w 0x28a464a42c79d4a 0x9ac40c8505199e 0x228c088886906aa 0x6cc19283d3058e))) (q (q (w 0x2bf4493869d1d4a 0x39cc64a41b393ca 0x249c35183d31d0a 0x273c22089e515fa) (w 0xbe0d989e7005e 0x279c01787bb12b5 0x2152017c8e90366 0xf9c1bc8dbf17c6)) (q (w 0x6ce57e892713ca 0x304a163c3a90a8d 0x256c15482fb0942 0x231c40c8327058e) (w 0x35dc084810d01fa 0x249c0208b3907ce 0x6cc4a089e515fa 0x24244e780191146))))))) (q (q (q (q (q (q (w 0x62c40c4041805e 0x28cc02281cb1c3e 0x215c75289090b62 0x231c0fd8d2d0212) (w 0x35dc1f982c7089e 0x2504131869d07ce 0xbc48484410366 0x1164f28afd124e)) (q (w 0x242457e8db7124d 0x1144ad8041005e 0x1040888db68083 0xbc484804512b6) (w 0x1065228afd124e 0x24241f384411905 0x2bf449389e5005e 0x30a40ae402f8082))) (q (q (w 0xbc07081171372 0x228c00c805d139e 0x2bf449389a90082 0x12244ec402f91d2) (w 0x1063eb8a170f3e 0x2c541ef8377152d 0x25cc4f28afd124e 0x1c640204045805e)) (q (w 0x231c070881b104a 0x228c58a8327022e 0x23a457e89270222 0x10634d80451282) (w 0x1b3436586431929 0xbc4b983df008b 0x6ce57e892713ca 0x2a243f48e4b06ad)))) (q (q (q (w 0x249c1ef804106fa 0xbc4b989e515fa 0xb1e438881884c7 0x249c02083270652) (w 0x172439542fb95fa 0xa5443a81530822 0x54e09483090ebe 0xab41648c950d9d)) (q (w 0x14e407581531212 0x30c65e88c70912 0xe6c1268179058e 0x1dc456e895b0732) (w 0x285c3eb80cb0e32 0x1a6c40d88251046 0x25043cf89d90252 0x23a460b8a7d185a))) (q (q (w 0xd5412c82631146 0xf7c17d835108ae 0x2bf4493804113ca 0x10601789730366) (w 0xf7c58a834b152d 0xbc4b98afd124e 0x1a7c64a8edb13ca 0x2c4a0a9c9e50082)) (q (w 0x1a7c3508ded192a 0x2794017897307be 0xbe0208afd124e 0x54c01786b50889) (w 0x279402086a10d3e 0x1061be8c8a805f 0x2b72017c02f1d49 0xbc4f1415394e6))))) (q (q (q (q (w 0x6ce637847e805f 0x95a017c4d1005d 0xddc1a94263850a 0x4dc56042c78646) (w 0x3c003811a8593 0xbee204840c8237 0x1cea206c69f1db5 0x1226350869f08fe)) (q (w 0x3762250c25f14f1 0x34ec4e844d18c8e 0x172634389c08a73 0x1f1a35ac7350921) (w 0x1cae00980110012 0x1cee04e80930875 0xba37ac6f5005d 0x1bcc0174235846a))) (q (q (w 0x1bbe377802e8de7 0xba2d1c5a3005d 0x17e401745578aae 0x17de2fb802e8bf3) (w 0xba2f9c5f3005d 0x8cc01745ab8b56 0x8c6118802e8467 0xba2d2c5a5005d)) (q (w 0x168401745a78b4e 0x17d62fa802e8b43 0xba2eac5d5005d 0x174c01745d18ba2) (w 0x175e2eb802e8ba7 0xba2fdc5fb005d 0x180401745558aaa 0x15462a8802e8c03)))) (q (q (q (w 0xba11dc23b005d 0x17f401745978b2e 0x16662cc802e8bfb 0xba2e7c5cf005d) (w 0x8a4017422b8456 0x8f611e802e8453 0xba11cc239005d 0x180c017460b8c16)) (q (w 0x181e303802e8c07 0xba304c609005d 0x178c2ef402f8c0a 0x176e2f185da8bbf) (w 0x13ea2eec5e30bb9 0x178c27f44fb8bc6 0x15762f1855c89ff 0x16da2dac5e30b69))) (q (q (w 0x178c2dc45b78bc6 0x15662f185588b73 0x2c2a2f1c5e30ded 0x168c6d846058d62) (w 0x20662ce8e588def 0x83a3c6c22f0f19 0x16c427b420f877e 0x214e1d8885289ef)) (q (w 0x287442ac31111c1 0x25c4e0485d937a 0x137626e893914de 0x28ec48083091439) (w 0x23844de84dd0646 0x226a26ec5c9123e 0x1f1c4e08a890e2a 0x240412c82730612)))))) (q (q (q (q (q (w 0x13744a98739113a 0x23844de83df152e 0x13764d085c9123e 0x17434d8735092d) (w 0x13741be89c11136 0x247c47084db09b2 0x21744b589a10b92 0x136e34289b289b3)) (q (w 0x12de25b8c21101d 0x13644de8c1910aa 0x166c321872a89bb 0x13746cb86cb0d9a) (w 0x13644e4869d09b6 0x136e188871489b3 0x12da26cc4d91381 0xf9c48089c10616))) (q (q (w 0x247c26c83df12d6 0x1a6a25bc9bd0b92 0x1a0c4e244d98d6a 0x5ca25bc9c1096e) (w 0x1b4c37c41738476 0x140451481b289bb 0x2f415180a28367 0x15e40cd42a397e6)) (q (w 0xb5403e831e8337 0xba638282ab05d2 0x2c7459f82a30399 0x2fcc0cd82e90026) (w 0x15e434042a385e6 0x15c42b942e98aee 0x9e35880268ae3 0x37a22b9c5d3005d)))) (q (q (q (w 0x1db40d845778026 0x5422e4c30904be 0x1ad635085d38d0e 0x1a7c35086491815) (w 0x31c34d8bc88df3 0x18543a282591046 0x1a8c10686b51646 0x3b434f86a108fe)) (q (w 0xd41f082748d6b 0x46c32486150da2 0x168c37a852d1a32 0x1a7c350847f0cf6) (w 0x1cac35a8e7c8e57 0x1ad60ce8337029a 0x350239cc687114d 0xce44a2877f145a))) (q (q (w 0x5a412c89dd1a46 0x18542a9816301c2 0x5440d1852d1686 0x19ec1d786871556) (w 0x1a7c350847f0e8e 0x1f1e39c86a30bca 0x168c39585570345 0xcdc0ce87c70e57)) (q (w 0xc243b683388f8f 0x311448683ad0edb 0x257c47688a71abe 0x38435182590d0e) (w 0x14b40858a3705ee 0x1a8423f867b1206 0x185217bc4370d3e 0x1a8423f82f70ba6))))) (q (q (q (q (w 0x1ad43e342f78d3e 0x1e217bc2f7146e 0x2f4c00880130012 0x14b235ac6490ba7) (w 0x19ec01a80090b5a 0x29623e3c6a10d3e 0x1a8423f861504d6 0x2962407c6f90d3e)) (q (w 0x442d6852d020a 0x18543e3880f0f9a 0x1a8423f867b0df2 0x37ac62c46f98d3e) (w 0x2f14350869f151e 0x2c1413787e90fca 0x2ff403c87ff05ee 0x1d1c33e80110026))) (q (q (w 0x11fc3e382590df2 0x25da407c69f0d42 0x1d1c495800105ee 0x244c04b8a6e90ab) (w 0x58c49283710b82 0x92c08d8b430aa6 0xf84395891504ea 0x19d433e82f707c6)) (q (w 0x68c3e387470d46 0x16b4296834d10aa 0x1a8423f867b101e 0x38ec49440978d3e) (w 0x1e1419c891507f2 0x25c244869b104a 0x1a8c1d1834d10aa 0x14b407082590e8e)))) (q (q (q (w 0x11fc33d880f0b5a 0x223204bc69f0d42 0x356c07f88b117d2 0x30e44798c450896) (w 0x1f1c3a386a3122a 0x1a8423f867b0a5a 0x1a1c40785ad0d3e 0x1bf434d88251416)) (q (w 0x1a8423f867b0a5a 0x46e40785ad0d3e 0x122613581050895 0x244c329840919c9) (w 0x2494691861f0b82 0x2d0c2a98163091a 0x23cc1848715111a 0x1d1c33a8c450496))) (q (q (w 0x1bd40d182590df2 0x1b4449486a3122a 0x46c17b860f012e 0x19ec2d6852d0912) (w 0x1a8423f87c7101e 0x334434d41638d3e 0x356c07f88b1111a 0xbdc37a81630896)) (q (w 0x122407086f90236 0x11fc3e3867b0a5a 0x25c368869f0d42 0x3ac4307880f0b5a) (w 0x16b4296848910aa 0x11fc33d87c7101e 0x206a04bc69f0d42 0x544401869b034a)))))))) (q (q (q (q (q (q (q (w 0x2f0c3f484b5189a 0x14b403c8bd305ee 0x1aec00880130012 0x185432486bd171a) (w 0x19ec33e847f012e 0x1a8434f86a30cea 0x1a1423c40978e8e 0x46e04b86a10d3e)) (q (w 0x25bc0b1c7bb1209 0x2aa41ef868512ae 0x68e351867d069e 0xa8c22483a91185) (w 0x2c5c48282d705f2 0xfe434d88251416 0x1a8433e895712de 0xd243688041163a))) (q (q (w 0xdc23781a30d46 0x18542648747012e 0x106342811b0c92 0x1a144d28b21113d) (w 0x7ec34d88250e32 0x1a8c1a486d10d6e 0x319448241a381c2 0x6964b788c3113e)) (q (w 0x2aa41d183df0d0a 0x40407e81a3069e 0x132404b867d0082 0x10608d86490c2a) (w 0x1a14020809711c9 0x1a140d288e48083 0x4061f483df0746 0x216411485e10c05)))) (q (q (q (w 0xc141fc87a1167a 0x25bc461893d1872 0x1a144ab88e5120a 0x16ec53741a382d6) (w 0x1e8459e8a2d0c12 0x230c49e8c39060a 0x255c472890512de 0x4041bc81a30d0a)) (q (w 0x19ec1f483df0746 0x25c34e86a10d46 0x1ae473584c10e8e 0x192430a84c91506) (w 0x19f402083530236 0x1eda020c0971dae 0x13c4248849900b6 0x3132080cc050cca))) (q (q (w 0x44bb411b87be 0x92e02087470347 0x1b44151c4630d6d 0x2a3c47686150992) (w 0xf7c1a7837d02a2 0x1a84351867d0496 0x1044958041012e 0xcdc04b84f28083)) (q (w 0x4dc64740418082 0x10217bc75b0497 0x37ac4e842f98c1e 0x227c137890504b2) (w 0x9cc13588291512 0x10404b88e507be 0x122604b89d3134a 0x3e442944c1948e))))) (q (q (q (q (w 0x1d9c3b4879301f3 0x27a40528309051e 0xdc41f8841d04ee 0x30b4066883d06de) (w 0x265c33a867d06ee 0x2a24453805d10fa 0x3e2066c4b711da 0x265c070883d18be)) (q (w 0x1d9c3c9876910fa 0x3e625b876f0e8a 0x346c46582a31aad 0x3e41a880df02f2) (w 0x285c3c9835f023e 0x2a3c33d867d0ece 0x229c351895f0812 0xa5206fc3df1512))) (q (q (w 0x3344a280df1396 0x243454488a700ba 0x1a8c4af8d7511da 0xbe412c80970e8e) (w 0xf7c020826f04d6 0x2092066c4c10912 0x1a1406640df941e 0x3c13a40cd8912)) (q (w 0x33427940f9800a 0x9e457340cd812e 0xa3e6c98add1a82 0x1a2151c4b716a5) (w 0x12dc4cf4069896e 0xdc625b87c485f3 0x1c92244c4b71779 0x12dc39644c1896e)))) (q (q (q (w 0x1aee25b87bc8d6f 0x127235ec4b70e01 0x12dc535449d896e 0x1bf625b8c4e8df3) (w 0x1c8a110c4b70441 0x12dc5064701896e 0x1c9625b8d308e47 0x36d210ec4b70439)) (q (w 0x12dc387472b896e 0x161625b85848e1f 0x2882396c4b71405 0x12dc16d47bb896e) (w 0x28625b80a085b7 0x6aa3dec4b71931 0x12dc3b041ab896e 0x404b8ed6896f))) (q (q (w 0xe9c71d47618e8e 0x58c4ab47c587f2 0x1d1c351800102c2 0x1d84020826f012e) (w 0x1040b088e48083 0x32d20b0c747012e 0x25c7414163826e 0x25e0b080cd12ee)) (q (w 0x379c2d187490e15 0x1a0c4e940cd812e 0x16942d5875882c3 0xf440358c9a8e93) (w 0x334c5278a4080d7 0x1a0c4ea85ab0432 0x61421589cd13ae 0x15f422083050702)))))) (q (q (q (q (q (w 0x32f41f888e500d6 0x227c23c86ab07a2 0x1b2c71f418593a6 0x274c0c2896f08ae) (w 0x79c59d890506a2 0x9ac4148189197a 0xc9403b806b06aa 0x61623c83d10d56)) (q (w 0x1a0406c855902e1 0x16d421e86cb0dbe 0x34243a480b30126 0x37843fa8223038e) (w 0x79c17781851512 0x20a40c48cbd073e 0x1dc59d835504d6 0xf4419286ab00d6))) (q (q (w 0x1b2a06cc92308f2 0xc442284185981e 0x15660888856887b 0xdc201ec69d0079) (w 0x115c44e46df8f62 0xf7c0f384170736 0x34ca20bc3250d46 0x1d260cb893f013a)) (q (w 0x441848af311c9 0x2fe432486130ce6 0x2a4c2be86cf16ca 0x13c404b820d1496) (w 0x20843aa88230fee 0x37ac45647598d36 0x1c8a3acc2590eb2 0x14463f82910626)))) (q (q (q (w 0x2344106805d0e2a 0x1dc43ac88af11f6 0x30c34d88250e32 0x37ac46a405184b2) (w 0x37ac46c475991ea 0x290c008476191f2 0x25c0288bf90df6 0x1ec62be8ea300a3)) (q (w 0x239c204850910b1 0x23c465e85c111ae 0x190c3658af108ae 0x16c42cf80110abe) (w 0x23bc04b80510df6 0x17a410688ad0d06 0x9ac3ef87b11526 0x206c278814d04e6))) (q (q (w 0x1d6434d88230fee 0xd2c1a38b3b06ee 0x9646f58259067a 0x4a4011815880a3) (w 0x1264189804d0e46 0x1c543848c7f0522 0x23ec46880c300ba 0xddc3ac80510fb6)) (q (w 0xd2c1a38b3b04b2 0x13c4139826b067a 0x1d5c41287710e32 0x23ba011c69b1046) (w 0x1414341852d1c22 0x2c59788e50afa 0x1d8400c84db0432 0x1a6c41187f70046))))) (q (q (q (q (w 0xd2c1a38b3b04b2 0x8e139826b067a 0x25c5fc86fb0021 0x1461918bb4809b) (w 0x1772148c0ed0b91 0x166423c433d8aea 0x16642d385d2868f 0x172637b86cc8a13)) (q (w 0x38ea3acc63d0d75 0xffc71d4761877a 0x58e34b81628f63 0x1bbc3668d97068d) (w 0x1bbc2e443478d3a 0x1fd61948e6a8f8f 0x10bc32382ef05a5 0x71c1918479086a))) (q (q (w 0xd9c2cf85b303d6 0x1fd441484a70102 0x3bb20f5c44110ae 0x13bc472802703f6) (w 0x7ac0848c9b04ce 0x381c1d5892313aa 0xe8c1f8844112ae 0x11e20f5cab5004f)) (q (w 0x6b42cf83678b66 0x27f441441ad839e 0x732217c2f30666 0x25521b3cd8106ce) (w 0x70635182bd0382 0x28c42f81f90a15 0x71403e80871052 0xa940e083670102)))) (q (q (q (w 0x10bc0e7839f035a 0x248c1dd8e090d46 0x110401382f303d6 0x11041c040278746) (w 0x334c2ad802e810f 0x141c34d88251416 0x239474b8571060a 0x11e405c808706d2)) (q (w 0x424269889f0116 0x934726801d069e 0xfc415b807f000e 0x248c192839f05de) (w 0xefc4ea86a3076e 0x9c48283a712ae 0x36436741ad8746 0x36625284af03ce))) (q (q (w 0xedc4918325035a 0x255c1df89d50d46 0xe8c0138905074e 0x6b405a839c835b) (w 0xefc4ea86a30746 0x255c1db8923064a 0x2d60138905074e 0x303a06cc0d913a9)) (q (w 0x2f9c1a780870856 0x36415b807f049a 0x25422082230466 0x1fe49189d5073e) (w 0x71c1b3806b0399 0xedc4ea892300fe 0xe8c0138905077e 0xe746c04027816a))))))) (q (q (q (q (q (q (w 0x35ec35680b5004e 0x2a443944027831a 0x8ac11e80a280d7 0x434142882880ff) (w 0xde42e58a9d01fa 0x192c4ea40878646 0x25c36540b582c2 0x2d671f80b507ce)) (q (w 0x274a06cc3e714c1 0x27d430a40b5816a 0x7061fb8cc2835b 0x7160be817f0e59) (w 0x1b220e7c2771611 0x169c23c41e78b4e 0xf4c36541eb8b32 0xe2c1cc422b812e))) (q (q (w 0x2a2c49788288467 0x2cf4461423d952e 0xe8c1ef83e912de 0x239405a89050612) (w 0x26d2179c9d313a2 0x18cc4d2836789e2 0xc2404b82f30d96 0x274447280b5120a)) (q (w 0xc241b342f393a6 0xbcc4ea89a50c76 0x274405a890511ca 0x8a417a42f393a6) (w 0x181c37386e307a6 0x16642e8834715de 0x25ba17ac097095e 0x1b2c4ab83df1872)))) (q (q (q (w 0x25c05a89050456 0xf4c61c895686cf 0x166457786cd12de 0x24141b3864308f2) (w 0x255a1b3c097016a 0x1b344b783d30f8a 0x274405a890515de 0xd9a1b4c09713a6)) (q (w 0x23941b485a7148a 0x274c71f89d305e6 0x79e32481e686cf 0xbd4371865f08f2) (w 0x17540b089d5012e 0x15541b389d70d1e 0xbcc2aa808705e6 0xbd63218346810f))) (q (q (w 0xe3a1b4c3d30456 0x15346dd86cb04a2 0x94604b8643131a 0xfc43358e55102d) (w 0x174437186e70ca6 0x2a9c319864908f2 0xf7c4b7853903d6 0x9444ab83470762)) (q (w 0x2d4482809706d2 0x1a3c4e888c305e6 0x123471f836713ae 0x2bc2043c9d3010e) (w 0x319c4b783df05ea 0x227c0b089d506d2 0x230c1b389d7010e 0x274c4e880b5120a))))) (q (q (q (q (w 0x1bdc5f3408785e6 0x21c71f819d012e 0x8f2043c9d305e6 0x21c76b40b586fa) (w 0x7ae2d186c882c3 0x3aca128c2b3084d 0x15c47142f38b3e 0x2cec42b8d2e85eb)) (q (w 0x1b3c6fa804b0a4a 0x25c32583e7147e 0x304051404b84de 0x48413c8702868f) (w 0x1c8a1b3c35f06ba 0x1224071815b03fa 0x2d5a0fec279096e 0x2f7c08987e104e6))) (q (q (w 0xca46f94113952e 0xe763f98cea86d3 0x29343f1826d14a5 0x46422543bf97c6) (w 0x2b42f4442f820a 0xf4c1ef894a815b 0xc943f480b4886b 0x87467544a7879a)) (q (w 0x208c3fb8a2d159e 0x1f5c29d85311316 0x1f5c0de85c11036 0x17aa0dec5c11036) (w 0x29ec44440ad815a 0x15f400d88c889df 0x1fa4367884b114a 0x24a419289d105c2)))) (q (q (q (w 0x25d435185c1079a 0x1b2c3a58b288037 0x303c21a83250a6a 0xb86351896f122e) (w 0x4c55e8e8d0e91 0x1b04267801108f2 0x1d2c69e86a30ada 0x1d2229cc3cd064a)) (q (w 0x28e229dc0110026 0x13ec12e454d8232 0xabc23084630146 0x644255808d152e) (w 0x976192853b0326 0x4cc08b8443199d 0x19242a6825d197a 0x1a8c1cc8d3d0c96))) (q (q (w 0xc943f483cd0e96 0xb841e685390a6a 0xfc41ff86850d0e 0x138420485e50da6) (w 0x14dc375869a8267 0x2d444f825d8252 0x208c3fb80ac8a73 0x1044056c69b037a)) (q (w 0x742be825d081e 0xb841e685390266 0xffc343801b0da6 0x10242f2868507e2) (w 0x2b2099c5c109c2 0x6c20784110b82 0x102434286870bca 0x1c02056c4e107fe)))))) (q (q (q (q (q (w 0x234c184869b103a 0x1cbc319856111e6 0x2b42be86cf1092 0xf34351840f0822) (w 0xffc342801b05c2 0x10242f286d307e2 0x1a1c428891909c2 0x6e2e0825d0266)) (q (w 0x9ac40840ad9cfe 0x444718407780ee 0x1a0c4ea837d1516 0x97445441338d0a) (w 0x25e419283c70266 0x170405686830bca 0x6c270840907fe 0x6f609685368267))) (q (q (w 0x10fa0c8c191072d 0x363c6dc8357008e 0x2a2c232846905d6 0xf7c1be823b0dea) (w 0x3a0409986d306b2 0x2322023c6871162 0x444044c8c30112 0xe8c69f425d829a)) (q (w 0xc9c5578355115e 0x10e45ed8c8685c3 0x29bc64480170b8e 0x4b413d8279162e) (w 0xd7445a8079025e 0xd54192832906be 0x3a4442288b905c2 0x168c38e412d87fe)))) (q (q (q (w 0x1e4044827b8aae 0x4b4139826b029a 0x22c4740813304ba 0x28b43c98a170d0e) (w 0x1a6c4128a0b1036 0x11e4568047116e 0x1a6c40d83ff0405 0x2302044c047110e)) (q (w 0x1b2c36685990c86 0x22445b86f51b2e 0x22d409983d30d46 0x1a6c40d8a1715ba) (w 0x3a0402388870252 0x1a8c2e440479d3a 0x11c0708c488113 0x14dc2dd89830136))) (q (q (w 0x140c09483250fae 0x4b615e83ec8137 0x28a101c50508e5 0x159211cc2390452) (w 0x15a42ed425d806e 0xb6e10a82da85c3 0xbae11d855702ed 0x1be21f6c5e1005d)) (q (w 0x5d20bdc17f02f6 0x1c5a0bac3790646 0x103e1bc83230222 0x9dc24d8c7306d5) (w 0x33bc1f88379051a 0x20943b88a0b060a 0x9bc488436b8d36 0x14ba1b5c25906d6))))) (q (q (q (q (w 0x155c13d85a30072 0x24441828b3d087f 0x27cc37483e7119e 0xd4c1d1840f06d6) (w 0x2cdc4eb8111168e 0xde419188f113e2 0x2d1c1d18b3c86d7 0xc8c1bc8353087e)) (q (w 0x60a207c3050222 0xfbc35482c90936 0x2d1c055844106b2 0x60e15e832306f2) (w 0x103c45a844d0d35 0x2ac349818307a6 0x4441a98259168e 0x9ac182832306f2))) (q (q (w 0xc8c1bc811106a6 0xb2661288cc8307 0x126c137826b0fb5 0x14140208680881f) (w 0x60c137840f121e 0xde4191811106a6 0x38ec48540418d26 0x17442cc86088307)) (q (w 0x19243218010881f 0x151c59e88b4889b 0x91434d88251416 0x23447438c2488cb) (w 0xf9c1e983a308ca 0x16640a8446587d2 0x1a7437786cd0d96 0x1386174857a88d3)))) (q (q (q (w 0x358229cc62f0d01 0x1b416d455587c2 0x155c0b9455b80e2 0x2ac35883ee82e7) (w 0xc8c5a384410082 0xfe40c1404186f2 0x2d1c1d180411222 0x1061918379070a)) (q (w 0x2ba20c1c72b15b5 0x190c61a456d8b36 0xf4c02088f68ae3 0x23441918379168e) (w 0x9ac6534041921a 0x23cc19186808b8f 0xe8c6ed45c98d2e 0x3664105890b0d9e))) (q (q (w 0x13dc2218571115e 0x140c2828677121a 0x172446880411116 0x123c482832311f2) (w 0x2432020c09711e6 0x1726487848f8d06 0x2745b340418082 0x338204ec14703de)) (q (w 0x1a1c02041478aa2 0xf346cb4041921a 0x1bd402241ef8de2 0x12ec25c84988b97) (w 0x12ee343890c8973 0xf7c08d8a4d0b8d 0x23cc020890506ee 0x106486853f0976))))))))) (q (q (q (q (q (q (q (q (w 0x30b22f5c0970d01 0x25c366462f87be 0x243434280408dd3 0x16842cb87e48083) (w 0x1bde34388f28dd7 0x44438bc4bb11e5 0x23423a4ca8d0e53 0x1f16486874b9c76)) (q (w 0x23e4343846511e5 0x183455384658de2 0x10447a85290aae 0x119437747e1921a) (w 0x23d42818571154e 0x1ca43f0890d0082 0x23e41ff87c488cb 0x2ffc2b886c90dea))) (q (q (w 0x1194488801b0aae 0x10447a83a30e52 0x24344858749120e 0x6e04b8b51012e) (w 0x141430a85c70ded 0x1ca4579852d0ae2 0xd5200dc90d0036 0xbb44c644658886)) (q (w 0x14fa394cdbb0c1a 0x1bda3a4c90d0036 0x1f863ed87c5864e 0x17642bd81b301b6) (w 0x120c48687490aba 0x18da0d9c6a70a06 0x18da3e2c90d0f8a 0x15ec3e287db01b6)))) (q (q (q (w 0x1a3c35385030ba2 0x6ce2418a950366 0x1a3c34080d10fc1 0x120c48686a70366) (w 0x375c5a740d18a06 0x6ce02088f5121a 0xa8a3e2c69b1219 0x2b7c24a824700a6)) (q (w 0x153c0bc8487190e 0x47c17185bb0af6 0xd7c6c986d70db2 0x285c3c98a2d0eae) (w 0x23ec3e2881b1046 0x23d420481b3120e 0x19f425888f70082 0x153e3438b86848f))) (q (q (w 0x91c24785eb121d 0x120c23a87491116 0x91e06889110a06 0x10240d98695120d) (w 0x1d24445804111ea 0x23dc2a78b508daf 0x344488890d0dae 0x11fc2e482470cea)) (q (w 0x91e328861481a3 0x14b4479850508c9 0x194607080ed10ee 0x19cc0ae89fb158d) (w 0x1c643fb87550cd2 0x1584278820d001a 0x1bd441288231042 0x1f1448586330ae2))))) (q (q (q (q (w 0x243c04b86cf0dd2 0x243447d884d091e 0x222c328804111ea 0x51c483400d8e92) (w 0x15c4607881b0136 0x25c36786e90f8a 0x1d24445804111ea 0x14fc48688f90da6)) (q (w 0x2434006868711e6 0x123c2a7890e801b 0x1572006c90d001a 0x4542fb84b10f3e) (w 0x140c57988190a4e 0x25c7278ac31262 0x14fc00688af0e92 0x1f6a006c0d1121a))) (q (q (w 0xcc4340409b9902 0x41408c809a8a4f 0x26e486852d0dee 0x14fa2a7c6ef1bcd) (w 0x1c5c22186150ae2 0x244404d85050a06 0x36068890d001a 0x241c45785011af1)) (q (w 0x285c5058b4f165a 0xfcc3e2881b104a 0x222c2e4803d11f2 0x3447b80d10e92) (w 0x26e38b804111ea 0x1d5c48580b111a1 0x20944118a170e32 0x14b407087c51036)))) (q (q (q (w 0x6cc4838501028e 0x23dc04d89110812 0x1d2444580d1001a 0xa8a006c04111ea) (w 0x7f202cc05300b2 0x10141b0822101d6 0x56440d8a17080e 0x26e412871902b6)) (q (w 0x1852058c1f30679 0x3ae27880d197aa 0x12c20acc62d0c3d 0x110a0d9c777020e) (w 0x15f45c841fd8a0a 0x24343428904867b 0x15c65fc800c86c3 0x16c400d45c991fe))) (q (q (w 0x6c1c08ca88037 0x11044798ae1022e 0xfcc3a545f78082 0x10447a890d1216) (w 0x1a142fb89048083 0xe140208ad71576 0x1064868683121e 0x15f42fbca9311fd)) (q (w 0x1946088852e8c5b 0x1414109862d199d 0x22bc13585c7087e 0x2434088801b06aa) (w 0x23cc1928b870d46 0x6e02088f70976 0x15f42d182190bed 0x172400d888b121a)))))) (q (q (q (q (q (w 0x10447b84bb170e 0x17140f2401b920a 0x242a020c12503b6 0x1adc617401b8036) (w 0xff61fe835e824b 0x6e48686850035 0x10fe28085510a51 0x6e486801b0a7d)) (q (w 0x176a2e3c501188d 0x320f9c57503e6 0x1a7c366400d8dd6 0x14fc1ef86f50b46) (w 0x6c47c890d001a 0x3647f84bb11e6 0x6c47c83df0ae1 0x23cc47f848f121e))) (q (q (w 0x444654453f8976 0x834549457186fa 0x17242b8888a8b93 0x14fc2be85b1115e) (w 0x123c48783df1216 0x12ec47988ff001a 0xd8400d88f9121a 0x8142088040801b)) (q (w 0x106280855c8037 0x8162d886f50dd1 0x134c297860103a1 0x155c61543618996) (w 0x2f4c2818bff199e 0x28cc2d8811706c2 0x13d4339436194c6 0x25dc1b08e92891f)))) (q (q (q (w 0x16c41028bf9012e 0x25c3098a32840b 0x30ac0b581d086c3 0xc9c19486dd0066) (w 0xd843b98a27198e 0x13da0b5c1170b62 0x14b443b86770cf6 0x29a42d8811702d6)) (q (w 0xc245fd833882d7 0x28cc31988ed04be 0x1a1c4f4809709e2 0x177a1b0c0e1075a) (w 0x260c6bd81f90f3e 0x2fe419880130a06 0x16c44af80970df6 0x81400683610d0e))) (q (q (w 0x20120fcc16b18ba 0x40c08a81f90d0e 0x7e62d886e88207 0x24d4297878d0081) (w 0x1062d884cb09a6 0x14b4026801308e5 0x16c451c8bf915e6 0x106020860d009b)) (q (w 0x40c02080971465 0x37aa020c16b040a 0x2d845f8410384b2 0x327c7088a2682d7) (w 0x45c2a6850315e6 0x1bec2d8892b02a2 0x1b721b0c0971466 0x184c0c58a27064e))))) (q (q (q (q (w 0x15340268d9508fe 0x16c45fc86fb022e 0x234a026c0971466 0x20843aa86730612) (w 0x13449484f10d36 0x25c519863306c2 0x1060208205001a 0x1041f183e914d1)) (q (w 0x244c09989248083 0x81634f8d588317 0x25c37486fb1b5e 0x3cc3da8da286c3) (w 0x362c1458d0f06e2 0x18cc31e86cf0afa 0x335c33986550cae 0x28b43ab87f70eaa))) (q (q (w 0x1a6c40d88231042 0x275c4e884f10612 0x25c1b086f10dea 0x21bc1f188e513a6) (w 0x34020896f130e 0x244a1b0c9a50083 0x2b64928c15015a 0x22ac1b8c1331141)) (q (w 0x10419f81f8875b 0xf8c4b441f986c2 0x19ca0fcc04103f2 0x94c31b43618a22) (w 0x194c243868f0c3e 0x303c2788cd70922 0x14b44b4848308ea 0x224c5a7897084a7)))) (q (q (q (w 0x29f42ab85510812 0x285c3ab875504a6 0x1a6c40d88231042 0x1ca44bd42538a52) (w 0x123434d882505f6 0x185423f8483095a 0x140428285030886 0x94e1ac82530cfe)) (q (w 0x1234142815904ad 0x185423f8483095a 0x140428285030886 0x1440acc3230cee) (w 0x314c12989330977 0x1c9a129c97511b2 0xbec4bd8a7d0d22 0x132e34d88250e32))) (q (q (w 0x1a0426580511265 0x224c3ff86150a3a 0x41408c868d0686 0x10d412980e10222) (w 0x1b0c35c86c50746 0x94e0fc88b71d26 0x47c4048add0cb9 0x10140b886b70ce2)) (q (w 0x804108804f18a6 0x126444984ef03f6 0x216c27885c91526 0x208c3ab881b142e) (w 0x25a434d88210eaa 0x245c21a850d12ea 0x18842be81eb0d0e 0x149428f84751652))))))) (q (q (q (q (q (q (w 0x80630880970d92 0x1e7c4bd813312e1 0x1a1c48b83410816 0x1b2459482010c2a) (w 0x80604b88b703d6 0x2f4c281860d0a59 0x2362108c6430c92 0x25a44b88129161e)) (q (w 0xd0c34086951126 0x84407080970222 0x190c3248bd30a06 0x3a4a108ce930d8e) (w 0x1b24129840b87ce 0x10d610880970a1e 0x16c4362840b0401 0x3712100c211086a))) (q (q (w 0x21e2108c0970b56 0x86c260440b8aa2 0x16fc36a421b840e 0x11ac36f847c886b) (w 0x132e280840a8983 0x269a1f0c3e10019 0x21da277c9db1526 0x8fc35944f78b5a)) (q (w 0x14462168398847f 0x3228ece210019 0x100c37643c98792 0x10241c3453f8d52) (w 0x23e5c1808e8ae3 0x2b6a2efc63b0cd5 0x1aca2fbc2190622 0x180631d8a71101a)))) (q (q (q (w 0xd5a309c097150d 0x2a2c738862d9aea 0x18de1be83df152e 0x4c004801108e1) (w 0x9a6134800c8cef 0x2da2346cd8d0019 0xe2235bc2190252 0x10241d98add1b4a)) (q (w 0x1b0e5bc88048d73 0x7540ed8c0d03c9 0x75651685c50822 0x1ecc02d84b90d75) (w 0x12420edc48b0f6e 0x6420f2c4971a0a 0x168c36741918832 0x374067852c8823))) (q (q (w 0x19e43cf89dc819f 0x166c29d40dd8cea 0x2e7429a86791236 0x106c37881ef0802) (w 0x7be1e68ad90d46 0x44528e3b1111 0xe8c6ed88a48803 0x221c10988890002)) (q (w 0x190c0c280f10b62 0x22ac07884410e9e 0x303c3744185812e 0x22445c988868833) (w 0x38ec6ed83f90426 0x3c422088a5181e 0x10641d188ab0002 0x6162208889030a))))) (q (q (q (q (w 0x420cc6831151 0x320c2c6d3030a 0x121400644919826 0x125e32186b4890b) (w 0xe8c44883f90801 0x3c42d18411003a 0x325c0f0835e8803 0x13b427a8a17145a)) (q (w 0x1a6c4df8bef1036 0x2264028888f07fe 0x174c18585610a06 0x190c3258649001a) (w 0x210444a84010c66 0x3c445280010882 0x106404b80010f02 0x6160c280f18002))) (q (q (w 0x320f0c685113d 0x207470944019b6e 0x9bc00644198d36 0x18cc31d861504df) (w 0x16642d38e268973 0x14ee374820509db 0x22322e2c64b0019 0x3c444946758e72)) (q (w 0x1ad637786f51156 0x3c444983df0a75 0x1b32078c6b50cea 0x3641f3864709da) (w 0x3c454888ab0cea 0x1ad429d44ed8d6a 0x174428186388a77 0x5e432486431c4e)))) (q (q (q (w 0x227c2d181eb0712 0x11243d087931b56 0xe8c0788a911156 0x224c18583d31122) (w 0x1ad433a853b07be 0x13b645284ed001a 0xfcc276463987e2 0xf7c44983d31122)) (q (w 0x229a276c6750a76 0x1744066853b83c2 0x22ac34786390dce 0x223c19180f11522) (w 0x33635a867509da 0x61445580ab03c1 0x324c0ef40ab910e 0x208c41087f70eaa))) (q (q (w 0x1a74448842b0d36 0x229418881851156 0x33405582131112 0x229418880ab187a) (w 0x2ae3c080cd1112 0x1e02078cacd0019 0x1f5431741df86ee 0x224c3e481df0f02)) (q (w 0x32055c1e10156 0x61444941df87ce 0x2ae05588a687cf 0x19ca276c7f717d5) (w 0x13c45af831303b6 0x14ee2cd853a83b7 0xc9c408854d03c1 0x229c25186811002)))))) (q (q (q (q (q (w 0x223c45383ad0a0e 0x14ec01e80cd0156 0x164201ec3df012e 0xf7c04b86cf0c86) (w 0x14040f0453b807a 0x2bc445383ad1d2e 0x334055888f0c86 0x119440f8e0083c3)) (q (w 0xeb41b4868100ee 0x229c06685b7012e 0x2bc4055888f07be 0xf429d8e270c86) (w 0x1a6c42c881a80ef 0xeb403b867f0abe 0x224420480cd114e 0x190c57888ab03c2))) (q (q (w 0x2ac447803d1c4e 0xc9c508881080ef 0xda403b85010d02 0x190c57888a7075a) (w 0x223c04b80cd1c4e 0x204201ec03d0156 0x18541b4826b04e6 0x132457888a7075a)) (q (w 0x223c29d803d0c92 0xf604b80cd0156 0x35fa03bc3090019 0x1dc33541e1864e) (w 0x17ba03bc6330c96 0x110c29543ad8ac6 0x14ee1be811116b6 0x248a073c0e70019)))) (q (q (q (w 0xfcc565454d810e 0x221c09488c48ac7 0x156454488128b23 0x18e61be83db168a) (w 0x2a5c29d848308dd 0x14ee1be823d1512 0x190635e87fd0c81 0x32325c46f0a55)) (q (w 0x78c29e42cf859e 0xa96152800c83c7 0x3229ec0971ad9 0x20c4c446138c26) (w 0x1e2c56e4083822a 0x1ad651d800c8ceb 0xe6202bc057060d 0x6ac41243078d46))) (q (q (w 0x84c1228aa48733 0xf6e1ed800c8d7b 0x321f2c3e50019 0xc6400643d587aa) (w 0x9c6138800c8633 0x32136c26d0019 0xf3c006426784ce 0xf5e1eb800c879f)) (q (w 0x321f7c2bd07dd 0xb4400642d785ae 0x193e327800c85a3 0x32326c64d0019) (w 0xb4c0064085810a 0xb5616a800c85a7 0xad215cc2bd0571 0xaf415b42b5857a))))) (q (q (q (q (w 0xc7615e831c856f 0x9d2045c2bd0115 0xfac0064275857a 0xaa6154800c87d7) (w 0x32040c0810019 0x191c00646458c8a 0xaae155800c8c8f 0x232156c2ad0019)) (q (w 0xa9c006408d857a 0x1f603e800c854f 0x32363caaf0019 0x2dac00646d5960e) (w 0x1b665ba800c8daf 0x3236fc2bd16f5 0xc5c006407380e6 0x1bae4c2800c862f))) (q (q (w 0x3237bc2bd18a5 0xaf40c945338a66 0xc6e15e831a8327 0x3238bcb1b0019) (w 0x2ecc0064727975a 0x1d2646e800c8e53 0x323a5cb3b0019 0x2ae4006474f988a)) (q (w 0x1dde15e8e788ee7 0x323c5c9c30019 0x3334006478d9a5a 0x1f263e5800c8f8b) (w 0x323e5ce8d0019 0x215c006472f8e5e 0x63e15e818e8fab 0x3652382c7050019)))) (q (q (q (w 0x1c1c00647db857a 0xe3e15e838e8e0f 0x3214dc2bd0535 0xc00647e19b8a) (w 0x1f965d3800c8007 0x15da07cc2bd01f1 0x2b4c0064577857a 0x1ff65a2800c8feb)) (q (w 0x32268c4d10019 0xaf40d248039a2a 0x12e025800c834b 0x322acc5590019) (w 0xefc006480d9c5e 0x1ae035800c877f 0x105a407cd210019 0x2ad40064417857a))) (q (q (w 0x13615e804c907b 0x32108c2110019 0xaf412345558aaa 0x10615e8040848f) (w 0x94a0fcc2bd03f1 0xaf404e4253857a 0x1b0e361800c813b 0x320f7c2bd03dd)) (q (w 0x18e400640d981b2 0x3629e800c857b 0x2eea29ec3ab1a8d 0x9b410146398252) (w 0x2046005881084db 0xd52420c0110012 0x1112136c7d504da 0x1fcc590484b84de)))))))) (q (q (q (q (q (q (w 0x9b429647f3965e 0xf3c1a7426d90ee 0x171430a484d864a 0xaac318485384de) (w 0x2106009884090ab 0x31a097c12f07f9 0x31e12f820d0786 0xff619481050e95)) (q (w 0x39a42bc4751c59 0x38c09140e784d2 0x1d063a0815c8247 0x30b402880d30885) (w 0x872069c0970236 0x231208dc7b70e12 0x1a3c34a88cf008e 0x1a0c465421d9196))) (q (q (w 0x232c1e98e8090b3 0x46454b800a90b7 0x2d1c5268d91110e 0x1eac461832510b6) (w 0xa342e68d4490b7 0x1a741b68277050a 0x233c1f886970646 0x30e458b88b3119a)) (q (w 0x1eac46189f70d06 0x1a6c41287711416 0x216c45a83051196 0x46400584b48b9b) (w 0x2322005c111020a 0x12d645688b70b9a 0x12d41df86830591 0xb263d588c31196)))) (q (q (q (w 0x1c3c3b182a117e9 0xbfc4598379110e 0x282c422843d0a8e 0x232c34d88250ee2) (w 0x1f543f142a18622 0x214c40684910a4a 0x230c04b83fd0b8a 0xe8c29e88cd0f56)) (q (w 0x22dc16488b50542 0xe041548262887b 0xc941a581110016 0x1eac461843d0802) (w 0x22b445b88c90592 0x230c04b879e8697 0x22b221ec3270f56 0x892150c3a70542))) (q (q (w 0x11c4598697050a 0x232c3e38ae3119e 0x23141a483270f56 0x38dc45940478d46) (w 0x1a3c1f8811f0b22 0x864607844f02ae 0x282c00e8535008e 0xc2c34d88250e32)) (q (w 0x232c21e834901c2 0x1eac4618111110e 0xd2c15088b50d46 0x11e45b82c91192) (w 0x11c76089b704a1 0x22d43d588c3119a 0x22dc464834b0542 0xb241a48327001e))))) (q (q (q (q (w 0x23341e983271afe 0xd2c15088b510b2 0x11e45b82c91192 0x1a04028821d1165) (w 0x1eac46182730406 0x11c192800b06aa 0x216446683d30d46 0x23241a582a1116a)) (q (w 0xb243d588c3116e 0x7aa023c8cb1d3a 0xf7c2e5421d8dde 0x230c0828a2484a3) (w 0xc9c34042a18f56 0x8cc18c82d08593 0x18541548331108e 0xff474e42338792))) (q (q (w 0x37e440687290fc6 0x230c2e2809701e2 0x216446683e10f56 0x3a72168c8cb008e) (w 0xf841688461077e 0x11c3d588c3001a 0xb4642c88cd1196 0xf7c3178a970541)) (q (w 0x7aa150c04706ee 0x30c474e43198dea 0x110446586cb0693 0x75c36d434b808e) (w 0x10d407988bf19d6 0xbf41a586f1119e 0x19a4338863d061a 0x28b445c884509e2)))) (q (q (q (w 0x1d5441187f71036 0xc64465869b1042 0x75e3d588c3008e 0x18c432988bd1192) (w 0x25c321862105a2 0xe3a17ec859119a 0x76c08d430d84aa 0x343c0ec85bf115a)) (q (w 0x15f414586571526 0xf340f78bf9119e 0x1d5c22088b9108a 0x20843aa88230fee) (w 0x75c02383190d36 0x25c16886210c86 0x1eac4618859119a 0x4c20ebc8cb1192))) (q (q (w 0x16fc06484391836 0x321c13c83090202 0x22b45378add1b26 0x22cc2be828b0cca) (w 0x2bc41508bf9119e 0x22d421b88b107be 0x285c45c884503ae 0x1dc440d8a2d0f26)) (q (w 0x208c3fb8757104a 0xc6416888cb0d36 0x216446680970c86 0xa5c3d588c3008e) (w 0x40645e88c905fa 0xc2433984f11179 0x232c34d88210eaa 0x232431982d10b96)))))) (q (q (q (q (q (w 0x240c02383cd0d9e 0x40442c88cd012e 0x4c645687ab1186 0x158445683090e01) (w 0x233c4608665180a 0x1bc431986491192 0x21142e586e90d9e 0x206c51680471172)) (q (w 0x232c34d88210eaa 0x40448182d1012e 0x216446687ab1186 0x23341a48131116a) (w 0x232c023844110b2 0x22a45a789de808f 0x4c604b8d968203 0x2e0a0ebc3e90099))) (q (q (w 0x303c10241d99982 0x7be11a804683b7 0x8d634d87351531 0x11c2cc820d061d) (w 0x8142be82f31ad2 0x25c1ef8aef0262 0xfea098c9f113da 0x75c02382a18416)) (q (w 0x25ec00c89d705a3 0x22ac4f6806b0262 0xb44025406b93e2 0x27b44bd801913ae) (w 0x1302098c9f11156 0x2a642c186730c46 0x17454984f119ae 0x2c6410689fb1362)))) (q (q (q (w 0x12c0268309008e 0x20943b883df13ae 0x1d5441187f70eae 0x4c437a869b1042) (w 0x1ac47888ab13da 0x63420b404d93e2 0x35a424885950d9e 0x118c0118e0105e6)) (q (w 0x11c23a81130df6 0x1ac402e8b351532 0x209438c83df012e 0x1bd434d88230eae) (w 0x23c445589ed0262 0x13428789f100d6 0x2a245b7404d9362 0x1ae02683df06fa))) (q (q (w 0x38ea089c211008d 0x27b41e989630ac6 0x168c2948cc708ca 0x23c44f8827b0aae) (w 0x134088836b1292 0x12c0eb8047077a 0x1ac4bd8b3713ae 0xc1402383bd167a)) (q (w 0x2cdc4eb804b03ae 0x27c4478806b12f6 0x12e58f89f11d36 0x136184825f1c71) (w 0x27c2035c213179d 0x13c4300404b8096 0xc2431d8b828263 0x846607821083af))))) (q (q (q (w 0x1822168c3eb0c26 0x169402342f39606 0xf0c0fc804685fb 0x25c248430f876e) (w 0xd2e32388408693 0x1c7c2f681e30b09 0x3a450b876b0fee 0x1e843d287a90d7e)) (q (w 0x11c3a6821300d6 0x97c278857d0b62 0xe3e085804686d7 0xe7c1cb81f5196d) (w 0x8c402341f5932a 0x78c6068cea877f 0xf2624e877483c7 0x11a1fdc13311cd))) (q (w 0xe8c35e4435906a 0x10de75181df086a 0x77c4758a4513ed 0xde44c044399d46) (w 0x319c444811104f6 0x268c47288eb0646 0x77c21b8385086a 0x10d621c88d51d46)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(1,7859263325091597942828),(4,128657491853445),(5,959366237305086017),(6,140754468479020),(8,128657491853459),(9,128657491853475),(10,89070240825456),(12,5704785945),(13,130881457555898974932819993),(14,1139540462862295221),(15,49851485795126144171606686325478227984),(16,68727530332221),(17,458092524516898805690812407833),(19,344402147240710695049731092305226053984317),(23,8191345279406278180960),(28,108312969625746),(30,9335160492920386289688),(31,180325276262407),(32,9334759612622918123565),(33,162735304744967),(34,9445872513898264363104),(35,1277980),(36,887312492833161364),(37,2080894),(38,742798178566701110682651533341),(40,137453047832757),(43,10920675176161690722321),(44,180759195041038193900940091401),(47,11806208973589176516653),(49,116561924366468),(50,10201669764),(51,10201727113),(52,28683151694626446698055066578456707283556130488326),(53,29318849441099861742297108),(57,9445872497403911667756),(59,13577943179255666819113),(60,9334782164709875376193),(62,86321394720812),(63,106114550341728),(64,86321126219820),(65,7859236316688711655557),(66,112709405286444),(67,140751716917332),(68,77380587354617104940302364),(69,918813498284212269),(70,918820095353978925),(71,500914421643742871103715344186341310267398),(72,66800162143235817224806557),(75,2072827),(76,14026932365),(77,4203821149319349288083191367047200534083731462),(78,340321251180721301172892796558322024202285),(79,96718677764131256136867865),(80,51508923621792879963710693824400588804),(81,11678236816),(83,572008833682432038),(84,15975317252734414413853),(85,1139545957937119256),(86,5213205730482604476313493551185972),(87,64381277328689901643726876),(88,139652943274081),(90,7822288785347173359700),(91,2292152471272627305893066048929821),(98,959366237305086072),(99,29319144589005041095122969),(101,1860056468783751209),(102,139098422247448),(103,990909029164474515),(104,13577686433944732041264),(105,1139516821214781621),(108,9445881522748329992236),(110,135803981201494),(111,7647077542693348182705207421116424),(114,84628238598039886771691528),(115,119859922100268),(117,111228407266875246023090224),(120,1139548159443738668),(121,2576128492272046993798200480104454),(124,98967120666669),(128,93701049143000802116747319),(129,49872654680116184255635481),(137,139094663725084),(141,29962043689431075850436218803949446985694165729286),(145,10330568510389526618120),(146,38085258972452033805811718),(147,67103352950441142543147160),(150,7084401006900703100973),(151,1396163717603188767),(152,309519165554831903600538918953),(153,572023679639806007),(154,959369535638675603),(161,64986884076261718724296848),(162,609131789255712101706524459154),(163,990910129817288800),(164,963870386419859607),(165,1004420376862843026),(167,128657491853432),(168,139104127500408),(169,1337638912277274646),(172,1062966624209264821),(175,100066363891861),(176,140751716425812),(177,824258248752439443),(180,959355791340642424),(181,279807092827433378072276271129),(182,2292152471272627305893065981820957),(185,64382421166437909583265888),(186,74356907723997784650727572),(189,2150123604822501389363800002658310),(192,9335160502267443372164),(193,67959073436977212249697353523620331526),(194,83571407069208),(197,64684246774943251159588916),(199,1135012671696379949),(200,8080543202379509874847),(201,986391685037711405),(205,1130505771655848082),(209,12885942392),(210,4300346252102955036053062480666665),(212,76472417133264108411363393),(213,71945946051184347768941032888032460804),(214,129756600500365),(215,9224340410292409507960),(216,11363433064927097757716),(217,76472638606801127431446681),(219,810737003167514745),(221,9408979018054733570205),(222,1540282755446136851),(224,11806353092076122890271),(226,2150123604822501335320604474130436),(231,135255902707751),(234,1072180908599094366901618794527),(235,111225787599524400567001129),(236,11843318661459563061296),(237,9372085529355679662177),(238,14094726672420107149343),(239,139100905971756),(240,103366241050772),(241,7748752072079032011749951346761759),(242,99143871076905710380458054),(243,1153060609606656096),(245,9445872513899808071776),(247,106113677393948),(249,122609909063777),(250,75565759779157417605283991),(252,1139497023025184813),(254,117112149811365),(255,117661972979867),(256,76472417268395735993810999),(257,117112149655684),(258,140754468823228),(263,37783101264017565820493849),(264,9482770507293168738348),(266,11584834534455804010531),(269,14462684238689358585862),(270,9408979025752388968544),(271,76473228907116186484113541),(272,237703832053155936910962720774),(273,95668317429913),(274,135255903879334),(275,106114550341785),(276,88521357598816),(277,1153060608666984629),(280,88521223381088),(281,71334482539536065003544620),(282,4464621025926817808392),(284,95668317397088),(285,106113677860960),(286,7822266265150013251668),(287,309519165960660268824236884009),(289,61577013633069),(290,4362477613),(291,9298212967625759424557),(292,1878024136908111907),(293,57430765657756865496383608),(296,9335178518314817593440),(297,5213205730180741996823706222460973),(302,108314177724565),(305,824256599753523363),(306,402905289620160521229942052066356835172356),(307,99516876611628),(308,11074297900),(310,66498779274588898083373100),(311,12148056108),(312,11074052140),(314,810738653508698157),(317,1139527813981954144),(318,421971237815181907624140084324042115432452),(319,14020088508100255383581),(324,100067236438181),(325,106390158108042179981795401),(327,34896808379660640042770672351675487515599152660484),(328,34154847867463557793947673),(333,1135037413930541101),(336,4464621008332752396313),(337,163424709612943488351884935172),(338,102816082649132),(339,129204361715756),(340,102815814148140),(341,129204093214764),(342,129205167022124),(346,837765199679471661),(347,1053937981793255469),(348,1053944579064422445),(350,76170185817991282428969004),(355,869295345544495252),(356,1126035160867184803),(357,16912449589),(358,69826572361793),(359,6936768498718703976492),(360,1144053406459207724),(361,8707709976289286914092),(362,8707709972990349377580),(363,8707709976288884260908),(365,52173537627114489957322259784651554820),(366,1333126515751460900),(367,14094726672420107149359),(368,1004424227301081185),(372,135254628515995),(373,64382421166437909448949856),(374,12215214247),(377,633891798708876797518158143584),(378,10920981420936486133777),(379,4989950664784240738847744404258936),(380,6287861433851449305176072557559812),(381,1072109877271378381799925702711),(382,121510329843740),(383,11806208974139200757801),(384,10920981428633671639048),(385,11806425149669825175584),(387,9334908288592877338794),(390,860291444690477101),(391,1139456889307177005),(394,11806425167262682415121),(395,106114751643692),(396,9335178530960543588448),(397,12886351917),(398,97318457180205),(400,1540300898059345942),(410,619044377214654560521313239220),(414,1585389679212765264),(415,2105416),(419,62870636657588969543925896),(420,139102986403884),(421,76473302829213112781512748),(432,4259943249667243254244544408709194691519954950),(433,170428463505415),(435,7971754517009027080008749750992900),(436,1126035161202729107),(437,189337265459844660900720063867431747248528266021412905),(440,64683139731604748190015512),(441,11806425149670295044137),(449,14228070512),(453,106115691405456),(455,117108257234972),(459,855787295844155546),(460,62641350080689936658614383466070048772),(462,10367579129515283652640),(470,871615573315140396604801155102),(479,88520954478620),(484,1346634568740470850),(487,103916399665196),(490,103916399468588),(491,139100906020908),(493,106115557138476),(496,139101174472748),(498,103915996815404),(499,105563317854232),(501,139100905775148),(502,5152276798839236981325370194378848),(503,9298023808194401501229),(509,7895778487227327635496),(510,959370086870835244),(512,102816485113900),(513,140200551866512),(514,1396148323769245737),(515,1396148323769114649),(517,1022603460071787194532265156663),(518,1139548709199716500),(519,77380661434344975260450912),(520,9335178530960543547488),(521,25234407476),(523,636377653495402075076345151533),(524,36574175502952481117708329),(526,106115691372688),(531,581897711858115769205664219282),(535,959379432719794325),(538,6973684477919580610600),(541,7121285481251126616208),(543,990910129816895584),(545,116010624786578),(546,1062978169551364260),(547,3210012722241076404244),(549,112710814679172),(550,139104127500435),(562,7785372775353125339282),(564,1148557005817839712),(567,108312768168068),(568,109412279795844),(569,116009349562500),(572,1053962173800874068),(573,1053962173263855674),(574,1459212463857246212),(575,128657491927237),(578,1139511872942530604),(580,163424709428498565612926271492),(581,21878194247),(582,1753287),(583,13577312604386650095633),(584,1139548159443697708),(587,1139541012483932287),(589,100617461899397),(591,77680605200228623989243948),(592,19647258416742091249156104),(595,9334921798841600778324),(596,7933059319582954913945),(597,120407396073604),(598,129203489095812),(600,120409074065540),(603,46524318627693204784707841249490567172),(604,882805041156464749),(605,1126029663510388917),(606,106390084321065883868340253),(607,34156139261161302376448008),(608,3911115113777477492740),(609,1153060606855192764),(611,1153060607593242805),(613,124829523934498703456821303),(614,99517815881786),(616,1148557008972505132),(619,9224480020230516654212),(620,544979540276461636),(621,36574175336301700571234329),(622,141304157175935),(623,65289853400915678338359429),(624,75566940523918666772398258),(625,12987016787981905403921),(626,130306758606892),(627,36574175444402937182822429),(629,2576128492272047016320048250077190),(630,129665448186568840202346569),(631,7895751452435088588832),(633,1736884),(635,9335011880730759684244),(636,846776247694557317),(637,14027423841),(638,14027423888),(639,14026932321),(644,9335106465118758625376),(645,9224371956933029175443),(646,7969952807730374017172),(648,77078245219249010892988586),(649,9076667383459068944550),(654,1153060608666984492),(656,869295345343078544),(659,1126035160867233955),(665,129203690422316),(666,1153060607593251003),(668,74357608821868127157780643),(669,7969862737936849772628),(671,9408947493956987871376),(673,7933059326178413994137),(678,140751716122676),(679,1148557007496257632),(680,119311441764448),(682,9334921792793145868332),(683,119311307055200),(684,7859159751646956953644),(685,6368840042372374262368439915094022),(686,119311374155873),(687,119311239938145),(690,108314177724548),(691,1932095923363209242),(694,1139531116745236676),(696,11585127268431583174698),(697,66499000725600768852484192),(699,8634058123377103904813),(703,66498890031626628634001540),(706,180759195041015678651917811721),(707,7464738897162693156261381829689383),(713,140204577882170),(715,121510733455456),(716,139103053766752),(720,121510330736736),(721,139103053717600),(722,121510330343520),(723,139103053652064),(724,9076653869361651818659),(725,139103053258848),(730,9298154428528259072097),(731,8154442781860312612961),(732,9298154428527721807969),(734,3300661392367683694741657975685453377106477062),(737,11806353092076122742801),(738,16980484140),(739,124829560837041331211059255),(740,36574175444402937182527513),(741,9335178518314817650784),(743,122610245099616),(744,140202699612256),(745,9335106463470297022591),(746,140202699579488),(747,140202699120736),(749,1004422578033639521),(750,1144036915529629793),(751,13577366650333440639021),(752,1144036915530088606),(753,141304291885153),(754,1523770),(755,959382731590189211),(757,139104731414706),(761,122610379333728),(762,141302211256416),(763,279803768724151304958199013401),(764,141302077005920),(765,141302076940384),(766,141302076547168),(767,9445872513898599907440),(768,37783101241492970278330409),(769,9445732885817342951520),(770,1474685),(771,9445732885817342558304),(772,9445732885816805687392),(773,9445723876418527690848),(786,9297978736455878959163),(790,6936804533561963200632),(795,1139516820744773752),(796,38386604771975918021410824),(800,37480722275692616723480620),(802,15906725932),(803,139104127639596),(805,65289853518010367826083972),(806,15906480172),(807,139104127393836),(808,8117540287062857916569),(812,990910129817165977),(813,1765472634030342190),(814,1648386740300103726),(818,1720444883153936415),(819,869295344202227862),(823,13577880060690826919984),(826,1896085266071216150),(827,128657491853511),(838,139102919041068),(858,869295895300423724),(859,240186664156287367314655092744),(860,38388006724525521289560086),(861,1769972933713297474),(862,4464548950739721232413),(865,463043378016762776894214963244),(867,1139510222467006508),(874,9335110950024809381932),(875,842272647127662636),(876,66497856761725583470239788),(878,8117526748223207784580),(879,131403116462125),(885,65893984296366659362512940),(887,141304359002208),(889,141304358510688),(890,141304224292960),(891,864753254150807593),(892,262470491963644309505084358662),(893,1139548158437064861),(894,14462819345579271913478),(895,14351864145614343290884),(896,500916747894234213338466006974054342574086),(897,14499438098204019703812),(898,8670771446647633502252),(899,8670816494187772534828),(900,99136086609449551411879961),(901,9224480051020600803506),(902,1130524467246309563),(904,1024040),(905,2892119),(906,4464440855001540362265),(907,117111747010604),(908,3547417),(909,8117540287063797285021),(910,990910679572750483),(911,10920981427534025793574),(912,3219725),(913,163424709428498568361369796612),(914,970660447901421206732835782662),(915,9224227824150619906092),(917,15089873537195483340806),(918,262470491963644302907209203716),(919,139102986395692),(920,128452353245149422426816524),(921,1878052727834763290),(923,76472712416232191306178581),(924,10200981528),(925,869297543829512349),(928,279803768724151286813908172808),(930,3514649),(931,16980598910),(932,130306758959148),(933,846776247694557228),(934,11806353092075317469213),(935,139101375586348),(936,16912908408),(937,1139539363417989232),(938,3481969),(939,3514697),(940,118781131232248614313541677),(941,74356059205296692592320662),(942,3416379),(943,10920720216006859235363),(944,36574175300271254553305117),(946,1153060608667033787),(949,3449129),(950,2292093042594217275201951136686100),(952,3547433),(953,8043699253276222578732),(955,837768491099988013),(957,3416365),(958,3547437),(960,98966248038424),(962,3547445),(963,2029312998639262662664),(965,76471347307693819772731436),(966,1139548158436810796),(968,3547447),(969,3383611),(970,3449161),(973,3547451),(974,869297544769216676),(975,137453383622834),(982,3187055),(984,38387859393772810056163369),(986,3252551),(987,387348603703902224),(989,2150158270166174178968100162125830),(990,1992455546986249306128),(991,959366237305086064),(992,972894631594500229),(993,33854018603825024037568558),(994,6789217060828159877164),(996,1139540462862295084),(997,140754468429868),(998,89070240825416),(999,56826302738956096288006264),(1000,10201571352),(1001,990910679572750469),(1002,846776246687924268),(1003,3383639),(1004,140204511477938),(1005,544755279439050588572141781037),(1007,89070240825384),(1008,1139548159443443756),(1010,8670825501388973514796),(1012,9335011874132683276441),(1013,963859390498111574),(1014,917589),(1017,279803768724151291762180300820),(1018,9335178530960543293484),(1019,3514721),(1020,810737003167514676),(1022,6936804533562298638380),(1023,864780198695960640),(1024,1126035161471164563),(1025,55012803315551214134001708),(1026,89070240825464),(1027,13540207406371123019780),(1030,129756667355180),(1031,9335178522163913654316),(1032,729666712316706881),(1033,1134996176338190460),(1036,999919528095211677),(1038,3088753),(1039,116012168552597),(1043,1139532766214004890),(1044,954852191243370580),(1046,37782916796570231319535641),(1047,34156213048133198765490208),(1051,14020088508101261893661),(1052,815249400095998013),(1054,842272646657376300),(1056,1053962173263577153),(1057,12080586864),(1060,76473782453573927482851380),(1061,8707917164964776157228),(1062,842274297536086060),(1063,137453047832739),(1065,139101375733804),(1066,9224444023324233981996),(1067,1477295589963669512),(1073,7859182273494592667801),(1076,846776247694598277),(1083,990909029164671124),(1084,124829560837039681943593015),(1099,4320608862524291282464005604655240),(1102,1139513522411446436),(1117,12885426229),(1168,9298212976966775767068),(1178,1067470223769706644),(1181,995363695423553564),(1191,837758600931737658),(1206,89464938379002743993171993),(1215,9224425999028509573298),(1222,140203572158634),(1223,109413689352324),(1224,1130524467246309524),(1228,1396149973036687401),(1230,8634067138275356352716),(1247,4464621031974601498669),(1251,9445881518899972260015),(1275,11806425149670093676589),(1276,8117540287060575985784),(1277,12987016787980898795549),(1280,9445872513899807908021),(1282,864796144299327633),(1284,3449113),(1285,3547457),(1288,129756667748485),(1289,16913006656),(1290,14020088508101597437981),(1291,3383607),(1292,122608030015634),(1293,1126035161471213715),(1295,3416445),(1297,10921224619164856254472),(1300,140203504844978),(1301,4464621008333893345312),(1302,3383679),(1303,3449175),(1304,572019278774394921),(1305,9335178530960543547549),(1310,11806208974138462412825),(1311,129756667609221),(1314,2629753),(1316,11806353092075653038109),(1318,959370087072440467),(1323,10330424396301230874644),(1325,959370087005331609),(1326,12618144956902162227225),(1330,10920981423135710715909),(1331,963871487609299096),(1335,1720444882952609847),(1336,13577366650331427348521),(1338,3137889),(1339,4685968444013859799120),(1343,1896041834153803784),(1346,959366236768223379),(1348,869298094323474579),(1349,846777897163366547),(1350,990910129816936596),(1351,139105066909816),(1353,4464621025928092917792),(1354,990912329042010260),(1355,103366442524835),(1356,12101573072442572177416),(1361,4464404833901371269149),(1362,544971293066657824),(1365,1139539363417989240),(1366,9334908288042517389469),(1369,14228062261),(1371,16913170485),(1375,96718234970215894344867865),(1378,1720444883154165822),(1380,96718234970215893875105821),(1383,63477776521381144031096923263240216582),(1384,2398315446753187569689),(1386,11584848045254686203930),(1389,279803768724151304958199070752),(1390,1396185707433091094),(1394,13577312604388260847633),(1397,11806488200064943972400),(1399,9445872513898734166197),(1401,1139531116543770772),(1402,990910679573217485),(1403,869297544567750809),(1405,54500639979653125647731306255031148560),(1407,10920720214357323309064),(1408,20804198407),(1410,1053962173263806516),(1414,1108005918950777010),(1422,13758660749),(1425,84628386370159656615223316),(1428,9335106465120168443968),(1429,11806208975238779346969),(1431,12987016787981905764384),(1432,1108014715043799218),(1433,9076626847213796114495),(1436,139105066270805),(1438,4464548950739721256989),(1440,8523849793),(1443,7859159753297432559769),(1445,36574175444388092903268381),(1446,4464621008333759160352),(1447,1396163717401862169),(1452,972894630655189140),(1454,65289853454974268908798100),(1455,12101501001654193168401),(1457,972894631594598548),(1458,1139548159443697773),(1462,2398355985748178812960),(1465,10330568524683177787400),(1470,71284841281583696477548920407461142548),(1473,13577312604388260913200),(1483,56827072948294402598061191660564512774),(1484,999917878962176150),(1487,1126035160867070115),(1490,9408965512754416566462),(1495,64986773395797275392901240),(1499,4464621025926280749085),(1501,38385571736276898901295112),(1505,1139541012483833908),(1512,34155733455309677091069977),(1513,1053962173263904832),(1516,2150098839976533167854894152990724),(1518,2292174757820739162940200003551238),(1520,9297974263098257735804),(1527,4685981961960506769456),(1528,10920801280799883427865),(1529,12886352031),(1532,139103993299132),(1534,128657491853352),(1538,1720444884227678255),(1539,129661463554701342867070988),(1541,128657491853384),(1542,210015244001311),(1543,141304291393633),(1544,141300130111585),(1553,3506297),(1555,139104127500400),(1556,2302073),(1557,7084396500551222886548),(1558,869298094457921684),(1559,1837537924649664558),(1563,10920801276951391404057),(1564,11806488200064876781609),(1565,11806353092076257116185),(1567,11806353092076257058845),(1569,465521675725584822268471689356),(1574,869298094457921700),(1576,1135035763589218428),(1580,128657491853424),(1583,10330361344806667583505),(1585,4464404832802060869657),(1586,36572404390312834182127641),(1588,138552693194873),(1590,1130506872711053460),(1592,99516876472360),(1596,1720444884228071486),(1598,12101392913613734617113),(1599,10330613560679854186504),(1604,1720444884026351671),(1608,1130524467044769940),(1611,2576145827663652890332513010057222),(1613,815240603533221972),(1614,4685909891718796730393),(1615,99517815881848),(1616,96718234826097956214775833),(1620,846777897163325484),(1621,84627500890415321537781780),(1623,3468379733113528696857),(1632,3023169),(1635,990910679572963476),(1639,626473225859655108036547354772),(1642,1153060607526346940),(1643,13577312605487772540976),(1644,2398355982998929932310),(1645,84628386370166254490329113),(1647,64987621946024666032447634),(1648,990910679707459780),(1652,972894631594852373),(1653,12987016787982039982112),(1654,104465886896278),(1655,11806479192865823367209),(1658,9482702919763586662558),(1660,9445872506202085826686),(1667,9335106465118356217914),(1670,968391031162069145),(1672,12987079838376621506589),(1673,1720444883154198590),(1675,819684822552518693),(1677,11584834533905108541466),(1678,8744815141316914987162),(1679,96718677764131257546350633),(1681,101167352012950),(1690,116006530498644),(1692,959372835784401053),(1694,1139515171880214682),(1696,14093884482798926389303),(1698,828761849185075237),(1701,56825417187140972093513861),(1702,309519165960682791220285775897),(1703,116561924366485),(1710,76473192162267170082291764),(1713,100617327509624),(1714,14027366544),(1717,7969822186296669536388),(1722,99516876472440),(1725,8080529691580627828893),(1728,9335038892430503157900),(1729,76471310400681127361019948),(1731,990909028023566469),(1736,846779546632364180),(1737,1396185707433091110),(1739,1153060609606656188),(1740,1062971022390223012),(1741,98960409002033),(1742,14228570166),(1743,77380661249645155413491740),(1744,11806208975238309716009),(1747,96718234970215894344900633),(1748,26296534919090384597655577),(1750,9408965512754616852543),(1758,11806353092076055748637),(1761,824258248618221716),(1763,15839297573),(1766,49870588406075404371361800),(1768,1139540462862303419),(1769,3375225),(1773,4464621008333759127584),(1774,77380587633866128213115000),(1777,837768491099987997),(1781,36574175336290705454956569),(1787,9334908288042517373082),(1788,1053963823134769180),(1789,102816619552918),(1792,139103993102500),(1795,7822284280641524047925),(1801,111225344864155832655814697),(1805,141304157175905),(1810,619035309570008661301602230392),(1813,1139539363417227292),(1816,9297987773347518365817),(1818,972894631594459269),(1821,4464621008333893500969),(1823,138552693170260),(1824,812114660628139026813890576400),(1826,837769594772398143),(1828,6936791021113813647480),(1833,9224480043873708187826),(1838,9334876744149534933020),(1842,2064437),(1846,819754649057902646),(1848,815240603264786552),(1851,76472122102460217629507717),(1855,16912908409),(1861,16912908412),(1867,1139545959749345461),(1873,16912425000),(1877,1153060609606516901),(1878,4464548950738714566685),(1879,117659824758870),(1880,12080586792),(1882,56826413320329801267052684),(1884,1474645),(1886,11806208970289970487328),(1891,12080586824),(1894,828761847171096620),(1897,99517816152184),(1906,138550680387638),(1907,138552827871318),(1908,16912908340),(1909,2064564),(1916,16913170552),(1917,11806208975237772812317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373542 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a21bc1371ad5 0xf4c75144398d1e 0x3a8a21ac43511ae 0x23b421a88d907be) (w 0x10f604b8eaa886b 0x14fa08bc117008d 0x70c04844638cc2 0x70e32186308123)) (q (w 0x68a24ec403138d 0x2ada25ac04b1cfe 0x120c55b453d90ee 0xc940838ee90a7a) (w 0xbc470d86e48a7b 0x19e4201853d0122 0x8b411782230cfa 0xc9411784b50462))) (q (q (w 0x88e19284f28123 0x24411185b11b0d 0x17d424e4091820e 0x22117c09508c6) (w 0xe5416a84cf0c8a 0x2440e881c70ade 0x8c61ea8081020e 0xb8436085430b69)) (q (w 0x118c24e822f0c62 0x15bc33e86790cc2 0x8be2528095072a 0x352a118c2710461) (w 0x100c1c682718726 0xc1437b897485c3 0x7441c881c885e3 0x5bc2a0814a8723)))) (q (q (q (w 0x155c38d414b82ee 0x19fc3e043938b4a 0x8c40fc8e64872b 0x8c419281f91dd2) (w 0x118e27889ae87ab 0xf561928eb907a9 0x9c61e582710715 0x28a24ec39309e5)) (q (w 0x3ad42d580b1045e 0x18401481d1038e 0xf6473b8009005a 0xa604881b3020e) (w 0xcac014837f0295 0x2440838333064a 0x3baa014c3d50882 0xa601480b1864a))) (q (q (w 0x19f433c82e11749 0xf6473b80090052 0x24405881b3020e 0x39dc004844103b6) (w 0x2c40d9810707b2 0xcc1c840b18122 0x2c424e414b90ee 0x2c6192867f0662)) (q (w 0x118a0d9c4610181 0x18520edc6710bbe 0xcc0df83970c52 0x206404180090062) (w 0x284c1e582710296 0x24401480b10446 0x4cc7724033820e 0xe52117c5431dce))))) (q (q (q (q (w 0xcc0e3822f0a3e 0xcac192814b0096 0xcc41c98a130796 0x24405882230cfe) (w 0x118444b4033820e 0x10ec0df80610182 0x198427d873b072e 0x19e437386ed0dbe)) (q (w 0x9c4199832b0cfa 0x284c1e580830012 0x2c433f83310726 0x52c01488190462) (w 0xa608380910446 0xc9401480330ea1 0xa475c81f88053 0xa619282310162))) (q (q (w 0xc941998331036e 0xccc1988029100a 0xce0b089d28053 0x1862d185571339) (w 0xe1c68d829902f5 0x57c21f81488107 0x10245a7409183d2 0xa7c0bf83c88163)) (q (w 0x2bd2083c3870712 0x21e440d41498b42 0x57e2b286808297 0x49e2e781270af5) (w 0x5dc290802d16b1 0xb6087837b09be 0xb411b83950a41 0x19243218060805b)))) (q (q (q (w 0x1674023416183d6 0x5ee1e0804682ef 0x1420bfc32b1619 0x11a0dfc5030d42) (w 0x4e46b541c78b3e 0x155c1be850c8273 0x309c4f541e98222 0x88e1d9895e83f3)) (q (w 0x2032117c2ed0c61 0x34e402342318c8a 0xf1c5448d74846f 0x2cc0b7427195ee) (w 0xa7e54b87ce8533 0x11a170c26f1b85 0x1a244e941d183a2 0x360c4f783918222))) (q (q (w 0xb8619182e1066e 0x99c4f7839106a5 0x155a133c327090a 0x1ea43fb850d097a) (w 0x274c4d688ed06e6 0x11c4af83f30d12 0xb844a287c5109a 0x9bc1338e7113d2)) (q (w 0xf6c654439192ee 0x99c73883910727 0x99e1338e711d9a 0x77c3c587fd193d) (w 0xe4413389ee8723 0xb541548e7084cf 0xe4613783cf0dae 0x140868c43008d)))))) (q (q (q (q (q (w 0xc7c031816d017a 0x2fcc17384c907e6 0xb5c188885312be 0x1fb44d6839105aa) (w 0x17142348491035a 0x1a244f781df1672 0x23b4170894504de 0xdf40d1804b12ee)) (q (w 0x16da086c50f04ce 0x2f425284af1886 0x2fcc173831f0576 0xbbc37640bd85ae) (w 0x12bc2b482bb0cc6 0x2f404080850b6e 0x1a3c36780d90dde 0x2061aa83290faa))) (q (q (w 0x140c2ab85970a51 0x3660ef8490810b 0x5b61fe84831009 0x444281852d0ab2) (w 0x27a215dc10d13a6 0x36f43d487f7097a 0xf941e7804712be 0x26b406c89ef0576)) (q (w 0x1a9c4bb82e1128a 0x99c1be81a30096 0x4344e98111010a 0xaee19d87d881b3) (w 0xfcc4f48633047d 0x1004402895f101a 0xf042be894507fa 0x167402382bb0ab2)))) (q (q (q (w 0x12bc06c8aab13de 0x12c35385030222 0x23b41be89770346 0x4344e982e104ce) (w 0x5b4272861481b3 0x4344e9855904de 0xaac101416d81b2 0x20344258a29131a)) (q (w 0x274c0d1804b09ca 0xdf419d80d9021a 0xfb206cc16d04ce 0x104023410d8dde) (w 0x12a020c0ed01ea 0xc444e840f58baa 0x11a11fc44902db 0xcc1d483a70422))) (q (q (w 0x27544ab86d30882 0x844522823e8423 0xe14472895707f2 0x16ac3ed42118002) (w 0x20f437d8c9b0312 0x3c00283d30d46 0x10a4391893c801f 0x13c06080a303a6)) (q (w 0xa54146806d00e2 0x1e943bd876b0582 0xa5c1588efb0f46 0x261c69e839f07e2) (w 0xef419283d30d46 0x1e940278a7e80e3 0x24f41c08aeb02e2 0x332060c3110882))))) (q (q (q (q (w 0x3041bc81d398ca 0x364412c807101aa 0x27541e9800106aa 0xc441088957064a) (w 0x74a038c3bd0186 0x17ec046807101fa 0x14242d385f90bfa 0xc6c0c9844d0d9e)) (q (w 0xe0c1e986a3077a 0x303c0078047000a 0x21c00084410da6 0x3e4ea821112ae) (w 0x1cbc20087070a11 0x8444ab83d3001e 0x11043698c0f13aa 0xab4213400f810e))) (q (q (w 0x1cbc41e85090b32 0x87a038c32507a6 0x109c159882904e6 0xf4c28485990b56) (w 0x21a40d240c1864a 0x11c1de83d3064a 0x1b4c607800f00e2 0x8444ab80870002)) (q (w 0xd7a06ac44113aa 0x1b43dd8c970256 0xb0c162807700ea 0x28b43bd875518f2) (w 0x1e843d187a7142e 0xef418883ff15d6 0x3541bc811c80db 0x11c14b806d127a)))) (q (q (q (w 0x2fe432484790ac2 0x741e986a316ca 0x303c00780710182 0x8444ab80870da6) (w 0x275422080010706 0x2042036c86f130e 0x8f41a78a9704e6 0x1b40f0807880eb)) (q (w 0xc94007807501aa 0x2754108895707a6 0x1d61f88e3a80db 0x11c1de806d060e) (w 0x3c0388383064a 0x21c00086d3181e 0x8444ab83d30882 0x1d46bd406d93aa))) (q (q (w 0x192423c806d004e 0x3c060801d17f2 0xf4c1928383181e 0x255c3698441010e) (w 0x13cc4ea80010422 0x9e1568630801f 0x3e5a0800f11c9 0x7a036c2a50a21)) (q (w 0x86c37c8721053a 0x114410385c305fe 0x274c04b8e3e803f 0x1f8412f892280e3) (w 0xe8c59e804707d2 0x192430a84c90d9e 0x110414682591c36 0x197203ac07113a6))))))) (q (q (q (q (q (q (w 0xb8c31187af0f5a 0x13c420c8b8303ca 0x9dc30f8383090e 0x1d5c007804b0d1e) (w 0x1a6c41087551046 0x347c6cf40c193a6 0x292412f838307e2 0x1d4146854d0dca)) (q (w 0x12c347816d0182 0x1dc45058071001e 0x12cc4e9869b104a 0x194c20c838280eb) (w 0xfc45d240d593a6 0x17a470385bb0892 0x1f8423c857d09a2 0x110452480470d1a))) (q (q (w 0x1c4007804b0d1e 0xb54200808081fb 0x77c0d68063006e 0x3f4491826f10a6) (w 0x1fdc038800f0096 0x18cc27880751046 0xc4441087551706 0x3541c180331c36)) (q (w 0x269434d88251416 0x17a201bc44113a6 0xafc2be84491b5a 0x304491828d0376) (w 0x1d3431e80470d0e 0x18cc0198e1b006e 0xe0c27883111706 0x3c025868f0882)))) (q (q (q (w 0x20943b88a0b00e2 0x20843aa88230fee 0x269406a89d30d36 0x1bbc71f403391ca) (w 0x12c01986870a9a 0x11a007c9d3001e 0x1a14007403387a2 0x28c2018aac806f)) (q (w 0x1b543b9853280e3 0x1be431a801e80eb 0xfd43a683150382 0xd7200fc30b0892) (w 0x1b64038408187e6 0x1c61f5802900da 0x30637a86a115dd 0x35607b80e90e59))) (q (q (w 0xb4207ec3bb0595 0x11046fb811d8806 0x11c01480fd076e 0x1e342e9412b8772) (w 0x28c036816d8096 0x1104095818d030e 0x3f435183b70746 0x1b61dc80470052)) (q (w 0xa4036811d0fc9 0xee402383b70882 0x1bbc025402981fa 0x191c519803680db) (w 0x164c3f0411d8d3e 0x257c08e8d070776 0x11c01483a3076e 0xb4407e83a50772))))) (q (q (q (q (w 0xee402383b70882 0x66c3f0402981fa 0x341c36c81cd01f6 0x24c1d1895f023a) (w 0x1f8207dc22d00fa 0x3f401480fb0d46 0xedc1d283b9008e 0x16cc01b814e823b)) (q (w 0x8b403e8d81023a 0x11c07e802901f6 0x4761db83a50772 0x4746fc810b00e1) (w 0xa407d86a30776 0xedc1d283b9008e 0x1a8c220816d01fa 0x3f41d280fb1b02))) (q (q (w 0xa411683b700fa 0x1d2038c3b9008e 0x3ec6c08071094a 0xedc014807d045a) (w 0x3f41dc8047074a 0x6401b88a68053 0x164c2e28a33001e 0x11c01483a50776)) (q (w 0x3f41db83a30772 0x11c1db82d08053 0xa422080fd0772 0x1fd43c6834a8053) (w 0x1c62d6880e806f 0x1d622084d1181d 0x27a447685f71359 0x1d428e407d914e)))) (q (q (q (w 0x1c442086470822 0xa403e407587ae 0xe1c14b898c80fb 0xa461f87a10f26) (w 0x3ee000804b0c8e 0x190455f8cc115c9 0x21f44cb89e90df2 0x87435885830b1a)) (q (w 0xfdc03e80010096 0x188401480fb07ea 0x4025821d11da 0x257c02388a70c8e) (w 0x1d603a80370d0e 0xc4456882590889 0x11c34388ed13d2 0x1d4420864f0e72))) (q (q (w 0x336c19f4037806e 0x27a465087a51412 0x1fd467c821d008e 0x402588ed0b8a) (w 0x1a1c39c80370052 0x19343228840806f 0x1f62cb8c5080eb 0x3c0a6869d006d)) (q (w 0x174402540fb8032 0x42e28b861481fb 0x3c0a680751019 0x25b44f4411d8032) (w 0x3af43d2876b04be 0x12c73280fb11da 0x4ae10c86870002 0x1d5c20788570a59)))))) (q (q (q (q (q (w 0x11c3b781b50372 0x26b402e829117e2 0x1142d1825f13d2 0x209c28186ef0d3a) (w 0x153c32188410ba2 0x1a74182812b043a 0x12c4768e6501f6 0x6400786870002)) (q (w 0x3fc21b40fb829a 0x5b62ab86508257 0x1aca0c3c42f1269 0x5ee2be85a502f6) (w 0x2620c9c00f12dd 0x25c07840998172 0x3062cc80c08173 0x15fa078c69f0385))) (q (q (w 0x3ec39b419b8406 0x2d605a8192834b 0x286a013c6ab004d 0xa45b641b58d5a) (w 0x6e604b88488053 0x1192044c50f0111 0xf0c02641bb8cfe 0x34e1ef80d2809b)) (q (w 0x5820e0c2690465 0x10346674161812e 0x2b6056892a8387 0x4aa0e9c50f04a5) (w 0x434305412b800a 0x7961b18366821b 0xb6a108c3b10ab5 0xec4041421d8762)))) (q (q (q (w 0x46e08d82208107 0x12a10fc6a90095 0x1a4402542218d26 0x8ce352804a845b) (w 0x12a11ec6a70095 0x10ac025423f8de2 0x99e370804a84a7 0x12a146c4210095)) (q (w 0x198c02542a58836 0xac62ec804a8557 0x12a159c4330095 0x108c02542bb8862) (w 0xb0e212804a857f 0x12a168c42d0095 0x1bcc02542d78cbe 0xb862eb804a85b7))) (q (q (w 0x12a171c6e50095 0x1b8c02542e78dce 0x12e376804a85ff 0x1772183c6d30bc1) (w 0x1b4c357431b8da6 0xd2e36985e2863f 0x11a0c4c189008d 0x16cc023418d831a)) (q (w 0xd8e2d7804686bb 0x11a084c109008d 0xf8c023436787ba 0xe461f48046870f) (w 0x11a1cac3d9008d 0x45402343978b62 0x1ee03d8046822b 0x11a1d2c5ab008d))))) (q (q (q (q (w 0xf9402343a987d6 0x72e0e580468767 0x11a0e4c1c9008d 0x6740ca4047839a) (w 0x6660ce8198832b 0x2320cbc19d032d 0x6742dc408d833a 0xede0ce83ee839b)) (q (w 0x1232096c19d0259 0xb5c17f861f01ea 0x1a040ff839a833b 0x152c0fb831a83ff) (w 0x194c2dd82fe83ef 0xee610687f28637 0x6962be8397034a 0xeee10f82530095))) (q (q (w 0x2dca0f9c1f30735 0xbf429743c181c2 0x94c17143c3871e 0xf2e0cb83a08793) (w 0x2a321e7c5971529 0xea41a443d1871e 0xf5610089328753 0x14042a880f51731)) (q (w 0xf7634b817e87b3 0xe8c6068b6506c1 0x28b45058aeb089e 0xffc185881b104a) (w 0x244c20988210eaa 0x3c281859b07ba 0x1a8c48c8851059a 0x3e48e89290ac2)))) (q (q (q (w 0x196a166c3870da1 0x854644829d0e06 0x1e4c51682df0ae2 0xa1c15a43618812) (w 0xf8e07f8af287bb 0xb9a111c22313dd 0x2f4a1f2c221051a 0xafc05143e99082)) (q (w 0x44428642bf8586 0x11cc32542c38aae 0x44400480130022 0x5121f5c5970aae) (w 0xb8a0a2c5510d2a 0x8841e443ed8872 0x3d411682fe8793 0x8f41198c0a845b))) (q (q (w 0xfd610582fc87df 0x353a041c4090105 0x90402c43f78a4a 0x384005815d02ae) (w 0x384655811680b3 0xe4408b835082af 0x4440ab818482bb 0x61604b841082af)) (q (w 0x100e1d18dd10eed 0xe861d08093032d 0xb8c23382ab0639 0x14841918e8a863b) (w 0xba61748198881b 0xd9c7188137150a 0x24b41918111185a 0x24c34b837b0596)))))))) (q (q (q (q (q (q (q (w 0x2582165c9ef081a 0xf1c27a81290136 0x6ec24c8a9913be 0x12cc0c3847d0a02) (w 0x1bfc3d782470c2a 0x6ac3ab875f01c6 0x220441288230ee2 0x174220850f1336)) (q (w 0x46400b8007000a 0xc24148892d04e6 0x1e4409180a0800f 0x1c34d409b8e32) (w 0xca402480ce800f 0x45c0f081cb1026 0x1261b381ef05fa 0x308a050c23308fd))) (q (q (w 0x187a071c4950eae 0x10e416b8233045e 0x8be02e82348247 0x3ba211ac1151b0d) (w 0xcc43fc440d81f6 0x1cbc206440f8666 0x106c2cd811c8837 0x64c20680fb081e)) (q (w 0x28f220dc4410032 0x104c4128a0b077a 0xe5c6c3442181f6 0xc2c21081150847) (w 0x64c207841b1086 0x3ec49584410032 0x8d40d44115881a 0x10842d1832f065a)))) (q (q (q (w 0x27dc1858da71226 0x24ac22080190326 0x103420988251416 0x4543bb80fb122a) (w 0x6a607d892b1086 0x64c11ac3970751 0x11040d4840d0032 0x378c65088d28353)) (q (w 0x104c4128a0b0352 0x3ec4958843022a 0xc2c0ec8da6822b 0x7662a889dc8353) (w 0x640c9800b1b0d 0xc9c19488110882 0x3802185c115029a 0x166c004848304e6))) (q (q (w 0x110400c81930b5a 0x53419383291022 0x30aa1d4c1150616 0x103619283b704e6) (w 0x24ec107c20f13d1 0x640c9800b081a 0x53419383291022 0x454220830b0afa)) (q (w 0x83c4f7440d8752 0x1b7c17782e2841f 0xc9433e8679056a 0xb5c31842ef864e) (w 0x165c004867d05de 0x16840a683291022 0x103422080190326 0x454193830b0002))))) (q (q (q (q (w 0x19fc2fc8e3485df 0xbfc2f9852a8837 0x106c17786270906 0x10342cb85a10012) (w 0x2c33f867d0cf2 0x204422080190326 0xc2c0a683270652 0x472177c1150002)) (q (w 0x110400c81930b2e 0x53419383291022 0x103608a82ef0616 0x287c35986331019) (w 0x640c98c3b0f46 0xfcc1d5840d0882 0xea4177894513de 0xca4408832512be))) (q (q (w 0x454191814d064e 0xfd2177c30b0afa 0x110400c81930432 0xeae31289608753) (w 0x25844a380a91049 0x5dc2cb86830d36 0xc94241811d10a6 0x2044177830b0646)) (q (w 0x4540a683270652 0x2a622080190326 0x11040c782431549 0xc940c78b4d064a) (w 0x2a418583a905de 0x309a08ec1150882 0x168c2cd8397176e 0x120c1398615023a)))) (q (q (q (w 0x204422080190326 0x53408a83270652 0x2a605482ef0616 0x1ecc2458b5f135d) (w 0x4a44cd835b03ca 0x4761948be0822b 0x57e28c848302bd 0x63e146822105c5)) (q (w 0x5aa0f2c5031609 0x9e4132416b89e2 0xf92121c2f50626 0xe94166426581fa) (w 0xbbe2c28294859b 0x52a0b2c1650ccd 0x65217ac5010aa6 0x17fa185c6070452))) (q (q (w 0x87c1e4435b99aa 0x10e4119819c8753 0xf261c886cc833b 0xb8c10f8dc30755) (w 0x16841f543f587e2 0x87c1eb804487d7 0x8f41198840881b 0x155c13d830a8837)) (q (w 0xb5c17f430b8b46 0x109601989608843 0x18407e830b104d 0x7ac3278647081a) (w 0x229a030c74700da 0x8cc0a740d981b2 0xf6404886068617 0x3945b9409181ea)))))) (q (q (q (q (q (w 0xb5c11640e58252 0x16842cb814f0466 0x277207ac5510122 0x8b608f812907b2) (w 0x155c11983eb1321 0xafc18e43eb8222 0x14140cb42bf8872 0x1a041cd82e101fa)) (q (w 0xf1c10f832505ce 0x16840a7431d85b6 0x8f41198c508737 0x8cc16b82e2881b) (w 0x168404844278872 0x6542bd40918aa2 0x165c28183cf0a16 0xa444d64429847a))) (q (q (w 0xa4647689e91256 0xe940e882f3008d 0xbce15583ec808f 0xe9623a857d10ed) (w 0xfb629685e70391 0x2cca215c5010449 0xb5c013442d826e 0x88611080aa804f)) (q (w 0x99c16882890c3d 0xc6c33442678872 0x9a144c4f119d6 0x10e434040278c8e) (w 0x21dc4bf852c85a3 0x3ec489431b95e6 0xe5c366442f911e 0x1ac449d86cc8863)))) (q (q (q (w 0x10de11f89ee8867 0x14b2218c7470861 0x5ac4d6443b86c6 0x8f4185416b914e) (w 0xd8c240826c8617 0xc844ee4445822e 0x88c1b0444f8aa6 0xd8643e899712be)) (q (w 0x222421a8a5b11a9 0x134c023445191ca 0x2b1453a828a808f 0x2a3c261804688c3) (w 0x7bc16684330112 0x11e37a850f070e 0x2263bf8a2d14dd 0x25c2166c3cd0a69))) (q (q (w 0x118e50b80b10996 0x285c20484cb0201 0x7dc2a2410192c2 0x2e00587fe83ef) (w 0xfe648a83f9122d 0x118e49984631295 0x976663825d19c1 0x1ca232c101128d)) (q (w 0xc4c24740738b46 0xf8437a807288cf 0x67c0ad407393de 0x1e3c3ae87450712) (w 0x4a431c8b4f0f12 0x144a0adc40900ba 0xc8c20e81430502 0x1bf44cc41438d32))))) (q (q (q (q (w 0xa060bb814e833f 0x24b20bbc17708f5 0x348c66f42bd857a 0xdec2a9813f0256) (w 0x1544386879e8257 0xa96152831c827f 0x1ed410b87e70759 0x1e7a18ec48b0f6e)) (q (w 0x5da1d6c325043e 0x253c1188d87088a 0x1d2c20083fd03c2 0x7f43404177822e) (w 0x1076192821f06aa 0x4fc23a8c7d12a1 0xfdc073413f828e 0x524238813f0b2e))) (q (q (w 0x14c42a881450f6e 0x9461b40e7829a 0x95c25b849504ee 0x1edc154805d0482) (w 0x317c4ac89a70fd6 0xc26680e714ae 0x295c62f826f0232 0x1114140402581c2)) (q (w 0x1d2c40282311b0e 0x39e08b81e107fa 0xc941aa825902d5 0x4fe0738309022e) (w 0x12fc2c0858b0981 0x17427882610c02 0x2fbc32a89ad02d6 0x4fc111895f0812)))) (q (q (q (w 0x143c4f4863b0612 0x4fe4a280e7029a 0x257c19281891c91 0x27740bc81290d72) (w 0xbf40f7843f0396 0x39c08b8945027e 0xe941aa413f86ce 0x13c412c8601097e)) (q (w 0x26b4184863b02d6 0x33c050868082f3 0x3f450c85e70652 0x72c04c860905c2) (w 0xbf40f782db03a2 0x88c4d6805d02f2 0x4fc21c841d13d2 0x5341b3811701ce))) (q (q (w 0xed425c882c819f 0x20144af84f10906 0x7841fe840113d2 0xf140bc89e881cf) (w 0x5344d6805d01ce 0x26b43f989e8827f 0x8342c7813f01c2 0x361c2cb84e4827f)) (q (w 0xff43a58805101a 0x10fc4ee417983c2 0x1d1441b857d01ca 0x3963b4876f143e) (w 0x120c0ad81d916b9 0xd541928c9f12be 0xc240728bf104b2 0x25140bc83c513d2))))))) (q (q (q (q (q (q (w 0x1822072c9ad00ba 0x115c2ba82cf0132 0x1fc393839f062e 0xa0c2cb86ad0322) (w 0xaa40e086c30e92 0x1e5c08f86748133 0x15442dd81070a92 0x37413f8a6f18f2)) (q (w 0x28c4419883f13ba 0xed420482fb02b6 0xc4f4809912be 0x9040828119135a) (w 0x3141938a9704d6 0x182c0d980a28133 0xabc274807f0ae6 0x148c30d8257097e))) (q (q (w 0x23412382c908ea 0x12bc2cb85030d5a 0x9ac08c89ad0946 0x19da03fc0c5064e) (w 0x1a540a281491662 0x2e5a046c5510a02 0x9fc233866b0caa 0x1f5c0658a1f0eaa)) (q (w 0x2dcc39e873f0e86 0x18ec1e2805d0252 0x1fc04641078612 0x3141938105029a) (w 0x71424486b880ff 0x119c13f8a650526 0x205c41987670caa 0x102417d887917de)))) (q (q (q (w 0x27742a8807f12be 0x18ec18481071a6a 0x19404c83c513d2 0x9041358a97064e) (w 0x39407080c50232 0x143c09f89ad00ba 0x2514067887d029a 0x27a431d8d4c80ff)) (q (w 0x102c415408d935a 0x10fc2be89e9106e 0x117c0174099928a 0x13a42be85bb0c06) (w 0x20fc538883714de 0x27a417d88171066 0x264062834d0686 0x56c69a89dd0aa2))) (q (q (w 0xf1c4af808d135a 0x143c03f83a307b6 0x39a017c0cf128a 0x8344d687f301c2) (w 0x35344d6407f8b1e 0x1fc1e2863b011b 0xb4438b830a80ff 0x31408c8003064e)) (q (w 0xa6a04cc26f02f2 0x1854072c5f30842 0x327c2418d8716ba 0x26421c8c6d06aa) (w 0x41e2d0852c81cf 0x141434086110616 0x39c09fcd751da6 0xaac15c40e78872))))) (q (q (q (q (w 0x6740a2c22504ae 0x1e1c135832704ee 0x39c0a4c0e1018a 0x26b407a805d0132) (w 0x1fc11682db054a 0x27a421c8945029a 0x18ec1d1808c80ff 0x11fc0c386148133)) (q (w 0x39e340823d0616 0x28c3ee80a50135 0x5c2dd82e10a6e 0x19ec10182e705e6) (w 0xd4c229842701ce 0x8b41e3895f0872 0x26e4d6805d05b6 0x361c28680e51421))) (q (q (w 0x10e433e8c9f0676 0x11fc49a8614814b 0x39e168823d0616 0xbcc15c861904ad) (w 0x109c073867b05c6 0x2941a9809b08a6 0xb6c1e383db0872 0x277421c8945027e)) (q (w 0x5240a682db01ea 0xb6c4d680f500ba 0xf6c1e38099045a 0xbc21c89e900fe) (w 0x1a0c4958945019e 0x30aa017c14d0e22 0x1fe13781170766 0xc2c1644099829a)))) (q (q (q (w 0x31408c80030e2e 0x68c21c826f1006 0x106c23f843a8137 0x1414340823d0466) (w 0x29608b83531aea 0x27a2067c58f041d 0x55450487a5013e 0x174105835301c2)) (q (w 0x53421c80a5135a 0x68c4bb80a911da 0x8b44d6805d1b9a 0xc14052820b019e) (w 0x8404d88ed0702 0x25dc4a284390152 0xbc34181a31256 0x90c034402f829a))) (q (q (w 0x31e40908279002e 0x101c08088131a26 0x1f542048add1b26 0x53408b81770802) (w 0x17449683fd1102 0x32c5168793142e 0x1a6c41287711036 0x3841364069935e)) (q (w 0x172459184750afa 0xf04012409b845e 0x26c23283850802 0x1c643b8875700d2) (w 0x206c41288230196 0xff44a3814d0d36 0x24b44d7805d13d6 0x8c44908d86804b)))))) (q (q (q (q (q (w 0x45c3ea874b1026 0x26a034c3fd0a1e 0x193403e409b9852 0x204c118880d1b0e) (w 0x1f61fe87d50e96 0x47434087170819 0x1f408c80031026 0x9421c80690136)) (q (w 0x27ac1fe88ef135e 0xe496826f07b6 0x364c20281150545 0x4744b0801715ba) (w 0x8c4f54025864a 0x2bfc012835506a2 0x208c50b87710eae 0x17434d881b104a))) (q (q (w 0x472011c117135e 0x37ac4f540259b0e 0x941aa809b84b2 0x251c01182fd135e) (w 0x8e4778367022e 0x1c2432981cf0525 0xc244d781db00ba 0x1dc43ab8755019f)) (q (w 0x1a6c41288231042 0x9427c804881cf 0x10e44f580e705fa 0xd9c08b88ef0046) (w 0x1d5406789ea8047 0x208c41087710eae 0x277c34a869b104a 0x9647789470266)))) (q (q (q (w 0x119419283c706a9 0x1260a6869b1036 0x37ac34d82610731 0x251c02480e113d6) (w 0x944d788ef0046 0x9647789af0136 0x1382024c43901cd 0x8f407e85970a06)) (q (w 0xbcc17083468137 0x1c33d860900ca 0x168430a852d098a 0x109c628847f163a) (w 0xd4c22d845308ba 0xb6c0a688ef06aa 0x1e21c809b135e 0xfc44ef85bb195d))) (q (q (w 0x109c3cf827705fe 0x10e4119819d05ae 0x1e1c13b814480cb 0x314404889df0252) (w 0x464082881300ca 0x27ac04d800701c2 0x23bc4d7805d05b6 0x251c21c82a5029a)) (q (w 0x21dc072852a800f 0x47424181190c2a 0x10e4003867d0cfe 0x41c628400785b6) (w 0x80c04d8065020a 0x9ac308811d1026 0x12416d800704e6 0x23bc012843913d6))))) (q (q (q (q (w 0x24b44a380030046 0xc0c02c88028007 0x1a6c4128a0b0e32 0x2644f5820b135e) (w 0x27bc4a3814d04de 0x3512003c9790152 0x26bc1508715022e 0xe04477830513d6)) (q (w 0xc4bc80a9000e 0x534017892d13de 0x1e30e819c8007 0x1faa011c68301b1) (w 0x7841ab855304e6 0x4442878a8b0a76 0x2a2c316402586fa 0x18fc23b8730805f))) (q (q (w 0x5f43e184eb06c2 0x29bc68981d7053a 0x15c41c48c8905be 0x1e4c51687550422) (w 0x88c43e882b1062 0x1262c7895f0812 0x27a202cc5530271 0xbc1b38049142a)) (q (w 0x251413889ad11da 0x1f441be81110d06 0x12630280030046 0x9cc135820316c5) (w 0xdf402482c30aae 0x181400187d10222 0xd9c2c786008093 0xbc4f4822309e2)))) (q (q (q (w 0x1a0c13889ad11da 0xbe088837d0726 0x14ec10183410d01 0x155c032c27304d6) (w 0xdf401782c307d6 0x143c02484390fa2 0x68a017c6050006 0x24601780498d06)) (q (w 0x181c6b28093060d 0xefc1e186590c16 0x444042855705fa 0x1814001802281cb) (w 0x39e019841c8047 0x282c3be801f12be 0x205c2c7858b0b02 0x7e27881d70c02))) (q (q (w 0x123407ac60d0245 0xbf41e1865908fe 0x40608880850aae 0x89417082ed0795) (w 0x19ac1f886530096 0x20c4505875519de 0xeb431d83051066 0x10e419286810a0a)) (q (w 0x3d607a847e820f 0x1234083817b02da 0x2141f5863b075a 0x5ea083c1010222) (w 0xdcc4fc87a3143e 0x257c1db83f303c2 0x7c2ab8101020e 0x23b44f480210c76))))))))) (q (q (q (q (q (q (q (q (w 0x21f44bb8945135a 0x24421c80230d06 0x181401787d10222 0x2d8c25440238006) (w 0x4cc4ef85010aa6 0x54c4b0402f8222 0x13c08f83c7052a 0xbac0b9853b04b2)) (q (w 0x143c017855703d2 0xbe1be88ef0222 0x15432e80c3100d 0x9ac14a82dd1026) (w 0x284408e835304b2 0x335c33986330c6a 0x20843b887550ebe 0x2204278869b104a))) (q (q (w 0x1940f440918612 0x10e404883eb0aae 0xdf44f58309005e 0x4444a3850f057a) (w 0xbe49689af11de 0x86c689875900d1 0xe8c1098207011e 0x195c32a8a2d0eaa)) (q (w 0x206c4108e3b1456 0xc44440869b0832 0x1a61d18e3a80cb 0x3943b083ff00fa) (w 0x44426e83ff00ca 0x27ac45488ef135e 0x38ea032c9ef12f2 0x20341fa811d1072)))) (q (q (q (w 0x2582047c11104de 0x23c756805f01ce 0x282c3aa8b830c66 0x106441288210ca6) (w 0x27bc0888e1b0d36 0x17e4bc89eb0622 0x100403e83ab00d1 0x1a64f588ef0222)) (q (w 0x1f630a812308fd 0x12c30685f502d9 0x18cc335865305c6 0x20841f8875500fa) (w 0x1414221869b1c76 0xc941d68681091a 0x10e447789eb0622 0x1a41de8111010a))) (q (q (w 0x38ea047c10107d6 0x1a41de808f0756 0x19421c805f0202 0x26bc017897913d6) (w 0x24b44f788a911de 0xe0018023128e 0x992011c50302fd 0x31c2017c2db047a)) (q (w 0x313402fc435149a 0xba2032c377086a 0x2ebc0a08a85083e 0xb1c1e382731aea) (w 0xddc19180c5185a 0x25415c4069846e 0x95c29c81430f3a 0x1404034826b050a))))) (q (q (q (q (w 0xc8c1bb86b50d2e 0x1dc4511822480d3 0x20dc00888330c56 0x14b42be85970b42) (w 0x2344d6805d0c22 0x9cc6ba820300a2 0x299c06282c704b2 0x27a431d830900d2)) (q (w 0x19434b8683114e 0xddc35a8237078a 0x4dc54240698646 0x126c2bc84ab011b) (w 0x66404684ac811f 0x80c028808f063e 0xb1c1e3809304d6 0x44424d88630a42))) (q (q (w 0x3ba411b832300d2 0xe6c29640698006 0xbc101842708fe 0xb1c6a6827305b6) (w 0x27a44d680c50c76 0x8dc1e28683114e 0xa1419183770d6a 0xbe34b828d0a26)) (q (w 0x112c36e81cd07d5 0x126c09b84d70956 0xdbc142802f0222 0x1a5c034828d0a26) (w 0x3ba411b832306ee 0xf1c165402f8006 0x37c34d406990c6 0x1a4454408d80ba)))) (q (q (q (w 0x27ac18489af011a 0xc8c1bb86b50d2e 0x3ba401789ef00ca 0x414005402f8006) (w 0x1440fe8c2a8017 0x45c17e8c910066 0xfa4326861480cb 0x564340406988fe)) (q (w 0x284296408d8466 0x24c1f6408f80a2 0xec03380bb0123 0xb8402540958906) (w 0x187c14383650146 0x2c7403d824705ae 0x10fc2468353012a 0x45c17e808f0cf6))) (q (q (w 0x120c19186970136 0x23c28282030886 0x26c08b82fd00ca 0x19a025c3230d2e) (w 0x37ec01d82b70742 0xee1f4809d09a6 0x34741dd82e1032d 0x80c241803b05ae)) (q (w 0x94c028850502b2 0xd541db821f075a 0x12c19186970136 0x19608c800a8077) (w 0x1a2033c58f0bed 0x26c03ac075011a 0x1a5c137809900ce 0x82c6e640678646)))))) (q (q (q (q (q (w 0x19c00f804b0076 0x26b4010831100ba 0x25dc47688a713d2 0x1a5c032868310fa) (w 0x140c028401f8092 0x1c14034403b847a 0xaac16b82b880cb 0x78421f8033044a)) (q (w 0xf62019c11705fa 0x194c0aa8225023e 0xb14359866b034e 0x1dec50f8a090eaa) (w 0x27c3d187a50f4e 0x1740d480330416 0x26b401083110c76 0x25dc47688a713d2))) (q (q (w 0x95c14b80650d06 0x1a5c00f826b050a 0x7e024803b0646 0xd8c62c813107dd) (w 0x8cc1f5857d076e 0x80c028808f043e 0x370c1d1826f04d6 0x126c1bc8b4708a2)) (q (w 0xec00f814d0222 0xc8c1ac850f0092 0xe8c0ab8c2a803f 0x82c4128ddb0e32) (w 0x27bc454807f0d36 0x9bc47789af12f2 0x1260888dc28043 0x1092010c26f0042)))) (q (q (q (w 0x45c50583551872 0x1a6c1508259104a 0x19618889af0e2a 0x9ac409842d1c75) (w 0xde45a38dc30746 0xf9c033c1110936 0x27ac477802100ca 0x25e44f783230d2e)) (q (w 0x9bc19180748043 0x95a024c26f0092 0x33c13b804b0066 0x1dc43ab87550526) (w 0x96441288231042 0x1c5402e869b0542 0xc444f789af1152 0xec02489eb11de))) (q (q (w 0x1a5c4bc80210646 0x25e44f588ef00ce 0xc8c017801f13de 0xe00186971dd2) (w 0xa00fc6ad0a4d 0x3ec4bb40219cca 0x36c0ca402f914e 0x1ac434580028067)) (q (w 0xec34189968077 0x247411789288077 0x1b1a024c8d3111a 0xff4367846f0a4a) (w 0x12e2e2809703be 0x834277869516f9 0x147c28c839701da 0x2e410040658afa))))) (q (q (q (q (w 0x19e2e280970d9e 0x13c406584e31c81 0x7544448899114a 0x19c2be839700ca) (w 0x12c02480370266 0x25c2e28475101a 0x1fdc3ab88251036 0x250a01bc69b1046)) (q (w 0x223c46a8937045e 0x171430a8475006e 0x282c7228b2a806f 0x1a6c40d882508c6) (w 0x104418c87c90746 0xdc2d180cd0226 0x1d0201bc5c5012e 0x15f41cb820d01da))) (q (q (w 0x26b44f480b900ba 0x68c453807311da 0x12c01b80659256 0x1714406803b0c2a) (w 0xb641898afa806f 0x1d5c61b8bf11252 0x2094411801b0ee2 0x2474099869b1036)) (q (w 0x1e04343891311a6 0x1a601b826f04b2 0x3ec2178d9b15d5 0x206c41284631416) (w 0xc643e483a30d36 0x1a42d180cd0822 0xdc13785c5012e 0xec01b826f00ca)))) (q (q (q (w 0x1961b8888e806f 0x234c23a830901d5 0x1a6024891d1252 0x345c46a8deb126d) (w 0x1a1c03440759286 0x1a6c410875500f7 0x1d4a03fc021006e 0x1efc2418d871c02)) (q (w 0x1e7c1b482c9002a 0x25c4ed86950a02 0x301c03787ba802b 0x344c63c812100ae) (w 0x25442048add05f2 0x299434a85011d2e 0x15e43288df134e 0xb7c10a801704f9))) (q (q (w 0xb2446b87df0812 0x1a5428083691d2e 0x342037c09711ce 0x13c4117830908ea) (w 0xec408c8422811b 0x3a5c16488d70fbe 0x1a54280879f06d2 0xfc04688e700de)) (q (w 0x1d5400a805709e2 0x1e4c51687710eae 0x20944118821142e 0x25c099869b1036) (w 0x1a6c40e808c802b 0x5446a89371286 0x56010803700fe 0x1a543aa803d00f5))))))) (q (q (q (q (q (q (w 0x4cc34d88a11042 0xdc00a888f07ce 0x31c49440158042 0x67a01fc9ab11d6) (w 0x27ec5ee88df0d76 0x17c401f85c909c6 0x6c3fb8b011a22 0x206c4128823142e)) (q (w 0x15dc34d820d0c42 0x21dc579857d072e 0x9d401c803509ee 0x3aba01ac0f9049e) (w 0x4cc04b80350f3e 0x37ac4a140358f02 0x223c01cc8d5126e 0x5412c8037006a))) (q (q (w 0xca43cf40358042 0x1d4a01fc7cd134e 0x31c425686dd1bd6 0x1a543cf8369068a) (w 0x9cc1358259012e 0x239c6f589da80af 0x25c099803f00ae 0xe4139826b04b2)) (q (w 0xf201cc259006e 0xe41f380650d2a 0x560108015006a 0xd62818551024d) (w 0x245448b83cd0b95 0xc640e94039812e 0x11fc3218bf90d92 0x1e7c0a380350152)))) (q (q (q (w 0xfe06685a3012e 0x2bac0078bc30805 0x234c48a80390612 0x3abc05886870b46) (w 0x206c4128a171416 0x244a02bc8430d36 0x33401f805700ea 0xe441aa4057806e)) (q (w 0x19605482a1022e 0xd4a037c09704a1 0xbc40548da9022e 0x23ac4ed897512ba) (w 0x1a6c231881a80eb 0xe0444e807500ca 0x1bc01b803f019a 0xfe010801500ae))) (q (q (w 0xfc4a180651265 0x15c03780cd006e 0xf5201fc021002a 0xbc41d1839118c6) (w 0x80c005805f0386 0xfc13582730702 0x168c066805700de 0x2e0108037002a)) (q (w 0x24ec1c38b6502d5 0x23b4148825f0612 0x27a445380970a1e 0x68c01b803b1256) (w 0x54200ac00b0042 0x3142418a3f15e6 0x14043cf82c9193e 0xe7201fc0970d2a))))) (q (q (q (q (w 0x38408b8b73041a 0x32744af832506aa 0x27a401f89dd0b82 0x23b44d6805d07be) (w 0x13b44ee403f8346 0x2fc43cf8b650ede 0xfc12c8ed302d6 0x23b41ef8309135a)) (q (w 0x251401b8097002a 0x840d189e9114e 0x1d7410e40158016 0x2eec3c4820900a6) (w 0x10240948b4f088e 0x10401a895f13ba 0x26b40a883cd1256 0xc642e5804700de))) (q (q (w 0x68c45380150b46 0x2c4a2887d0002 0x2e0108097006e 0x214a001c6870005) (w 0x562e2880d0096 0x2dcc101855d19d1 0xc0418e874f0a62 0x174384847518fe)) (q (w 0x2474469804909e2 0x1dc438c880d1226 0x208c3fb8757104a 0x171400a88430d36) (w 0xfe11f800c806b 0x25a446c81a500cd 0xd407d803f1266 0xd6a01ac0151086)))) (q (q (q (w 0x25c11f892907be 0x3ab4054815c8097 0x12c49489750702 0x210a029c8eb006a) (w 0x1a2029c053066e 0x20843aa88d30206 0x14c01a891d0d36 0x8341448c0a80cf)) (q (w 0x8146cb8cd50c66 0x8fc1ef8a010862 0x1d5441187f7012e 0x2344b440699042) (w 0x20843aa806911b2 0x2a44b4407580ca 0x80c18485eb0e2a 0x964135827300be))) (q (q (w 0x1a6c03480750702 0x14c01a843900ce 0xe445b240358d0e 0x13c475689bf072e) (w 0x22644498889114a 0x10e4446803d002a 0xd63438035012e 0x7e44ba80a90135)) (q (w 0x1b40f584390096 0x6541c3403d812e 0xe340f880db122e 0x26c17388270152) (w 0x7ac0228bc301fa 0xf52029c09700da 0x14c03783c90542 0x1142d18439007a)))))) (q (q (q (q (q (w 0x25c03681eb0b8a 0x209c0f88032807b 0xcd407e809b05ce 0x3ec1ea82cd070e) (w 0x1924321803d066e 0x334036804503d6 0xc04b80350b46 0xe00584390076)) (q (w 0x10dc1ef82051bb9 0x7aa019c9ef012e 0x140c35b815100da 0x1e7c2f583bd13ba) (w 0x25dc1c080a9014a 0x1744f483090066 0x24ac00a89ad11da 0x229c4a2800b0872))) (q (q (w 0xec00189ef012e 0x25c1c384328067 0x10dc00680458522 0x229c0198337005e) (w 0x143c005800313de 0x13c426c40038076 0x11ac236897d1326 0x612005c003132e)) (q (w 0xa8403283910c1e 0x15c037899312ca 0xec4cd80370016 0x2e0018895132e) (w 0x2c01a86870079 0xc4cb899b112a 0xcbc2f540038076 0x5434b82030ff2)))) (q (q (q (w 0x213a005c5c5101a 0xa14134870503ca 0x25c0058717065a 0x3044364400b802a) (w 0xce343800a805f 0x24a423a8dc71bd5 0x34c469891d0092 0x12ea01ac6970156)) (q (w 0xe5c2014037812e 0x8641828ead154a 0xd401b88d3122e 0xc34b80ab0066) (w 0x234c0df8bfc806b 0x1c0201dc6430c92 0x28b43aa8c050cca 0x1a6c48a881b1042))) (q (q (w 0x2f0c18485610046 0x8e31988511252 0x8c19181bf0e15 0xd432486430076) (w 0x8434b8033012e 0xe541fc40238006 0x24a41d182a11c76 0x104418c88d3122e)) (q (w 0xd604b8033006e 0x77414984670f79 0x28b43b8875505be 0x2094410825b0f26) (w 0x17434d8deb1036 0x24a448e83a30612 0x110406985cb0072 0xec319809706b2))))) (q (q (q (q (w 0x17ac05489168077 0xf61f48503037e 0xd432486430076 0x1a5c05580330046) (w 0x1b3a011c0030042 0xd604b8397070e 0xee2011c6870045 0x1cc01a857d01da)) (q (w 0xee35885c50172 0x104187825f0ed9 0x26b449589e90076 0x23b400081a301a6) (w 0x143c01080ab0046 0x266a000c0030d2e 0x4011c9970d06 0x192432188408077))) (q (q (w 0x6fc069803712ca 0xee01d80010006 0x265c01d86871231 0x1c1400940018002) (w 0x80c38b828504d2 0x174071403b8a06 0x11ac236897d11b6 0x1060108997112a)) (q (w 0x20843aa8cd71239 0x63c18486530d36 0x34c11f804b11a6 0x136a005c00b012e) (w 0x245c49484751b8e 0xdc48e804911a6 0x402082210016 0x190c01e40498006)))) (q (q (q (w 0x1a5c00580490c92 0xc00080410442 0x1924321870a8017 0x7ac19181bf007b) (w 0x25c34b806d00a6 0x6fc0a880368093 0x884024800b1256 0x2e00180010082)) (q (w 0x8fc01f80450d0e 0x2c19b80fb1176 0xc00080410442 0x8c01040018a1e) (w 0x3f42cb86068007 0x7c3e084aa8017 0xbda00fc503036a 0x1792010c37b1ac6))) (q (q (w 0x7dc34d81810296 0x2b42a986950a02 0x2034000892b1226 0x171404b83190882) (w 0x2e42cd8015007e 0x6040fb4023801a 0x10600085530d2a 0xab416981f50531)) (q (w 0xc5c1c5845708b2 0x3fc09a86eb0022 0x11634380228023 0x201410180410021) (w 0xfc40680010382 0x25c18c83e1001a 0x2e42d6859b0b8a 0x2f62006c003008a)))))))) (q (q (q (q (q (w 0x1e6c6c9857104f2 0xa5c07840118f22 0x194c38187890492 0x3224392828f0e46) (w 0x16c008883f0cca 0x3dc29584750926 0x188419c80e101d2 0x35c0b84011875e)) (q (w 0xa9c402804f044e 0x149407888550926 0x96430a861708ea 0x121c3bf87b90022) (w 0x154c0fb879f10f2 0x11844ee8d3501ba 0x344af84091462 0x23b44d68aab09e2))) (q (q (w 0x21f44cb894513d2 0x15f42cd8023008a 0xfc05c8319006a 0x25c000814d0a1e) (w 0x3600185c5101a 0xf5c3e58c110821 0x4600185c5012e 0x4cc34d82f51249)) (q (w 0x43438913122a 0x68c00180150047 0x234a022c00d0022 0x1a1c024ce451c76) (w 0x104442183a307aa 0x25c0d18011008a 0xc00a800d0b8a 0x84c5498c0a8023)))) (q (q (q (w 0x1d4c2be859b072e 0x1c42088b291556 0x25c1eb80270e5e 0xc2e28011001a) (w 0x378c1cb8348804f 0x24541f98e3b0746 0x1a1c48b891311a6 0x4a022c0151086)) (q (w 0xac40b4871710aa 0x12342a985491ad6 0x47c329861f0856 0xa466c882f04ee) (w 0xfcc188821309e2 0x25dc49589ad12be 0x1144a289e911da 0x4421c802700c2))) (q (q (w 0x25c000800d06fe 0x8d42e2880d002a 0xc019800d8006 0x358c01d85ea8023) (w 0x203400686970022 0x102006c0030b8a 0x1a54280801f0f82 0x2352008c0010aa6)) (q (w 0x1a1c0c5401387f6 0xf342e58011002b 0x25c000850f094e 0xf7c01240278006) (w 0x245443c8dd2804b 0x140401286871226 0x9c00085310aa6 0x4cc73640278006))))) (q (q (q (q (w 0xdf4194802506ae 0x5408883df0fd2 0x9e0018001004e 0xc640b0860d0ad9) (w 0x401385570dea 0xbfa013c003012e 0x18cc32986c9067a 0x1fdc3aa867319ae)) (q (w 0x1a6c18488231042 0x12c48e84f111a6 0x8fc21c800d012e 0xc2988025004e) (w 0x18c2012c6870002 0xcd416b8427061a 0x1b2467c86cb0b5a 0x10e40068003012e))) (q (q (w 0x33e40918d5c8053 0x1d5433986330d92 0x13c4184869b1042 0x12c48e88d3091a) (w 0xc11f800d012e 0x963438027004a 0xf7c1be843d06ad 0x8fc00080250222)) (q (w 0x582012c003004e 0x942ab823b0016 0xc0008027047e 0xc0088022804b) (w 0xda4193864a8047 0x1e7c3e080230222 0x42a986950a02 0x54011c003012e)))) (q (w 0xe8c59e83d4802b 0x166c66a83c9004f 0x9c1cb4033812e 0xcc24b86c90d96) (w 0x540098c1105e2 0x3400180970046 0x13804a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1745048),(1,2064597),(3,1153050710578806880),(4,128657491853445),(5,77379333102135180203638880),(6,1744940),(7,626463855466919321369921880109),(8,9335020892327456530529),(9,959366784711860321),(12,5704785945),(13,130881457555898974932819993),(14,1139540462862295221),(15,9076784491345045053593),(16,74356059205296690914427000),(18,117110941859961),(20,633896634596622708868258357374),(22,7969952812678310469765),(23,76473782525632621300408417),(26,1139540462392582172),(27,1139540462392500405),(28,76472417214301409349419060),(30,9335178536459712544946),(31,139101173956652),(33,162735304744967),(35,9335011874128588963868),(36,3772978850859858477924968789671988),(38,90673605782064157847527453),(40,137453047832757),(44,64987621946008172418457732),(49,116561924366468),(53,29318849441099861742297108),(54,141304223744096),(59,13577943179255666819113),(60,9334782164709875376193),(62,71334667097054843168391294),(64,1396151622572630054),(65,427415756497255400471982284776375700291590),(66,986405426651365472),(67,140751716917332),(68,1391682110154563639),(69,918813498284212269),(72,4462657534504331135835065795313692),(75,2072827),(83,572008833682432038),(87,64381277328689901643726876),(90,954866487243513940),(91,2292152471272627305893066048929821),(94,176616355197473653651617520403119407643775373702602796),(96,1139531115201470560),(101,1860056468783751209),(105,139101174423733),(106,2150158270166174214993048353546246),(108,99513855737880),(121,2576128492272046993798200480104454),(122,8043739791722867507326),(126,122610244370528),(132,99516071190556),(133,1062968823366967460),(134,5131994389235585310901422943092832),(141,3657476034479552188456484635929657242607026182),(145,1062978717964746878),(146,38085258972452033805811718),(149,968391030826524825),(150,7084401006900702191645),(151,1396163717603188767),(153,572023679639806007),(167,128657491853432),(168,139104127500408),(175,9224480043873439621303),(176,9445872496306078031968),(177,824258248752439443),(178,977387234293719193),(180,959355791340642424),(186,74356907723997784650727572),(193,67959073436977212249697353523620331526),(198,120409073868828),(201,14228652116),(202,837756402512576541),(205,8117540287061851127940),(209,12885942392),(213,71945946051184347768941032888032460804),(214,129756600500365),(215,9224340410292409507960),(216,11363433064927097757716),(219,810737003167514745),(220,9335043413074439995444),(221,950362887616102546),(222,1540282755446136851),(226,2150123604822501335320604474130436),(227,139103053766684),(228,8117288053044910587932),(233,636377652609953857034143662125),(239,139100905971756),(240,103366241050772),(241,7748752072079032011749951346761759),(243,1153060609606656096),(249,619037425153195903869584293985),(255,619044376476757768278719815858),(258,140754468823228),(276,88521357598816),(277,1153060608666984629),(284,95668317397088),(285,106113677860960),(287,141304224292990),(290,4362477613),(293,57430765657756865496383608),(297,105015911309438),(302,8117540288163510411443),(305,824256599753523363),(307,77680789681183458837438590),(311,12148056108),(317,1139527813981954144),(325,106390158108042179981795401),(335,6936804533563976523896),(341,16040452222),(344,122610245099646),(345,105015642677374),(346,837765199679471661),(348,1053944579064422445),(349,105015642808446),(351,633900865099112577825688764461),(356,1126035160867184803),(358,1153060607593291963),(362,8707709972990349377580),(363,16040943742),(371,9445859000900962992254),(375,49182916623367663556143806921285287954),(383,9445859000902036996222),(391,1139456889307177005),(394,11806425167262682415121),(396,9335178530960543588448),(397,626473226376195468948147830932),(400,1540300898059345942),(410,619044377214654560521313239220),(415,2105416),(420,139102986403884),(421,141304156643425),(430,139103053651996),(436,1126035161202729107),(437,189337265459844660900720063867431747248528266021412905),(449,14228070512),(455,117108257234972),(456,139100905971740),(458,139100906020892),(459,139103053717532),(468,1153052359041409150),(477,9076870063034755113086),(479,88520954478620),(484,9445872513898734067740),(487,986407079945338976),(488,990910129816936476),(490,76472417268395740087918656),(494,6863013048171214684205),(497,9335038906726570205331),(498,9445858987704877244542),(507,121509726691477),(512,102816485113900),(513,76473265944718964639113261),(514,1396148323769245737),(519,842272098378350644),(520,9335178530960543547488),(521,25234407476),(523,636377653495402075076345151533),(524,36574175502952481117708329),(532,4503237215037731240598471871037469),(533,1108016364512764070),(538,12685058088),(540,2023550),(545,116010624786578),(550,139104127500435),(551,846816578955916297634027675670),(560,38387564173824881884471358),(568,109412279795844),(572,1053962173800874068),(575,128657491927237),(582,1753287),(587,1139541012483932287),(589,100617461899397),(591,77680605200228623989243948),(592,19647258416742091249156104),(597,120407396073604),(600,120409074065540),(611,1153060607593242805),(619,9224480020230516654212),(627,36574175444402937182822429),(633,1736884),(638,14027423888),(639,14026932321),(678,140751716122676),(682,9334921792793145868332),(683,119311307055200),(687,119311239938145),(691,1932095923363209242),(706,180759195041015678651917811721),(707,7464738897162693156261381829689383),(716,139103053766752),(721,139103053717600),(724,9076653869361651818659),(734,3300661392367683694741657975685453377106477062),(738,16980484140),(739,124829560837041331211059255),(740,36574175444402937182527513),(749,1004422578033639521),(757,139104731414706),(761,122610379333728),(771,9445732885817342558304),(772,9445732885816805687392),(795,1139516820744773752),(805,65289853518010367826083972),(814,1648386740300103726),(823,13577880060690826919984),(862,4464548950739721232413),(867,1139510222467006508),(890,141304224292960),(896,500916747894234213338466006974054342574086),(901,9224480051020600803506),(905,2892119),(910,990910679572750483),(911,10920981427534025793574),(917,15089873537195483340806),(918,262470491963644302907209203716),(921,1878052727834763290),(938,3481969),(939,3514697),(941,74356059205296692592320662),(943,10920720216006859235363),(946,1153060608667033787),(949,3449129),(952,3547433),(955,837768491099988013),(958,3547437),(962,3547445),(969,3383611),(970,3449161),(975,137453383622834),(984,38387859393772810056163369),(992,972894631594500229),(1001,990910679572750469),(1003,3383639),(1019,3514721),(1023,864780198695960640),(1024,1126035161471164563),(1026,89070240825464),(1039,116012168552597),(1043,1139532766214004890),(1057,12080586864),(1063,137453047832739),(1065,139101375733804),(1076,846776247694598277),(1084,124829560837039681943593015),(1181,995363695423553564),(1223,109413689352324),(1247,4464621031974601498669),(1276,8117540287060575985784),(1280,9445872513899807908021),(1282,864796144299327633),(1285,3547457),(1291,3383607),(1302,3383679),(1303,3449175),(1304,572019278774394921),(1316,11806353092075653038109),(1326,12618144956902162227225),(1339,4685968444013859799120),(1349,846777897163366547),(1350,990910129816936596),(1361,4464404833901371269149),(1362,544971293066657824),(1365,1139539363417989240),(1369,14228062261),(1380,96718234970215893875105821),(1383,63477776521381144031096923263240216582),(1386,11584848045254686203930),(1389,279803768724151304958199070752),(1399,9445872513898734166197),(1401,1139531116543770772),(1428,9335106465120168443968),(1431,12987016787981905764384),(1445,36574175444388092903268381),(1458,1139548159443697773),(1473,13577312604388260913200),(1487,1126035160867070115),(1505,1139541012483833908),(1512,34155733455309677091069977),(1532,139103993299132),(1559,1837537924649664558),(1588,138552693194873),(1614,4685909891718796730393),(1643,13577312605487772540976),(1648,990910679707459780),(1654,104465886896278),(1658,9482702919763586662558),(1660,9445872506202085826686),(1670,968391031162069145),(1696,14093884482798926389303),(1713,100617327509624),(1717,7969822186296669536388),(1722,99516876472440),(1731,990909028023566469),(1740,1062971022390223012),(1742,14228570166),(1744,11806208975238309716009),(1761,824258248618221716),(1773,4464621008333759127584),(1792,139103993102500),(1801,111225344864155832655814697),(1810,619035309570008661301602230392),(1813,1139539363417227292),(1821,4464621008333893500969),(1823,138552693170260),(1826,837769594772398143),(1833,9224480043873708187826),(1838,9334876744149534933020),(1848,815240603264786552),(1867,1139545959749345461),(1879,117659824758870),(1880,12080586792),(1891,12080586824),(1916,16913170552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2373542 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x562a4813d0329 0x3e1c2800f0071 0x245c00787770091 0x4c421800d0d0e) (w 0x234a007c0250006 0x74c34389130f62 0x58424b84110746 0x3404b8843001e)) (q (w 0xc00980250002 0x10d47228aa2801f 0x5840e983d30722 0x4440cd808503c2) (w 0x168c2ab87d3001e 0x3400180010026 0x54413400f804a 0xac400f83d10e3a))) (q (q (w 0x4e28085530b36 0x2bc3ff830f1695 0x143c198840f0666 0xe5c1e840158d62) (w 0x33845fc847e8047 0x11c407f8058804f 0x18c4091825506fe 0x16b419a864305ae)) (q (w 0x210c00a812d004e 0x25c3cf8025001a 0x4c2a985010f82 0xc011800f0872) (w 0xb2432540278002 0x1f04013811106d2 0x25c00085530a02 0x9e00784390006)))) (q (q (q (w 0x22a019c10f1b0d 0x35c0e4816f0166 0x13c419f403981b6 0x2e7c30f86530ce2) (w 0x2a940fd80390956 0x1b3c1d181d3048a 0x123400680970d92 0x20843aa84a306fe)) (q (w 0x9442180270d36 0x10e428185eb0066 0xe3c001859b001e 0x183418d40398002) (w 0x128c000838f0072 0xc04b859b095e 0x194c03b8eb08073 0xf8c2558b9f0c3e))) (q (q (w 0xe409686cf0c1a 0x20843aa8033002a 0x140c2cd85eb0d36 0x10e400680970002) (w 0x944218027091a 0x6e201cc00f0006 0x14b41c7812d0d0e 0x17ac019801501ea)) (q (w 0x123421c800d0002 0xc0128843004e 0x1c2a01dc039001e 0x25c3678bf90c92) (w 0x18d417281248083 0x3b1c2788b830ce2 0x10c5528449040e 0x282c3b88755062a))))) (q (q (q (q (w 0x210c34d88251042 0x1041ea82450746 0x10e401c803b0cfe 0x3c001800d004a) (w 0x10e32181228077 0xcd400480150e15 0xe401d85ad0086 0x25c000848d1086)) (q (w 0x10e4012800d0006 0x12aa00ac027001e 0x20042f582c91b0e 0x44404b85030b36) (w 0x192403e40398002 0x14b418d85050886 0xe423f8111012e 0xe600080430872))) (q (q (w 0xe5c59483bd0d79 0x5424680430072 0x940068003004e 0x10a41df4015801e) (w 0x2c07e801f0452 0x155c005c06d02c2 0x40078439002a 0xcc255400f8006)) (q (w 0x166c42785eb065e 0x1a5c04b80010a06 0x154c12e879e802b 0x125c017401f8002) (w 0xc847574025812e 0x47c34d881b0fae 0x9e00086970eb6 0x2b3a017c0970079)))) (q (q (q (w 0x1f5c51787ef1076 0x214448e83210077 0x9a01ec9251232 0x10401786c908aa) (w 0x5404b801f004a 0x7e001800f0d2e 0xcb41978033036d 0x7e0078001003e)) (q (w 0x210c012c6870079 0xb428d8d6b023e 0x7c1cb8e530bd6 0xdec00180970d2e) (w 0x9e000800f0256 0xac0b7811f0049 0x1f0400481651c02 0xcbc42181b7021e))) (q (q (w 0x4ac013867f065a 0xe5c2d6800106f6 0x5434b801f02be 0x960078003012e) (w 0x245c48e841911a5 0x245c273891c804f 0xe5c01288430d0e 0x7e001801f0afa)) (q (w 0x176c0f68093057d 0xdec095823f07ca 0x5400680970002 0x18d461740258006) (w 0x376c17289bf0e56 0x9c20184f11c76 0x214448e88d31786 0x11fc2974027922e)))))) (q (q (q (q (q (w 0x10ac1b682d702ce 0x1a5c000828519da 0x5434380268057 0x7c01288430006) (w 0x263a013c00f001a 0x154c280879f0f82 0x7ca01ec0011a1a 0x94c1d483bb0d8a)) (q (w 0x187c1268287056a 0x1c2c6cc82d70c62 0x1a5c00685eb005e 0x16b404b803d002a) (w 0xf7430f40418006 0x12616b80458c62 0xcac0db80090c86 0x16b4020832d065e))) (q (q (w 0x3400f8027091a 0x3c01e80150d2e 0xda004c003012e 0x5434b8323005e) (w 0x13a4086401f8006 0xdd43aa813b0ce2 0x104c1f881fb1042 0x1a1c4698e3b1bb6)) (q (w 0xa14427842b0ca6 0x74c1228079065a 0x210c24b84110746 0x5843e986f500da) (w 0x242d1855704f6 0x1a5c00a803d003e 0xc04b8001001e 0x171c3bf4009801a)))) (q (q (q (w 0x38447684090362 0x440118a8d12be 0x251400680010aa6 0x3e001859b0012) (w 0x6f40f182ef0e3d 0x1f5c51687710fee 0x202c40b8815142e 0x9e184825f0b82)) (q (w 0xde3c280d50361 0x3504053883f04f2 0xd436783cd12be 0x19cc32a86330c7a) (w 0x23b4184802719ae 0x166c00789dd0b82 0x21f400680970ac2 0x26b42788945132e))) (q (q (w 0xc49589e90346 0x160c2b3400f8012 0x1cb40e280f30f32 0x15407486550106) (w 0x1340d88cd700b6 0x1dfc405875f052a 0x21e451887670ef2 0x154c280801112be)) (q (w 0x26b44cb887d0002 0x24ac4f4830904be 0x4600680090006 0x20fc13c8583006d) (w 0x10246a080a708c2 0x1ccc06a40378b82 0xb040d8875f0342 0xa5c3c2877d0ee2))))) (q (q (q (q (w 0xa2c31887fb0fe2 0xf34367857d1556 0x195431e803712be 0x9c66b86730ca6) (w 0xc2400889dd0b82 0x54401a88ed04be 0x21f404b81a3001e 0x143c1878945132e)) (q (w 0x24ac4f484f1001a 0x3e00489ad0006 0x1e0c30f87550cdd 0x3840b48339173e) (w 0x4319860d15e6 0xc1878009012e 0x46281800d0a1e 0x1e543aa85870101))) (q (q (w 0x1e843d287a7142e 0xfcc5798da108ea 0x8fc0968977071e 0xc240088cf90d9e) (w 0x12c44af88ed04be 0x4c2f5848d0066 0x25c00085030b36 0x27a42788945001a)) (q (w 0x244d680031256 0xa2008c00f0872 0x4e001823f0eca 0x1ac1b580e11519) (w 0x1e7c011801312ee 0x26b44cb80970002 0x25140a8850f061e 0x3c00888ed0612)))) (q (q (q (w 0x24001892b13d2 0x161438f4013801a 0x128450b876b025e 0x84c3d087a501d2) (w 0x8e1848a4900d6 0xd7c14a80c90b09 0x1dac56a8081025e 0x1e843d28a170f26)) (q (w 0xe544af83f31b42 0x1b3c11f89770046 0x12340218aab0d92 0x97c184801313ba) (w 0x3c008815111da 0x24ac4d6830f13d2 0x3400180970a1e 0x3e0048945132e))) (q (q (w 0x42a985011c49 0x460048003012e 0x123401c80431555 0x431b81a30022) (w 0x6c2008c0090006 0x16ec07088ed0112 0xb3430383cf12be 0x1bd411d804702c2)) (q (w 0x24ac00689450346 0x3c2d185570012 0x4e00080030022 0x155c00984390015) (w 0xc0008011001e 0x1b3c28a802c8017 0x10541e685eb0042 0x540a880010656))))))) (q (q (q (q (q (q (w 0xc0058697012e 0x47c227400f8012 0x43c0168d8706de 0x1b2436784550042) (w 0xd401d800106f6 0x540a889e90346 0xf44ee8697135a 0x265c00180970016)) (q (w 0x112008c00910fa 0x185432983f10b52 0x57c5558a7708c2 0xdec00780110afa) (w 0x277400081a30b82 0x540a889e909e2 0x3404b803d091a 0xc0058697135a))) (q (q (w 0x18d42de400f8012 0x16c5c18e130bde 0x1dac3aa87f70b1a 0x1e9c3d48adb0942) (w 0x97c56482130f4a 0x33d2008c4f10612 0xa14015861f0566 0xe543648001071e)) (q (w 0x3c01289770022 0x143c187848d13d2 0x277400f892b135a 0x21f44cb88ed007a) (w 0x54404b86cf001a 0xc2f58009002a 0x242009c00b0d2e 0x53a010c4ff017e)))) (q (q (q (w 0xc401084d50092 0x20144fc84830216 0xe3c2f585050026 0x25dc00883950002) (w 0x12344f4800f004a 0x1a5c4d6850f061e 0xf44ee801f1256 0x3443e899711da)) (q (w 0x540a880970d9e 0x4e00180090016 0x400980331ac5 0x4449d800b0012) (w 0x1ac4007802512ee 0x23b44ee899710fa 0x143c495830f135a 0xc04b803d13d2))) (q (q (w 0x24005801f001a 0xc640d1806c801b 0x540a8800d02c2 0xc04b80090016) (w 0xe27980018002 0xc19b834b0a99 0x463486890002 0x172410b811a8013)) (q (w 0x1b3c2be89a5165e 0x4472886f012e 0xc242b087008017 0x192432185c508f2) (w 0x1fdc3aa800b0c66 0x2084065801b0eae 0x1a6c40d88251046 0x261c437889f11ca))))) (q (q (q (q (w 0x1552005c1330002 0x6b426483f7093e 0x2804000826f10a6 0x361ef80970d9e) (w 0x41c186850015 0x32005c44107be 0x2c6ce400d8b8a 0x2e00480030002)) (q (w 0x2c00086850169 0x26004800307be 0x4005c6850325 0x38fa004c009001f) (w 0x21a008c6850002 0x4411f80138d0a 0x3c00480010006 0x100400280bc8013))) (q (q (w 0xfdc03182d50d8e 0x214c1a481ad0992 0x1600085c504de 0x7fc22682670d95) (w 0x135c1b48801091a 0x4192886906aa 0x3e0f080970872 0x3be2002c1df0009)) (q (w 0x185200ac0010012 0x6bc74b81bb103e 0xc9404b869506d2 0xa2c3898a5c8037) (w 0x15f41ae801b13ba 0x229c1ef89e9003a 0x6e4d681a30c6e 0x71c0c684170791)))) (q (q (q (w 0x3404b801b02a2 0x21e43dc401b8346 0x11d41fb84990376 0x25c367861506ba) (w 0x141c43c880a803b 0x7431981510ce6 0x277434a83691aea 0x2f4400d895f193a)) (q (w 0x26b42af84f100ba 0x3445388ed0612 0x27a4001863707be 0x251400089d30346) (w 0x3600a80970012 0x8fc57782051c55 0x202200dc391012e 0x2d9432e857d0306))) (q (q (w 0x10147098b830c6a 0x1e843d38a170eaa 0x257c1f983a70892 0x229c08489ad001e) (w 0x25dc00280190622 0xe444f488ed0036 0x251400089d310fa 0x3400a80970012)) (q (w 0x205c336400f8006 0x5c4d684f10356 0xb2417f88050ca6 0x15ac2b480ef1002) (w 0x2bbc453863302a2 0x18dc4f483091402 0x274c4cb803f047e 0x5e21c80970002)))))) (q (q (q (q (w 0xc144d68adb13d1 0x25dc0028213077a 0x3c2c488ed002e 0x251400a800d0006) (w 0x16000800913a6 0x4a004c09703cd 0xba006c0010dea 0x8ac19284c70b32)) (q (w 0x1b40038042801f 0xc006800a800f 0x3600280010022 0x34009c0011df1) (w 0x3040a88a00802b 0x13cc00bc6f5012e 0x1400081a3002a 0x4559401b801a))) (q (q (w 0x53a00ec00d1256 0x8e43044007800e 0xbfc50282ab09fa 0x10e42cc80fd05ce) (w 0x1c0368009012e 0x3c4bb8019114e 0x1b4004801d002e 0x274c00d8439002a)) (q (w 0x160008005001a 0x370c0ba81370885 0x4069800a800f 0xd3c54584428017) (w 0x440058002801b 0x17cc17f400b800a 0x58c00386c90c32 0x1a5c221834d0c1e)))) (q (q (q (w 0x25c0288379001a 0x4a003c06d0646 0xae4131400d8016 0x1a5c125836e801f) (w 0x229c24d83790646 0x3406989770032 0xc005800113a6 0x2dc4f44011800a)) (q (w 0xef44768305135a 0x36419b88a71cba 0x3406989770032 0xc00089d3000a) (w 0x4e00883f10016 0x370c700800f1ce1 0x1b40048063000e 0xf4c00882bb0026))) (w 0x3641bc849b053e 0x68c4bb8019114e 0xc191800d01a6 0x4002800b13a6)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h64 h84 h100 h116 h120 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2373542 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z762,Z1562,Z2480⟩,⟨⟨Z290,Z3935,Z290,Z290⟩,Z954,Z1756,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z472,Z4006,Z472,Z472⟩,Z1189,(R u121 Z2093 121),Z3318⟩,⟨⟨(R Z621 u5 5),Z4082,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1445 u84 84) u124 124),Z2332,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,Z782,Z1586,Z2700⟩,⟨⟨(R u71 Z332 71),Z3952,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1049 u5 5),(R u101 Z1890 101),(R u121 Z3137 121)⟩,⟨⟨Z496,Z4024,Z496,Z496⟩,(R (R Z1234 u84 84) u120 120),Z2156,Z3373⟩,⟨⟨Z657,(R Z4103 u100 100),Z657,Z657⟩,Z1499,Z2366,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z811,Z1606,(R Z2778 u50 50)⟩,⟨⟨Z386,Z3970,Z386,Z386⟩,Z1097,(R u101 Z1932 101),Z3198⟩,⟨⟨Z535,Z4043,Z535,Z535⟩,Z1319,Z2203,Z3434⟩,⟨⟨Z691,(R Z4126 u124 124),Z691,Z691⟩,Z1516,Z2388,Z3661⟩⟩,⟨⟨⟨Z178,Z3913,Z178,Z178⟩,Z876,Z1650,Z2847⟩,⟨⟨Z440,(R Z3988 u84 84),Z440,Z440⟩,(R u7 Z1146 7),(R u101 (R u71 Z1988 71) 101),Z3246⟩,⟨⟨Z575,Z4063,Z575,Z575⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2276,Z3500⟩,⟨⟨(R u7 Z723 7),(R Z4149 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1541,Z2434,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,Z769,Z1566,Z2485⟩,⟨⟨(R Z295 u69 69),(R Z3940 u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z964 u84 84),(R Z1788 u51 51),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z478,Z4010,Z478,Z478⟩,Z1195,(R u121 Z2106 121),Z3325⟩,⟨⟨Z631,Z4086,Z631,Z631⟩,(R (R Z1470 u25 25) u61 61),Z2342,Z3574⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,Z791,Z1591,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z340 7),Z3958,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1054,(R u101 Z1896 101),(R u121 Z3144 121)⟩,⟨⟨Z503,(R Z4030 u120 120),Z503,Z503⟩,(R u121 Z1271 121),(R Z2166 u122 122),Z3386⟩,⟨⟨Z673,(R Z4107 u100 100),Z673,Z673⟩,Z1503,Z2370,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3899 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z833 u25 25) u49 49),(R (R Z1628 u28 28) u64 64),(R u114 Z2796 114)⟩,⟨⟨(R u1 Z398 1),(R Z3976 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1109,(R u101 Z1936 101),(R Z3205 u122 122)⟩,⟨⟨Z544,Z4049,Z544,Z544⟩,Z1326,Z2219,Z3443⟩,⟨⟨Z700,Z4130,Z700,Z700⟩,Z1528,Z2401,Z3670⟩⟩,⟨⟨⟨Z247,Z3918,Z247,Z247⟩,(R u114 Z897 114),Z1658,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z446,(R Z3992 u84 84),Z446,Z446⟩,(R u71 Z1161 71),Z2011,Z3261⟩,⟨⟨Z588,(R Z4067 u100 100),Z588,Z588⟩,Z1374,(R u101 Z2304 101),Z3509⟩,⟨⟨(R u71 Z736 71),(R (R Z4162 u120 120) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1545,(R (R Z2456 u44 44) u64 64),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,Z773,Z1572,(R u116 (R u114 Z2583 114) 116)⟩,⟨⟨(R u71 Z319 71),Z3944,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z994 u28 28) u52 52),(R (R Z1839 u44 44) u52 52),(R u121 Z3037 121)⟩,⟨⟨Z482,Z4016,Z482,Z482⟩,Z1200,Z2135,Z3332⟩,⟨⟨Z641,Z4090,Z641,Z641⟩,Z1479,Z2347,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,Z797,Z1597,(R Z2748 u113 113)⟩,⟨⟨Z360,Z3962,Z360,Z360⟩,Z1064,(R u101 (R Z1904 u69 69) 101),Z3158⟩,⟨⟨Z515,Z4034,Z515,Z515⟩,(R u121 Z1279 121),Z2170,Z3395⟩,⟨⟨Z678,(R Z4113 u100 100),Z678,Z678⟩,Z1508,Z2374,Z3635⟩⟩,⟨⟨⟨Z155,Z3903,Z155,Z155⟩,(R u65 Z849 65),(R (R Z1632 u28 28) u64 64),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z421 65),(R Z3980 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1124,(R u101 Z1940 101),(R Z3210 u122 122)⟩,⟨⟨Z548,(R Z4053 u100 100),Z548,Z548⟩,(R Z1337 u122 122),Z2250,Z3452⟩,⟨⟨Z704,(R Z4136 u120 120),Z704,Z704⟩,Z1532,Z2411,Z3690⟩⟩,⟨⟨⟨Z264,Z3922,Z264,Z264⟩,(R u114 Z909 114),(R u101 (R u65 Z1698 65) 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z454,(R Z3998 u84 84),Z454,Z454⟩,(R u71 Z1171 71),Z2028,Z3294⟩,⟨⟨Z594,Z4071,Z594,Z594⟩,Z1391,(R u101 Z2313 101),Z3515⟩,⟨⟨(R u71 Z745 71),(R Z4166 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1553,(R (R Z2461 u44 44) u64 64),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,Z777,Z1582,(R u116 (R u115 Z2627 115) 116)⟩,⟨⟨(R u71 Z327 71),(R Z3948 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1025,(R (R Z1844 u44 44) u52 52),(R u121 Z3041 121)⟩,⟨⟨Z486,Z4020,Z486,Z486⟩,Z1222,Z2148,Z3339⟩,⟨⟨(R Z649 u69 69),(R Z4098 u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1495,Z2358,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,Z802,Z1602,Z2767⟩,⟨⟨(R u71 Z364 71),Z3966,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1073 u69 69),(R u37 Z1908 37),Z3188⟩,⟨⟨Z523,Z4039,Z523,Z523⟩,(R (R Z1309 u25 25) u28 28),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3427⟩,⟨⟨Z684,Z4118,Z684,Z684⟩,Z1512,Z2379,Z3652⟩⟩,⟨⟨⟨Z159,Z3908,Z159,Z159⟩,Z864,Z1642,Z2821⟩,⟨⟨(R u65 Z428 65),(R Z3984 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4057,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1341,(R (R Z2270 u100 100) u124 124),Z3467⟩,⟨⟨(R u7 Z714 7),Z4140,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1536,Z2420,Z3719⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3931 u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,Z919,Z1727,(R u121 Z2938 121)⟩,⟨⟨Z458,Z4002,Z458,Z458⟩,Z1182,Z2034,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z599,Z4077,Z599,Z599⟩,Z1423,(R u101 Z2322 101),Z3527⟩,⟨(R u71 Z751 71),Z1557,Z2473,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3822,(R u65 Z19 65),(R u65 Z19 65)⟩,Z764,Z1563,Z2482⟩,⟨⟨Z291,Z3936,Z291,Z291⟩,(R u115 Z956 115),(R u114 Z1758 114),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z473,Z4007,Z473,Z473⟩,Z1191,(R u121 Z2096 121),Z3319⟩,⟨⟨(R Z625 u5 5),Z4083,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1446 u84 84) u124 124),Z2333,Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,Z785,Z1588,(R u37 Z2703 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3953,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1050,(R u101 Z1891 101),(R u121 Z3138 121)⟩,⟨⟨Z497,Z4025,Z497,Z497⟩,(R u121 Z1265 121),Z2158,Z3382⟩,⟨⟨Z659,(R Z4104 u100 100),Z659,Z659⟩,Z1500,Z2367,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3896,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u1 Z814 1),Z1608,(R u114 Z2784 114)⟩,⟨⟨Z387,Z3971,Z387,Z387⟩,Z1098,(R u101 Z1933 101),Z3199⟩,⟨⟨Z538,(R Z4046 u120 120),Z538,Z538⟩,Z1320,Z2209,Z3436⟩,⟨⟨Z694,(R Z4127 u124 124),Z694,Z694⟩,Z1517,Z2389,Z3663⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3914,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z878,Z1651,(R u115 Z2850 115)⟩,⟨⟨Z441,(R Z3989 u84 84),Z441,Z441⟩,(R u7 Z1148 7),(R u101 (R u71 Z1997 71) 101),Z3258⟩,⟨⟨Z576,Z4064,Z576,Z576⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2278 37),Z3501⟩,⟨⟨(R u7 Z725 7),(R Z4150 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1542,Z2435,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,Z770,Z1568,Z2487⟩,⟨⟨(R Z296 u69 69),Z3941,(R Z296 u69 69),(R Z296 u69 69)⟩,Z976,(R Z1791 u51 51),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z479,(R Z4013 u120 120),Z479,Z479⟩,Z1197,(R u121 Z2109 121),Z3327⟩,⟨⟨Z632,Z4087,Z632,Z632⟩,(R (R Z1473 u25 25) u61 61),Z2343,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,Z794,Z1592,(R u101 Z2740 101)⟩,⟨⟨(R u7 Z341 7),Z3959,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1056,(R u101 Z1898 101),(R u121 Z3149 121)⟩,⟨⟨Z505,(R Z4031 u124 124),Z505,Z505⟩,(R u121 Z1274 121),(R Z2167 u122 122),Z3388⟩,⟨⟨Z675,(R (R Z4110 u100 100) u120 120),Z675,Z675⟩,Z1504,Z2371,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3900 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z840 65),(R (R Z1629 u28 28) u64 64),(R u114 Z2797 114)⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R Z3977 u124 124),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1114,(R u101 Z1937 101),(R Z3206 u122 122)⟩,⟨⟨Z545,Z4050,Z545,Z545⟩,Z1328,Z2220,Z3445⟩,⟨⟨Z701,Z4131,Z701,Z701⟩,Z1529,Z2404,Z3674⟩⟩,⟨⟨⟨Z259,Z3919,Z259,Z259⟩,(R u114 Z899 114),(R u37 (R u1 Z1666 1) 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z451,(R (R Z3995 u84 84) u120 120),Z451,Z451⟩,(R u71 Z1163 71),Z2022,Z3262⟩,⟨⟨Z591,Z4068,Z591,Z591⟩,Z1388,(R u101 Z2307 101),Z3510⟩,⟨⟨(R u71 Z739 71),(R Z4163 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1546,(R (R Z2458 u44 44) u64 64),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,Z774,Z1579,(R u114 Z2586 114)⟩,⟨⟨(R u71 Z320 71),Z3945,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z995 u28 28) u52 52),(R Z1841 u52 52),(R u121 Z3038 121)⟩,⟨⟨Z483,Z4017,Z483,Z483⟩,Z1201,(R (R Z2139 u41 41) u44 44),Z3333⟩,⟨⟨Z644,(R Z4095 u120 120),Z644,Z644⟩,Z1485,Z2349,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,Z799,Z1598,Z2753⟩,⟨⟨(R u71 Z361 71),Z3963,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1067,Z1905,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z519,Z4035,Z519,Z519⟩,(R u121 Z1280 121),Z2188,Z3397⟩,⟨⟨Z679,Z4114,Z679,Z679⟩,Z1509,Z2375,Z3644⟩⟩,⟨⟨⟨Z156,Z3904,Z156,Z156⟩,(R u65 Z851 65),Z1633,Z2806⟩,⟨⟨(R u65 Z422 65),(R Z3981 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1126,(R u101 Z1941 101),Z3211⟩,⟨⟨Z557,Z4054,Z557,Z557⟩,(R Z1338 u122 122),Z2253,Z3458⟩,⟨⟨Z705,(R Z4137 u124 124),Z705,Z705⟩,Z1533,Z2412,Z3707⟩⟩,⟨⟨⟨Z266,Z3924,Z266,Z266⟩,(R u114 Z910 114),(R u101 (R u65 Z1703 65) 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z455,Z3999,Z455,Z455⟩,(R u71 Z1172 71),Z2029,Z3300⟩,⟨⟨Z595,Z4072,Z595,Z595⟩,Z1392,(R u101 Z2316 101),Z3521⟩,⟨⟨(R u71 Z746 71),Z4167,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1554,Z2462,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,Z778,Z1583,(R u116 (R u115 Z2629 115) 116)⟩,⟨⟨(R u71 Z328 71),Z3949,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1028,(R u37 Z1876 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z487,Z4021,Z487,Z487⟩,(R (R Z1230 u84 84) u120 120),Z2150,Z3341⟩,⟨⟨(R Z651 u69 69),Z4099,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1496,Z2361,Z3596⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,Z803,Z1603,Z2768⟩,⟨⟨(R u71 Z365 71),Z3967,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),(R u37 Z1911 37),Z3192⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,Z1315,(R (R Z2195 u44 44) u59 59),Z3430⟩,⟨⟨Z685,Z4119,Z685,Z685⟩,Z1513,Z2382,Z3654⟩⟩,⟨⟨⟨Z160,Z3909,Z160,Z160⟩,Z865,Z1643,(R Z2829 u51 51)⟩,⟨⟨(R u65 Z430 65),(R Z3985 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1971 7) 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4058,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1358,(R (R Z2273 u100 100) u124 124),Z3469⟩,⟨⟨(R u7 Z716 7),(R Z4143 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1537,Z2430,Z3722⟩⟩,⟨⟨⟨Z284,(R Z3932 u120 120),Z284,Z284⟩,Z922,Z1730,(R u121 Z2940 121)⟩,⟨⟨Z467,Z4003,Z467,Z467⟩,Z1183,(R (R Z2058 u100 100) u120 120),(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z602,Z4078,Z602,Z602⟩,Z1426,Z2325,Z3528⟩,⟨Z758,Z1558,Z2475,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z765,Z1564,Z2483⟩,⟨⟨Z292,Z3938,Z292,Z292⟩,(R u115 Z958 115),(R Z1760 u100 100),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z476,Z4008,Z476,Z476⟩,Z1193,(R u121 Z2100 121),Z3321⟩,⟨⟨Z626,Z4084,Z626,Z626⟩,Z1447,Z2336,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,Z788,Z1589,(R u37 Z2716 37)⟩,⟨⟨Z334,(R Z3956 u120 120),Z334,Z334⟩,Z1051,(R u101 Z1892 101),(R u121 Z3142 121)⟩,⟨⟨Z499,Z4026,Z499,Z499⟩,(R u121 Z1268 121),Z2161,Z3384⟩,⟨⟨Z665,(R Z4105 u100 100),Z665,Z665⟩,Z1501,Z2368,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3897,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u1 Z817 1),Z1609,(R u114 Z2786 114)⟩,⟨⟨(R u1 Z389 1),Z3972,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1100,(R u101 Z1934 101),Z3200⟩,⟨⟨Z540,(R Z4047 u124 124),Z540,Z540⟩,Z1322,Z2217,Z3437⟩,⟨⟨Z696,Z4128,Z696,Z696⟩,Z1520,Z2392,Z3665⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z3915 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R Z889 u50 50),Z1655,(R Z2856 u120 120)⟩,⟨⟨Z443,(R Z3990 u84 84),Z443,Z443⟩,(R u7 Z1149 7),(R u101 (R u71 Z1999 71) 101),Z3259⟩,⟨⟨Z579,Z4065,Z579,Z579⟩,Z1372,(R u37 Z2291 37),Z3505⟩,⟨⟨Z728,Z4151,Z728,Z728⟩,Z1543,Z2437,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,Z771,Z1569,(R u116 (R u114 Z2579 114) 116)⟩,⟨⟨(R Z298 u69 69),Z3942,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z992 u28 28) u52 52),(R Z1813 u100 100),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z480,(R Z4014 u124 124),Z480,Z480⟩,Z1198,Z2112,Z3328⟩,⟨⟨Z635,Z4088,Z635,Z635⟩,Z1474,Z2344,Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,Z795,Z1594,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z343 7),(R Z3960 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1058,(R u101 Z1899 101),(R u121 Z3150 121)⟩,⟨⟨Z509,Z4032,Z509,Z509⟩,(R u121 Z1276 121),(R Z2168 u122 122),Z3390⟩,⟨⟨Z676,(R (R Z4111 u100 100) u124 124),Z676,Z676⟩,Z1505,Z2372,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z843 65),(R Z1630 u64 64),(R u114 Z2798 114)⟩,⟨⟨(R u65 Z415 65),Z3978,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1121,(R u101 Z1938 101),(R Z3207 u122 122)⟩,⟨⟨Z546,Z4051,Z546,Z546⟩,Z1331,Z2221,Z3446⟩,⟨⟨Z702,Z4132,Z702,Z702⟩,Z1530,Z2408,Z3675⟩⟩,⟨⟨⟨Z261,Z3920,Z261,Z261⟩,Z907,(R u37 (R u1 Z1672 1) 37),(R Z2882 u52 52)⟩,⟨⟨Z452,(R (R Z3996 u84 84) u124 124),Z452,Z452⟩,(R u71 Z1167 71),Z2023,Z3263⟩,⟨⟨Z592,Z4069,Z592,Z592⟩,Z1389,(R u101 Z2310 101),Z3512⟩,⟨⟨(R u71 Z740 71),(R Z4164 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1547,(R Z2459 u64 64),Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3831,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z775,Z1580,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨(R u71 Z321 71),Z3946,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z996 u28 28) u52 52),(R (R Z1842 u44 44) u52 52),(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨Z484,Z4018,Z484,Z484⟩,Z1202,Z2144,Z3335⟩,⟨⟨(R Z646 u69 69),(R Z4096 u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1490,Z2354,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,Z800,Z1600,Z2757⟩,⟨⟨(R u71 Z362 71),Z3964,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1070 u69 69),(R u37 Z1906 37),Z3186⟩,⟨⟨Z520,Z4037,Z520,Z520⟩,Z1282,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3405⟩,⟨⟨Z681,Z4115,Z681,Z681⟩,Z1510,Z2376,Z3645⟩⟩,⟨⟨⟨Z157,Z3906,Z157,Z157⟩,(R u65 Z854 65),Z1636,Z2808⟩,⟨⟨(R u65 Z424 65),(R Z3982 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1127,Z1957,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z567 u28 28),Z4055,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1339 u122 122),Z2256,Z3460⟩,⟨⟨(R u7 Z710 7),Z4138,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1534,Z2414,Z3708⟩⟩,⟨⟨⟨Z267,Z3925,Z267,Z267⟩,(R Z911 u84 84),Z1712,(R u121 Z2935 121)⟩,⟨⟨Z456,Z4000,Z456,Z456⟩,(R u71 Z1175 71),Z2030,Z3306⟩,⟨⟨Z596,(R Z4075 u120 120),Z596,Z596⟩,Z1393,(R u101 Z2317 101),Z3524⟩,⟨(R u71 Z748 71),Z1555,Z2464,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,Z779,Z1584,(R u116 (R u115 Z2630 115) 116)⟩,⟨⟨(R u71 Z330 71),Z3950,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1032,(R u37 (R Z1888 u5 5) 37),(R u121 Z3132 121)⟩,⟨⟨Z488,(R Z4022 u100 100),Z488,Z488⟩,(R (R Z1231 u84 84) u120 120),Z2152,Z3351⟩,⟨⟨Z652,Z4100,Z652,Z652⟩,Z1497,Z2362,Z3610⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,Z804,Z1604,Z2769⟩,⟨⟨(R u71 Z368 71),(R Z3968 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1076,(R u37 Z1914 37),Z3193⟩,⟨⟨Z526,Z4041,Z526,Z526⟩,Z1316,Z2198,Z3432⟩,⟨⟨Z686,(R Z4124 u120 120),Z686,Z686⟩,Z1514,Z2383,Z3656⟩⟩,⟨⟨⟨Z161,Z3910,Z161,Z161⟩,Z866,Z1644,(R Z2832 u51 51)⟩,⟨⟨(R u65 Z431 65),(R Z3986 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1973 7) 37),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4061 u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2274 u100 100) u124 124),Z3479⟩,⟨⟨(R u7 Z720 7),(R Z4144 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1538,Z2432,Z3724⟩⟩,⟨⟨⟨Z287,(R Z3933 u124 124),Z287,Z287⟩,(R Z940 u51 51),(R Z1737 u50 50),(R u121 Z2941 121)⟩,⟨⟨Z469,Z4004,Z469,Z469⟩,Z1186,(R (R Z2060 u100 100) u120 120),(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z605,(R Z4079 u100 100),Z605,Z605⟩,Z1432,Z2329,Z3534⟩,⟨Z759,Z1559,Z2477,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,Z768,Z1565,Z2484⟩,⟨⟨Z293,Z3939,Z293,Z293⟩,(R u115 Z961 115),Z1765,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z477,Z4009,Z477,Z477⟩,Z1194,(R u121 Z2102 121),Z3322⟩,⟨⟨Z628,Z4085,Z628,Z628⟩,(R (R Z1469 u25 25) u61 61),Z2340,Z3572⟩⟩,⟨⟨⟨Z61,Z3866,Z61,Z61⟩,Z790,Z1590,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z335 7),(R Z3957 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1053,(R u101 Z1895 101),(R u121 Z3143 121)⟩,⟨⟨Z500,Z4027,Z500,Z500⟩,(R u121 Z1270 121),(R Z2164 u122 122),Z3385⟩,⟨⟨Z670,(R Z4106 u100 100),Z670,Z670⟩,Z1502,Z2369,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3898,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u1 Z823 1),(R Z1627 u28 28),Z2788⟩,⟨⟨(R u1 Z392 1),Z3973,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1102,(R u101 Z1935 101),Z3204⟩,⟨⟨Z541,Z4048,Z541,Z541⟩,Z1325,Z2218,Z3439⟩,⟨⟨Z699,Z4129,Z699,Z699⟩,Z1527,Z2394,Z3668⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z3916 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,Z895,Z1657,Z2862⟩,⟨⟨Z444,(R Z3991 u84 84),Z444,Z444⟩,(R u71 Z1158 71),(R u101 (R u71 Z2000 71) 101),Z3260⟩,⟨⟨Z582,Z4066,Z582,Z582⟩,Z1373,(R (R Z2299 u41 41) u61 61),Z3508⟩,⟨⟨(R u71 Z733 71),Z4152,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1544,Z2444,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,Z772,Z1571,(R u116 (R u114 Z2580 114) 116)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3943,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z993 u52 52),Z1831,(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨Z481,Z4015,Z481,Z481⟩,Z1199,Z2117,Z3330⟩,⟨⟨Z637,Z4089,Z637,Z637⟩,Z1475,Z2345,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,Z796,Z1595,(R u101 Z2746 101)⟩,⟨⟨(R u7 Z344 7),Z3961,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1060,(R u101 Z1901 101),Z3155⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,(R u121 Z1277 121),(R Z2169 u122 122),Z3392⟩,⟨⟨Z677,(R Z4112 u100 100),Z677,Z677⟩,Z1506,Z2373,Z3632⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,(R u65 Z845 65),(R (R Z1631 u28 28) u64 64),Z2799⟩,⟨⟨(R u65 Z418 65),Z3979,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1123,(R u101 Z1939 101),(R Z3209 u122 122)⟩,⟨⟨Z547,Z4052,Z547,Z547⟩,(R Z1336 u122 122),Z2222,Z3449⟩,⟨⟨Z703,Z4133,Z703,Z703⟩,Z1531,Z2409,Z3689⟩⟩,⟨⟨⟨Z263,Z3921,Z263,Z263⟩,(R u114 Z908 114),(R u101 (R u65 Z1692 65) 101),(R Z2883 u64 64)⟩,⟨⟨Z453,(R Z3997 u84 84),Z453,Z453⟩,(R u71 Z1169 71),Z2025,Z3293⟩,⟨⟨Z593,Z4070,Z593,Z593⟩,Z1390,(R u101 Z2311 101),Z3514⟩,⟨⟨(R u71 Z742 71),(R Z4165 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1550,(R (R Z2460 u44 44) u64 64),Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3832,Z35,Z35⟩,Z776,Z1581,(R u116 (R u115 Z2626 115) 116)⟩,⟨⟨(R u71 Z322 71),Z3947,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1023,(R (R Z1843 u44 44) u52 52),(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨Z485,Z4019,Z485,Z485⟩,Z1210,Z2145,Z3337⟩,⟨⟨(R Z647 u69 69),(R Z4097 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1494,Z2356,Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,Z801,Z1601,Z2762⟩,⟨⟨(R u71 Z363 71),Z3965,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1072 u69 69),(R u37 Z1907 37),Z3187⟩,⟨⟨Z522,(R Z4038 u100 100),Z522,Z522⟩,Z1288,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3424⟩,⟨⟨Z682,Z4117,Z682,Z682⟩,Z1511,Z2377,Z3651⟩⟩,⟨⟨⟨Z158,Z3907,Z158,Z158⟩,(R Z859 u113 113),Z1639,Z2815⟩,⟨⟨(R u65 Z427 65),(R Z3983 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1128,Z1958,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4056,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1340 u122 122),Z2262,Z3465⟩,⟨⟨(R u7 Z713 7),Z4139,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1535,Z2418,Z3716⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3926,(R Z269 u5 5),(R Z269 u5 5)⟩,Z917,Z1725,(R u121 Z2937 121)⟩,⟨⟨Z457,Z4001,Z457,Z457⟩,Z1177,Z2031,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z598,(R Z4076 u124 124),Z598,Z598⟩,Z1421,(R u101 Z2320 101),Z3525⟩,⟨(R u71 Z749 71),Z1556,Z2467,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,Z780,Z1585,(R u115 (R Z2646 u113 113) 115)⟩,⟨⟨(R u71 Z331 71),Z3951,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1046 u5 5),(R u101 Z1889 101),(R u121 Z3136 121)⟩,⟨⟨Z493,Z4023,Z493,Z493⟩,(R (R Z1233 u84 84) u120 120),Z2154,Z3372⟩,⟨⟨Z653,Z4102,Z653,Z653⟩,Z1498,Z2365,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z809,Z1605,Z2773⟩,⟨⟨(R u71 Z369 71),Z3969,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1094,Z1931,Z3194⟩,⟨⟨Z529,Z4042,Z529,Z529⟩,Z1317,Z2201,Z3433⟩,⟨⟨Z687,(R Z4125 u120 120),Z687,Z687⟩,Z1515,Z2385,Z3658⟩⟩,⟨⟨⟨Z164,Z3912,Z164,Z164⟩,Z875,Z1648,(R u115 Z2843 115)⟩,⟨⟨Z436,(R (R Z3987 u84 84) u100 100),Z436,Z436⟩,(R u7 Z1145 7),(R u37 (R u7 Z1974 7) 37),Z3244⟩,⟨⟨Z573,(R Z4062 u124 124),Z573,Z573⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2275 u100 100) u124 124),Z3488⟩,⟨⟨(R u7 Z722 7),Z4145,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1539,Z2433,Z3735⟩⟩,⟨⟨⟨Z288,(R Z3934 u124 124),Z288,Z288⟩,(R Z943 u51 51),(R u114 Z1755 114),(R u121 Z2944 121)⟩,⟨⟨Z470,(R Z4005 u100 100),Z470,Z470⟩,Z1187,(R (R Z2062 u100 100) u120 120),Z3317⟩,⟨⟨Z609,(R Z4080 u100 100),Z609,Z609⟩,(R (R Z1442 u84 84) u124 124),Z2330,Z3563⟩,⟨Z761,Z1560,Z2478,Z3818⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
