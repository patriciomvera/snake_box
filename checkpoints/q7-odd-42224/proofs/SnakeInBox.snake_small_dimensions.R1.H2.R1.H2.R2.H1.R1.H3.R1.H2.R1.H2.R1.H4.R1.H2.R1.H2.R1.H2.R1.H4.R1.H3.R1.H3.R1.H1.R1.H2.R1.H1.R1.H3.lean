import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2262228 : Store4 := (node (node (node (node (node (lf 286725) (lf 104465886920854) (lf 7181475939) (lf 3482023)) (node (lf 1253525) (lf 4362575929) (lf 131957301805228) (lf 139648446742556)) (node (lf 12819112095) (lf 15906611405) (lf 17114710238) (lf 123158724870216)) (node (lf 1417261) (lf 123709622509769) (lf 3506487) (lf 1417261))) (node (node (lf 9740205138888510980100) (lf 103366643761306) (lf 108203214782563297027211302) (lf 3375485)) (node (lf 1253401) (lf 1613893) (lf 7584211025) (lf 102266795671606)) (node (lf 123708011454623) (lf 123709085556881) (lf 8389533793) (lf 1695864)) (node (lf 8707709976289488437388) (lf 122060556427418) (lf 3490121) (lf 8707709976289488437388))) (node (node (lf 112161730035853) (lf 12685107357) (lf 66527500738633) (lf 983047)) (node (lf 972865490711134344) (lf 126457663258823) (lf 974899) (lf 12482936890)) (node (lf 55528357404707) (lf 12544200348022960848916) (lf 3522821) (lf 14362280022)) (node (lf 35737416622125) (lf 1826911) (lf 3359063) (lf 35737416622125))) (node (node (lf 10805715081) (lf 140200686117047) (lf 68726792478821) (lf 10201563160)) (node (lf 85837127663781805736280084) (lf 1695949) (lf 8120901689) (lf 12885721152)) (node (lf 11879637129) (lf 48934106603545) (lf 3522841) (lf 15436054630)) (node (lf 3691405347) (lf 53332690051105) (lf 3506533) (lf 3691405347)))) (node (node (node (lf 4630585349) (lf 104465886920854) (lf 13134568226422340206660) (lf 3506547)) (node (lf 30238650343447) (lf 106115691421857) (lf 132507192090855) (lf 11543273516)) (node (lf 14966841503) (lf 647239) (lf 140203706269886) (lf 13422755912)) (node (lf 90671650296583557193433100) (lf 123159866687688) (lf 3440955) (lf 90671650296583557193433100))) (node (node (lf 13490135177) (lf 35738222026781) (lf 130857454854310) (lf 3506557)) (node (lf 84628054144109948558278664) (lf 55530236715013) (lf 132507192107185) (lf 12214501430)) (node (lf 106113677893777) (lf 132506252353681) (lf 8121098305) (lf 17047347326)) (node (lf 4228243495) (lf 68725718605853) (lf 3342667) (lf 4228243495))) (node (node (lf 9961593105864873607174) (lf 12684992669) (lf 15638257865) (lf 94568200896536)) (node (lf 50031738724379) (lf 57729259970569) (lf 811091) (lf 126456320278586)) (node (lf 1368103) (lf 103367511432038939215151126) (lf 3293449) (lf 126458870415456)) (node (lf 16174686383) (lf 123710025195735) (lf 3539287) (lf 16174686383))) (node (node (lf 14027202705) (lf 140200551866543) (lf 62129722662957) (lf 102265050841116)) (node (lf 121506572181645) (lf 1925327) (lf 8389615675) (lf 12885917760)) (node (lf 96768164659336) (lf 66526426882121) (lf 3391779) (lf 139654083887216)) (node (lf 1548437) (lf 123710025212065) (lf 3457383) (lf 1548437)))) (node (node (node (lf 73735) (lf 66524816023577) (lf 13134568226422339960868) (lf 3408249)) (node (lf 12282175639) (lf 106115624304800) (lf 132507192058031) (lf 117659287601196)) (node (lf 35736342749209) (lf 1695943) (lf 8523849793) (lf 1695828)) (node (lf 90673421238059478307602444) (lf 6241869907) (lf 3522881) (lf 90673421238059478307602444))) (node (node (lf 24740957888517) (lf 68723570860061) (lf 1908841) (lf 3408255)) (node (lf 84628054252200188107194376) (lf 1638597) (lf 132507057660081) (lf 126456051843126)) (node (lf 123705863905425) (lf 6107603027) (lf 3227907) (lf 15435874388)) (node (lf 16040468655) (lf 68725987057693) (lf 3342673) (lf 16040468655))) (node (node (lf 1695903) (lf 34638576148511) (lf 7315742763) (lf 109961363914776)) (node (lf 14698127515) (lf 8560262142083443769540) (lf 8523817079) (lf 139650460008506)) (node (lf 10846928735012479320070) (lf 122060287959238) (lf 3211535) (lf 139653010145376)) (node (lf 16174686381) (lf 140202833862815) (lf 3277151) (lf 16174686381))) (node (node (lf 1269911) (lf 7084410014100092207262) (lf 68726792429613) (lf 10469670940)) (node (lf 8117414157133615939732) (lf 7315497029) (lf 8389615725) (lf 14362001475)) (node (lf 127555161325704) (lf 66526963769429) (lf 3227943) (lf 127555161325704)) (node (lf 34638307581975) (lf 123709890961617) (lf 3441003) (lf 34638307581975)))) (node (node (node (lf 1122313) (lf 94905178124558541550600218) (lf 56631493189671) (lf 3506553)) (node (lf 118209782161559) (lf 565315) (lf 8855513644349823500462) (lf 131952938975276)) (node (lf 106113677910173) (lf 53331750395977) (lf 8523620417) (lf 15435874383)) (node (lf 6936768500368374268044) (lf 104576584825608357357961242) (lf 3260743) (lf 6936768500368374268044))) (node (node (lf 112710479126669) (lf 68723570745373) (lf 62129454243913) (lf 14362001415)) (node (lf 119307817394313) (lf 98530627489893313900199942) (lf 1085498367650955440) (lf 139650191573046)) (node (lf 2886000675) (lf 46734814781461) (lf 3350935) (lf 17046683732)) (node (lf 16040452263) (lf 68725718491165) (lf 3424597) (lf 16040452263))) (node (node (lf 3288473609) (lf 106115691405471) (lf 16040960235) (lf 10201366552)) (node (lf 18143888236557) (lf 647245) (lf 8523800679) (lf 13893107776)) (node (lf 126456052433063) (lf 122060220711062) (lf 3375385) (lf 1015908)) (node (lf 16174817457) (lf 8265145767599913156766) (lf 3375461) (lf 16174817457))) (node (node (lf 46731190542357) (lf 1581121) (lf 132507057873069) (lf 126454307012636)) (node (lf 6375596059) (lf 15906513101) (lf 14020088513050138345532) (lf 1015875)) (node (lf 32438613270563) (lf 66526426865689) (lf 3178801) (lf 32438613270563)) (node (lf 93696104703966975552176150) (lf 1013431976714698912) (lf 3285391) (lf 93696104703966975552176150))))) (node (node (node (node (lf 1161964990027055108) (lf 12752183462) (lf 6778806307) (lf 3359091)) (node (lf 1286293) (lf 4362543153) (lf 1957999) (lf 100067101294636)) (node (lf 12819095707) (lf 14832738445) (lf 17114710206) (lf 13422592072)) (node (lf 59926403964965) (lf 123709622509721) (lf 3522871) (lf 59926403964965))) (node (node (lf 10268844169) (lf 104466155389082) (lf 131407277777063) (lf 3391869)) (node (lf 18143619768341) (lf 55530505183301) (lf 111225344864161882050265136) (lf 105565330604086)) (node (lf 88521223381137) (lf 132506252353737) (lf 8389533761) (lf 1015887)) (node (lf 1433647) (lf 1810525) (lf 3195211) (lf 1433647))) (node (node (lf 647185) (lf 103916399599773) (lf 66528037642313) (lf 1015815)) (node (lf 972865490711117960) (lf 126458200178887) (lf 1007715) (lf 117660227125306)) (node (lf 55528357404677) (lf 12544200349672429617172) (lf 3547567) (lf 14362312790)) (node (lf 11216124826914795126800) (lf 53332690034775) (lf 3408215) (lf 11216124826914795126800))) (node (node (lf 14026940553) (lf 140200686117039) (lf 59930565189677) (lf 139648178307096)) (node (lf 85837127663780156267462668) (lf 1794253) (lf 13872496543862660726840) (lf 126456722931776)) (node (lf 15637733513) (lf 53332287348809) (lf 3277083) (lf 139653412798566)) (node (lf 3959840803) (lf 106389051217826615441096736) (lf 3539301) (lf 3959840803)))) (node (node (node (lf 2483200005) (lf 35737953558553) (lf 13134568226422340206628) (lf 3539315)) (node (lf 47830836387863) (lf 106115557105825) (lf 140203907735787) (lf 109962706092076)) (node (lf 8191210140627843104918) (lf 778319) (lf 8523849849) (lf 13422788680)) (node (lf 90673421238059478307651620) (lf 119311374549144) (lf 3522875) (lf 90673421238059478307651620))) (node (node (lf 109961364504713) (lf 68723839311931) (lf 1071984270166769830) (lf 3539325)) (node (lf 84628054252200188107210772) (lf 55531042086981) (lf 132507192074417) (lf 117659958689846)) (node (lf 123705863938193) (lf 8265082710607389065360) (lf 8120967233) (lf 14362001492)) (node (lf 7449468967) (lf 53332555767885) (lf 3440973) (lf 7449468967))) (node (node (lf 1302673) (lf 1564735) (lf 16175145161) (lf 100065759117336)) (node (lf 1270046982769180699) (lf 99135754527527676485877828) (lf 811059) (lf 131953878499386)) (node (lf 56628003266595) (lf 103367511405016791359471638) (lf 3326217) (lf 131956428636256)) (node (lf 132504104607919) (lf 140202833862875) (lf 3359067) (lf 132504104607919))) (node (node (lf 7674638256168252833928) (lf 140200551866527) (lf 68727060930637) (lf 105563585773596)) (node (lf 121508719730837) (lf 1925339) (lf 8523833403) (lf 139650862661696)) (node (lf 127555161342116) (lf 48934106505241) (lf 3522851) (lf 1015928)) (node (lf 12617810068) (lf 123710025179345) (lf 3506535) (lf 12617810068)))) (node (node (node (lf 188423) (lf 94902964506261946789871642) (lf 1892455) (lf 3424633)) (node (lf 14429659287) (lf 869299194305052832) (lf 140203907735727) (lf 123156845821996)) (node (lf 35736342732825) (lf 1827023) (lf 8523817073) (lf 14362001487)) (node (lf 95119232770189) (lf 6241869851) (lf 3547567) (lf 95119232770189))) (node (node (lf 42334217805837) (lf 35738221912093) (lf 66527500755045) (lf 11543085063)) (node (lf 119307280507017) (lf 1671365) (lf 1085498367919587536) (lf 131953610063926)) (node (lf 123708011454617) (lf 6107619411) (lf 3252619) (lf 16107044948)) (node (lf 11745452199) (lf 68725718556749) (lf 3227987) (lf 11745452199))) (node (node (lf 1695919) (lf 69823216705591) (lf 7449960547) (lf 10201235480)) (node (lf 120409073885339) (lf 8560226109437932765320) (lf 8121147495) (lf 12885450816)) (node (lf 12282355879) (lf 999917878962077846) (lf 3244303) (lf 15435874404)) (node (lf 106114751766673) (lf 140202699612375) (lf 3318163) (lf 106114751766673))) (node (node (lf 10335994004) (lf 9371810785588751548590) (lf 59930162339885) (lf 117658213859356)) (node (lf 8117414157133615939724) (lf 100344827939109294114897932) (lf 68727732019293) (lf 15033172035)) (node (lf 1400875) (lf 53332287332377) (lf 3309863) (lf 1400875)) (node (lf 93694038668630720082395158) (lf 123709890896033) (lf 3309933) (lf 93694038668630720082395158)))) (node (node (node (lf 40133852209157) (lf 94905178115550791936065562) (lf 108203214782563847118798918) (lf 3539321)) (node (lf 12282224791) (lf 581699) (lf 9372022478413690945710) (lf 11543707692)) (node (lf 123705863954589) (lf 53331750363153) (lf 8389599345) (lf 16107044943)) (node (lf 8707709976289488486564) (lf 14967087323) (lf 3375433) (lf 8707709976289488486564))) (node (node (lf 112711552966797) (lf 12953559227) (lf 66527500755017) (lf 15033171975)) (node (lf 720660063086346376) (lf 98531217785703672605851654) (lf 1085497268139327664) (lf 105565599039546)) (node (lf 6644129827) (lf 12544200349672429731908) (lf 3416479) (lf 14362116182)) (node (lf 16040583343) (lf 123709890977949) (lf 3473749) (lf 16040583343))) (node (node (lf 5435957257) (lf 140200686117051) (lf 15906726059) (lf 126454038577176)) (node (lf 15944730714125) (lf 745551) (lf 7986798679) (lf 12885590080)) (node (lf 11879637157) (lf 1777753) (lf 3408153) (lf 17046683748)) (node (lf 16174686353) (lf 9371954918371161129118) (lf 3391845) (lf 16174686353))) (node (node (lf 46730922074117) (lf 4362592317) (lf 132507057627309) (lf 131951865233436)) (node (lf 6375596055) (lf 14027432077) (lf 2089087) (lf 13422420040)) (node (lf 58827831877675) (lf 66526963769417) (lf 3211569) (lf 58827831877675)) (node (lf 93696104730989123407757334) (lf 1013431976446263456) (lf 3309935) (lf 93696104730989123407757334))))) (node (node (node (node (lf 872488965) (lf 12752183446) (lf 7181492323) (lf 3391859)) (node (lf 10537345173) (lf 96716463925156082222497824) (lf 61030076833839) (lf 102266124582956)) (node (lf 12819095703) (lf 15906480269) (lf 17114579134) (lf 126457259802696)) (node (lf 59927477723173) (lf 119311441666201) (lf 3359035) (lf 59927477723173))) (node (node (lf 110511187435657) (lf 1548349) (lf 131407143297191) (lf 3416479)) (node (lf 31337759285257) (lf 55531042054213) (lf 132507192107241) (lf 109963377180726)) (node (lf 106113677893785) (lf 123709085524113) (lf 8389402689) (lf 1695868)) (node (lf 3288719399) (lf 68725718605909) (lf 3244363) (lf 3288719399))) (node (node (lf 647199) (lf 12953559213) (lf 132506789404873) (lf 17046683655)) (node (lf 1269787) (lf 1646665) (lf 1007699) (lf 123157785346106)) (node (lf 1315075282931302404) (lf 1761367) (lf 3178761) (lf 139652339056726)) (node (lf 106114751783085) (lf 105785658228184424664121374) (lf 3473751) (lf 106114751783085))) (node (node (lf 11879587985) (lf 140200686117023) (lf 68726792478765) (lf 94568469331996)) (node (lf 85837127663781805736230924) (lf 1925325) (lf 8523849851) (lf 131954281152576)) (node (lf 11879620745) (lf 66526963769431) (lf 3440925) (lf 16107110512)) (node (lf 12684927125) (lf 123710025212121) (lf 3359079) (lf 12684927125)))) (node (node (node (lf 4630683653) (lf 66524816023607) (lf 13134550210374361710628) (lf 3252619)) (node (lf 47832447000599) (lf 869299194305052832) (lf 132507192090799) (lf 13892943916)) (node (lf 1318945) (lf 909391) (lf 8523849841) (lf 139651399532616)) (node (lf 90673421238059478307651596) (lf 1794139) (lf 3350935) (lf 90673421238059478307651596))) (node (node (lf 1155085) (lf 33539064438813) (lf 127558852591782) (lf 3359103)) (node (lf 84628054252196339615170568) (lf 55531042021381) (lf 132507191877809) (lf 123157516910646)) (node (lf 123708011454621) (lf 8855378520966094717072) (lf 7584096321) (lf 15033172052)) (node (lf 7449600047) (lf 68725987057749) (lf 3178833) (lf 7449600047))) (node (node (lf 1433745) (lf 35738356244535) (lf 1925227) (lf 102264782405656)) (node (lf 10671595675) (lf 99135754527523827993837576) (lf 679987) (lf 12483231802)) (node (lf 56628540137507) (lf 103367511432038939215052822) (lf 3244301) (lf 15033368672)) (node (lf 12953460909) (lf 140202833862871) (lf 3490139) (lf 12953460909))) (node (node (lf 1237141) (lf 140200551833775) (lf 68727060930605) (lf 109961632350236)) (node (lf 6936696433977169445004) (lf 128657491869900) (lf 8255266875) (lf 13422362691)) (node (lf 127554490237064) (lf 66526426882073) (lf 3227941) (lf 17046683768)) (node (lf 31339772698647) (lf 123710025179297) (lf 3539303) (lf 31339772698647)))) (node (node (node (lf 319495) (lf 94905178124558541550665770) (lf 57731273482311) (lf 3449251)) (node (lf 100615985504407) (lf 106115624206496) (lf 140203773485287) (lf 11543543852)) (node (lf 53328528777241) (lf 1958095) (lf 8523817057) (lf 15033172047)) (node (lf 130304812884133) (lf 6376087579) (lf 3211591) (lf 130304812884133))) (node (node (lf 9887797121270329483268) (lf 68723839311917) (lf 57731273498697) (lf 13422362631)) (node (lf 88520954912905) (lf 1630279) (lf 1085498367919587504) (lf 12214796342)) (node (lf 123708011454609) (lf 12470404365078758056002) (lf 3260675) (lf 983124)) (node (lf 12819226795) (lf 51132995575837) (lf 3375445) (lf 12819226795))) (node (node (lf 113261375897744) (lf 106115691405495) (lf 7181459499) (lf 117657945423896)) (node (lf 981886983952629915) (lf 8560262142083443769480) (lf 8121147479) (lf 109964048269376)) (node (lf 15503581351) (lf 122060287959190) (lf 3293455) (lf 16107044964)) (node (lf 132504104607917) (lf 140202699612319) (lf 3490145) (lf 132504104607917))) (node (node (lf 1220629) (lf 9371810785588751548574) (lf 68726792233005) (lf 123155772080156)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 8389501021) (lf 819267)) (node (lf 32438747504683) (lf 66526426865737) (lf 3326247) (lf 32438747504683)) (node (lf 93696104730989123407855654) (lf 1013431976714764496) (lf 3162479) (lf 93696104730989123407855654)))) (node (node (node (lf 40133852274697) (lf 105015911211163) (lf 108203214782563847118798886) (lf 3187075)) (node (lf 14429905047) (lf 680003) (lf 1974385) (lf 11543740460)) (node (lf 106113677910169) (lf 101553901350691461298487312) (lf 8389599329) (lf 16107823216)) (node (lf 8707655931444491223180) (lf 14832853147) (lf 3408201) (lf 8707655931444491223180))) (node (node (lf 112160656195725) (lf 106115557187757) (lf 66528037642341) (lf 819207)) (node (lf 972865490711134356) (lf 127008023060679) (lf 974947) (lf 109963645616186)) (node (lf 87650737709102135901454371) (lf 12544200349672429731860) (lf 3490053) (lf 126458199326806)) (node (lf 8781505959783715651750) (lf 123709890863261) (lf 3490133) (lf 8781505959783715651750))) (node (node (lf 9731940489) (lf 106115691372719) (lf 130857723322538) (lf 131951596797976)) (node (lf 51129237069845) (lf 876623) (lf 7986798647) (lf 117660629778496)) (node (lf 11208532105) (lf 48934106603593) (lf 3473689) (lf 131956831289446)) (node (lf 132504104607889) (lf 9371950412022486253726) (lf 3424613) (lf 132504104607889))) (node (node (lf 46731190509573) (lf 4362592313) (lf 131957302050988) (lf 10469965852)) (node (lf 10805829787) (lf 14832738501) (lf 115457101795695841518534718) (lf 13422461000)) (node (lf 128654538801323) (lf 66526963769369) (lf 3359031) (lf 128654538801323)) (node (lf 93696104730988573316399126) (lf 1013430876934635680) (lf 3342703) (lf 93696104730988573316399126))))) (node (node (node (node (lf 2483101701) (lf 12282282134) (lf 59930430972003) (lf 3424627)) (node (lf 1237015) (lf 106115691421873) (lf 110621361578709332567638062) (lf 105564659515436)) (node (lf 14966579351) (lf 663631) (lf 140203706269886) (lf 131954818023496)) (node (lf 59926403915789) (lf 123709622395033) (lf 3391803) (lf 59926403915789))) (node (node (lf 13490069641) (lf 35738222026797) (lf 130857454854342) (lf 3441021)) (node (lf 48930482233353) (lf 46734143692805) (lf 132507192107217) (lf 13893025846)) (node (lf 123705863938201) (lf 132505178546321) (lf 8121098337) (lf 17046683727)) (node (lf 7449485359) (lf 51133398294557) (lf 3293515) (lf 7449485359))) (node (node (lf 647215) (lf 12953559197) (lf 16175145191) (lf 85772107743256)) (node (lf 32437673631771) (lf 57729259986953) (lf 1007667) (lf 12483067962)) (node (lf 1417381) (lf 103367511432038939215151174) (lf 3211529) (lf 15033204832)) (node (lf 12953460911) (lf 105785658223678075989245982) (lf 3490135) (lf 12953460911))) (node (node (lf 14027071633) (lf 140200551866551) (lf 68727060930661) (lf 100066027552796)) (node (lf 121508719730843) (lf 1794255) (lf 8389615707) (lf 12885884992)) (node (lf 15637717129) (lf 53332287348761) (lf 3522845) (lf 16107143280)) (node (lf 1548453) (lf 123710025212113) (lf 3408231) (lf 1548453)))) (node (node (node (lf 78582687194285503361908741) (lf 66524279136281) (lf 13134568224772871192612) (lf 3375481)) (node (lf 10671562903) (lf 106115624304816) (lf 140203907735783) (lf 11543412780)) (node (lf 18144022470681) (lf 1712335) (lf 8523849825) (lf 688207)) (node (lf 90673421238057828838834188) (lf 6376104027) (lf 3440961) (lf 90673421238057828838834188))) (node (node (lf 24740957921293) (lf 68723570860077) (lf 130857387475110) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 13691846853) (lf 132507057856721) (lf 12214632502)) (node (lf 106113677861009) (lf 5839167571) (lf 3195139) (lf 819284)) (node (lf 12819243183) (lf 53332555767837) (lf 3211601) (lf 12819243183))) (node (node (lf 1433759) (lf 34638576148527) (lf 7449976939) (lf 105563317338136)) (node (lf 12550643867) (lf 99135754527527676485861384) (lf 13651140118577370775602) (lf 12483264570)) (node (lf 56628540203047) (lf 122610110881991) (lf 3162383) (lf 15033401440)) (node (lf 11879686289) (lf 123710025162911) (lf 3211615) (lf 11879686289))) (node (node (lf 1269909) (lf 140200551833759) (lf 68726792429645) (lf 13892812828)) (node (lf 8117288054694580748428) (lf 6241755205) (lf 8255135803) (lf 688195)) (node (lf 127555161342088) (lf 53332287332425) (lf 3211559) (lf 17046683772)) (node (lf 30239992635415) (lf 123710025113761) (lf 3359083) (lf 30239992635415)))) (node (node (node (lf 581639) (lf 94905178124558541550665754) (lf 57731273252903) (lf 3473785)) (node (lf 118208171548823) (lf 106115489988768) (lf 140203773452463) (lf 126455380754476)) (node (lf 35736342700049) (lf 1712209) (lf 8523817025) (lf 819279)) (node (lf 130303739076749) (lf 6107586587) (lf 3227975) (lf 130303739076749))) (node (node (lf 95118293082253) (lf 68723839311901) (lf 66528037642343) (lf 688135)) (node (lf 119307280490633) (lf 56630687899719) (lf 1085498367919390896) (lf 12214829110)) (node (lf 2617548835) (lf 51132995625029) (lf 3326211) (lf 1015892)) (node (lf 12819226791) (lf 68725718556701) (lf 3391829) (lf 12819226791))) (node (node (lf 1187857) (lf 106115691405487) (lf 109412288176133265261609002) (lf 123155503644696)) (node (lf 1286173) (lf 8560262142083443753096) (lf 8121147447) (lf 12885549120)) (node (lf 15503646887) (lf 118761685827734) (lf 3326223) (lf 983140)) (node (lf 12953460881) (lf 140202699579551) (lf 3514795) (lf 12953460881))) (node (node (lf 15944596496389) (lf 9371806279240076607646) (lf 110016382146554406048989228) (lf 10469802012)) (node (lf 2080595991) (lf 14832771277) (lf 8389500989) (lf 983107)) (node (lf 58827026571307) (lf 48933972287513) (lf 3522861) (lf 58827026571307)) (node (lf 93696104730989123407855638) (lf 1013431976714764448) (lf 3244399) (lf 93696104730989123407855638)))) (node (node (node (lf 9739988966106397196292) (lf 104466222637210) (lf 108203214755541699262988326) (lf 3219847)) (node (lf 118209782210711) (lf 811075) (lf 62129856946257) (lf 139649520484396)) (node (lf 123705863954585) (lf 132506252353741) (lf 8389599297) (lf 983119)) (node (lf 8707709976289488486540) (lf 14967070875) (lf 3457353) (lf 8707709976289488486540))) (node (node (lf 112161729937549) (lf 12685107373) (lf 62129454227529) (lf 15435874311)) (node (lf 972861642219094152) (lf 117661570236615) (lf 974931) (lf 13893058618)) (node (lf 1351717) (lf 12544182333624451366932) (lf 3514795) (lf 131955757547606)) (node (lf 1450033) (lf 121510666272924) (lf 3539285) (lf 1450033))) (node (node (lf 10805715085) (lf 106115691372703) (lf 1941613) (lf 10201530392)) (node (lf 51129237020685) (lf 12175328519692063703106) (lf 7986667575) (lf 123158187999296)) (node (lf 15637733541) (lf 66526426882133) (lf 3490073) (lf 15436021862)) (node (lf 3959873587) (lf 1843297) (lf 3457381) (lf 3959873587))) (node (node (lf 10537345173) (lf 4362592289) (lf 130307833036972) (lf 10469998620)) (node (lf 10805829783) (lf 15906480325) (lf 140203773386943) (lf 117661166649416)) (node (lf 128655344124075) (lf 66526426767385) (lf 3408183) (lf 128655344124075)) (node (lf 105015642742935) (lf 6913040483) (lf 3457393) (lf 105015642742935))))))
set_option maxRecDepth 524288 in
private def p2262228 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20f207ec35f0b6d014602880fc909f0d84448484d889621323f4c1330fd11e9635f87a488a710cc2294151802a054219ac29d0669121e1868486878f0c2c1e343c586160f12010c0110041007e008801e8577005c15d42b9802e0ae218ec3070639200e223884e89330c54401432d861e0cb2195c30f06550f6e18a849886270c4c1ed43dd86260f721ecc31307b1126e18a849a912b0ffc20e489384c20a52448c32f011a0d22297c52f00051f3630b87890821162e2c9858a8b0b18bc2c2406580ca1f32447c62709f1223604e82048f330f34191838107e912b6256850684eb18bc3cc427384ea013c139479b8f36215a445c35f06f21952444c09f0409221e10181530f29221628d850b0ed1220e24984b6910300a4061487f8916140a17bc2f7060212da43ec44109c521ee24784b490f30134025827690b3216436145db89a2176a43bc37106f2195a355c4d509ae1aaa3d2c7a50cd121d6222848f09710efe06b83be90e7122c23c84b690b30e0442c487187d204d43ca87e70926141a437c08703f121b62648339081921ae0bd821490d30cbc19e47e5840a080c04a87e490cf024405d486582a6080a431c4b909760c0422c82ec90471344411486185fa0bdc16847c585220a5c08287c490bf097c12e805490b30f341fd832510b120463f3881090bb075c3e2485b84da09bc02a48598fce141242bc02300d51e16172878490ab0c5418784b890a70cbc1a5446d88e211b43aa485182aa125c214484f82aa1244214484d83b6212e013816e9093123c222842887870ccc1e18346908f021c1a547af8f5e0cea422c48f084d02d603080b5005516a62d482de8f97081c10281b70f95210e12381ea90830cbc1ae82a5067e177c204483f898a0cf241ec0890a6520ee0a482068f5b0a943d64839899a0cf23fbc4f90fee0cf241bc08d09be07da2b0c2b7083d07160e981c500a9150e2a185608aa31544024483587fe106a419c09300e520c630784e2905f055c101482d8a561d422dbc4d5065e138c3d7833c8a7716dc29d861109c612f425f840d0bbe0cfa415c09d040d176e26b86b88b4b169416f45b78b6e176c415479f8f3e16da3d6c3ff0811180e1ff832f09b60cfc3d685b50c5e180a1f0c3e1015520961d7882490571034264833e904b0dbc412482987820f8a413c2a50f71209615283429047134c3b1482189a60dd440fc43b09c520760ec84ba903706cc0bf455f8bae157a40cc4f90986102a3cec11f0f39205e04c82068b8318bc2e0481584aa087a3c1c12f03ae0a52337c7830cde19b422086768fd70f34280466f8fd619d43c184310cde19fc28d850b0a3e19ec340866b0646204c33c84330ced204e24784b903960994408c3d10a0d1f6e09081350fb5201624484268393072402a442d82ae10b23c1c7830fd619d23c1c78309aa19cc269867909a21a0440283cd0cf6123c28047838f061a04407c50b0cfd203622584ba8f07138c3c1867306be19c20e5c1dd039601523c1c7830cea0dc4338480b864e0152404c09306a91e0e1e68783100a19ea3c1c783100f19ac28f867e8f070d6c33785010a0a124c132878300a9201628d867e900701940d8805488a70ffc205444f889e114c2044801865e0d223ffc2cd00b60b2a3fec4eb04291fee24981c909711fe60dc81b102dd1fde31385b98c2a16e23fac1b702dd168e2d182de8fe708fc10f4227844e1b3a3f8c74f046a1a4a3f7c52b0e9d1f86134826b00a909661e6850484af095c12c40fd81fa087c11081010fc11fb613382048fd7147433f47e986460e1c1fe47e784c6099402a47e582a601523f1c1c902dd1f860da80548fbf051c0e881708fbb09bc102416d82ae05b23edc49300a916662fc85988fb30acc3ebc2ff09751f5604080ba8fa71e3c20f45658b7218542b247d187fe10cc20647bf828e09143df425984b201522efc5df0c0216ea3e7c5210ed51f260a987c88f9b06bc3e5c10100a91f2612e82008f8f071c0a9816e8acf150c2b3477b8ef6176a3e2c1c700a91f0e31285da8f83096c10f47bf810207aa3dec239045a1b3a3ddc35f0f730cbc19f47b7875e0dc41a147b58f6a07340e886e48f6b1a1c0ec86988f6707340a381688f63184427147af8f0e18423d6c32f099d177630a85dc8f57076425c457d8afa18bc2ac47a980920b7c2a8861f0b4517562eb85d48b07150c2c1462d8c5e18b2309c6150c251e9e2f2860e8f4b0ef41dd82ec8f470db437f47a1846a1b523cfc6250ab51e7609880548f0309843c0479b860601023ccc603099d1e5e3cb82948aaf076408e82948a73012429c85568f2f047409780548f2b048409a80548f0309940ec805500461e022dec1db004605ba29fc53f0b79188e31286228f270ca41fc47918f1a183a3c7c5d90bcb18bc2f2478d8c5e15f23c5c091040d153607280e10062031c299c003009214bc30f8550806b039401a854d0a63000c29985308f1318042ef45918a8616423c3c6250b6d1e1617583be8f070ca409a83fa8f0305640b7477f8652076c25c477d85be16a429bc0030a7214da3bdc6250c211de60e884b48af301240e1854f0c3a15e23bbc51d0e15067e121821d033d046e095811b00a91dd6223815702dd1dce35e86c70d821dc6152833a86cb0d941be8654886f1dc43a984370ea91dc621e84330eb9) (ReplayFast.packedGroup 6 0xc6c167492f83da107a496c2a305521df2495c2a5081924a610381050405249e21a83ff0c110cae25a84b905f2019c195454f83be0ffc26e814d02f2050420f854f0bcd24961a589238b8e133a490c297051e098c409491f865e0edc03c87f6923b171c2f0491b89f2189c2dc85dd115d0d3e422848f057e0d3c280491987760e82250c2a507fe1eb42ec86090bca128420d491782a609b4101491589d21fda489c2d312230bfc159490f84aa0a3a483c85f120d243612481ea920f241c02a490b88b2126a484c2b305a1241e04d8204920b00a40b84903804e05c2480c3cb0a0923fe1db886891fb1b44118868091f708b410b48f984c20a3a47bc33f0992102223bc14902d110062008476901721d42478327101523d615283750a75221e04a80c0834f030c07f80be834b069c0d2841c82ff06840cc847902fd204e0948812910707640b54839891210a2409c11900a9204604181ea90171f9c28147db864612e23d2c8750d7e202a3cbc125052d1afe24785010212140a255c6cd0a161b4428d86cb0d7e147436284ab08be147c3cb86bb03b20a543ed879507de220a3cbc6bb0d7e098c3ca86c7114623d2255c4ab0d811dce22584b88d43114c2c6c77b09c512ae366851f0d76146c36581d909561b3428586d10a3e1aec28d86cb0a3a1b14350858c8d7b009c16946a187a21afc35084b9092613fc3ca82948d431afc19487e700aa17e624985028b1b12ac366850b0da2147c35d851b0d96147436286bf0b1a17e419487e70fb517e6366850b0da2147c35d851b0d96147436286bf102612e436482c10916124c3ca83f907f60e8c3d285f90496098435085cb0d9a134c35e83750c9a0e2c03c820f06b22084043860f0c221e343c3883903ed17e63cb82590715163625586cd0a161b4428f86bb0a361b2c28e86c50d7e0c8c25c848b09261e5431783fb074616343d2835b070e0cbc326807910d21fdc2da84c70f1a17043ed86cd04c21a8410785f889571b3428586d10a3e1aec28d86cb0a3a1b1435f84ab0ee6112c35e44ab83ba072c25588108ee71b3428e86c50a361b2c28f86bb110e19340998297048e19a41db86cd06ea0b1421884470d8e1b243d685e10bba14fc3138773098a13e2443c6cd0a161b4428f86bb0a361b2c28e88870d891f6e14a87db0a0d221e21886cd0d7e076422386c70d921eb43e186111042083c3508261110d23d6238868491e704b414b455d8f121572478c4cd069523be26e808d056e214a476c07b0a5d18262048609059523ae2f388e98f0e0cea473c5ab0b7522ce1e088b291cb03fc10248e382ae0b0a470c09d06b122fe45f834c91bf01b41ab48dd85fa0aca46dc157040d2366060806d0185235e197834691ab0b2c20d85e50b35234e264841a91a3179420d48cf825223360eb829691970cbc19e834711931e1c2e148c78812177e2ef833a918b044c19e879f0155230e1a483db0155230608a80aa917f171c2f548b39166140245ec56b0c4d06ce25f832f083e14bc2ca82b882fb06cc0be48bb819e087a456c837115a0c420e4c1db0391221e443829491730c8c16b48b786661df2299c08b0a6522d60f0852e90ff099c43f48b38906106a458c1d5048a0a5a457c40909920cea451c245114522b62e385808f730d843dc486986c221a2455c0c7021e0382454c6270b720d0a453c6270b720cea452c7510e1a1d14191838107f9228e148829703a61f9a450c1e3080615a244fc401081109460ef808904a117ce245850088ef1694201853085bf11dc16f85f2913b0cc419d489b86fe1bf244cc247048a199244bc0830ce9224614e82990675218e38b86f50c7a1ea230ac2970c2a0a4242cc1170a79094612881f690ab0984101484f84c208123d1c72505d91c4638882ec8f030c7c1fc462f86460fe230fc08704090bc6178834285df168c19e82ef067d0e6619880c9074e187c1cc4625853a0a6419f461f86620e3c19e461d867e0ab4297461584be072a306c149010e0822008c013002202b2305c2cd081a18263e1859c8c0f178c20646058d4e0bb21edc5c10ab106c60d883da8c030ffc20f45ff8db20bb22fcc8370622092c2fac3c10a0917c60ba8532854f0a9c1a145ef8b02171c1a545e9892a109a121c243006e06622ebc32907f9174e19484ba8b9b17343d186508b9b0da41bf8654804b0094193806a8b97098c3c0458d8d7e2162188c4df109d0b0e18882c2857f0c4415f42c186220b0215dc30905750ae618482b885770a6c15d42b985360ae22bac58d0ae9152e2c6854a85bf174c16f40498ba601222a4c5d30a91000e2fc8002866b183419a45718c1a15c22b6c60d0ad9165e30685968b47187c2d1452f8c3e14ba2a0c61d0a81164e30e85f4827b164c09e400f8b26003a2bbc5930aed15ae30a856a8ad318942b4454f8c4a153a2c3c6250b0d154e2eb85528a6b175c29a45c78bae171a2d0c5d70b4116ce30085fe8b5718042f4459f8c02167a2aac62f0aa90e663178398899f182426745a78c16133a2b5c607099d15a630284ce88af17c422b45558bde115a1ccc5cb0731154e2e68398866b16cc19a42f38b560bca16fc5a705bd04f62b5813c8a9f15a409e40498aaa01222a0c54f009114f62a98048801f150400745358a7a003a001c53500051536116854c907b215443145b78026)) (q (ReplayFast.packedGroup 6 0x234430745b783ea07dc0a7814d0b6d265e1ad83810afa02343a049958a4a1d322d6c241047e199223ac47508ca16a22a0c5410b5a0c72478c08d0f1a17044788836932710ec2198702802f005c00a841e9323020405e45758aea17f24c7c3bb1281263623784088afb082c2be897293170e0416045538662154a007c077001d177e21a85de832f11040cb415989b605622b4c4db0ad1169e26f85a6801f0aa400744cb89b6132a200c29f08010d8e26d836282b310d40ac493f89b624fa4bbc4db12ed158626d856086df0dec1b744a1825e128243bc3df10ed07ce12281f29313008c0b44987916a07da4b9c11300f202aa124c249108f051c4084827865e209c2da8601856e17044238600822304444b9485986ba209a303c11110b1003e01881430036003c303498588960724481815302d5260e04d80cd00e5240e22581c9120601524c0c241117525fe28b85118a221daa4bec20d0d6d20ee01180c28c03179441d860092f70ed4155833a92f300a4170482d828e20b24bbc32f06ba0ba249fc435127d25d6197835f067925ce08b855092e31984108876a92df020c33e496d813a0d52497c44b096524a62a6802f01c916c649481c902d108860388220835306a420e454b8a9616c2492c2ab068524362a3802090ef0df443b8652905b02144864519905a14643a785110dbd15a615b843507fe15a449285e7125d2596220844e8a3314644b24835886620d2267c53f099d25ae3e886e292d31a74115868492cf16d419d49658a1e1ba24b1c695054a1a2a4b0c2a50fa122fe21a870885c3020417044cb90020d3415b86fc86c715841b182b7117d02fe04c80bf017a0184265482d8eda20b4375456f8a5e15bc0a841238046048c05d45df87fe0a942ef840c8027004c00b88530c711dd60ab8207125202cc3ba401f859a1ffc00f47ef8a3e1fba4afc51f0a521d9a4aec157040121d6193887492b702543ee488f876e223a4acc03f1281255e097811d00a91de6223877892ab1a6c23d847912810f4e1e9850092a7024c05f4097817a030c04b802300a925461dd87a28eeb07243ba494f8e4a172a4a5c24b09060f042834949812a015249ac84d00a9226e1bc889a9243111c483c48f085523ce29187649047208c3b648a38bb61db2444c88909a6135439e48898e82136c3af444388861d54220870690f3099c1044443888610f4381487187020fea42fc48f0fd5217624784450965216e39285050a060f5c409c49300a9202e3a387ad0e9110a624784288fcf1d8426e86b680a7014c42e47e580a624823f0c05312911f4e029880a8f9b014c48347cb80a622223e2c05312691e9602987a48f3b014c409479580a6228a0e4c05303911856029861485db014c17641c580a60712394c05310bd019602980648e4b014c42d472180a61f8238ec0530fcd1b6602988708d4f014c3e245cb80a61f92265c0530f95072e02981ca8983014c3ce442f80a61e5212bc05304ad0e8602985ca80ab014c02a411b80a6046a034c06300d205ba1a9c3bb07410c5608680aa861f0ddc38442f9841e20da029c7250e42146c029402b805605a2174c2b7068d0b9e042884285c3024405f41fb81260d4a029c7250e42147c029871d061e0c5436c81d9096d07ce0a381ea832f0dd415287cd09c5064e3e187ac82b30ffc15b87d30f59014e390871d032e0b9c462805302b2147c12286d882b3147c36c81470325014e38e819705ce23140e880530a3e142c36c8729048a23e2029c1d1062a0c3c25c844700a605620cfc41302b1065e17482e108fd064e44181eb0f66112c05a88b081eb07ec26081f281e7132c25e81f481a71d5c3b284670ed5034615f842e80771a9c01d812d02521ab406887e712961ae2068c03b0d4e04640e5828e807f12e417c84b4807700fc0ea828d007600fc0ea88f30d4e095c01b80f3033e034c23d84790c0900ee01f81d511e61a9c4a7828d10f2020c35380f501e2210c01d81030326065c02a81bb01a21174302403f8d4e00fc4a8494d8c26138a01fc03f11e6020c07881dd09f60a340678878928f0a941ba88f685f70eb41a1403f810623cc07a803f05f60c1407880cd0d4e072c02a8293037612da01fc8f3007e03d2479c6a7010625341de812d11e6072c0ea81dd128e0a42479c8f3129b1a9c4a689518d72253e49089490232072a4a6c6ad1297143c35b45fb809217ea4a4c297052207743f34947820600fc076494588e2250e152891a927b076414b457d8afa07da462c47b08f21e8a1d0c0d30741128601180ba83670a740d9448180f2231223ec47d05ca12020d9c4c9036510e621c84a0925b136c49e4299853224b2299c0130a650e66277839891a7136c46948b7853a22da477c35d11dd239613788e48f5b10d43d6405180960142346c68d05d9250639082ec922b0edc48a45a7906e160c2d348c5876e231249fc3ff065e0adc1ae82a5083e239c19f493d86ba0adc19783ff086a0a9420685d90bc217042d0853f06960b3419f8087003201d405f48c188c6121a0e0c1c10f510d9e04683671181102e1ff843508150dbe1b7873491a717042f288d3069524ee0eb890292730a9419f4935926a233c42f488990be222402a493780e2081249ac28f0522071c409493380f22092300c4350c0124c631184f88ac310d41ff85608637) (ReplayFast.packedGroup 6 0x1b3408983b70ba613a43fb85b50b7e11c423782750a86159c0f180b1006a039201cc01b01a21ad4077804b009a1d041b0832f079603e424584ff0071070e47385d281f3006c3a087570ebe0f04210870901a21ad448c80ee81a3006c3a0836107be03144bf848101f2023433e86cd058e0f0418885c90b0603d40a481c30ebe123c42480d08387190400d8741018a0d84240867d12fe0f7c07c86cd058e0f0445681e10eae0cbc18885c30f0e1bdc22a857b011a17242c180f50c4616441e881ff0256013402b84c70e3e1274050825900f614c40a7860702fa0a141d181c310e213e2163c5f30a02141424982710e41096626f808d06c20cbc0628311115a230c2e485c303c2160c3c3845501ea053c08841ff80aa1c842fc401b83fe1dac4af81ff0ed61d6400d87ef06f20f3442f87eb01de17cc3b0848309260ca426983ff0866138c307861b0bca150c20d82b506b2021c4b9867f025609ec4a883f883ff0d4c0ff87ef132a07fe28f801b079a1d5c2bc83cd0be61fac249885b04e219f41db885f04b20b1c1c081fe858f01e4160870906b20a9404382d3068509c608d827b131e1e4a00dc01b04e2257c3b5427180360d4a0f7c7a709c5006e3c0877b10be1fac2eb848304e21dac35b87e70eb21d841bc83ff0866138c307861b03de006a138c7eb0926217c2eb8259079a12741a2851f04e20d6c1bb83550e120414191844b0392015425d8027122222e2138c51f0d6a0b1c13847818a4a21e23bdc7ef0e99175e13c83cd0fd6096424985d70cfe1e0400e827b0e41175e24985d70b02046c13e45d789260f341608359020a01543bd827c8ba701e447f4069891e111c0e480690971163e193880c85a71e7c4b9421f839212da0e0c07906f2147c3a18329018a044c26a804b0392087c2e9832f07460e9c1da82d309fe070425c8285086225342c742d386521d0c26a83790142140431783f5094a01841c582d305421eec3c3861109c610cc3ac41c180ae135437c87230c860f2c17787a3118a022c22681c10d39174e22f82ff0eb20ffc21988410e16112c35e421f8652147c3a180790142174c25b843109fe03f41d1821f07e903be39280ee8af30d6c4b641ff86aa07fc42645598af20d6201ac0050069105e28f86ab06f203143a1895f0d6e02344b985590abe1e34418861901ea0ad427181490862105c48387608b2b0d4c3b341ef8bca150c20e81ef12e5006e37c872309ae0f341bc8079022603142be808700361c2c1c083548037135c1bc88210c1e186c3c68543003515e64c5835484e31d0435a86cd03be0edc3b286f70e3e01e408980c504f2268c3f5885f09261d7c2eb827109ba0cf408085b50b7e16043c685430e12006e00d80b0858f0b1c3a08481865e023424042c7876e1d9437b871f0c8201e408980c5068a09643f5885f0e42120c3af805709ba175c240833d011216d42df878d0bca16442a18567050a02c407288ed0af200140a785b701e60b1c45a859491db0edc03c833d0b6a1e3426e80570dee1c7c43887f7098e00c42db45d78ebe13741e680c5099a175c2be82c1010e265c1aa487188e21d5a2ebc0c5099a0d64043857c82fb18bc1e583d100aa072419485d707162464225817d0916174c182894087570eac492483189be23c2409c52d0ec90f561ea85048c3b17cc176458186460f3443843538a3e23ca00ec3cd06a6204c3f5401b803a006c2db429f80ae008207cc4df09d20d841978345011a077c0fb88ad0b4e15fc2c0830b053e161c3c385c7042a085c00980f888ab23b430e439582361e4c1dd883085df0f0427f83490b82183c271813b88621dfa07cc39501f2115409d83c50b9e23b4177491988961dfa317c62f07160fda3c0c259079a14040dd848b04e2046c081878112321e8a4d3c065096d26961bc83730e9912ae25586ce92d31adc28f86b49063140424582ed0f030ef43c0477b82361e4c1dd827b102509f628f867c818b25fc062827d0edd18e622084e30ef6251a30fc2590fdd09f613e863912d214a41b080c504961d9c3ac861f09aa141428183c1091e20c4400461f934a092c30f49a58a5203143ac86b704961d9c4c0c4d506c2141428183c1091e0c44418c7610b8210cc4184969818a1daa480c5290e812326198833c90ff19fc1de874e8c73092c0628639018a1d3c43cc52b0ed5204e24582ec8c7309643a143db8616088a008c361068a004c1ed8010884321644648976858f108420e82c705711596389863884ff0234461427b82360ef43c940c58a3e0312111c30911ae1c4a10fc44b071503be282850307a2204a062c97f0eda0314366824d04961494291827d0d6a1d343b2890113461414281832f06c20f442498071891600e64a0820500aa021c038806d090219f408d83bd007203ba0bec1c912d1031628f897f0eda09fc13d827d0a46149428f824b1302087c11f867d0e9a1d942b289a3018a0cbc1b082230902021c04686b510f221fc0be421f843e03142b2c67d0e9a01e41db89a301c21594434498184962602378c0710fd918e637886390f5126864d082410cf9082e108820b0d69268e12c87408aa7139c1d285528b5b16b44d0c8bb0cf9267e0f181790ff925a6013806a844f25a411a8226933b0d7c1ba86fe9333112c4cc489d874a22724cdc08711b5266601487de91a3))) (q (q (ReplayFast.packedGroup 6 0x74e0dd849a821f00640b440dd852e0a440e98256818b0a4414b81dd04ad02ae193804d089612e4485858e81130cbc3b8407788e2065a00ec75f003a1b8c28f8760804b022408780aa803b1d7c3b082c70ec2007432d80dd0e9204cc3af80250e7a0e0c12483cd00ed00963af80dd0e92007432d829904761b243b082450d2e091c33c822504b21d8c012873103b20edc3828369026613a414a83a108620312012c133070e1fa403b83d103960a5438e84ff004a0bdc02042598ec2142c3af40dd84b21d7a062c9450ea500763b0875f0a3a1d2400e875280ef0fec194871d095a0a5200ec0c50d621d7c10784d7053208ec364876103be091434b82470cf2089438c863f00ee142c3b1829f0e0a007406e429f8b021b643cc40dd88e21c141bf81170c221e1c31c873080ef0a6412286970ec211c43af823b0d9213a41238679044a1cf41b6891f0e61007603b847109d2110408b860f0c2216143e1862309f20ee41d480dd0802086c00e840885331d4c3af82990ec10a6e132805285331cc414d86790532142c3b188cf0e390a6e14d8079076e0de406286b1041e135c14c824b054e0a7c271860f0c221e343c3833d0686133415281f50e0a052442682c78a361d72153c431086e11040ec87050a3a1d243ed8297037610ba14dc2990cb61d843af829b0a3a1d2214dc75f02660a6c14b429f8e3a092214dc1d703b21c744424165810a0b9c14b8165119e1a9c05d42998ebe0a44147805302421d240ec85270eb909ee11d8255126e2052062c0c50ec109a614b829104be014a124c50b0ec50316124875f0a16147428d87630e9203143ae42498dc61cc4004865b04d209243a48917129e1304138c0230102219a134c76312fe1b8a12cc51d0ec109263af852b0dc5090e00c82ce817307641d085570f060a5402a813301721fe4195423788ce10fc20441c1841e134c21d82b7038108ce3e18623103108ae049835684530a5c147812f04ad089e27582170ffa031c2f8421d866622dc14c898c841306d422e41ff87660cea0f7c4e904e9078603d82a6839f13a44a241c1811a170441888d312960d320d2c8bd09f105f619384b88277080c4268724826f01e41b3411b86fa138a08bc37f10f9044e22384288223142c37440f985c60bac23f40f5811e1f52077c447108903b611386e90d0e08bc35d40d192d61b82062c1d91126245c21740a58262255c28c40a389aa0adc21d841e81170da426981ef0ac1020e18685fb090d01c614d829d069501a600880090073147c39b403782ae248200ec17b02f20a62008c735001300244bf876f0a3e25fc3b680098022028400482110416007411b8970803b0074366822b12e1007613389a08027054c1368208801300440048013003a1b3c114867e803b08dc115866880270044004801d0cfe08cc34e803700261fbc00985290026002400e86b709ae19fc03c8379018a1d9c01c89730afa156c2af84cd0f0e186419e83a3082e1e6442f870b10421d8201cc01d0ece021c0468743079a217c2ac403784ce1bc43f94009802200241138225108d00d6271879105f1007628f80128013004c3f78011044a00d4009851f12be002430f872104d20f3413d801c806b099c45d401380221dac11b867d04561b3411a869b010608940a385ad04d21c8401b81cf04860874076811b13290046009897f0022006e28f876e802725fc3b68011802208443b58353002208443b58995041608443ab80ef00960ca4009801b0ebe055c034401b86c20cbc1a2841309b60b0c00d8709056e10d415288270c0202942cd82cc8037076c013858f0896244a009c741079a217c04e8558802300d44af80350fde00d4038801106f2147c0098761091e140428184d5065e03bc4cd82ee8027034403880f500f601e4008803509aa0cbc1bc843307fe138c307803904ce09b400d85c100260f6c30d85910bca184428f849d018a25fc05086f90d9e19fc077805701f20bbc051808b034a0a1207cc11b0be618bc13d895081171f0c1ff843309aa0cbc04585330a72154445085fd09da13bc2d184870556107409b87d081eb01c4068803509aa0de421984e30c221e1c4ba83a310b2004419783ff0c1e00e4136801b08260b0c28f80a10e1603bc0e0867f023618bc27f891881a300d4056c51f0eb101c601a801b0a3e1d0a008c0350fde00d400d807112be00263ac8743065e1aac1bc80c50d6e02344c0800900f600443b0848f0d7e14041e082ef115a07fc0ef86ce8023023437c87230c860de4062843309c6183c30d878d0b82150c41b80f5130e23bc0ef814f0a8e1b3c0888721053e02ba004c08d06f2028400483c10a02123c3b0843301fa138c1d1861b0c5e150c18a4009802202341978379018a0d2446188ad0b92170c2e0811703c2150c3c3860f015a1eec31284e3001214bc164890c80e3147c01a40398a0a140c1e084830b8217941a4860d083900d63b58353132a00d422380d10d6a00d4247877f01dd00d606886b501de013401a80790cfa0e5401a80790cfa006c06886b501de1d041b0875701420f2c01c84ff04ce1b34274813b02560134124869b02fa246443883a312861c2201cc0ef009601343a08361065e01c428140358eae1d7c1ff801b1112034435a80ef009a015c3a08361065e1bdc32080390be6141413882670cfa) (ReplayFast.packedGroup 6 0x7a22b7c3bd092907a61ff81e88ab3147c36b455786721c9a28cc3290e3912562858726891f146c38d445587ea019c1f9442b877a17ca212c3230975104e29583bc87fb01540e5835509710fee1c3813307e1089e116822686d713742db41c186d6070200ac0150add0ba626d82e887f3136c247408b886a022a097c12f0929029602680a487bf1364212438987be0e22189c3df06250f661ef83d881730fec05c43f787f202e21fac3f701710fce1fa80b887e30ff405c4131826202e209ac1350171047e08f80b88243048405c43c9879202e21ddc3bb017104ce09980b887db0fb405c4383870602e21c0c38101710e1e1c380b887d70fac05c43ef87e602e21f4c3f101710c8619080b886530ca405c43e787de02e2192c32501710c8e19180b887cb0fa405c43d187ce02e21e7c3cf01710f361e880b887970f2c05c43bd879a02e218fc31f01710dfe1de80b8824f049c05c412b825602e21a7c3e5017104b609680b8868301d4465430d861a0c2418383ff086a0a9446a43398a161c8a14fc37f103d08de1b482e883d30c24186841a837b0a941a084c9046d02e63a6874f067202e40a381e9009a160c3bd86df037a02e40e682450f2a05fe02f817e83d3160c3bd86df01721c740e9c1cd048a0a3a0dec77b0dbe02e43a7874d03d207ca0d9c5850f1a077c0fa8215029205cc0de41978896241205cc57d017206cc1a7874d0e9e142c3a882c703b20bdc1ed851881730a7c36281b3032e01d405c86570e5a26941a7874f0e9a1a4c21586ad0a16077c3a881d905ee225c1dc845f082615fc0e9442b8366055a14fc1970e9e1d340f4c06f053e15ea0e9c74f069e06cc05c86570e9a05240ab86ad09ae083c0fa850b049614cc3a841b3832e01d405c86570e5a26943a786930e8e11c40d986110826225a0d9c1b30d8a1d343a3843303d20d3c0ec84d30172195c3968489041e243c35641b38d261d3c11784e9032e1cb43a6874708e206cc0e9813f08a6225c2ee888e83a707a41a781d9032e05a4441844b016a0a5a0d9c74d08661d3c349819700ea02e432b872d134a18ec0a4889707fe11c411784e9076e104c48d89450fee13e40e985e7055a18ac0d98179028204f220bc149110507a60f481968827188c3c38239076e104a0cbc417032e1ab43a786930e8e11c4396834f0e9a076422a842b08a61c0409f844b130a24ec02787cc88ab1d343a381970d5a1d3c34984710e5a1774313855711f215ea20bc1970d5a0d3c21f855f08aa027415f41978ab21d343a78747069e07641d2819708821c041f0857a832f0d3c0ec85590172195c3a6820f09ae1d3c349874708e21cb44d284e30c22188c2ab81eb027e065c380850b082e1d422abc74f044a091c2ab45598172195c3a6820f09ae1d3c349874708e21cb44d2843309c618443e1862308a604fc0f58843044a155e33a83b70b5912461a88507054e0b1a1a7c74d0e9e0ce628d874a81730204349874f0e8e11c424880b90bae1d342c1857d0e9e146c3a581d90bd2091c33a83b70e5902e63a685830afa0d3c24885810d5a135c3a786930e2a1bcc31d862b0c4e159c2ee851b01721d2c21485f103b21c741ff84530452155c2ac82950812050436280550cea04340ef84e9034615ac3968339076e24a20f7c1df03dd10a6097883a869f10c42198441087a1c043a5802903b205bc21481550e3a155c02a40b98c4e17742be85830e9a1d3c28d874b069e114c09f80b908961c043d6872c8173076448280b8869f1d3c3a6851b0e96076417b85330e3a10a41a745f18e9e146c3a581d90bd20bdc163853309721c741448063018515f62be874c8bd31f84147812f0e3908a611d82288baf1d3c3a684f90b5a13a428d851f0d8a1d2c36f85c983b208a22d6c74f0e9a13e4274851f0d8a08ec36f44918b061a4c3a78225045e08e43f886c50cea124436f45838e9e15ec3a645818e9a15e42bec7ef0dbd15e604885788af7142c3a845798102128439482048abf055c42687290859156609282948a670b1c2814519877200fc23f449b876e251208ec49b023a072a276c2c70a01130617b82d287ab1c741ea8054844f267c11344ad886210cc1dc449b8c2a0a3c12e8956892f0adc26d8853123a1eb2236c46d0ecd12560eb885688fb060423e449184b622ea247c369103d089e116822689130de4271403b8d46199c01d86b28903112c19386bc88ab0bdc1ca4449878213f2223c49304c6141a209c83f09f1074e26384cd0fed06c620981d28157104c05540ef882606c205cc41301710076077801c8227044c00e40d18826034201bc03700391116402801c887f236c00e44378eea0072217c413111110b6417801c8857104c405442990ea0072213c7790039109620988228847257400e442190ba007220bc7d300390d3e1a7801c87c31e9400e43db907200720b6c16d00390ee643d801c875317a400e43a5900600721d0c85100390e56216801c82ab055400e4367884a007215ec2bd00390d56248801c867b108c00e4333892e0072195c49500390c56244801c82af055c00e42f988260e8217bc44700390bbe224801c85c7111400e42d388560072166c42700390b262098436858f123c00e42c388260b0a160c41309350a9e20982c0853f08ec3e0429984ea183a12cc3a511910926188808d07c1)) (q (ReplayFast.packedGroup 6 0xfb6114870d01021ce41f08745065e0f5419d43e180520e144a943db88e21dba12ec47308c609721eac3b70edd0ed61ba8441054a10244a38411113e1324201800b067614dc1d383b5083108a63b6873906ea1d6c22083d50dd61dbc442851d03b204cc114829711621b4411282470d3e13a424d868087ab006c3b643a985ee055c1ed43a18eda134c26a85db02ae205c3a243398f0e1f0c19d8343066201f4436825d8282150210ec7870f8622ba091c40900fa100203fc09100fe048c4c1805483db112c2c041d588760fe415b88d081df03bc2d6805280d30e04034411b87460fda04dc25f01360802051c3cb09d900e639b85510e6e00e439a856503aa0bdc0ec850b0e720b1c1dc803f08fe17cc1d483a107c20afc28e83bc811704841e780b880d30c8c1de8307088e0ce405c40398072194c39a80a300d2087436d808b041e1aa4449891711ca015439b851d0269022e04586fd0e6a159408d83230a3a1cda08dc21d0db601a4051856501161bf422580390ca61cd4397843309a612ec25c81ed08be120c1e2811b09c60d6c1b6872b077a097418383d510790f1621983ff09a6183c30885e50f861074229813f082d087601c821c80d300e4329856503b201a436d40ab83b602aa01cc3c5007107b622587fa807307b401c86da83db159404586fd013f0e1c191813307e202e41cd844b03b220f2045c7350aca022c39581ed0db6076404f8737078a0e0c099829507da02e4194854c87db0ef429843c58e6e147439a409f8e6a1cdc28e81d50d1e1cbc04f86a90e6a194c10784d3022e18443e1873708e2102c0a1813f0c1e1e340f686db0aca0b14045872b03b20a9c377836b0476142c360873903be0c4438e824b04550dae14b81eb11be01b41f683588457015c1b541ed83da0876034865283db022c3958735058a0a9c29583830455027e04f86db01161cac16282a70e6a07b439c841311c107b604f85570db5027e045872b0e6a159404f80a383da1ce204fc84f013e072c44987370a3a0ef409a84470f95022e16287350e5e0ffc1b4808b03da1ce401c86db109e098404382030292028c2f585c70bea132a01cc0390e6907b60f6873483f318540fc857c81171cd4045873903db142c39b408b8e6a1aa415b8369011605240f683f90c1e18440e087c30ca6087401c86da8553050c154840c843b1cd4397856503aa1a3c0ec873708e2102c212813f131215320f6c1490d521cd439784330aca0754347820d041e07b436d865303b21cdc2f48471048e147409982950e3a0ca4011812f02d204fc0208453060a17641e284b681171cbc39a82b706d210cc1ff856503aa1a3c31b808b0146083410785ed0bce1b6c329858b0f86076439b85e9045211c428e82250d82102c09984e903be153c0a182950ad2092c435821c8acb159439a4051851e0a4402880528b3708ec12d857c83fb014c14a41e584960a2414380c10186021c0f2847703f915962b287328b33099438e8053026a0a5a2c1c0c90a8115f614782910242014a2b7c14702ae0bdc0e8816a838b048409a81c50e3a0a3a1a8c3bd06a10f1624188d2834306840cd805f078909761ad825c878b04041e241d58e6e1cd40ea851b0e650ff60a382451021097643b85d682ff07440a382450c2a074c394825d02fd075639a850b0e72147428f86db07fa07522b2c51b0e6d1566090813500a9155e28b87348aa31b6c28f87348a9b1c74298c50b0e710b5619182d488f70ca405c4425852a1cdc28e813287fb04d445841d583aa1c741fe824505250ff60ea812100aa124c22383cb07ce21cc25b847b0e210f160da80548627112c2124311877a141211ec1c90971037611e80dd051e04d412b42dd873e0c4a168c32305c60e0415e82bb05a20fc443082b2857704d409083fc804b01e4046831110a600941e282bb0b321742113c53105b9010e0218226843b010c10e4475808611d22a0c0430ef914f6021854086d7010c1b545398086181a200c0430801126602188b6892b010c3d442df80860b7a247c0430b45106602185a8861b010c29c430b80861542024c04300910c2602185a485bb010c29e42db8086153216cc31f07e1088e10780fc83f304d4394411d823a18520f4c5c10f1a135c1bc832f011a09d41a5841903f1011e32480090d0d01161de838306a1010e391871f0a3a088c16e8043008e0b6416d80450e3e134c184830b0e1e0c34389835f11ae17142d581e910c50ce60908054861b1c7c391856f06721bec16e8043008e0b6416d80450e1e1c7c11184d306ea0c3443143398e3e1c8c2ac83810e3e1c8c18383390e3a125219cc3390a0a1c9a183c325026a02e217ec5e50c1e1222111c71f0e46123c38f870f05ba0b6c16c8047008a010c111835b06be0dc41ba85650df60b8c191858305660bf417f83f307e212cc25d83cf0931088e38f8557060e1c7c38b85f90df6110438782a506120b2c2cd85c1044617c42be831f058e17ea111c71f0e1e0c2c38984d5044517ee1de83d30c3917e62f8871f0b6e1c8a2f8c2f70e3e1c8c28f850b0dae1c9c16387aa8baf0ef41f945b78a3a0c8a2c1c2e30e3e1c3c16e82db05b2011c022804306be0dc42c185648b5b0f3428342d1857a0e041684583857a0e042c0c32305a10ce619c871e8afb1c7c28e87228af70e0c40441e98866) (ReplayFast.packedGroup 6 0x213c04380110136054c1308159002605243a0806d07b207cc0e387650eae03e41b1858f0e110ac605d809b02a61f3213dc0bb04c214120e3c0bb04c21dac008809b02a614840acc559052902ae05587288137026c39a413b86c211c448f409b8016197c05d809b10561d041b08757027e004c42a83df0eda080c1038729010e0e84384884d04f61d9204dc0bb10aa1db400880130016197c0b5816908621dac2728735013607cc0f588430d3608943ab867d040604ec39480270e11026e39a876b10aa1db432f896f1056026c03687410f920d8419785d300aa16d4013806100c61704384838b05d2143c1e080b882770ddc24d40118016197c00881d7038e1f32074c50d0ec902ee00580a48027002c00980a58cbe004600886e6806f097c39480531095004e009842d04c20c92009c76502ae20ac00986e70a221db401b813b057d004e17b855f057e0e52005c0bb0eca002c0ab82f70561002e05d876500161c2422582b102a601fc1a282c30af21b9c288876d12b6072402a83270fb21202005c0130176002c3b2807f068a1d5c217869b0af21b9c288876d0c821bdc162836f056e1e2c0a481530ac2179c2f587c30b8e0f0c4ad81c900aa008c39a838901d20564052833e80171d9403f834505861d5c21785790dce14443b682190e12002c4a782070046076c19480870b6201ac09f835b07421cd2158c5790dce14443b685bd129d08662258218801705243ab807f0d3615e437385110eda190437b85610bce17ac3c387c30b8e253c0ed832900d60d6c39a832f02b20a9442c833f12ee11cc231833b001605041c78540817715e437385110eda253c0118091010202ec29681308027004c03f83450af21b9c288876d0562253c098802307120b82009c1470af21b9c288876d129e0ac4048801302621f744818812856315e437385110eda02444a780230fa903a6496893f027e11da035c131004601ac06183a501d20fc210cc029070e0b52109c0c9018e125204cc213098e086203fc2b1013210fc10382050102054c05f8385054e02fc1c1809900fe01cc4708103073e0b743f680d485631e2c1ea83c50af21b7404887dd05660ac44c289010e7d0ace1ea83c5129e008c15982f505fe15e436e815f02b612ec1f082e10e7e14b41c343d587aa0f861e2894f00460244170808101760e2409843d587aa1cfc2bc89010db90f6e0ab878a87ab0f144a7813b11c612021e2c5790dba25fc3a243ad8af21b541d68023129e145c38643ad812215e436a897f0e1a253c29581310fa90e963cd83f087430adc429891d067f0ffc21a892a818300a41c380c0865b0204250422984520c963b6827b8a1a1daa114c513084907fe098811f00a906c60988325017105fe1fb83f5070e0cb20b6c387110103d619184b2814b002c12e407782660a52012c06b09760c14020401b8036198c01280090e710096375802500ee091c3e240778dd61dbc03b827b004901de375876d0d021b4447e841709d2009428d876902fe01da03dc72910ca1f2a03bc07700f61c3434f875b0882126c39c407b83b20094225855f06460c4c25c84590362219416040778036198c1bc8738804b1ce400d8663004a0de43b640258eb6006c33180090dd61ae403b82a50e1a1dbc3b688a3041e01ec2e1855b0c22029428e84e30d022214219802505a2189c3a285b90ba501ee35c801b0cc601dc152876d041e228c3b7870d0a361da407a843300f6122207ac7870036198c00486eb01ea1a042e987450a3a0b4207ac1d9048e0a5c1d2879c80f701dc152870d0ede006c33180090eda01ec07a845f08e2119c3da87690a3a0c4a07ac01b0cc60024375851b0ed207641e284830b6e12e203dc44b110901de3b7841700ee1844052868100f616e4313855b0b86006c331876d004b0edc00486eb0d72083c2ed84e3022e221421884330e1a076419182d105760c4c3a2829708be009411284e709f1029600d866300120294375407b80ee184400d866300121bac35c876f00f601e434080a5848e1db428e8885025a24f203dc76f0036198c00486eb067e0d0c3dc84bf075a1d143b6820f09c6045c442843305a21c3203bc01b0cc61e1c03b807b014a1a0203dc7c30f0e006c33180090dd61914123876d0ede227407a807500f607ac0f9813f0d3e11c420784c903fe100207ac78706861eec1d183ad025a03d4452876881eb1f0c3c3843d08ce23da03bc7870036198c35c80a50d021db4451820f00ed029603c83d5068501de00d866300121bac123876f014a01d40f581f3027e01dc34f40a588821f0c3c38947068611c423383ad0d3e1da409688b081070adc1ff82a50c1e184430c85c10bca1f0c2d0897710a6158420d87ad0ffe0b2c07d81ab089e127c041401b8eda1ce400d835f0e8a08a4386808107c1006e114870d003616ec3c387890c22100c1d0876d014a138c27680f513321a7c05280290eda1d6c20c82a107b6112c0148411081204fc1ff819702da076435c820d0dd5006e114870d0052006c150841307da1064276c76d084b22143b7441988960c8c16b44178a3a1db2209c2290e1a100e1c383ed8eda03d628e876e814b00a4218875b0eda10cc21e876901ea02040d380c3014a015207ac1550fc5006e114870d00521db41f6868101ea006c37540f5848e04943cb80f500a5)))) (q (q (q (ReplayFast.packedGroup 6 0x9fe4bf864e84d3248c1a342498b3215f2055c32305c60aea01bc0ab006d07b616b8381058506b61ad85cd05860d940f641ab87020ef4183419189a620d2036c32300d905de242817708ad01c61dd807083170e6c05c418984a613f20a5c32f011a20dc1b085ee82730c8c1fd40fb8b0e18c427e40e98012196204dc65500121caa038c87f0f4501b60ff80b88093077c12987fc803f136c15b85c10bca22cc4bb4017879a03a2002c29105360a5a000c2b706d20ffc2698441002e00040a1826904fe182c03685d90bc6001410685e50aee026c2b0841b0a5215c40d58517050217dc0c4819108a2121a00bc2b706d20ffc2698441002e09fc206806d0bb2178c2f0820d042217942bb85a10492007c2b0841b0a5204e42a2814b0a2e0a040c585931181005e15b836907fe134c22081410092005c2e285c10b3e183c1fc820d04220922024c2b706d214ac1ff84410bce17ac2f287c30b42183c20482cb0ffe0fe4294847304220c742a5801e802f050415b836907fe134c2208561083606ac00b87ff0b3a16843e1861912ca0fe42948517041a121c2ba809a802f158415b844109a60ffc20d81ab02820da42958017041a138c30882830f8611a42044017856e134c20d81ab002e0da404d81ad0ae60a74038804901f60ba2141c2b706d20ffc26984410c1e184430c85c10bca1f0c2d0801708361024165896508e6126429e82e901f60d2a13fc36909a60a0c036408387fe183c2f2801712fe020a13dc46308e6123a134c441055106b626982b7083606ac00a41a9835a06a2124c09b003e15242b9414588e6118c3c38441054a224419c40e386620e9c19d403f854a0dd41a185bf0b76159c3c489610f5a050c0a08473030e160c071402580161ad2003c0250d0e1a3c34e81450d36001c1bc8649026600fc34581c1810205b2028c23b00a1051634d8371000d01b6219858d0fa101a604980bc808f0b1c284403f8d360dd4003c69b05661a5413c800700ea01b4341869b0a3a142c28d869f0d321ed401f859b0d0a077c274806900f21924099804702da0702034c66511321f92023c69f0d2a001c03a869b00da1a0c26b8633026617a403b816d11321c743458963076e0ca4214891b0706117c34884bb065e0bdc2b4808307f1001e34d851d0d36001c023403f844a166c2be86850e3a08c44678664800f001c0a2869e800f1a6c036868309ae00fc348832f00d2001c08685590266111c32483c1041e09fa003c06903b200fc348832f000e0a5414b825b044a226448a868480d30acc34d403f8d360acc21583bd00da1a0c34d81d900d2111c2ac803f041e0a54324871d07060ca4035403f8d16076434d806d0d06135c12484e3104210c416383d3007e1a32124c68b000e1a6c036868309ae18443c386390d29001e003851b0d35001e1348145000d0706220868a800f1a6c28e869f0492070400384f3107d001e344869b0d3e09240e0825904aa0b7c34c80070c9209ec34282b10567147c34342b1826608ec3f0427b8492001c324845f04f601b434181df0d321a6c26b8323084210cc1ff851f09c61a1c307806904ea0cbc348427b8d361a2c4b184410a760d0c28f813f076e1a1c173866484931a64003864908be01b4341869b041a1a1c3da859b02660c4c14a86850e3a077c2748329097601ac34a896305ee0e0c301869083831e1c30885b50d32001c324869b00da1a0c26b851f09c613c434381330fc208ec34281df038209d4197869107060ef403480b90a3212420e0c4070d29001e22f869b00da1a0c26b8009041e09a400382590f0e1844244850b0a3a146c218869f04f61a620a2c50b0d35001e34d850b0d3e1a6c00380478a361a62003c2b10d120c24050804708be12740ec82df000e0bdc1dc40078d3601b434184d7041e028402381d9095a138c30887c30f0e183c003844b0d16258c15381c112c20d0c17d8691027e0edc44c836a800f0ffc34d806d0d06135c10784e30c32168430887c30c36150c30785e50b82028402381d90ada165c25a84bb09060c5c20e841b029a09241528961059e001c0a2424980da1a0c34d820f0d160ae4191824901f90ac603686830d36083c004845f09ae11ac12a86990f0e1844244850b0a3a10c434f827b84f61a2c19187b5097509ee218869900da1a0c34d820f09ae0a7c3da83b884d3118434a425587660bc20aec26104a905461488269051d01b634d806d02ba09840a8869e84d304840e5425580ee256c0e5415d80da1a7434d851b0d320764036869d0d36057434f81c78a3a245c0ac415d8d360546285869c806f055c177803681d3014c0ac40bb829222540ab409b8836107c0d5815080db1a1c012c69b0a3e1a72009c08d06690046008821707260e5c0d240118b1216142b58621072213e2005c0110176026c0a9806d0eda09ec2ac800b028e05740af876b0a1a0a5413487650e52091c1948024801702ec13d806d0eda004c005865f0ed60ac43a082550d9a071c0fc80e8838f1dac0e382b10e8201ec39a82470cfa091434d804b0eda1dac272850d0eca26143ab870906ee10d424d42b18eda1dac27287350562089412282470d3619f409d8756856307e4114876484f71dac036850f0ed9095605d8255111901b605d8261111a01b20e3c225046225bc0f5406d856209ec1e0804b0176) (ReplayFast.packedGroup 6 0x7243b941d5865e0d7c16282a5057e0cec2da85c1046e06d617b82cc82bb120c16383ff03a9035e1b1845d06e206d402a8329134e0fc2020c0d7008100f606b803c81ab035c06a40f181e20572095c12b02b90dfe1bf815c871f0eec0ae411982320572075c0eb02b904a6094815c824b04940ae4247848e0572042c08502b9039e073815c819b03340ae40cf819e057213bc4fb04ed0b0627d82c084e713ec139438989f60f7200dc50100350e16282801a86e3140c00d436f8a0e006a1b5c3cd00350cae195801a84d709ac00d426584ca006a131c263003509b6136801a84df09bc00d43338666006a12dc25b00350986130801a86cb124c00d43638916006a163c2c700350d8627f801a84cf099c00d403f845a00fa109c22d042509f6117827c8107136c041401189ce00421a9c23909350d461ba8638806b0db401a41d589b6075218dc361123d09061d7824083eb077c0fa4177880a05da036c38700d900de1308036846f135411b429f86ba125a0edc4d3053d011e0a3804682fb076c0be41b183b20c4a0d0c3870361019603281a083c30ddc0f042f183b6163a105c20b0d46083c37342cb8dd21b7437386e10daa0cbc4c9835f054a0adc17882cb0b3a13d447442df8eae1c2432f82b706ba0b7c02242bb8796006a070c0e101ca00c42c142a9863e1f5a120c079022a03920fac24d03e9016602c831a845309040ae4199877a006a0b2c1d90619044e0b2815c808f06940e68198808b01143b540078eca0d4c00386e6808b02040f98044800f06942908229000e0aa2022c01d06a61b9a00fc2a506ba180a00ec2b9010200740f986e6803b1dac288801b01021d5c15d815d0e6a007c089801d05ee055415f829d0046015404983d700e6040c023401f876e144400d8709054e10d429280450e820d7400f434b86aa06dc16942878e520a1c19484ba868f08bc366407180e20572062c23b01890ce612281cd1036066219bc2d50dd103be1e480ee866b1d5c3a08709056e0bc206fc32f054a0dd420885e30bc215dc29f87bb12f60cec03e80df031e0c9e0bc817b0a8105161ba87870f86051212ec14304b9025e0ff8383012d0c964bf86e085330a64271431180f221a2104c48d04110c3609982968613161402442ff80f20e62109c21511f605d410942f98866134c35042f187fe10d41528608838b071436a409b81361b72038c0d700e10bbe28886e685c315041ac814d10dd0ac60e5807684fb13a42c48627042a085c27c81750192031c1704145828a0ed2051c0a30035049e093815c8493008c46c41c783fe030c05e8023129104b6096815d82ba19c20bec44b02f90316062815082bb19f433f851b0cfa201c0ae867b05ee19fc33e81d9038e1a0416384b90a661c7428e8328838f203c33e415d8cfe057413e866a82bb19f433f850b0cfe19f4340851d0cfe19f428d867b02ba22640a8871d026a0a0a0aec67f0cfa146c33d815d0c8e0ac433781c70cce166c1248669044a13a40ef82ee838f19f40e3867e856319fc33e820f0cce071e0ec8261038d057633f867d0a3619ec158866902ba13a433381df05e213840ec867700ee1c7417c8329089601ac33683830ce60bd6197856885e30ac4334815d0cce077c33f84e9045e19f433782ef8cee184431187c30c1e134c21983ff08e2102413a833709f10b9e1c0808a85c30c3423a42df854a11c449340c584ae04d4062413b847204ea16ec23b0b910b5633080090e6d071632880090df905be0cf816e806b135c107803483031a8c35480090c9503a6074872e803f0cbc1ff82a5003e259a074c0e90dc101ae0c0806a800f071400340dd81ba001a164c56f000d06860d0800683a7074c00342bd884e001a07cc18101f103b60c080ec857720b400342b99332001a0f9c1f3000d0ace462800685531e54003429d8fbe001a122c7b3000d01060c08040847f060423f41cd839a001a0cec19d000d066e0cd8006845711e40034195832a001a111c23f000d07460e88006828f051c00341a5848a001a002c767000a06943b241e98f7e001a0d2c51f0a3a22142cd86e4822f092c115825681df0e0c1fa4017915213e2002c765002e088c32e820f000a19ec39981a503d20aa407784d70d961d5408b87070ece13a4285876904920914003813b0e7e0af41c08350822f001433d80790eca0de408b82a50c221e1c1a183b70ecd088e0d281e905521b2c3b384e901021d9c099873303e605b400387650e0e0dd4002867b0eaa110c24d41a5834a1d920f4c2b30d9503be077829c82970cbc1af84d7041e052c0f485a70c1e105427140ef8eca03bc0d2c51d0ecd03be3b282c901dd05fe10785d303d216d2077c733000a19ec3b383b70d9613a411882a9002e077c3b281a506221cfc0d5865d026601dc3c1805301de0f34172878502fd06ae03c8222834b092412280070e66001433d87650e3a069439f81ab0e0e0dd424d8754834b001433d83b70eca135c197875508da0ffc0d240178eca0aa4359829d0ece14741308917002e1412159c0050cf608c43b342a98b2a1b9214ec29d0ec905961fe8006800b1d9414e82a902ca197439980090dca091c00242a98eca1d9c15486e50a3a04b20b2c5950dca049412381648553147c3b241998332001a14ec8850ecd0a6e09982839162001a140c4890071)) (q (ReplayFast.packedGroup 6 0x1be180807f012601bc11f829a818708fc0a3406f812601fc0158301047e0114060806f016b0e6c00d409380fe00ac180809303b202542ac83ef097202d411f81b703a5025611f828280ff00ac18082eb00fe024c048c1d9077e023e0968247052d01fe18082eb012a0c04175808f012201fc08e83bf010a030c0b381ea80ff0c04175802b01da01fc115808f086212bc048811d017204441128301074600e41df80c1045206644ce815482230c0422f82ef0e121d5c0cc81110e8202f401c8087053d0556090851f09561b840e786d4824325f4374411f84ca098c02a408f85d60c04047809181220592047c02b014203b403f808f062e0f441f488090072047c3b582df0e81047e01c82cb041a25a2088c3bf0109023e04784b90392044408ec34f0136006a088c0b9020e2642076c10b01da024a085c44b06461eaa076c3870052237420c40938416193c325820d0cbd023e08f83ef047901fe03f82eb05ee00ac18080eb01da12c41f7832907d20c8c0478091052d023e105827f010202f4047809300aa0afc0aa82d281db0bdc25c81d9013503ae17b801b06e20f44084823c80ff0c0403f8301047e074417b814702d6055404d80cd8ab20a0a04dc0c105dd01fe05182ec80df181410685fe80570c0403f802b075203ac11f81d08057002c26980cd00de00ac04d807f0602117c0858433022208fc0e8803901da120c252816b02a602ec16085e70f860e143d6826f130a0712088c00b01361164076410b8cb2084437040ed8a16006a066c06f0056026c005830107360f441768459019a12e40e4850b06d50336180806f00560e6c176822b08b20ea404d83a3089610c400582af0a1606641b881ad04ce03b4255851f09d21b8436a89450071026e4b886e8805701fc03781d9013600ac12f803701d60a9c066839b069e0e2404e835681d70bdc0ab816a819b07e4037807f00560a243948329017200dc15388e1071500ae0ec829502b204d40908153130a00aa04dc261052a05641f2836506dd01fe03f81f9032a0c0411f807f03f20c041758091877e091a03fc13f00de002c180845f0072051c11f80e90752116422985d90b82030400d83c107a206641b5807f046e222c10380870996026a03fc15f02b612e2037c301019a01bc0a380f9077e02040488127017901be066806f06020e8c01c807f05920ea411f407f80fe002c1af84d5068a15e41618219075a0adc060826d01d6071c1e08340819b01bc005807f0af20c041d1835b069e0e1c01c832f086e0eb406680c101d709b413780550392008c0b884a50035033601c813f028e177c11f832508b2006a037c06f001615e41c280c192fe044204ac3bf024d01be03781c9001615e4180839b07a20d3c04a806b0b95025611582b30a3e17fa037c00b00fe13541d1804f023e025421180c1075a0adc1b4806f0072033408583c1069e232c03a81c680df025408f830100de0d3c0ce810a80df02542118201023e013c0e3888702c60584037810b009e0f441b584b908b20b0205fc11d02660984394825f065202e41cd8389017e0efc07541c3804e1ba2073c10b01ce06761ce83be829709841c240b5889608fc0f980b5048904ae3b587410cbe139418d41018a161d6207ac3470ed5035e1aa83671269034617b881c81930b8c07a405d84de0e12013c51b0a161474372803901ae006c1c28365058e009c153805d062e0ca402a810506b20b2a02ec039004e1b541ba850b0a361b9406b801b058e0d94241851d00ba193c0ff80b907ee0e0c1d186dd065e0adc3708191054a23aa02ec50b0a361b9406b801b058e009c153836306ca0e1428e81010dba0d64082805500ba04ac15483f706fe17fa02ec0570a16146c37280d700360b1c01386d5087600e41ba84d3070a092c241851d0da60edc03c86e1054a0ffc1a185b50b761e1c2c285e50b3e1e24308841d01a210244108149027e117c27b847108de118410585b10f6a099c00c805d0d760b3c0ce831d02e616bc04c80c9091d040605080270daa142c28d86e501ae006c163836509060e1401c851d068a0adc1c580b902020154370812b03860642013c50b0a361b9406b801b058e0d8c1b2838500721474191806d0c9e0de40a5805504d617fc15483b705e2009c22f82cd0dba0b0c197848105421b8421983ff118d0b36225832307020fcc46e82d6855304ac1c783f684d7142c28e803901ae0e1428d86e500360b1c191836500da193c0f6814b849609bc13581010d461aec05c81df09d20e040a586dc83db112c191805503920ba401382a903d9035e28d86e50a3a142c15d836b01ae17fc18f82cd07220b1c11b4391859a147428d86e50a160aec06b85ff063e0dac11b851d0a16066416182cd0576035c2ff836b0a361b941b2805505d3072422582a909010b3628e851b0dca142c15d80d70bfe0c7c01c81990dba0cbc1af836b07821b5416682e9056e170c2e287c30b5607241c8848303221b821c8c391096d0b3628e850b03320afc28d86e503ab0b1c0da40d78072147428581990a361b941b181d5059a1b5415f81b506c6066436e832f06be0dac1e082e90b861f0c0e48391096e0fac06b439188be1eb437042cd8a16146c37283630a3a0dac191823683ab146c372850b06c600e428e81990dba0dac1e083a307a21b840ea86d5046f) (ReplayFast.packedGroup 6 0x30c05f80ad0dc21d5c0ec80b505ee142c064c2c709720ca403f40b5815a1b8406480bf016a091c11d81a5044a1d5c067872f041e1c0c0ed86110c461e1c307878d054e226c36381df09ae13a437a863d02020edc03c817f03c20bfc27c82550e7611940cc82e0819f02b437086c709d21d5c191810b0362116422f80f905da1cbc080831b06ca1cec17381ec81931abc06480cb8a161d5a064c0bf015a1b843ab82610406054c2ac806b03b2030e28d8754817f14743ab40b58eae147405686e10afa1d5c05686e10166040408f40b3826a2332056c0ad0ead0296136820280ff047c03f4095858e006a049c00d08f902260cc838480ff0b1c1b8406b84c20a5201dc0cf01e100ae03f800d03621c2c3b5802b06ea1cda015c02b0eb2179c044859d0afe1dac00681b10e1611042bc86b709ae04cc0ec829502ca0b7401d86cf0e6e01ac0ef82a5062e024612181e480571d642f38089001a06c40154089801a06c438581d90ed60fa41c184b701a21d0c24182b7032101fe3ac800d03621c2c1d1878700fe0d6c1c1873701121d0a03fc00d036201fc015c03b005501fe01d85790266076414a800d036201ac1e8832900aa06ec25a82f7054e07ea035c2b1039604cc00680b9096e06640dd805504ee01ac06e402b8266072c14a8071063e00ac05f86b680e3003405c84b707360e241b0402b839604cc14a832900aa06ec08f82570d9e13ac0ef81b70ed61d0c15f82970746130414d87590e160da426a86f90c86091c39b82f5005500ee09981d9052a04144c84013801a004c1c381b1066d004e01d82e505d60efc1918013001a112c04982c303621ba419b897f024e066405c403b8646004c3b5843309a600341d18071007601fc271860f0c2217943c380910906064415a80950896024a04ac387070219841888742812721844844091801a0c8c497407f86461dac1bc835f0cc21d0c0cc806d06ca12dc0d7836e807700344bf81b10dd1004e3b586f90c8600341d1873700260b1c18a84d112fe1ba4038802b03621c2a015c44106ea05143d840138e6e1dac37c8643001a0e8c00984d101921c2c049844106ea0a9427186110f0e1f0c19d83430662097443640138e6e1dac00683a301921c2c2208375054a02440098742801b000c008802b01860032015c97f0dd10046008850b0005003600180110a16000c4bf803b0dd1000e00e8003064608dc1b5801a80070074001872f0e06003400883750056004c39d84d509c6183c2e080eb12ee0f0400d400d8022264c07540038022000c4c982c701d5000e18080a505d60efc115844d002200ac059807f003a004c37f84d509c6184431186190c1e0e8c37e809101fa117c049800305f208cc04a87a080071704155800d00261bfc19786350dda050400d83c10692150400184e70aa6158c27c80f7045e032a052c301003a02d4176407f86021bf4008835f014a1bfc0098459094e0d9403f40b3802202cc1ba803881670044015845f074602cc271861101d20a9401c40e988be0e8c10e8038816712f425f8039054a231a049c70b0eb21cdc2208375054a087430884e3097a12fc463409189aa0cbc3d784e28027066400d4011860202cc4a0845908b603a4048801100360f941a78735077e024c1148085044202f2008c6cd01da0c8c22f83a30ed602cc3ab895501221b9c11a84e909f218ac2c886210f1a03a4180894108b21904015800b089603ac11b86b509720ffc027836b09ba077c12681f5037e07bc036801103ee053c142865f0126004c29c40ed88be0e8c3b580b30eae255404886e7046a13a427c86270bba03a4180894108b2113432086f70e12002c07586b5086a0ffc20584dd03be09342048141028600441518540812302cc1808090816702cc074c2ef018600ea059c39b003a006a01dc03b05360c040ec808f01f20efa01dc039012a00ec4c988bf0ead00ee052809509b200ac22f803b09c6142c30880b30eb100ee052809504f200ac22f83a3093a1dac37b865f0eae1c2427283ff0f5a0a9446385d90bc2246c266878d0a7e08940f0834303f201e401d838f12aa03d408b8050812b0bdc04a40a5814a0c3c32f40e78cc21dac3ac870b050201e4308878706a1030e00e810a814b226c1ba8650812b007418081d9011e12e41df83ef05d6025204dc5cd09c501fe0ff809a803b1164180823f003a02dc03f8045014902de0d281f880ff070c00e807f094e1164015830108be00e44bf8365058e07fc269809b0a3e1d6415984330736138c03686110167064c385409b86b602e41cd82ec80ff1164015830108be0e8c176839b071e00e4074807f0c9e1ba428582c7070a134c219826709121aec308823109d224c203fc51f05a900762548459094a00ac180801d00de05240dc80cd00720604074809309ae026c4bf807e8137024c241864f0dd2142c16383ff08660bf420e40938cbe0024373401d895211642528301003a06e4037401d895211642528301003a01be061816a803b05240ff829b003a129c22c84a50602030c14e82b90046015403781eb012e088c3558093069e041c05e4093894e120c015830101720d6c05980e7049609cc163899309c6183c3c685e5083a0ffc07986ae80df021405b818b077d00ae03784a509520c0422c80c302d606e4015823f019a026c03fc19f058d))) (q (q (ReplayFast.packedGroup 6 0xcfc0a6813d0bc500260148001001200ee29380048053002400287cf0001002600180290af2076422580090006076414781e7032d00ce01c83ff12660a942df85bb0ace1e2419f8409030e061412040278662038c27784ce80470a941d783ff0f5a231c2ec85e30bc2177426283310b0a15dc29f882500fa009c193821b042a008c06d80c7035205040c68059044d009e019831905e5008e0c780db043500862a385cf00420f1c02d83e280131fd40b740038002000c43c80030a4a0002001c0010dce147437440018002000c065806b00a60dac0a54003815a000400486b70006008c02e80270cc200ec0448742807715f43b5820f09ae0db4046803b06de0104086855905160ccc1b281b9008a001427184690c360be42a1813f021e02ba020c76b09ae083c046803b06de120c1b68295037e0764002843d08d2138c30b85b309460c5c1fb83a303561cda01dc76b06da0f041b58053008a138c30785c110021cda013c133052a014c1b583848047000c0e98000800702b400080090ed61adc26b825b04ca047c36780530166011404181a5000606642bd8661041e009c271860f0c221e1c39b82ff0076006e330873700f21be432180ad0e16039c12e88f48007047c05981a5010608943b5826500a6011435b825b0d9e077c09a824b09ae1d0c01a866100460704124870b0e6e000c020832100360ca4002401b8e861be4321846901ae006c19587a3071a037c09f8169067a05c2020c135025e0fdc181804080071d0c39b832f06b606943b5826500a6011408f81350c860f041b083eb014e12dc00284690006170c1a480870659011621e8045000900260008009019601ac0ec80c9000900260368009000202b4064800503b2030c022805102a2056403b8295044a0d9404a812d06de06641f385cd096e117c0e980d10b9a0dbc1e080ad09a6026c30786110f0e01c404285d30071021636184e9010901c632684e90bca170432a864b0ca206cc15b856103e20d32036c009015a000412d826104ca047c029813500e2028c03684710472032400280c3008a0ca405f84d307fe02e41fb848306b60e8c04981b1095613a427c86210c4e17942ee8613083a114c2718149027e05a401180d180720344328820f0d49032628d800880e3000408f813504ca014c004819906c2028c036851b000a0ca408584b700e20e2c053c05310ae0c14020401780f20edc1bb82a5002d017609682470521002602e80090709017605680010496096c132811f00a6017402b86cd004a190437b80b3044a023c0d28735012f11c40ef84e900f20edc13e84f90b72188431586290b0a159c10a8217115605e40bd817505b6084c18580d9055614bc1a18143014e14d202ec00104b61b34274811f04ca014c05680090cbe0c340d082250e12025c3a0805d0e6a0cbc15280a3076e02f423881a48147020c0004097815a0004004811f03421c241328053061a089412d86cd09d2098c1c180970146115403a800501a60e8c27c86270b7217740de8734810b1cac37f83b71285020e1328053011d00260568001001202140cc80c901ba13a43a0808300020dac029812d048e0a4a06ec0510d990326000808503a502561b2810a810b00241b581990002014c056825b0d9a13a40368741011e020e09d873480db000408f81a5016500261b58001001207f4099865e801300040cc836b023e017412d86cd09d20024117865f026a02b42388053061a070439a87410e120cbc15280bd076e091a02ec13506b6092432f4045886210cc064403b87020c1a013c35b060e226a004c0450cbd000e1ae82a5065e1e1c3e1885901c625ec0914001804e020c001803901d602b4013800900761d0c02e800101d21c2a000c2a500020f6a02ec121010201743858387005205b40d381ff0a5200141918365046d01763a182c5054a0afc0008529000a05740da403b8012147c013400980161dac01380ad046a00ec00286b500120edc02e806d0e1101763a082c501ba03b415f8431086a0dac15d82c7088a07244ac40098e820cbc0568471024e02140b68709057e0d7402e800901da0e8c1fb8317066a0252076c0dd086a0252004c4df07820dac1f5834f0392002436681df09d203b41ff82b704d103b616382f7097102f645384f880bb02f4043829f03a900ee2918026801308a401d4003804e00e400480030cc2147c02e8038800702b4013800301d706642bd40a3826211ea008c32300220c4a001c003010700e400486610a3e0176004865e800700e400180a503fe0174138805480bb0dac02e4003808a1aac28f81210e860d7c294800500061c2c2208082800707441c3832300060c4a041c4e306be057404182bd01460aca06bc375056e10e2036c32304320b0c03680d7046d03461db823906a6131406840e9870e25e2013c0270dd102960a980a4804f009c373400380060acc15d83f281bb0cbc1ae80d188e20a944a284c3118d01b6027806c819709844328558802300441f9406d86d601b2061c1d905ee0322056c7590eae02b406140b583b2023a038c07107e102b60658757016a196428e80ac819f091c0928291052e09940e540ad815a1b84068811f019e077404740d1815a1b840ec8076819f02b437081330536047c0ee832910ae01041828303096e0d841fb40bf87ee004425b40b58eae) (ReplayFast.packedGroup 5 0x1e43b58379018a1b3c27587bd0df2190c05683ff0866004c35b80190e16003c00d807b0e521d0c0ac801f127e068c0f18014803702b4152843307fe015c026804b026a0ca40ac824b0046102400d84630782046c01f4023800202b42ec85e10b0a14fc02184cd1271006e056843307fe000427584d108121f4422f847308c605040c1821f0b06120c07d809880330764047807906f206c4225803708be056414a804f0f921f1c0868985010e006409f80a90aba114a009c0ad08660ffc00084eb0142134410781df04a6122401a860f0e8618b413a833100360c8c08580130702120c22483f280431cdc000800312fe1ba4330876b00020b7436784eb026613440568165005607642bc8247027201dc01082f700460afc1a58277020a040c040807280470e0c07783f5079e03540408832804300ac09c870b06ea110416e86cf0af21adc0ef83ff00421d0c19785690531008601581390e160a941ba844105ba1b3c2bc86b703be076403b816502660e0c07783f105b20fd418b83290f460f3c02a80210f5a117c10440218bb217843c685a10121002628580008007000428a876b0a1e00060008003028e07340d281d3052e096c08f806500be0184023845b067100060108001001200ea010c001005200260018009058e0bdc0ec84b900fe019c031829703ce05c2004c02f015a002400180010076009c022851d00461adc01080410d9d008e0ec84330a3a09841018205014a0a5407f805500ce00c4178845f004500c6019870a8047134c2198985046e04fc24184530f1e02ea010c027008a147437c86430e6e083c269837d0866138c307878d04a218642ea86110f0e186c2b38543045a0ebc03c824100420d0c01882f90282008a022c51d0cc100be000802f0051009e123802703ae014c08f8119052100be001802f0d9a010612d8050805f1dac000800303b2009c004865f004a02b41ff873504720ec408a847109d213e431585670c52175431385b90c42190437b837300f2005c12c82fb04820eac4558709055a00bc0208327012e120c2aa824f092901060ec844b02fa12e408f831710520dba013c247051e0a5c094811e804304541d78933026e01e43db82ff01620ab413d8020804708b430887870c36159c3098115075e090403c82ab01c220fc0178177044d002601380010076000c2bc80ad0012000406782dd0eee147432186f90d6e1b3c0118038804f02b400080030012009c014c7cf0009009e06782dd0e121dac11c83b10d9a11c427484f90c4e17743d680388047077c116837b09a610cc1ff83af054a051401385e70b3a008c2398463007e01f412e8541064e)) (q (ReplayFast.packedGroup 4 0x14373800d018a001a004c00112fe0014373800d08be005a002c001018200140068112800b00e40048013001a00440008661001e083c2898005016e1ada007c013001a069400a800f000a054406681bb0215005e0a381cd034a074c0328296802b00443308079002600340d2800109a202b4385800f088223d4002813f01ce074c22f806505050046008801381820002008c00d03d1003e2898000801b000400785130019003e3b580010a1a0036002800d0002142c39a800f0e12004c000800d09ca02b423880150472005a007c00d0002142c39a80030646003c00980a10002003427280ad08e2005411c83b7025613e416883810116188426c81cb0c5a0094008810b0782031424181890d99005600180b5001d004e00680010a16003c32f87350006027c3848165048e003416e80f50266000427280ad08e20a941db80150e820d74009401581020e0c0344013865e02f2007c00105de142c006c0050e6e000c000897f0dd203140ec808f0f7a1b3c01080a10ed6003c17b8013002a1adc0fc842d02ae0ea421f8289050e01bc00682d9013a0e2a00ac0ad0e160a94220807906f2028400084d1041e122429d80e70c1e060c1844013818a076419180ab021606c42af8295003a0d541fb810904ed003e001800112fe1ba40ec808f0042) (ReplayFast.packedGroup 2 0x6001439a80050ed600044bf80050dce00342728025001607340d2800903e6051c03a800f000e0edc366823109f2188431585850ace01240b98047033600b418280e5007a0434026804b04ee0a32007c005001a00044bf86e712de07ca003c00112fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2262228 : (runProg 6 (evenMask 217) (s2262228,get4 s2262228 0) p2262228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h73 h84 h90 h92 h122
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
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
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2262228 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1388 u89 89) u92 92),(R u57 Z2493 57),Z3830⟩,⟨(R u90 (R u73 Z469 73) 90),(R u64 Z1619 64),(R (R Z2805 u114 114) u126 126),Z3979⟩,⟨(R u71 Z739 71),(R u101 Z1939 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4107⟩,⟨Z1076,Z2254,Z3578,Z1076⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z1498 u89 89) u125 125),Z2620,Z3873⟩,⟨Z546,Z1712,(R u64 Z2867 64),Z4034⟩,⟨Z794,Z2052,(R u64 Z3278 64),(R Z4127 u124 124)⟩,⟨Z1128,(R (R Z2325 u105 105) u125 125),Z3658,Z1128⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u90 Z1532 90),Z2661,(R Z3933 u124 124)⟩,⟨(R Z597 u92 92),(R (R Z1814 u67 67) u97 97),(R u57 Z2922 57),(R Z4056 u106 106)⟩,⟨Z871,(R Z2142 u58 58),Z3338,(R Z4144 u124 124)⟩,⟨Z1184,Z2382,Z3716,Z1184⟩⟩,⟨⟨(R u71 Z365 71),Z1586,Z2758,(R Z3958 u126 126)⟩,⟨Z675,(R u101 Z1889 101),(R u64 Z3071 64),(R Z4073 u114 114)⟩,⟨(R u84 Z1002 84),Z2227,Z3439,(R Z4160 u126 126)⟩,⟨(R u57 Z1250 57),Z2439,Z3782,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1393 u89 89) u123 123),(R Z2562 u58 58),Z3840⟩,⟨Z499,Z1635,Z2833,Z4003⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1971 7) 37),(R (R Z3263 u123 123) u125 125),(R Z4111 u124 124)⟩,⟨Z1097,(R (R Z2270 u106 106) u124 124),Z3593,Z1097⟩⟩,⟨⟨(R u84 Z187 84),Z1503,(R (R Z2642 u113 113) u123 123),Z3878⟩,⟨Z568,Z1728,Z2889,(R Z4041 u106 106)⟩,⟨Z798,Z2057,(R u64 Z3282 64),Z4131⟩,⟨(R u7 Z1146 7),Z2339,Z3670,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u90 Z1543 90),(R u84 Z2683 84),Z3941⟩,⟨Z609,Z1834,(R u57 Z2926 57),Z4060⟩,⟨Z917,Z2193,Z3357,Z4148⟩,⟨(R u84 Z1215 84),Z2409,Z3724,(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 Z370 71),Z1594,Z2766,Z3964⟩,⟨Z696,(R u101 Z1896 101),(R u57 Z3112 57),(R Z4077 u126 126)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2231,Z3479,Z4164⟩,⟨(R u122 (R u90 Z1333 90) 122),Z2465,Z3789,(R u122 (R u90 Z1333 90) 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1413,(R Z2567 u58 58),Z3859⟩,⟨(R u73 Z522 73),(R (R Z1655 u92 92) u128 128),Z2839,Z4009⟩,⟨Z764,(R u101 (R u71 Z1997 71) 101),(R u64 Z3268 64),(R Z4115 u106 106)⟩,⟨Z1102,(R u37 Z2281 37),Z3619,Z1102⟩⟩,⟨⟨Z264,Z1510,Z2647,Z3882⟩,⟨Z572,(R (R (R (R Z1762 u66 66) u97 97) u106 106) u114 114),Z2901,Z4045⟩,⟨Z802,(R u57 Z2070 57),Z3321,(R Z4135 u106 106)⟩,⟨(R u71 Z1165 71),Z2345,Z3696,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z331 71),Z1565,(R u37 Z2710 37),Z3948⟩,⟨(R u73 Z632 73),Z1865,(R u57 Z3000 57),Z4064⟩,⟨(R Z938 u20 20),(R (R Z2217 u105 105) u123 123),Z3384,Z4152⟩,⟨(R u84 Z1221 84),Z2418,Z3754,(R u84 Z1221 84)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1600,Z2771,(R Z3971 u106 106)⟩,⟨Z701,(R u37 Z1911 37),(R u64 Z3160 64),Z4087⟩,⟨(R (R u84 Z1022 84) u92 92),Z2235,Z3501,(R (R u84 Z1022 84) u92 92)⟩,⟨Z1358,Z2472,Z3805,Z1358⟩⟩⟩,⟨⟨⟨Z141,Z1471,Z2610,Z3863⟩,⟨Z529,(R u37 (R u1 Z1666 1) 37),Z2855,Z4013⟩,⟨Z787,Z2022,(R u64 Z3274 64),Z4122⟩,⟨Z1123,Z2299,Z3647,Z1123⟩⟩,⟨⟨Z288,Z1520,Z2653,Z3923⟩,⟨Z590,Z1787,(R Z2910 u128 128),Z4049⟩,⟨(R u1 Z823 1),Z2126,Z3328,(R Z4139 u106 106)⟩,⟨(R u71 Z1174 71),Z2349,Z3710,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1582,(R u101 Z2729 101),(R Z3954 u114 114)⟩,⟨Z654,(R u37 Z1873 37),(R u57 Z3010 57),Z4069⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2222 u105 105) u123 123),Z3432,(R (R Z4156 u114 114) u126 126)⟩,⟨(R u84 Z1226 84),Z2430,Z3775,(R u84 Z1226 84)⟩⟩,⟨⟨Z453,Z1606,Z2783,Z3975⟩,⟨(R u7 Z720 7),(R u101 Z1934 101),(R Z3183 u58 58),(R Z4099 u126 126)⟩,⟨Z1028,Z2239,Z3545,Z1028⟩,⟨Z1365,(R Z2485 u128 128),Z3823,Z1365⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u57 Z2497 57),Z3833⟩,⟨(R u90 (R u73 Z472 73) 90),(R u64 Z1624 64),Z2806,Z4000⟩,⟨(R u71 Z745 71),(R u101 Z1940 101),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4108 u114 114)⟩,⟨Z1083,Z2256,Z3579,Z1083⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1499 u89 89) u125 125),Z2627,Z3874⟩,⟨Z547,Z1724,Z2882,Z4035⟩,⟨Z795,Z2054,(R u64 Z3279 64),(R Z4128 u126 126)⟩,⟨Z1129,Z2329,Z3663,Z1129⟩⟩,⟨⟨(R u7 Z306 7),Z1534,Z2664,(R Z3935 u126 126)⟩,⟨(R Z598 u92 92),(R (R Z1817 u67 67) u97 97),(R u57 Z2923 57),Z4057⟩,⟨Z883,(R Z2143 u58 58),Z3339,(R Z4145 u126 126)⟩,⟨(R Z1205 u20 20),Z2383,Z3718,(R Z1205 u20 20)⟩⟩,⟨⟨(R u71 Z367 71),Z1588,Z2760,Z3959⟩,⟨Z677,(R u101 Z1891 101),(R Z3076 u58 58),Z4074⟩,⟨(R u84 Z1006 84),Z2228,Z3446,Z4161⟩,⟨(R u57 Z1253 57),Z2457,Z3783,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1400,(R Z2563 u58 58),Z3841⟩,⟨Z500,Z1646,Z2834,Z4005⟩,⟨Z754,(R u37 (R u7 Z1973 7) 37),(R u64 Z3265 64),(R Z4112 u126 126)⟩,⟨Z1098,(R (R Z2273 u106 106) u124 124),Z3596,Z1098⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1504,(R Z2643 u113 113),Z3879⟩,⟨Z569,Z1729,Z2892,Z4042⟩,⟨Z799,Z2059,(R u64 Z3283 64),(R Z4132 u106 106)⟩,⟨(R u7 Z1148 7),Z2340,Z3674,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1553,(R u84 Z2692 84),Z3943⟩,⟨(R (R Z620 u5 5) u9 9),Z1839,(R u57 Z2927 57),Z4061⟩,⟨Z930,Z2194,Z3359,Z4149⟩,⟨Z1217,Z2411,Z3733,Z1217⟩⟩,⟨⟨Z386,Z1595,Z2767,Z3965⟩,⟨Z697,(R u101 Z1901 101),(R u57 Z3118 57),Z4078⟩,⟨(R (R u84 Z1018 84) u92 92),Z2232,Z3486,(R (R Z4165 u124 124) u126 126)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2466,Z3791,(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1468,Z2594,Z3860⟩,⟨(R u73 Z523 73),(R Z1656 u128 128),Z2841,Z4010⟩,⟨Z770,(R u101 (R u71 Z1999 71) 101),(R u64 Z3269 64),Z4116⟩,⟨Z1108,(R u37 Z2285 37),Z3620,Z1108⟩⟩,⟨⟨Z267,Z1514,Z2649,Z3901⟩,⟨Z581,(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),(R Z2906 u128 128),Z4046⟩,⟨Z803,(R u57 Z2076 57),Z3322,(R Z4136 u106 106)⟩,⟨(R u71 Z1167 71),Z2346,Z3701,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z332 71),Z1566,(R u37 Z2712 37),(R Z3951 u106 106)⟩,⟨Z635,Z1867,(R u57 Z3001 57),Z4065⟩,⟨(R u84 Z948 84),(R Z2218 u105 105),Z3385,(R Z4153 u114 114)⟩,⟨Z1222,Z2420,Z3756,Z1222⟩⟩,⟨⟨(R (R (R u73 Z436 73) u89 89) u105 105),Z1601,Z2772,Z3972⟩,⟨Z702,Z1931,Z3166,Z4089⟩,⟨Z1023,Z2236,Z3505,Z1023⟩,⟨Z1362,Z2476,Z3816,Z1362⟩⟩⟩,⟨⟨⟨Z156,Z1472,Z2615,Z3864⟩,⟨(R u73 Z531 73),(R u37 (R u1 Z1672 1) 37),Z2858,(R Z4014 u124 124)⟩,⟨Z788,Z2029,(R u64 Z3275 64),Z4124⟩,⟨Z1124,(R u101 Z2304 101),Z3652,Z1124⟩⟩,⟨⟨Z293,(R u90 Z1527 90),Z2655,Z3925⟩,⟨(R Z593 u92 92),Z1788,(R Z2911 u128 128),Z4050⟩,⟨(R u1 Z830 1),(R Z2138 u58 58),Z3331,(R Z4141 u114 114)⟩,⟨(R u71 Z1175 71),Z2359,Z3712,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1583,(R u101 Z2736 101),Z3955⟩,⟨Z657,(R u37 Z1879 37),(R u57 Z3013 57),(R Z4070 u106 106)⟩,⟨(R u84 Z997 84),Z2223,Z3433,(R Z4157 u114 114)⟩,⟨(R u84 Z1227 84),Z2432,Z3776,(R u84 Z1227 84)⟩⟩,⟨⟨Z455,(R u64 Z1610 64),Z2795,Z3976⟩,⟨(R u7 Z723 7),(R u101 Z1935 101),Z3211,Z4103⟩,⟨Z1032,Z2240,Z3546,Z1032⟩,⟨Z1366,(R Z2486 u128 128),Z3824,Z1366⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 Z2499 57),Z3835⟩,⟨(R u90 Z478 90),Z1627,Z2819,Z4001⟩,⟨(R u71 Z748 71),(R u101 Z1941 101),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4109⟩,⟨Z1094,Z2258,Z3589,Z1094⟩⟩,⟨⟨Z185,Z1500,Z2639,Z3875⟩,⟨Z560,Z1726,Z2886,Z4038⟩,⟨Z796,Z2055,(R u64 Z3280 64),(R Z4129 u126 126)⟩,⟨(R u7 Z1135 7),Z2335,Z3665,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z315 7),(R u90 Z1537 90),Z2679,Z3937⟩,⟨Z599,Z1818,(R u57 Z2924 57),Z4058⟩,⟨(R (R Z885 u20 20) u26 26),Z2170,Z3351,Z4146⟩,⟨Z1210,Z2406,Z3721,Z1210⟩⟩,⟨⟨(R u71 Z368 71),Z1589,Z2762,Z3961⟩,⟨Z678,(R u101 Z1892 101),(R u57 Z3106 57),Z4075⟩,⟨(R u84 Z1008 84),Z2229,Z3454,(R Z4162 u124 124)⟩,⟨(R u90 Z1331 90),Z2462,Z3784,(R u90 Z1331 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1401,(R Z2565 u58 58),Z3854⟩,⟨Z503,(R Z1653 u92 92),Z2836,Z4007⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),(R u64 Z3266 64),Z4113⟩,⟨Z1100,Z2276,Z3613,Z1100⟩⟩,⟨⟨Z247,Z1508,(R (R Z2644 u113 113) u123 123),Z3880⟩,⟨Z570,Z1732,Z2895,Z4043⟩,⟨Z800,Z2060,(R u64 Z3284 64),(R Z4133 u106 106)⟩,⟨(R u7 Z1149 7),Z2341,Z3689,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1554,Z2700,Z3944⟩,⟨(R u73 Z626 73),Z1842,(R u57 Z2928 57),(R Z4062 u124 124)⟩,⟨Z932,Z2195,Z3375,(R Z4150 u124 124)⟩,⟨(R u84 Z1219 84),Z2414,Z3739,(R u84 Z1219 84)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1597,Z2768,Z3968⟩,⟨Z699,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3123 57),Z4079⟩,⟨(R (R u84 Z1020 84) u92 92),Z2233,Z3491,(R Z4166 u124 124)⟩,⟨Z1349,Z2468,Z3792,Z1349⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1469,Z2597,Z3861⟩,⟨Z525,(R (R Z1657 u92 92) u128 128),Z2843,(R Z4011 u114 114)⟩,⟨Z771,(R u101 (R u71 Z2000 71) 101),(R u64 Z3270 64),Z4118⟩,⟨Z1120,(R u37 Z2291 37),Z3644,Z1120⟩⟩,⟨⟨(R Z270 u5 5),Z1515,Z2650,Z3915⟩,⟨Z583,Z1765,(R Z2907 u128 128),(R Z4047 u124 124)⟩,⟨Z804,(R Z2086 u9 9),Z3323,(R (R Z4137 u106 106) u124 124)⟩,⟨(R u71 Z1169 71),Z2347,Z3707,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1580,(R u37 Z2719 37),Z3952⟩,⟨(R Z649 u69 69),Z1869,(R u57 Z3002 57),Z4067⟩,⟨(R u84 Z950 84),(R (R Z2219 u105 105) u123 123),Z3388,(R Z4154 u114 114)⟩,⟨Z1223,Z2424,Z3762,Z1223⟩⟩,⟨⟨Z440,Z1602,Z2773,Z3973⟩,⟨Z704,(R u101 Z1932 101),(R u64 Z3172 64),(R Z4091 u114 114)⟩,⟨Z1025,Z2237,Z3506,Z1025⟩,⟨Z1363,(R Z2482 u128 128),Z3818,Z1363⟩⟩⟩,⟨⟨⟨Z159,Z1487,Z2616,Z3866⟩,⟨(R u73 Z535 73),(R u37 (R u1 Z1677 1) 37),Z2859,(R Z4015 u126 126)⟩,⟨Z790,Z2035,(R u64 Z3276 64),Z4125⟩,⟨Z1125,(R u101 Z2311 101),Z3653,Z1125⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1528,Z2658,(R Z3927 u114 114)⟩,⟨(R Z595 u92 92),Z1799,(R u57 Z2920 57),Z4053⟩,⟨Z833,(R Z2140 u58 58),Z3336,Z4142⟩,⟨Z1177,Z2370,Z3713,Z1177⟩⟩,⟨⟨(R u71 Z361 71),Z1584,(R (R Z2748 u113 113) u125 125),Z3956⟩,⟨Z659,(R u37 Z1880 37),(R u57 Z3014 57),Z4071⟩,⟨(R u84 Z999 84),Z2225,Z3436,Z4158⟩,⟨Z1228,Z2434,Z3778,Z1228⟩⟩,⟨⟨Z458,(R u64 Z1613 64),(R (R Z2801 u114 114) u126 126),(R Z3977 u124 124)⟩,⟨(R u71 Z733 71),(R u101 Z1936 101),Z3237,(R Z4105 u106 106)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2242,Z3572,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1367,(R Z2487 u128 128),Z3825,Z1367⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2542,Z3837⟩,⟨Z493,Z1634,Z2830,Z4002⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1962 7) 37),(R (R Z3262 u123 123) u128 128),Z4110⟩,⟨Z1095,Z2267,Z3591,Z1095⟩⟩,⟨⟨(R u84 Z186 84),Z1502,(R (R Z2641 u113 113) u123 123),Z3876⟩,⟨Z564,Z1727,Z2888,Z4040⟩,⟨Z797,Z2056,(R u64 Z3281 64),Z4130⟩,⟨(R u7 Z1139 7),Z2336,Z3668,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u90 Z1538 90),(R u84 Z2680 84),Z3939⟩,⟨Z602,Z1828,(R u57 Z2925 57),(R Z4059 u114 114)⟩,⟨(R u90 (R u84 Z901 84) 90),Z2191,Z3352,(R Z4147 u114 114)⟩,⟨(R u84 Z1213 84),Z2408,Z3722,(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 Z369 71),Z1592,Z2764,Z3963⟩,⟨Z688,(R u101 Z1895 101),(R u57 Z3111 57),(R Z4076 u124 124)⟩,⟨(R u84 Z1012 84),Z2230,Z3458,(R Z4163 u126 126)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z2463,Z3786,(R u122 (R u90 Z1332 90) 122)⟩⟩⟩,⟨⟨⟨Z61,Z1404,(R Z2566 u58 58),Z3858⟩,⟨(R u73 Z520 73),(R (R Z1654 u92 92) u128 128),Z2837,(R Z4008 u106 106)⟩,⟨Z759,(R u101 (R u71 Z1988 71) 101),(R u64 Z3267 64),(R Z4114 u106 106)⟩,⟨Z1101,(R u37 Z2278 37),Z3616,Z1101⟩⟩,⟨⟨Z261,Z1509,(R (R Z2646 u113 113) u123 123),Z3881⟩,⟨Z571,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2897,(R Z4044 u114 114)⟩,⟨Z801,(R u57 Z2067 57),Z3319,(R (R Z4134 u106 106) u114 114)⟩,⟨(R u71 Z1163 71),Z2342,Z3690,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1564,(R u37 Z2703 37),Z3945⟩,⟨(R u73 Z631 73),Z1844,(R (R u57 Z2929 57) u58 58),(R Z4063 u126 126)⟩,⟨Z935,Z2201,Z3382,(R Z4151 u126 126)⟩,⟨(R u84 Z1220 84),Z2415,Z3752,(R u84 Z1220 84)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1598,Z2770,Z3970⟩,⟨Z700,(R u37 Z1910 37),(R u57 Z3124 57),(R Z4085 u106 106)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2234,Z3500,(R Z4167 u126 126)⟩,⟨Z1355,Z2470,Z3801,Z1355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1470,Z2604,Z3862⟩,⟨Z526,(R (R Z1658 u92 92) u128 128),Z2850,Z4012⟩,⟨Z775,Z2011,(R u64 Z3271 64),(R Z4120 u114 114)⟩,⟨Z1121,(R u37 Z2294 37),Z3645,Z1121⟩⟩,⟨⟨Z287,Z1516,Z2652,(R Z3921 u106 106)⟩,⟨Z587,Z1773,(R Z2909 u128 128),(R Z4048 u126 126)⟩,⟨(R u1 Z814 1),Z2122,Z3327,(R (R Z4138 u106 106) u126 126)⟩,⟨(R u71 Z1172 71),Z2348,Z3708,(R u71 Z1172 71)⟩⟩,⟨⟨Z334,Z1581,Z2722,Z3953⟩,⟨Z652,Z1870,(R u57 Z3003 57),Z4068⟩,⟨(R u84 Z952 84),(R (R Z2220 u105 105) u123 123),Z3390,(R (R Z4155 u114 114) u124 124)⟩,⟨(R u84 Z1225 84),Z2427,Z3763,(R u84 Z1225 84)⟩⟩,⟨⟨Z451,Z1605,Z2776,(R Z3974 u114 114)⟩,⟨(R u7 Z716 7),(R u101 Z1933 101),(R u64 Z3173 64),(R Z4097 u124 124)⟩,⟨Z1027,Z2238,Z3534,Z1027⟩,⟨Z1364,(R Z2484 u128 128),Z3821,Z1364⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z1496 u89 89) u125 125),Z2618,Z3868⟩,⟨Z538,(R u37 (R u1 Z1678 1) 37),Z2862,Z4016⟩,⟨Z791,Z2051,(R u64 Z3277 64),(R Z4126 u124 124)⟩,⟨Z1126,(R u101 Z2317 101),Z3656,Z1126⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u90 Z1531 90),Z2659,Z3929⟩,⟨(R Z596 u92 92),(R (R Z1813 u67 67) u97 97),(R u57 Z2921 57),Z4055⟩,⟨Z864,(R Z2141 u58 58),Z3337,Z4143⟩,⟨Z1182,(R (R Z2380 u106 106) u126 126),Z3715,Z1182⟩⟩,⟨⟨(R u71 Z362 71),Z1585,Z2753,(R Z3957 u124 124)⟩,⟨Z670,(R u37 (R Z1888 u5 5) 37),(R u57 Z3015 57),Z4072⟩,⟨(R u84 Z1000 84),Z2226,Z3437,(R Z4159 u124 124)⟩,⟨(R u57 Z1248 57),Z2435,Z3780,(R u57 Z1248 57)⟩⟩,⟨⟨(R u73 Z467 73),(R u64 Z1616 64),(R (R Z2804 u114 114) u126 126),(R Z3978 u126 126)⟩,⟨(R u71 Z736 71),(R u101 Z1937 101),Z3257,Z4106⟩,⟨(R (R Z1075 u69 69) u81 81),Z2243,Z3574,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1384,(R u57 Z2490 57),Z3829,Z1384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2262228 ok2262228)
